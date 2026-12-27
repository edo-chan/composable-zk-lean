"""Freeze only data reachable from the public RV32 kernel environment and type."""
from pathlib import Path
from struct import pack_into, unpack_from
import re
import subprocess


def assemble(dump):
    # Lean 4.19's 32-bit object layout with the probe's standard malloc build.
    # Each odd word is an immediate. Only typed reference slots are relocated.
    base, env, ty = unpack_from('<III', dump)
    heap = dump[12:]
    objects = []
    labels = {}
    data = bytearray()
    relocations = []

    def reference(slot, ptr):
        if ptr & 1:
            return str(ptr)
        if ptr not in labels:
            labels[ptr] = f'.Llean{len(objects)}'
            objects.append(ptr)
        relocations.append((slot, ptr))
        return labels[ptr]

    if (ty | env | base) & 3 or len(heap) > 8388608:
        raise ValueError('invalid snapshot roots or heap')
    offsets = {}
    with Path('snapshot.S').open('w') as asm:
        print('.section .rodata.frozen,"a",@progbits\n.balign 8\n.global frozen\nfrozen:', file=asm)
        print(f'.long {reference(0, env)}, {reference(4, ty)}', file=asm)
        data.extend(bytes(8))
        # The list grows as references are discovered. Preserve sharing exactly.
        for ptr in objects:
            i = ptr - base
            if i % 4 or i < 4 or i + 8 > len(heap):
                raise ValueError('pointer outside the captured Lean heap')
            _, stored, other, tag = unpack_from('<IHBB', heap, i)
            if tag <= 243:  # LeanMaxCtorTag
                size = stored or unpack_from('<I', heap, i - 4)[0]
                if not 8 + 4 * other <= size <= 8 + 4 * other + 1024:
                    raise ValueError('invalid constructor size')
                fields = range(2, 2 + other)
            elif tag in (246, 248, 249):  # Array, ScalarArray, String
                count, capacity = unpack_from('<II', heap, i + 8)
                if count > capacity:
                    raise ValueError('invalid array size')
                size = {246: 16 + 4 * count, 248: 16 + other * count, 249: 20 + count}[tag]
                fields = range(4, 4 + count) if tag == 246 else ()
            else:
                raise ValueError(f'unsupported Lean object {tag}, cannot copy external pointers')

            raw = bytearray(heap[i:i + size])
            if len(raw) != size:
                raise ValueError('truncated object')
            # lean_set_non_heap_header: immutable, no reference counts or allocator.
            pack_into('<IH', raw, 0, 0, size if tag <= 243 else 1)
            if tag > 243:
                pack_into('<I', raw, 12, count)  # discard unused capacity
            raw += bytes(-size % 4)
            data.extend(bytes(-len(data) % 8))
            offsets[ptr] = len(data)
            words = unpack_from(f'<{len(raw) // 4}I', raw)
            values = [reference(len(data) + 4 * j, w) if j in fields else str(w)
                      for j, w in enumerate(words)]
            print('.balign 8\n' + labels[ptr] + ': .long ' + ','.join(values), file=asm)
            data.extend(raw)
    subprocess.run(['riscv32im-osx-arm64/bin/riscv32-unknown-elf-gcc', '-march=rv32im',
                    '-mabi=ilp32', '-c', 'snapshot.S', '-o', 'obj/snapshot.o'], check=True)
    return data, [(slot, offsets[ptr]) for slot, ptr in relocations]


def check_link(data, relocations):
    # Check the final ELF's complete read-only region, including every reference
    # and both roots, against the original heap with the link base applied.
    line = re.search(r'^\s*([0-9a-f]+)\s+[0-9a-f]+\s+0\s+1\s+frozen$', Path('guest.map').read_text(), re.M)
    if not line:
        raise ValueError('missing frozen symbol')
    address = int(line[1], 16)
    for slot, offset in relocations:
        pack_into('<I', data, slot, address + offset)
    elf = Path('cache/riscv32im-risc0-zkvm-elf/release/test-kernel').read_bytes()
    phoff = unpack_from('<I', elf, 28)[0]
    stride, count = unpack_from('<HH', elf, 42)
    for i in range(count):
        kind, start, vaddr, _, size, _, flags, _ = unpack_from('<8I', elf, phoff + i * stride)
        if kind == 1 and flags == 4 and vaddr <= address and address + len(data) <= vaddr + size:
            pos = start + address - vaddr
            if elf[pos:pos + len(data)] == data:
                return
    raise ValueError('linked snapshot differs from initialized kernel objects')
