SECTIONS {
  .lean_state ALIGN(4096) : {
    __lean_start = .;
    LONG(0x4c45414e)
    *libprobe.a:*(.data .data.* .bss .bss.* .sdata .sdata.* .sbss .sbss.*)
    *libc.a:*(.data .data.* .bss .bss.* .sdata .sdata.* .sbss .sbss.*)
    *libstdc++.a:*(.data .data.* .bss .bss.* .sdata .sdata.* .sbss .sbss.*)
    . = ALIGN(4096);
    *(.lean_arena)
    __lean_end = .;
  }
}
INSERT AFTER .data;
