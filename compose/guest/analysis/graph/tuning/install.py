from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def tune_snapshot(expression_cache=False, prepared=False):
    """Keep the disposable probe's stock objects and loader for reproducibility."""
    if Path('tuned').exists():
        raise FileExistsError('Use a fresh disposable probe for a tuned build.')
    mode = 'expression-cache' if expression_cache else 'stock'
    subprocess.run(['bash', HERE / 'compile.sh', mode], check=True)
    link = Path('linkguest').read_text()
    archive = '$AR rcs libprobe.a obj/*.o'
    marker = 'println!("cargo:rustc-link-arg=--wrap=__cxa_throw");'
    if link.count(archive) != 1 or link.count(marker) != 1:
        raise ValueError('Unexpected link driver, review it before tuning')
    link = link.replace(archive, '$AR rcs libprobe.a tuned/*.o obj/snapshot.o')
    flags = [
        '--symbol-ordering-file=$T/tuned/hot-symbols.txt',
        '--no-warn-symbol-ordering',
    ]
    if prepared:
        flags.insert(0, '-T$T/lean-state.ld')
    lines = [f'println!("cargo:rustc-link-arg={arg}");' for arg in flags]
    driver = Path('tuned/linkguest')
    driver.write_text(link.replace(marker, '\n'.join([marker, *lines])))
    driver.chmod(0o755)
    return './tuned/linkguest'
