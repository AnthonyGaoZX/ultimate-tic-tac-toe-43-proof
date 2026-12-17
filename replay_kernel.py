"""Rebuild the analytic proof from source, replay, export, and attack its proof term.

Only the lean/ subtree and this file are needed. No game engine, advice,
certificate, mathlib, pre-built .olean, downloaded script or C compiler input.
"""
import argparse, gzip, hashlib, json, os, re, shutil, subprocess, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = 'Game Tile Cost Bound Plain Strategy History'.split()
KERNEL = ('Count Route Bridge Spread Lock Geometry Seven Core Last Arena Pivot '
          'Wheel Twin Middle Loop Deviation Opening Start Attack Finale Special Launch Full '
          'Charges Isolated FarRound FarStart').split()
AX = {'propext', 'Classical.choice', 'Quot.sound'}
BAD_THEOREM = 'UT3.Kernel.exact43'
EXTRA_DECLARATIONS = ['UT3.Exact', 'UT3.Sharp43']
ROOTS = ['UT3.Kernel.' + s for s in 'lower upper exact43 plain43 sharp43 unique_first'.split()]
LAKE = b'''name = "ut3kernel"
version = "1.0.0"
defaultTargets = ["Kernel43"]

[[lean_lib]]
name = "UT3"

[[lean_lib]]
name = "Kernel43"
'''

def sources():
    files = ['lean-toolchain', 'Kernel43.lean', 'KernelAudit.lean']
    files += ['UT3/' + k + '.lean' for k in CORE]
    files += ['UT3/Kernel/' + k + '.lean' for k in KERNEL]
    src = {f: (HERE / 'lean' / f).read_bytes().replace(b'\r\n', b'\n') for f in files}
    src['UT3.lean'] = b'import UT3.Kernel.FarStart\n'
    src['lakefile.toml'] = LAKE
    for f, b in src.items():
        if re.search(rb'\b(?:sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b', b):
            raise ValueError('unexpected token in ' + f)
    return src

def sha(b):
    return hashlib.sha256(b).hexdigest()

def run(*cmd, out=None, bad=False):
    cmd = list(map(str, cmd))
    print('$', *cmd, ('> ' + out if out else ''), flush=True)
    t = time.monotonic()
    if out:
        with open(out, 'wb') as f:
            p = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.PIPE)
        result = p.stderr
    else:
        p = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        result = p.stdout
    s = result.decode('utf8', errors='replace')
    if s:
        print(s[:2600] + '\n[omitted]\n' + s[-700:] if bad and len(s) > 3500 else s.rstrip())
    print('exit', p.returncode, 'seconds', round(time.monotonic()-t, 3), flush=True)
    if bad:
        rejected = ('assertion failed: self.def_eq(u, v)' in s if cmd[0] == 'nanoda_bin'
                    else BAD_THEOREM in s)
        if p.returncode == 0 or not rejected:
            raise RuntimeError('the malformed proof was not rejected with the expected type error')
    elif p.returncode:
        raise RuntimeError('nonzero exit')
    return s

def build():
    src = sources()
    for path, data in src.items():
        f = Path(path)
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_bytes(data)
    print('fresh project', len(src), 'files, normalized source manifest',
          sha(''.join(f'{sha(b)}  {k}\n' for k, b in sorted(src.items())).encode()))
    run('lake', 'env', 'lean', '--version')
    run('lake', 'build', 'Kernel43')
    audit = run('lake', 'env', 'lean', 'KernelAudit.lean')
    for k in ROOTS:
        m = re.search(re.escape("'" + k + "' depends on axioms: [") + r'([^\]]+)\]', audit)
        if not m or set(m[1].split(', ')) != AX:
            raise ValueError('axiom audit failed: ' + k)

def export():
    run('lake', 'env', 'leanexport', 'Kernel43', '--', *ROOTS, out='good.jsonl')

def corrupt():
    """Require the named roots and axiom set, change the proof, never the proposition."""
    names = {0: ''}
    axioms, roots = set(), set()
    prop = None
    changed = 0
    with open('good.jsonl', 'rb') as src, open('wrong.jsonl', 'wb') as dst:
        for line in src:
            if line.startswith(b'{"in":'):
                z = json.loads(line)
                d = z.get('str', z.get('num'))
                names[z['in']] = (names[d['pre']] + '.' + str(d.get('str', d.get('num')))).lstrip('.')
            elif b'"sort":0' in line:
                z = json.loads(line)
                if z.get('sort') == 0:
                    prop = z['ie']
            elif line.startswith(b'{"axiom":'):
                decl = json.loads(line)['axiom']
                axioms.add(names[decl['name']])
            elif line.startswith(b'{"thm":'):
                z = json.loads(line)
                decl = z['thm']
                name = names[decl['name']]
                if name in ROOTS:
                    print(name, 'type', decl['type'], 'proof', decl['value'])
                    roots.add(name)
                if name == BAD_THEOREM:
                    if prop is None or prop == decl['value']:
                        raise ValueError('no distinct replacement term')
                    decl['value'] = prop
                    line = json.dumps(z, separators=(',', ':')).encode() + b'\n'
                    changed += 1
            dst.write(line)
    if changed != 1 or roots != set(ROOTS) or axioms != AX:
        raise ValueError((changed, roots, axioms))
    print('roots found, axioms', sorted(axioms))
    for label in ('good', 'wrong'):
        b = Path(label + '.jsonl').read_bytes()
        print(label, 'bytes', len(b), 'sha256', sha(b))

def check_external(only_rust=False):
    corrupt()
    for label in ('good', 'wrong'):
        bad = label == 'wrong'
        cfg = dict(export_file_path=label + '.jsonl', use_stdin=False, num_threads=3,
                   stack_size_bytes=134217728, permitted_axioms=sorted(AX),
                   unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                   pp_declars=ROOTS + EXTRA_DECLARATIONS, pp_to_stdout=True,
                   pp_options=dict(proofs=False), print_success_message=True)
        config = label + '.json'
        Path(config).write_text(json.dumps(cfg, indent=2), encoding='ascii')
        print(config, json.dumps(cfg))
        s = run('nanoda_bin', config, bad=bad)
        if not bad and (any(k not in s for k in ROOTS) or 'with no errors' not in s):
            raise ValueError('required output missing from Rust checker')
        if not only_rust:
            for name in ('leanchecker', 'leanchecker-paranoid'):
                run('lake', 'env', name, '--from-export', label + '.jsonl', bad=bad)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save', type=Path, help='write successful exported closure as gzip')
    parser.add_argument('--read', type=Path, help='only check an existing .jsonl.gz export')
    parser.add_argument('--rust-only', action='store_true',
                        help='use nanoda alone when replaying a .jsonl.gz with --read')
    parser.add_argument('--build-only', action='store_true', help='compile and inspect axioms only')
    parser.add_argument('--skip-fresh', action='store_true', help='omit full imported-environment replay')
    parser.add_argument('--work', type=Path, help='keep a new scratch directory for inspection')
    a = parser.parse_args()
    if a.rust_only and not a.read or a.read and (a.save or a.build_only) or a.build_only and a.save:
        parser.error('incompatible operations')
    original = Path.cwd()
    read = a.read.resolve() if a.read else None
    save = a.save.resolve() if a.save else None
    tmp = HERE / 'tmp'
    tmp.mkdir(exist_ok=True)
    work = a.work.resolve() if a.work else Path(tempfile.mkdtemp(dir=tmp, prefix='replay-'))
    if a.work:
        work.mkdir(parents=True)
    print('fresh work directory')
    os.environ.pop('LEAN_PATH', None)
    os.environ.pop('LEAN_SRC_PATH', None)
    os.environ.setdefault('LEAN_NUM_THREADS', '3')
    try:
        os.chdir(work)
        if not read:
            build()
            if a.build_only:
                print('OK build and audit')
                return
            if not a.skip_fresh:
                run('lake', 'env', 'leanchecker', '-v', '--fresh', 'Kernel43')
            export()
        else:
            if not a.rust_only:
                Path('lean-toolchain').write_bytes((HERE/'lean/lean-toolchain').read_bytes())
                Path('lakefile.toml').write_bytes(LAKE)
            b = read.read_bytes()
            print('input', read.name, 'gzip sha256', sha(b))
            Path('good.jsonl').write_bytes(gzip.decompress(b))
        check_external(a.rust_only)
        if save:
            data = gzip.compress(Path('good.jsonl').read_bytes(), compresslevel=9, mtime=0)
            save.parent.mkdir(exist_ok=True, parents=True)
            save.write_bytes(data)
            print('saved', save.name, len(data), 'bytes, sha256', sha(data))
        print('OK all requested proof checks and negative controls')
    finally:
        os.chdir(original)
        if not a.work:
            shutil.rmtree(work)

if __name__ == '__main__':
    main()
