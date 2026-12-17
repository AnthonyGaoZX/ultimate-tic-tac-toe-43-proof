"""Build from source, regenerate both DAGs and independently verify them.

Set CXX to a C++20 compiler or UT3_ZIG to the Zig executable.
"""
import gzip, hashlib, os, subprocess, sys
from pathlib import Path

def run(*args):
    print('+',*args,flush=True)
    subprocess.run(args,check=True)

def compile_one(name):
    zig=os.getenv('UT3_ZIG')
    cc=[zig,'c++'] if zig else [os.getenv('CXX','g++')]
    exe=f'tmp/{name}'+('.exe' if os.name=='nt' else '')
    run(*cc,'-std=c++20','-O3','-DNDEBUG','-march=native','src/'+name+'.cpp','-o',exe)
    return exe

def main():
    Path('tmp').mkdir(exist_ok=True)
    p=sys.executable
    print('Python',sys.version,flush=True)
    run(p,'tests.py')
    run(p,'crosscheck.py',compile_one('cross'))
    solve=compile_one('solve')
    run(p,'upper.py','tmp/new-upper.gz')
    run(solve,'41','45000000','root','tmp/generated.bin')
    run(p,'upper.py','tmp/new-lower.gz','--pack','tmp/generated.bin')
    for side in ('upper','lower'):
        generated=Path(f'tmp/new-{side}.gz').read_bytes()
        supplied=Path(f'certs/{side}43.ut3.gz').read_bytes()
        # zlib versions can differ while encoding identical proof bytes.
        if gzip.decompress(generated)!=gzip.decompress(supplied):
            raise RuntimeError('DAG bytes differ: '+side)
        print('IDENTICAL DAG',side,'gzip identical',generated==supplied,
              'raw sha256',hashlib.sha256(gzip.decompress(generated)).hexdigest(),flush=True)
    run(p,'verify.py')
    run(p,'fastverify.py',compile_one('fastcheck'))
    print('REPRODUCED both certificates from source, including negative controls')

if __name__=='__main__': main()
