"""Verify both strategy certificates with stock Python 3.10 or later."""
import hashlib
import subprocess
import sys
from pathlib import Path

def run(*args):
    print('+ python',*args,flush=True)
    subprocess.run([sys.executable,*args],check=True)

def main():
    for line in Path('certs/SHA256SUMS').read_text('ascii').splitlines():
        digest,name=line.split()
        if hashlib.sha256((Path('certs')/name).read_bytes()).hexdigest()!=digest:
            raise ValueError('wrong checksum: '+name)
        print('SHA-256 OK',name,flush=True)
    lo,up='certs/lower43.ut3.gz','certs/upper43.ut3.gz'
    run('negative.py',lo,up)
    run('checker.py',up,'U','43')
    run('checker.py',lo,'L','43')
    print('VERIFIED: open variant, D* = 43 plies')

if __name__=='__main__': main()
