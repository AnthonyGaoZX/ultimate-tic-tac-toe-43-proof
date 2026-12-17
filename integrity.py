"""Verify the SHA-256 inventory of this research copy. Python 3.10+."""
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
INVENTORY = 'checks/SHA256SUMS'


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def check(root, rows):
    seen = set()
    for line in rows:
        m = re.fullmatch(r'([0-9a-f]{64})  ([a-zA-Z0-9./_-]+)', line)
        if not m:
            raise ValueError('Malformed digest line')
        target, name = m.groups()
        if name in seen or name==INVENTORY or any(x in ('','.','..') for x in name.split('/')):
            raise ValueError('Invalid or duplicate path '+name)
        path = root/name
        if not path.resolve().is_relative_to(root) or not path.is_file():
            raise ValueError('Missing or unsafe file '+name)
        if digest(path)!=target:
            raise ValueError('SHA-256 mismatch for '+name)
        seen.add(name)
    if not seen:
        raise ValueError('Empty manifest')
    return len(seen)


if __name__=='__main__':
    count = check(ROOT,(ROOT/INVENTORY).read_text('ascii').splitlines())
    print('OK',count,'files')
