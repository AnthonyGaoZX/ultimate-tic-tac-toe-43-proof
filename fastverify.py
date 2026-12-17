"""Optional second reader. Pass the compiled fastcheck executable as argv[1]."""
import gzip
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic
import sys

def main(binary):
    lower=gzip.decompress(Path('certs/lower43.ut3.gz').read_bytes())
    upper=gzip.decompress(Path('certs/upper43.ut3.gz').read_bytes())
    with TemporaryDirectory() as tmp:
        def test(kind,target,data,valid,reason):
            path=Path(tmp)/'test.bin'
            path.write_bytes(data)
            print(reason,kind,target,flush=True)
            t=monotonic()
            result=subprocess.run([binary,str(path),kind,str(target)],text=True,capture_output=True)
            print(result.stdout.strip() or result.stderr.strip(),f'wall={monotonic()-t:.3f}s',flush=True)
            if valid and (result.returncode or 'ACCEPT' not in result.stdout): raise RuntimeError(reason)
            if not valid and (result.returncode!=2 or 'REJECT' not in result.stderr): raise RuntimeError(reason)
        i=lower.index(b'\n')+1
        test('L',43,lower[:i]+b'\xfe'+lower[i+1:i+100],False,'missing first branch')
        test('L',43,lower[:i+18]+b'\0'+lower[i+19:i+110],False,'occupied cell')
        test('U',43,upper[:-1],False,'truncated')
        test('U',43,upper+b'1',False,'trailing')
        test('U',41,upper.replace(b'U 43',b'U 41',1),False,'overstrong bound')
        test('U',43,upper,True,'full upper')
        test('L',43,lower,True,'full lower')
if __name__=='__main__': main(sys.argv[1])
