"""Compare the plain, packed and triple-system rules in a fresh Lean project."""
import re
import replay_kernel as kr


def agreement():
    kr.ROOTS = ['UT3.Agreement.'+s for s in
                'same_game plain_time opening_cutoff packed_cutoff'.split()]
    kr.BAD_THEOREM = 'UT3.Agreement.opening_cutoff'
    kr.EXTRA_DECLARATIONS = ['UT3.Agreement.translate','UT3.Agreement.Valid',
                             'UT3.Can','Triples.Force','Triples.Nine.rules']

    def sources():
        lean = kr.HERE/'lean'
        data = {}
        pending = ['Agreement']
        while pending:
            name = pending.pop()
            path = name.replace('.','/')+'.lean'
            if path in data or name=='Init':
                continue
            source = (lean/path).read_bytes().replace(b'\r\n',b'\n')
            if re.search(rb'\b(?:sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b',
                         source):
                raise ValueError('unexpected token in '+path)
            data[path] = source
            pending.extend(re.findall(r'^import ([a-zA-Z0-9_.]+)$',source.decode(),re.M))
        # No solution of the standard game may be imported.
        permitted = {'Game','Tile','Cost','Bound','Plain'}
        for path in data:
            if path.startswith('UT3/') and path[4:-5] not in permitted:
                raise ValueError('unexpected dependency '+path)
        data['lean-toolchain'] = (lean/'lean-toolchain').read_bytes().replace(b'\r\n',b'\n')
        data['lakefile.toml'] = kr.LAKE + (
            b'\n[[lean_lib]]\nname = "Triples"\n\n[[lean_lib]]\nname = "VisitControl"\n'
            b'\n[[lean_lib]]\nname = "Agreement"\n')
        data['Kernel43.lean'] = b'import Agreement\n'
        audit = 'import Kernel43\n' + ''.join(
            f'#check @{t}\n#print axioms {t}\n' for t in kr.ROOTS)
        data['KernelAudit.lean'] = audit.encode()
        return data

    kr.sources = sources


if __name__=='__main__':
    agreement()
    kr.main()
