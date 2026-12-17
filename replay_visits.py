"""Audit the directed-graph theorems in isolation, with no UT3 imports."""
import re
import replay_kernel as kr


def visits():
    kr.ROOTS = ['VisitControl.'+s for s in
                'scatter scatter_first visit_bound visit_iff capacity two_extra'.split()]
    kr.BAD_THEOREM = 'VisitControl.visit_iff'
    kr.EXTRA_DECLARATIONS = ['VisitControl.May', 'VisitControl.Keep', 'VisitControl.Send',
                             'VisitControl.OneEach', 'VisitControl.Together']
    kr.LAKE = kr.LAKE.replace(b'name = "UT3"', b'name = "VisitControl"')

    def sources():
        lean = kr.HERE / 'lean'
        src = {s: (lean/s).read_bytes().replace(b'\r\n', b'\n')
               for s in ['lean-toolchain', 'VisitControl.lean']}
        source = src['VisitControl.lean']
        if re.search(rb'\b(?:sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b',
                     source):
            raise ValueError('unexpected token in VisitControl.lean')
        src['lakefile.toml'] = kr.LAKE
        src['Kernel43.lean'] = b'import VisitControl\n'
        audit = 'import Kernel43\n' + ''.join(
            f'#check @{t}\n#print axioms {t}\n' for t in kr.ROOTS)
        src['KernelAudit.lean'] = audit.encode()
        return src

    kr.sources = sources


if __name__ == '__main__':
    visits()
    kr.main()
