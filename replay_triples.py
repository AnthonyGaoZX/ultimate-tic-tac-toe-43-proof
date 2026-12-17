"""Rebuild the parameterised game proof without the fixed-board project."""
import re
import replay_kernel as kr


def triples():
    kr.ROOTS = ['Triples.'+s for s in
                ('attains upper lower only_doubles criterion last_choice '
                 'first_iff split_formula dichotomy design threshold_iff fast_iff '
                 'capacity_count bonus_clique classification fixed_double '
                 'Matching.matching_formula Matching.cover_iff '
                 'Cone.vertex_cover Cone.degree_four Cone.blocks_nd '
                 'Ternary.lines Ternary.cap_time Ternary.cap_bound Ternary.affine_time '
                 'Binary.lines Binary.maximum Binary.projective_time Unequal.two_times '
                 'Ternary.secant_bound Switch.maximum_shape Switch.local_time '
                 'Switch.switched Switch.family '
                 'Twist.large_form Twist.reduction Packing.greedy Packing.minimum '
                 'Packing.realised Packing.complete_system '
                 'Packing.three_values Packing.distinguish Packing.rational_gap '
                 'Packing.omission Packing.compare Packing.delay Packing.recognition Packing.local_bound '
                 'Nine.nine Nine.by45 Affine.plane Fano.fano Uneven.uneven').split()]
    kr.BAD_THEOREM = 'Triples.criterion'
    kr.EXTRA_DECLARATIONS = ['Triples.Universal', 'Triples.AttackPoint', 'Triples.Strong',
                             'Triples.Rooted', 'Triples.Defenders', 'Triples.deadline',
                             'Triples.Exact', 'Triples.Force', 'Triples.index',
                             'Triples.SplitsAt', 'Triples.AllSplit', 'Triples.threshold',
                             'Triples.Matching.Maximum', 'Triples.Cone.Covers', 'Triples.Cone.Minimum',
                             'Triples.Uncovered', 'Triples.localIndex', 'Triples.first',
                             'Triples.Ternary.Largest', 'Triples.Ternary.ProgressionFree',
                             'Triples.Binary.add', 'Triples.Unequal.rules',
                             'Triples.Switch.singleMask', 'Triples.Switch.regular',
                             'Triples.Switch.Margin', 'Triples.Switch.exampleSeed',
                             'Triples.Twist.complete', 'Triples.Twist.Least', 'Triples.Twist.Supported',
                             'Triples.Packing.label', 'Triples.Packing.selected', 'Triples.Packing.order',
                             'Triples.Packing.CoverNumber', 'Triples.Packing.Near',
                             'Triples.Packing.Taken', 'Triples.Packing.query', 'Triples.Packing.switches',
                             'Triples.Transitive', 'Triples.Steiner', 'Triples.Independence']
    kr.LAKE = kr.LAKE.replace(b'name = "UT3"', b'name = "Triples"\n\n[[lean_lib]]\nname = "VisitControl"')

    def sources():
        lean = kr.HERE / 'lean'
        modules = sorted((lean/'Triples').glob('*.lean'))
        data = [lean/'lean-toolchain',lean/'VisitControl.lean',lean/'Triples.lean',*modules]
        src = {s.relative_to(lean).as_posix():s.read_bytes().replace(b'\r\n',b'\n')
               for s in data}
        for name, source in src.items():
            if re.search(rb'\b(?:sorry|admit|native_decide|axiom|sorryAx|ofReduceBool|trustCompiler)\b',
                         source):
                raise ValueError('unexpected token in '+name)
        src['lakefile.toml'] = kr.LAKE
        src['Kernel43.lean'] = b'import Triples\n'
        audit = 'import Kernel43\n' + ''.join(
            f'#check @{t}\n#print axioms {t}\n' for t in kr.ROOTS)
        src['KernelAudit.lean'] = audit.encode()
        return src

    kr.sources = sources


if __name__ == '__main__':
    triples()
    kr.main()
