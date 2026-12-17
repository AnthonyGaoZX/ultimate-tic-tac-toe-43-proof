"""Run all the proof-term checks in replay_kernel.py, with extra opening theorems."""
import replay_kernel as kr


def extend():
    base = kr.sources
    kr.KERNEL = kr.KERNEL + ('Prefix Reserve RimEight Early Choice Partial Sprint Shift '
                             'Intercept Quiet FinalGrid Shield Barricade Corner Perimeter Rivals '
                             'LastShot Seventh SeventhB Marks Spokes Ledger FirstSpokes Nine '
                             'Pairs Repeat Fourth Stripes Lanes Crossing Rays OppositeLines '
                             'FinalReturn OuterLine ThirdEdge Third FirstNine Joint ReserveExit '
                             'Release Funds Blocks Keep FourSet Fans Duel EndSpecial Pressure '
                             'Dry Slack ReserveTwo ThreeHold Exchange AfterFour FreeLoop Restore '
                             'ChoiceSet UseSet Nineteen Shutter Screen LastOffer Passage '
                             'SafeFour AfterSend Frame Eleven FiveOnly Aside CloseB Fence AvoidB '
                             'Slim ThinFinal RemoveHot Spent Panel Clamp Rules4 Plans UsePlans '
                             'FiveOpen Twelve ShortScreen Quick Ends FreshFour SpentPlans '
                             'SpentFour FreeAt24 AtB24 Corridor Jump OneSpare Links Trip '
                             'ThreePairs Target Aligned Patch Trail Fork Arrival Depart Ninth '
                             'Port TwentyFour TablePlay Guide SevenReply CentralPlay Numbers '
                             'CountEnd CountSeven Totals Census Independent Spine NextMove '
                             'Freedom ForkCount Choices Interchange Location Boards Stationary '
                             'BoardReplies').split()
    kr.ROOTS = kr.ROOTS + ['UT3.Kernel.' + s for s in
                           ('Prefix.at16 Prefix.response Rim.response7 Attack.Post.either '
                            'Shift.both23 Shift.exact37 Core.redirect Center.response13 '
                            'Center.handled Ring.Seven.close Ring.Marks.busy '
                            'Ring.Matching.wheel9 Ring.Two.delay Ring.repeatHub '
                            'Center.response11 Stripe.Table.close Stripe.Parallel.wheel9 '
                            'Stripe.throughLine Center.response9 first_nine exact_prefixes '
                            'Core.common before_release Late.reserved Late.Reserve.options '
                            'Guard.Bank.route Guard.Zone.guard Guard.pair4 Guard.Layout.deflect '
                            'Late.bothExact Late.back24 Late.Once.secondD Three.Slack.resist '
                            'Three.Net.finish Three.Fresh.resist Three.Rack.only '
                            'Three.Freed.fresh Three.Returned.attack Three.Freed.onlyReply '
                            'Three.tenth Three.Screen.guard Three.later Three.normal Three.holdD '
                            'Three.Frame.play Three.eleventh Three.Freed.five Three.Aside.wait '
                            'Three.Freed.forbidB Three.fenced Three.keepOut Three.Slim.resist '
                            'Three.Fresh.resistSlim Three.Rack.doubleLock Three.Carried.off '
                            'Three.Carried.remove Three.Carried.delay Three.Returned.waitOne '
                            'Three.Returned.delayWin Three.checkTwo Three.checkThree '
                            'Three.Returned.perform Three.Frame.freeLast Three.twelfth '
                            'Late.Reserve.optionsAt Three.Freed.freshAt Three.Screen.short '
                            'Three.Returned.quick Three.Returned.triple Three.Freed.freshFour '
                            'Three.checkSpent Three.Carried.fourSpent Three.lastO '
                            'Three.OpenB.release24 Three.Frame.at24 Cross.Dense.pathway '
                            'Cross.Dense.cycle Cross.cutoff Cross.Stage.trip Cross.Stage.last '
                            'Cross.Stage.three Cross.aligned Cross.Links.secure Cross.Walk.use '
                            'Cross.Walk.pending Cross.eight Cross.Dual.afterJ Cross.Dual.depart '
                            'Cross.Dual.nine Cross.Port.exact Cross.twentyFourth '
                            'Optimal.achievable_stays Optimal.optimal_path Optimal.last7 '
                            'Optimal.book24 Optimal.tuples Optimal.totalBy Optimal.total7 '
                            'Optimal.counted7 Optimal.histories Optimal.follow '
                            'Optimal.Entry.fixed Optimal.projected Optimal.fork_id '
                            'Optimal.simultaneous Optimal.only_two Optimal.PossibleFor.unique '
                            'Optimal.realized Optimal.forkCount Optimal.choices Optimal.quartet '
                            'Optimal.position_iff Optimal.positions Optimal.Local.optimal '
                            'Optimal.positional').split()]

    def sources():
        src = base()
        src['Kernel43.lean'] = b'import UT3.Kernel.BoardReplies\n'
        # KernelPath is only an audit driver. The proof files were checked by base().
        src['KernelAudit.lean'] += b'\n' + (kr.HERE/'lean/KernelPath.lean').read_bytes().replace(
            b'\r\n', b'\n').split(b'\n', 1)[1]
        return src
    kr.sources = sources


if __name__ == '__main__':
    extend()
    kr.main()
