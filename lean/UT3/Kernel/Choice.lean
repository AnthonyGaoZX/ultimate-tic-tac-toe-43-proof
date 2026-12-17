import UT3.Kernel.Early

/-! The extra reply on turn 23. Count as if c→k and k→c had already been used. -/
namespace UT3.Kernel
noncomputable section
open scoped Classical

namespace Attack

variable {u : Plain} {i j k f g p a b c d t : Sq} {n : Nat} {A D S P : Sites}


/-- Transfer a position invariant. The order of O's previous marks on c does not matter. -/
theorem Post.transfer {w : Plain} (h : Post u c d A D)
    (same : slots w = slots u)
    (own : ∀ i, ordinary c d i → w.owns i = u.owns i)
    (grid : ∀ i j, ordinary c d i → w.spot i j = u.spot i j)
    (won : w.owns d=1) : Post w c d A D := by
  refine ⟨?_,won,by rw [same]; exact h.sc,by rw [same]; exact h.sd,h.aw,h.dw⟩
  refine ⟨?_,?_,by rw [same]; exact h.stock.vacantD,by rw [same]; exact h.stock.vacantC,?_,?_⟩
  · intro i hi
    unfold Clear
    rw [own i hi]
    exact h.stock.clear i hi
  · intro i hi
    rw [grid i 4 hi,h.stock.fixed i hi]
  · intro i hi mv
    rw [grid i c hi,h.stock.ownsC i hi mv]
  intro i hi m ex
  rw [own i hi,h.stock.won i hi m ex]

theorem putX_equiv {w : Plain} (eq : ∀ j, w.spot i j=u.spot i j)
    (same : w.owns i=u.owns i) : (putX w i k).owns i=(putX u i k).owns i := by
  simp [putX,Plain.play,same,eq]

structure Pending (u : Plain) (c d k : Sq) (A D : Sites) : Prop where
  done : Post (answer u c k k c) c d A D
  pri : u.owns d=1
  openK : Clear u k
  here : ordinary c d k
  out : slots u c k
  back : slots u k c
  noA : ¬A k
  noD : ¬D k

theorem Pending.normal (_h : Pending u c d k A D) (oi : ordinary c d i)
    (ne : i≠k) : (answer u c k k c).owns i = u.owns i := by
  rw [answer,x_other ne,o_other oi.1.2]

theorem Pending.clean (h : Pending u c d k A D) (i : Sq)
    (hi : ordinary c d i) : Clear u i := by
  by_cases eq : i=k
  · exact eq.symm ▸ h.openK
  unfold Clear
  rw [← h.normal hi eq]
  exact h.done.stock.clear i hi

theorem Pending.safe (h : Pending u c d k A D) : guard u 4 c := by
  intro i hi
  by_cases eq : i=d
  · exact eq.symm ▸ (Or.inr h.pri : Clear u d)
  exact h.clean i ⟨hi,eq⟩

theorem Pending.finish (h : Pending u c d k A D) (op : Opposite c d)
    (cnt : size A + size D=0) : u.won true=true := by
  have na (j : Sq) (v : A j) := size_pos v
  have nd (j : Sq) (v : D j) := size_pos v
  obtain ⟨r,hr,cover⟩ := op.2.2 k
  have all (i : Sq) (hi : touches r i) : u.owns i=1 := by
    rcases cover i hi with eq|⟨v,ne⟩
    · exact eq.symm ▸ h.pri
    rw [← h.normal v ne]
    exact h.done.stock.won i v (fun y => by have := na _ y; omega) (fun y => by have := nd _ y; omega)
  obtain ⟨s1,s2,s3⟩ := (touch_three r (P:=fun i => u.owns i=1)).mp all
  exact List.any_eq_true.mpr ⟨r,hr,by simp [s1,s2,s3,color]⟩

theorem Pending.change {A' D' : Sites} (h : Pending u c d k A D) (nf : ¬ordinary c d f)
    (op : ordinary c d p) (pk : p≠k)
    (ok : Post (answer (answer u c k k c) f p p t) c d A' D')
    (na : ¬A' k) (nd : ¬D' k) :
    Pending (answer u f p p t) c d k A' D' := by
  have nk : k≠f := fun e => nf (e ▸ h.here)
  have kc := h.here.1.2
  have pc := op.1.2
  have pr : (answer u f p p t).owns d=1 := x_protect (o_protect h.pri)
  refine ⟨?_,pr,x_clear (o_clear h.openK nk),h.here,?_,?_,na,nd⟩
  · apply ok.transfer
    · simp only [two_slots]
      apply grid_eq
      unfold erase
      grind
    · intro i hi
      have ic := hi.1.2
      have ni : i≠f := fun e => nf (e ▸ hi)
      by_cases eq : i=k
      · subst i
        unfold answer
        rw [x_other (Ne.symm pk),o_other nk]
        apply putX_equiv
        · intro j
          rw [o_spot kc,x_spot (Ne.symm pk),o_spot nk,o_spot kc]
        rw [o_other kc,x_other (Ne.symm pk),o_other nk,o_other kc]
      rw [answer,x_other eq,o_other ic]
      by_cases ep : i=p
      · subst i
        apply putX_equiv
        · intro j
          rw [o_spot ni,o_spot (u:=answer u c k k c) ni,answer,x_spot pk,o_spot pc]
        rw [o_other ni,o_other (u:=answer u c k k c) ni,answer,x_other pk,o_other pc]
      simp only [answer,x_other ep,o_other ni,x_other eq,o_other ic]
    · intro i j hi
      have ic := hi.1.2
      have ni : i≠f := fun e => nf (e ▸ hi)
      simp only [answer,putX,putO,Plain.play]
      grind
    exact x_protect (o_protect pr)
  · rw [two_slots]
    exact ⟨⟨h.out,by grind⟩,by grind⟩
  rw [two_slots]
  exact ⟨⟨h.back,by grind⟩,by grind⟩

theorem Pending.go (op : Opposite c d) (h : Pending u c d k A D)
    (flow : Flow c d f A D) (act : Active u f)
    (cnt : size A + size D = n) : Can (2*n) false u := by
  induction n generalizing A D f u with
  | zero => exact h.finish op cnt
  | succ n ih =>
    have room {p f t : Sq} (yes : slots (putO (answer u c k k c) f p) p t) :
        slots (putO u f p) p t := by
      rw [o_slot,two_slots] at yes
      rw [o_slot]
      exact ⟨yes.1.1.1,yes.2⟩
    rcases flow with ⟨rflD,sub⟩|⟨rflC,gap⟩
    · subst f
      have le := size_mono sub
      obtain ⟨q,hq⟩ := pick (S:=D) (by omega)
      have dest : ∀ i, slots u d i ↔ D i := by
        intro i
        rw [← h.done.sd,two_slots]
        have dc := Ne.symm op.1.2.2
        have dk := Ne.symm h.here.2
        simp [erase,dc,dk]
      apply forceO act h.safe.safe ⟨q,(dest q).mpr hq⟩
      intro p hp
      have m := (dest p).mp hp
      have pk : p≠k := fun e => h.noD (e ▸ m)
      have safe : guard (putO u d p) 4 c := by
        intro i hi
        by_cases eq : i=d
        · subst i; exact .inr (o_protect h.pri)
        exact o_clear (h.safe _ hi) eq
      apply forceX safe.safe (allows_dest u d p)
        (room (h.done.stock.swap.room notD (h.done.dw p m) m))
      have next := h.change notD (h.done.dw p m) pk (h.done.moveD op m)
        h.noA (fun y => h.noD y.1)
      apply ih next (Flow.afterD sub) arrived
      have := drop m
      omega
    subst f
    apply forceO act h.safe.safe ⟨k,h.out⟩
    intro p hp
    have safe : guard (putO u c p) 4 c := fun i hi => o_clear (h.safe _ hi) hi.2
    by_cases pk : p=k
    · subst p
      have back : slots (putO u c k) k c := by
        rw [o_slot]
        exact ⟨h.back, fun y => h.here.1.2 y.1⟩
      exact forceX safe.safe (allows_dest u c k) back
        (post op h.done (.inr ⟨rfl,gap⟩) arrived cnt)
    have m : A p := by
      rw [← h.done.sc,two_slots]
      exact ⟨⟨hp,by grind⟩,fun y => h.here.1.2 y.1.symm⟩
    apply forceX safe.safe (allows_dest u c p) (room (h.done.stock.room notC (h.done.aw p m) m))
    have next := h.change notC (h.done.aw p m) pk (h.done.moveC op m)
      (fun y => h.noA y.1) h.noD
    apply ih next (Flow.afterC m gap) arrived
    have := drop m
    omega

theorem earnsC (op : Opposite c d) (clear : Clear u i)
    (x4 : u.spot i 4 = 1) (xd : u.spot i d = 1) :
    (putX u i c).owns i = 1 := by
  obtain ⟨l,hl,sub⟩ := op.2.1
  let r := fun j => if j=c then 1 else u.spot i j
  have good (j : Sq) (hj : touches l j) : r j=1 := by
    have m := sub j hj
    unfold r
    unfold trio at m
    grind
  have win : aligns (fun j => r j == 1) = true := by
    apply List.any_eq_true.mpr
    obtain ⟨w1,w2,w3⟩ := (touch_three l (P:=fun j => r j=1)).mp good
    exact ⟨l,hl,by simp [w1,w2,w3]⟩
  rcases clear with z|z
  · unfold r at win
    simp [putX,Plain.play,z,color,win]
  · exact x_protect z

theorem Post.leave (h : Post u c d A D) (op : Opposite c d) (ak : A k) (dk : D k) :
    Pending (answer u d k k d) c d k (without A k) (without D k) := by
  have hk := h.aw k ak
  have kc := hk.1.2
  have kd := hk.2
  have cd := op.1.2.2
  have od := h.moveD op dk
  rw [target,ite_eq_left ak] at od
  have oc := od.moveC op ak
  rw [target,ite_eq_right (show ¬without D k k by simp [without])] at oc
  have cl : Clear (answer u d k k d) k :=
    x_clear (o_clear (h.stock.clear k hk) kd)
  have new : (answer (answer u d k k d) c k k c).owns k=1 := by
    apply earnsC op (o_clear cl kc)
    · rw [o_spot kc,answer,x_keep op.1.2.1,o_spot kd,h.stock.fixed k hk]
    rw [o_spot kc,answer,x_mark]
  refine ⟨?_,x_protect (o_protect h.wonD),cl,hk,?_,?_,
    fun y => y.2 rfl,fun y => y.2 rfl⟩
  · apply oc.transfer
    · simp only [two_slots]
      apply grid_eq
      unfold erase
      grind
    · intro i hi
      by_cases ik : i=k
      · subst i
        exact new.trans (oc.stock.won k hk (fun y => y.2 rfl) (fun y => y.2 rfl)).symm
      simp only [answer,x_other ik,o_other hi.1.2,o_other hi.2]
    · intro i j hi
      simp only [answer,putX,putO,Plain.play]
      grind
    exact x_protect (o_protect (x_protect (o_protect h.wonD)))
  · rw [two_slots]
    exact ⟨⟨(h.sc k).mpr ak,by grind⟩,by grind⟩
  rw [two_slots]
  exact ⟨⟨h.stock.vacantC k hk ak dk,by grind⟩,by grind⟩

/-- On row d, any index not yet used in either row permits *either* reply.
After using d first, keep the normal policy on all other rows until check-out at k. -/
theorem Post.either (h : Post u c d A D) (op : Opposite c d)
    (sub : ∀ i, A i → D i) (ak : A k) (cnt : size A+size D=n+2) :
    ∀ r, r=c ∨ r=d → (k,r) ∈ (putO u d k).moves ∧ Can (2*n) false (answer u d k k r) := by
  have dk := sub k ak
  have ok := h.aw k ak
  have pd := drop dk
  intro r hr
  rcases hr with ec|ed
  · subst r
    have m := h.stock.swap.room notD ok dk
    have now := h.moveD op dk
    have flow := Flow.afterD (k:=k) (c:=c) (d:=d) sub
    rw [target,ite_eq_left ak] at m now flow
    exact ⟨legal.mpr ⟨allows_dest _ _ _,m⟩,post op now flow arrived (by omega)⟩
  subst r
  have m : slots (putO u d k) k d := by
    rw [o_slot]
    exact ⟨h.stock.vacantD k ok (.inl ak),fun y => ok.2 y.1⟩
  refine ⟨legal.mpr ⟨allows_dest _ _ _,m⟩,Pending.go op (h.leave op ak dk)
    (.inl ⟨rfl,fun i hi => ⟨sub i hi.1,hi.2⟩⟩) arrived ?_⟩
  have := drop ak
  omega

open Prefix
variable {path : List Sq}

/-- Position after the central eight exits and the move cc. -/
def ply17 (path : List Sq) (c : Sq) : Plain := answer (view (centre path)) 4 c c c

theorem ready17 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite c d) (fresh : c∉path) :
    Pre (ply17 path c) c d (ordinary c d) (pair 4 d) := by
  obtain ⟨fr,num⟩ := path_standard nd nc
  have leg := (fr.launch.at4 c).mpr ⟨Ne.symm op.1.1,fresh⟩
  exact fr.launch.last leg op (num.trans len)

def ply21 (path : List Sq) (c d i j : Sq) : Plain :=
  answer (answer (ply17 path c) c i d c) c j d d

theorem ready21 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite c d) (fresh : c∉path)
    (fi : pair 4 d i) (sj : pair 4 d j) (ji : j≠i) :
    Post (ply21 path c d i j) c d (ordinary c d) (ordinary c d) := by
  have r := ready17 nd nc len op fresh
  have nc := num_pair op.1.2.1
  have dec := drop fi
  exact (r.first op fi nc).second op ⟨sj,ji⟩ (by omega)

theorem choice23 (nd : path.Nodup) (nc : 4∉path) (len : path.length=7)
    (op : Opposite c d) (fresh : c∉path)
    (fi : pair 4 d i) (sj : pair 4 d j) (ji : j≠i)
    (ok : ordinary c d k) :
    let w := ply21 path c d i j
    (d,k) ∈ w.moves ∧ ∀ r, r=c ∨ r=d →
      (k,r) ∈ (putO w d k).moves ∧ Can 20 false (answer w d k k r) := by
  have h := ready21 nd nc len op fresh fi sj ji
  have sl := (h.sd _).mpr ok
  have act : Active (ply21 path c d i j) d := arrived
  exact ⟨legal.mpr ⟨.inr (act.trans (aim_open sl)),sl⟩,
    h.either (n:=10) op (fun _ a => a) ok (by rw [op.ordinary6])⟩

#print axioms Post.either
#print axioms choice23

end Attack
end
end UT3.Kernel
