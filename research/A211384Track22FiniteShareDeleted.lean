import A211384Track22FiniteShareMate
import A211384Track22BendLocal

/-!
# The common factors that every smaller rectangle must contain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ShareDeleted (x d u : Nat) :=
  1<u ∧ ((x≠3*d ∧ x≠5*d) → ShareSplit u)

theorem TieGap.all_deletions (h : TieGap n (2*x) c) (hh : Prior n)
    (hx : 6≤x) (hn : x≤n) (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b)
    (hm : a (2*x)=modulus (2*x)) (hr : IsPrime r) (hr' : r≠2) (he : x=r*d) :
    let u := residual (residual (Q 2 x) b) (Q 2 d)
    u∣H 2 r d ∧ ShareDeleted x d u := by
  have hd : Removed 2 x d := ⟨r,hr,hr',he⟩
  have hi := (hd.share_bounds (by omega) hc).1
  have hp := q_pos (by decide : 0<2) (by omega : 0<x)
  dsimp only
  rw [←residual_cancel hp,Nat.mul_comm b]
  refine ⟨?_,h.single_loss hh hx hn hc hu hd,
    fun ht=>h.forced_split hh hx hn hc hu hm hd ht.1 ht.2⟩
  apply (residual_spec hp).mpr
  rw [he,←delete_quot (by decide : 1<2) hr.large (by omega : 1<d),
    Nat.mul_comm (deleted ..),←Nat.mul_assoc]
  exact Nat.dvd_mul_right_of_dvd (Nat.mul_dvd_mul_left _
    (show deleted 2 r d∣Q 2 d from residual_dvd ..)) _

theorem share_quotient_gap (h : Prior n) (hx : 6≤x) (hn : x≤n) (hc : ¬IsPrime x)
    (hu : a (x-1)<k*(slots 2 q x+1)) (hm : a (2*x)=modulus (2*x))
    (hq : 1<q) (hj : 0<j) (hg : TieGap n (2*x) (k*j))
    (hr : IsPrime r) (hr' : r≠2) (he : x=r*d) :
    let u := residual (residual (tieShare 2 q x) j) (Q 2 d)
    u∣H 2 r d ∧ ShareDeleted x d u := by
  have hx' : 0<x := by omega
  have hp := q_pos (by decide : 0<2) hx'
  have hh := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ (tie_share_slots (by decide : 1<2) hq hx'))
  have hv : tieShare 2 q x ≤ j*residual (tieShare 2 q x) j := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.le_of_eq (residual_mul (tieShare 2 q x) j).symm)
      (Nat.mul_le_mul_left _ (Nat.gcd_le_right _ hj))
  have hs := Nat.lt_of_lt_of_le hh (Nat.mul_le_mul_left k hv)
  rw [←Nat.mul_assoc k,tie_share_pitch (by decide : 1<2) hq hx',←residual_cancel hp] at hs
  rw [tie_share_pitch (by decide : 1<2) hq hx',←residual_cancel hp]
  exact hg.all_deletions h hx hn hc hs hm hr hr' he

end A211384Rounding
#print axioms A211384Rounding.TieGap.all_deletions
#print axioms A211384Rounding.share_quotient_gap
