import A211384Track22FiniteTieTransfer

/-!
# Both doubled deletions must have large greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_missing_pair (hm : a (2*z)=modulus (2*z)) (hz : 0<z)
    (hr : IsPrime r) (hx : 0<x) (hd : z=r*x) (hb : 0<b)
    (hs : ∀ j y, IsPrime j → j≠2 → j≠r → z=j*y → Q 2 y∣Q 2 b)
    (hl : 2*b<z) (hu : a (z-1)<2*Q 2 z) (hj : 2*x≤r*b) (hr' : 2<r) :
    a (min b (x/r))<2*multiplier (2*x) := by
  by_cases he : r∣2*x
  case neg =>
    have hv := tie_multiplier_cost hm hz hr hx (by rwa [Nat.pow_one] : z=r^1*x)
      he hb hs hl hu
    rw [spanBucketCost,spanBucketCost,Nat.pow_zero,Nat.one_mul,Nat.mul_one] at hv
    exact Nat.lt_of_le_of_lt (term_mono (Nat.min_le_left b _)) hv
  have hc : SpanBucket r (2*z) (Q 2 b*a z) := by
    intro j y hg hi hy
    by_cases hn : j=2
    · subst j
      rw [←Nat.mul_left_cancel (by decide : 0<2) hy]
      exact Nat.dvd_mul_left ..
    have hp := hg.large
    have hn' : ¬j∣2 := fun he'=>hn ((twoPrime.factors j he').resolve_left (by omega))
    obtain ⟨v,hv⟩ := (hg.coprime_of_not_dvd hn').dvd_of_dvd_mul_left (show j∣2*z from ⟨y,hy⟩)
    rw [hv,Nat.mul_left_comm] at hy
    rw [←Nat.mul_left_cancel (by omega : 0<j) hy,←quot]
    exact Nat.mul_dvd_mul (hs _ _ hg hn hi hv) (divides ⟨j,by rw [hv,Nat.mul_comm]⟩)
  have hp := hr.large
  have ht : 2*z=r*(2*x) := by rw [hd,Nat.mul_left_comm]
  rw [ht] at hc
  obtain ⟨y,hy⟩ := (hr.coprime_of_not_dvd
    (by intro h;have := Nat.le_of_dvd (by decide : 0<2) h;omega)).dvd_of_dvd_mul_left he
  have hv := hc.single (v:=Q 2 y) (by omega) (by omega) (by
    intro w hw
    rw [hy,Nat.mul_left_comm] at hw
    rw [←Nat.mul_left_cancel (by omega : 0<r) hw,←quot]
    apply Nat.mul_dvd_mul_left
    exact Nat.dvd_trans (divides (show y∣z by rw [hd,hy,←Nat.mul_assoc];exact Nat.dvd_mul_left ..)) (Nat.dvd_mul_left ..))
  rw [←ht,←hm,←quot,←Nat.mul_assoc] at hv
  have hy' := Nat.pos_of_mul_pos_left (by omega : 0<r*y)
  have ha := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos
    (mul_pos_of_step (by omega : 0<2*x)) (q_pos (by decide) hy')) (q_pos (by decide) hb))
    (Nat.dvd_of_mul_dvd_mul_right (positive hz) hv)
  have hw := Nat.lt_of_le_of_lt (term_mono (by omega : 2*b≤z-1))
    (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left 2 ha))
  rw [←quot,←Nat.mul_assoc,Nat.mul_comm (Q 2 b)] at hw
  have hn := Nat.lt_of_mul_lt_mul_right hw
  rw [hy,Nat.mul_left_comm] at hj
  have h₂ := Nat.le_of_mul_le_mul_left hj (by omega : 0<r)
  have h₃ := Nat.mul_lt_mul_of_pos_right hn (positive hy')
  rw [Nat.mul_assoc 2,Nat.mul_assoc (multiplier _),quot] at h₃
  have h₄ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono h₂)) h₃
  rw [Nat.mul_comm (a (2*y)),←Nat.mul_assoc] at h₄
  have h₅ := Nat.lt_of_mul_lt_mul_right h₄
  exact Nat.lt_of_le_of_lt (term_mono (by rw [hy,Nat.mul_div_cancel_left _ (by omega : 0<r)];exact Nat.min_le_right .. : min b (x/r)≤y)) h₅

end A211384Rounding
#print axioms A211384Rounding.tie_missing_pair
