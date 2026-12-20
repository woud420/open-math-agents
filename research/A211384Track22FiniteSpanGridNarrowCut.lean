import A211384Track22FiniteSpanGridNarrow

/-!
# Cover the common part of every surviving cofactor with a fixed divisor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i : Nat}

def spanNarrowCut (p x y t : Nat) := tieRoot (spanLength y*t) (spanNarrow p x y)

theorem span_narrow_cut_pos (hp : 0<p) (hx : 0<x) (hy : y∣x) (t : Nat) :
    0<spanNarrowCut p x y t :=
  (tie_root_charge (span_narrow_pos hp hx hy) _).1

theorem Prior.span_narrow_cut (h : Prior n) (hp : IsPrime p) (hx : 0<x)
    (hy : y∣x) (hs : SmallFour (p*x)) (hn : x≤n) (t : Nat) :
    spanNarrowCut p x y t^t≤a (x-1) ∨ y=1 := by
  have hv := Nat.pos_of_dvd_of_pos hy hx
  by_cases hl : y=1
  · exact .inr hl
  left
  have hb := span_narrow_pos (Nat.zero_lt_of_lt hp.large) hx hy
  have h₁ : spanNarrowCut p x y t^(spanLength y*t) ≤ a (x-1)^spanLength y :=
    Nat.le_trans (Nat.le_of_dvd hb (tie_root_charge hb (spanLength y*t)).2)
      (h.span_narrow hp hx hy hs hn)
  rw [Nat.mul_comm,Nat.pow_mul] at h₁
  exact Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge h₁ (Nat.pow_lt_pow_left he
    (span_length_bound (by omega : 1<y)).1.ne')

theorem span_narrow_cut_fresh (hp : 0<p) (hx : 0<x) (hy : y∣x) (ht : 0<t)
    (hi : i∣x) (he : ¬a (p*i)∣spanNarrowCut p x y t*a x)
    (hd : d∣y) (hg : d∣x/i) :
    d≤spanLimit p y t := by
  have hv := Nat.pos_of_dvd_of_pos hi hx
  have hu := Nat.pos_of_dvd_of_pos hy hx
  have ht' : 0<spanLimit p y t := Nat.pow_pos (by omega)
  by_cases hl : y=1
  · have := Nat.le_of_dvd hu hd
    omega
  have h₁ := span_length_bound (by omega : 1<y)
  have h₀ : spanStairs p y (y/d)<spanLength y*t := by
    by_contra! hl'
    apply he
    apply (residual_spec (positive (Nat.mul_pos hp hv))).mp
    exact tie_weighted_root (tie_at_pos hp hv) (span_narrow_pos hp hx hy)
      (Nat.mul_pos h₁.1 ht)
      (Nat.dvd_trans (Nat.pow_dvd_pow _ hl') (span_narrow_steps hp hx hy hi hd hg))
  have hf := span_stairs_cover hp hu (Nat.div_dvd_of_dvd hd)
  rw [Nat.div_div_self hd hu.ne'] at hf
  apply Nat.le_trans hf
  unfold spanLimit
  apply Nat.pow_le_pow_right (by omega)
  have h₂ := Nat.mul_le_mul_right t h₁.2
  have h₃ := span_length_count y
  rw [Nat.mul_assoc,Nat.succ_mul t,Nat.mul_comm t (spanWidth y)]
  rw [Nat.mul_assoc] at h₂
  omega

theorem span_narrow_cut_gcd (hp : 0<p) (hx : 0<x) (hy : y∣x) (ht : 0<t)
    (hi : i∈tieSupply p x (spanNarrowCut p x y t*a x)) :
    Nat.gcd y (x/i)≤spanLimit p y t := by
  obtain ⟨_,_,hd,he⟩ := tie_supply_iff.mp hi
  exact span_narrow_cut_fresh hp hx hy ht hd he (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

end A211384Rounding
#print axioms A211384Rounding.span_narrow_cut_fresh
#print axioms A211384Rounding.span_narrow_cut_gcd
#print axioms A211384Rounding.Prior.span_narrow_cut
