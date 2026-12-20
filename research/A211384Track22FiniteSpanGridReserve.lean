import A211384Track22FiniteSpanGridStairs

/-!
# Every larger cofactor is covered by one inexpensive divisor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i : Nat}

def spanReserve (p x t : Nat) := tieRoot (spanLength x*t) (spanTable p x)
def spanLimit (p x t : Nat) := (2*p+1)^(4*(t+1)*spanWidth x)

theorem span_reserve_pos (hp : 0<p) (hx : 0<x) (t : Nat) : 0<spanReserve p x t :=
  (tie_root_charge (span_table_pos hp hx) _).1

theorem Prior.span_reserve (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n) (t : Nat) :
    spanReserve p x t^t ≤ a v := by
  have h₁ : spanReserve p x t^(spanLength x*t) ≤ a v^spanLength x :=
    Nat.le_trans (Nat.le_of_dvd (span_table_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hx))
      (tie_root_charge (span_table_pos (Nat.zero_lt_of_lt hp.large)
        (Nat.zero_lt_of_lt hx)) (spanLength x*t)).2)
          (h.span_table hp hx hs hv hn)
  rw [Nat.mul_comm,Nat.pow_mul] at h₁
  exact Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge h₁ (Nat.pow_lt_pow_left he
    (span_length_bound hx).1.ne')

theorem span_reserve_all (hp : 0<p) (hx : 1<x) (ht : 0<t) (hi : i∣x)
    (hl : spanLength x*t≤spanStairs p x i) :
    a (p*i)∣spanReserve p x t*a x := by
  have hu := Nat.zero_lt_of_lt hx
  have hv := Nat.pos_of_dvd_of_pos hi hu
  apply (residual_spec (positive (Nat.mul_pos hp hv))).mp
  exact tie_weighted_root (tie_at_pos hp hv) (span_table_pos hp hu)
    (Nat.mul_pos (span_length_bound hx).1 ht)
    (Nat.dvd_trans (Nat.pow_dvd_pow _ hl) (span_stairs_fund hp hu hi))

theorem span_reserve_fresh (hp : 0<p) (hx : 1<x) (ht : 0<t)
    (hi : i∈tieSupply p x (spanReserve p x t*a x)) :
    x/i<spanLimit p x t := by
  obtain ⟨_,_,hd,he⟩ := tie_supply_iff.mp hi
  have h₀ : spanStairs p x i<spanLength x*t := Nat.lt_of_not_ge fun hl=>
    he (span_reserve_all hp hx ht hd hl)
  apply Nat.lt_of_le_of_lt (span_stairs_cover hp (Nat.zero_lt_of_lt hx) hd)
  unfold spanLimit
  apply Nat.pow_lt_pow_right (by omega)
  have h₁ := span_length_bound hx
  have h₂ := Nat.mul_le_mul_right t h₁.2
  have h₃ := span_length_count x
  rw [Nat.mul_assoc,Nat.succ_mul t,Nat.mul_comm t (spanWidth x)]
  rw [Nat.mul_assoc] at h₂
  omega

theorem span_reserve_dvd (hp : 0<p) (hx : 1<x) (ht : 0<t) (hi : i∣x)
    (hl : spanLimit p x t≤x/i) :
    a (p*i)∣spanReserve p x t*a x := by
  have hv := Nat.pos_of_dvd_of_pos hi (Nat.zero_lt_of_lt hx)
  have hu := Nat.le_of_dvd (Nat.zero_lt_of_lt hx) hi
  have hl' : i<x := by
    by_contra! hh
    rw [Nat.le_antisymm hu hh,Nat.div_self (Nat.zero_lt_of_lt hx)] at hl
    have h₁ := span_length_bound hx
    have h₂ : 1<spanLimit p x t := Nat.one_lt_pow
      (by have hw : 0<spanWidth x := by omega
          positivity) (by omega)
    omega
  by_contra he
  exact Nat.not_lt_of_ge hl (span_reserve_fresh hp hx ht
    (tie_supply_iff.mpr ⟨hv,hl',hi,he⟩))

end A211384Rounding
#print axioms A211384Rounding.Prior.span_reserve
#print axioms A211384Rounding.span_reserve_all
#print axioms A211384Rounding.span_reserve_fresh
#print axioms A211384Rounding.span_reserve_dvd
