import A211384Track22FiniteSpanGridReserve

/-!
# Pay the dyadic certificate using the term before the base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i j z : Nat}

theorem Prior.span_repeat_strict (h : Prior n) (hp : IsPrime p) (hm : 1<m)
    (hv : (2*p+1)^t*m≤x) (hn : x≤n) :
    Q p m^t≤a (x-1) := by
  have hp' := hp.large
  cases t with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hv
    rw [Nat.pow_zero]
    exact positive (by omega)
  | succ t =>
    rw [Nat.pow_succ',Nat.mul_assoc] at hv
    let c := (2*p+1)^t
    have hc : 0<c := Nat.pow_pos (by omega)
    have hv' : (2*p+1)*(c*m)≤x := hv
    have ho : ¬2∣c := fun hh=> (by omega : ¬2∣2*p+1) (Nat.prime_two.dvd_of_dvd_pow hh)
    have h₀ := Nat.mul_lt_mul_of_pos_right (by omega : p<2*p+1)
      (Nat.mul_pos hc (Nat.zero_lt_of_lt hm))
    have h₁ := Nat.le_mul_of_pos_left (c*m) (by omega : 0<p)
    have h₂ := h.tie_repeat_fee hp.large hm (Nat.le_refl (c*m)) (by omega)
    have h₃ := h.scale hp hm hc (.inr ho) (by omega)
    rw [Nat.pow_succ']
    apply Nat.le_trans (Nat.mul_le_mul h₃ (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (positive (Nat.zero_lt_of_lt hm))) h₂))
    rw [quot]
    exact term_mono (by omega)

theorem Prior.span_table_strict (h : Prior n) (hp : IsPrime p)
    (hs : SmallFour (p*x)) (hn : x≤n) :
    spanTable p x ≤ a (x-1)^spanLength x := by
  rw [spanTable,spanLength,←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro r hr
  unfold spanColumn
  have he : a (x-1)^spanLadder x r=∏ _∈Finset.range (spanLadder x r),a (x-1) := by
    rw [Finset.prod_const,Finset.card_range]
  rw [he]
  apply Finset.prod_le_prod'
  intro j hj
  have hi := span_level_proper hp hs hr (Finset.mem_range.mp hj)
  have hd := span_level_dvd hr (Finset.mem_range.mp hj)
  apply h.span_repeat_strict hp hi _ hn
  apply Nat.le_trans (Nat.mul_le_mul_right _ (span_level_steps hp.large hr))
  rw [Nat.mul_div_cancel' hd]

theorem Prior.span_reserve_strict (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hn : x≤n) (t : Nat) :
    spanReserve p x t^t ≤ a (x-1) := by
  have h₁ : spanReserve p x t^(spanLength x*t) ≤ a (x-1)^spanLength x :=
    Nat.le_trans (Nat.le_of_dvd (span_table_pos (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt hx))
      (tie_root_charge (span_table_pos (Nat.zero_lt_of_lt hp.large)
        (Nat.zero_lt_of_lt hx)) (spanLength x*t)).2)
          (h.span_table_strict hp hs hn)
  rw [Nat.mul_comm,Nat.pow_mul] at h₁
  exact Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge h₁ (Nat.pow_lt_pow_left he
    (span_length_bound hx).1.ne')

end A211384Rounding
#print axioms A211384Rounding.Prior.span_repeat_strict
#print axioms A211384Rounding.Prior.span_table_strict
#print axioms A211384Rounding.Prior.span_reserve_strict
