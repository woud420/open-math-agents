import A211384Track22FiniteSpanGridSurgeDescent

/-!
# A quadratic depth bound for necessary cofactors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i B : Nat}

theorem span_offset_square (hc : B^(2*(k+1))<x) (hi : i∣x)
    (hs : x^(2*k+1)≤(B*i)^(2*k+1+1)) :
    x^k< i^(k+1) ∧ (x/i)^(k+1)<x := by
  have hx := Nat.zero_lt_of_lt hc
  have h₀ : x^k< i^(k+1) := by
    by_contra! he
    have h₁ := Nat.pow_le_pow_left he 2
    rw [← Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm k 2,Nat.mul_comm (k+1) 2] at h₁
    have h₃ := Nat.mul_lt_mul_of_lt_of_le hc h₁ (Nat.pow_pos hx)
    rw [←Nat.mul_pow,←Nat.pow_succ',Nat.succ_eq_add_one,show 2*(k+1)=2*k+1+1 by omega] at h₃
    exact Nat.not_lt_of_ge hs h₃
  refine ⟨h₀,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=i^(k+1))
  rw [←Nat.mul_pow,Nat.div_mul_cancel hi,@Nat.pow_succ' x k]
  exact Nat.mul_lt_mul_of_pos_left h₀ hx

theorem span_offset_fresh (hp : 0<p) (hx : 1<x)
    (hc : (spanOffset p x (2*k+1) t)^(2*(k+1))<x) (ht : 0<t)
    (hi : i∈tieSupply p x (spanBudget p x (2*k+1) t*a x)) :
    x^k< i^(k+1) ∧ (x/i)^(k+1)<x := by
  obtain ⟨_,_,hd,he⟩ := tie_supply_iff.mp hi
  exact span_offset_square hc hd (Nat.le_of_not_lt (fun h=>he (span_budget_all hp hx hd ht h)))

theorem Prior.span_offset_surge (h : Prior n) (hp : IsPrime p) (hx : 1<x)
    (hs : SmallFour (p*x)) (hu : x≤u) (hv : x≤v) (hn : v<n)
    (hc : a u*a v<modulus (p*x))
    (hl : (spanOffset p x (2*k+1) (t+1))^(2*(k+1))<x) :
    TieTotientSurge p x v t k := by
  let D := spanBudget p x (2*k+1) (t+1)
  let d := D*a x
  let G := tieGain p d (tieSupply p x d)
  have hp' := hp.large
  have hx' : 0<x := by omega
  have hD : 0<D := span_budget_pos (by omega) hx' _ _
  have hd : 0<d := Nat.mul_pos hD (positive hx')
  have hm := tie_gain_supply hp hx' hd (Nat.dvd_mul_left ..)
  have hg : a v < G*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a x)
    rw [Nat.mul_comm (a v),Nat.mul_assoc G]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono hu)) (Nat.lt_of_lt_of_le hc hm)
  have hh := Nat.pow_lt_pow_left hg (by omega : t+1≠0)
  rw [Nat.pow_succ (a v),Nat.mul_pow] at hh
  by_contra he
  have ht := tie_totient_spend (d:=d) (t:=t) hx (by omega : 0<p) (by omega : 0<v) (by
    intro i hi
    apply Nat.le_of_not_lt
    intro hy
    obtain ⟨hi',hh,hv,_⟩ := tie_supply_iff.mp hi
    obtain ⟨ht,he'⟩ := span_offset_fresh (by omega : 0<p) hx hl (by omega) hi
    exact he ⟨i,_,hi',hh,hv,ht,he',tie_increment_charge (by omega) hi',
      Nat.dvd_trans (tie_increment_factor (by omega) hi' (Nat.dvd_mul_left ..))
        (tie_at_K hp' (by omega) hi' hh hv),hy⟩)
  exact Nat.not_lt_of_ge (Nat.mul_le_mul ht (h.span_budget_price hp hx hs hv hn
    (2*k+1) (by omega : 0<t+1))) hh

theorem Peak.span_offset_surge (h : Peak p q (r*x)) (hz : 27≤r*x)
    (hr : IsPrime r) (hx : 1<x)
    (hs : (test p q (r*x)).oneSided (a (r*x-1)+2))
    (hf : (test p q (r*x)).fits (a (r*x-1)+2))
    (hh : a (r*x-1)<2*(slots p q (r*x)+1))
    (ht : (spanOffset r x (2*k+1) (t+1))^(2*(k+1))<x) :
    TieTotientSurge r x (r*x-1) t k := by
  have hu := Nat.mul_le_mul_right x hr.large
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (by have := h.pair.left.large;omega : 0<p) (by have := h.pair.right.large;omega : 0<q))
  have hm := h.modulus_square_high hz hs hf hh
  rw [Nat.pow_two] at hm
  exact h.before.span_offset_surge hr hx (h.high_slot (by omega) hs hf hh).2.1
    (by omega) (by omega) (by omega) hm ht

end A211384Rounding
#print axioms A211384Rounding.span_offset_square
#print axioms A211384Rounding.Prior.span_offset_surge
#print axioms A211384Rounding.Peak.span_offset_surge
