import A211384Track22FiniteSpanGridShadow

/-!
# Bounding the support of the necessary greedy multipliers
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i B : Nat}

def spanBudget (p x k t : Nat) :=
  tieRoot (tieTotal x) (spanShadow p x (tieThreshold p (2*(k+1)*t))^(2*(k+1)))

def spanOffset (p x k t : Nat) :=
  let B := tieThreshold p (2*(k+1)*t)
  B^(spanShort x B).card

theorem span_budget_pos (hp : 0<p) (hx : 0<x) (k t : Nat) :
    0<spanBudget p x k t :=
  (tie_root_charge (Nat.pow_pos (span_shadow_pos hp hx _)) _).1

theorem span_budget_all (hp : 0<p) (hx : 1<x) (hi : i∣x) (ht : 0<t)
    (hl : (spanOffset p x k t*i)^(k+1)<x^k) :
    a (p*i)∣spanBudget p x k t*a x := by
  have hx' : 0<x := by omega
  have hh := Nat.pos_of_dvd_of_pos hi hx'
  have hb : 1<tieThreshold p (2*(k+1)*t) := Nat.one_lt_pow (by positivity) (by omega)
  apply (residual_spec (positive (Nat.mul_pos hp hh))).mp
  exact tie_weighted_root (tie_at_pos hp hh) (Nat.pow_pos (span_shadow_pos hp hx' _))
    (tie_total_pos hx) (span_shadow_cover hp hi hx' hb hl)

theorem Prior.span_budget_price (h : Prior n) (hp : IsPrime p)
    (hx : 1<x) (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n) (k : Nat) (ht : 0<t) :
    spanBudget p x k t^t≤a v := by
  have hp' := hp.large
  have hh := h.span_shadow_price hp (by omega) hs hv hn (by positivity : 0<2*(k+1)*t)
  rw [Nat.pow_mul] at hh
  have h₁ := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pow_pos
    (span_shadow_pos (by omega : 0<p) (by omega : 0<x)
      (tieThreshold p (2*(k+1)*t))) (n:=2*(k+1)))
    (tie_root_charge (Nat.pow_pos (span_shadow_pos (by omega : 0<p)
      (by omega : 0<x) _)) (tieTotal x)).2) t
  have h₂ := Nat.le_trans h₁ hh
  rw [←Nat.pow_mul,Nat.mul_comm (tieTotal x),Nat.pow_mul] at h₂
  exact Nat.le_of_not_lt (fun he=>Nat.not_lt_of_ge h₂ (Nat.pow_lt_pow_left he (tie_total_pos hx).ne'))

theorem span_budget_fresh (hp : 0<p) (hx : 1<x)
    (hc : (spanOffset p x (k+1) t)^((k+2)*(k+1))<x) (ht : 0<t)
    (hi : i∈tieSupply p x (spanBudget p x (k+1) t*a x)) :
    x^k< i^(k+1) ∧ (x/i)^(k+1)<x := by
  obtain ⟨_,_,hd,he⟩ := tie_supply_iff.mp hi
  have h₁ := tie_scale_beyond (Nat.le_of_not_lt (fun h=>he (span_budget_all hp hx hd ht h))) hc (by omega)
  refine ⟨h₁,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=i^(k+1))
  rw [←Nat.mul_pow,Nat.div_mul_cancel hd,@Nat.pow_succ' x k]
  exact Nat.mul_lt_mul_of_pos_left h₁ (by omega)

end A211384Rounding
#print axioms A211384Rounding.span_budget_all
#print axioms A211384Rounding.Prior.span_budget_price
#print axioms A211384Rounding.span_budget_fresh
