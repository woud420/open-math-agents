import A211384Track22FiniteSpanGridVisible

/-!
# Charging many prime power deletions simultaneously
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i B : Nat}

def spanShade (p x B r : Nat) :=
  if spanSlice B r∣x then Q p (x/spanSlice B r) else 1

def spanShadow (p x B : Nat) := ∏ r ∈ x.primeFactors, spanShade p x B r^tieWeight x r

theorem span_shade_pos (hp : 0<p) (hx : 0<x) (B r : Nat) : 0<spanShade p x B r := by
  rw [spanShade]
  split
  · rename_i hd
    exact q_pos hp (Nat.div_pos (Nat.le_of_dvd hx hd) (Nat.pos_of_dvd_of_pos hd hx))
  exact Nat.zero_lt_one

theorem span_shadow_pos (hp : 0<p) (hx : 0<x) (B : Nat) : 0<spanShadow p x B :=
  Finset.prod_pos fun _ _=>Nat.pow_pos (span_shade_pos hp hx _ _)

theorem span_slice_not_all (hp : IsPrime p) (hs : SmallFour (p*x))
    (hr : r∈x.primeFactors) (hd : spanSlice B r∣x) :
    1<x/spanSlice B r := by
  have hv := Nat.mem_primeFactors.mp hr
  have hx : 0<x := by omega
  have hh := Nat.div_pos (Nat.le_of_dvd hx hd) (Nat.pos_of_dvd_of_pos hd hx)
  obtain ⟨a,b,c,d,ha,hb,hc,_,h₁,h₂,_⟩ := hs
  have hs : ∃ s, Factor (p*x) s ∧ s≠p ∧ s≠r := by
    by_cases h₃ : a≠p ∧ a≠r
    · exact ⟨a,ha,h₃⟩
    by_cases h₄ : b≠p ∧ b≠r
    · exact ⟨b,hb,h₄⟩
    exact ⟨c,hc,by omega,by omega⟩
  obtain ⟨s,hs,he,hg⟩ := hs
  by_contra! hl
  have he' := Nat.mul_div_cancel' hd
  rw [show x/spanSlice B r=1 by omega,Nat.mul_one] at he'
  have ht' := (prime_iff.mp hs.prime).dvd_mul.mp hs.dvd
  have h₅ : ¬s∣p := by
    intro hh
    have := hs.prime.large
    exact he ((hp.factors _ hh).resolve_left (by omega))
  have hv' := ht'.resolve_left h₅
  rw [←he',spanSlice] at hv'
  exact hg (((prime_iff.mpr hv.1).factors _ ((prime_iff.mp hs.prime).dvd_of_dvd_pow hv')).resolve_left
    (by have := hs.prime.large;omega))

theorem Prior.span_shade_price (h : Prior n) (hp : IsPrime p)
    (hx : 0<x) (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n) (hr : r∈x.primeFactors) (ht : 0<t) :
    spanShade p x (tieThreshold p t) r^t≤a v := by
  rw [spanShade]
  split
  · rename_i hd
    have hi := span_slice_not_all hp hs hr hd
    apply Nat.le_trans (Nat.le_mul_of_pos_right _ (positive (by omega : 0<x/spanSlice (tieThreshold p t) r)))
    apply h.tie_repeat_fee hp.large hi _ hn
    have hb : 1<tieThreshold p t := Nat.one_lt_pow ht.ne' (by have := hp.large;omega)
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (span_slice_bounds (Nat.mem_primeFactors.mp hr).1.one_lt hb).1)
    rw [Nat.mul_div_cancel' hd]
    exact hv
  rw [Nat.one_pow]
  exact positive (by omega)

theorem Prior.span_shadow_price (h : Prior n) (hp : IsPrime p)
    (hx : 0<x) (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n) (ht : 0<t) :
    spanShadow p x (tieThreshold p t)^t≤a v^tieTotal x := by
  rw [spanShadow,tieTotal,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro r hr
  rw [←Nat.pow_mul,Nat.mul_comm _ t,Nat.pow_mul]
  exact Nat.pow_le_pow_left (h.span_shade_price hp hx hs hv hn hr ht) _

theorem span_shade_cover (hp : 0<p) (hi : i∣x) (hx : 0<x) (hr : r∈spanVisible x B i) :
    tieAt p x i∣spanShade p x B r := by
  obtain ⟨he,hd⟩ := span_visible_dvd hi hx hr
  have hv := Nat.pos_of_dvd_of_pos hi hx
  apply (residual_spec (positive (Nat.mul_pos hp hv))).mpr
  rw [spanShade,if_pos he]
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hd))
  rw [←quot]
  exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd he))

theorem span_shadow_cover (hp : 0<p) (hi : i∣x) (hx : 0<x) (hb : 1<B)
    (hl : (B^(spanShort x B).card*i)^(k+1)<x^k) :
    tieAt p x i^(tieTotal x)∣spanShadow p x B^(2*(k+1)) := by
  have ht := span_visible_weight hi hx hb hl
  apply Nat.dvd_trans (Nat.pow_dvd_pow (tieAt p x i) ht.le)
  rw [Nat.mul_comm (2*(k+1)),Nat.pow_mul]
  apply pow_dvd_pow_of_dvd
  rw [←Finset.prod_pow_eq_pow_sum]
  apply Nat.dvd_trans _ (show (∏ r ∈ spanVisible x B i, spanShade p x B r^tieWeight x r)∣
      spanShadow p x B from
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..))
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ hr=>pow_dvd_pow_of_dvd
    (span_shade_cover hp hi hx hr) _

end A211384Rounding
#print axioms A211384Rounding.Prior.span_shadow_price
#print axioms A211384Rounding.span_shadow_cover
