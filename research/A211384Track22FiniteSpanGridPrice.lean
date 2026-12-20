import A211384Track22FiniteSpanGridOffset

/-!
# Bounding every prime power of an indispensable cofactor
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i B D : Nat}

def spanPrice (p x B : Nat) := ∏ r∈x.primeFactors, spanShade p x B r

theorem span_price_pos (hp : 0<p) (hx : 0<x) (B : Nat) : 0<spanPrice p x B :=
  Finset.prod_pos fun _ _=>span_shade_pos hp hx _ _

theorem Prior.span_price (h : Prior n) (hp : IsPrime p)
    (hx : 1<x) (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n)
    (ht : 0<t) (hc : x.primeFactors.card*t≤k) :
    spanPrice p x (tieThreshold p k)^t≤a v := by
  have hk := Nat.lt_of_lt_of_le (Nat.mul_pos (show 0<x.primeFactors.card from
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hx)) ht) hc
  have hh : spanPrice p x (tieThreshold p k)^k≤a v^x.primeFactors.card := by
    rw [spanPrice,←Finset.prod_pow,← Finset.prod_const]
    exact Finset.prod_le_prod' fun _ hr=>h.span_shade_price hp (by omega : 0<x) hs hv hn hr hk
  have h₀ := Nat.pow_le_pow_left hh t
  rw [←Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm k t,Nat.pow_mul] at h₀
  exact Nat.le_of_not_lt fun he=>Nat.not_lt_of_ge
    (Nat.le_trans h₀ (Nat.pow_le_pow_right (positive (by omega)) hc))
    (Nat.pow_lt_pow_left he hk.ne')

theorem span_price_restrict (hp : 0<p) (hx : 0<x) (hb : 1<B) (hi : i∣x)
    (hc : ¬a (p*i)∣spanPrice p x B*a x) (hr : r∈x.primeFactors) :
    r^((x/i).factorization r)<B := by
  have hv := Nat.pos_of_dvd_of_pos hi hx
  have hu := Nat.div_pos (Nat.le_of_dvd hx hi) hv
  have hr' := (Nat.mem_primeFactors.mp hr).1
  apply (span_slice_bounds hr'.one_lt hb).2.1
  by_contra! hh
  have h₀ : Nat.log r (B-1)+1≤(x/i).factorization r := Nat.le_of_not_lt fun he=>
    Nat.not_lt_of_ge hh (Nat.pow_lt_pow_right hr'.one_lt he)
  have h₁ : r∈spanVisible x B i := Finset.mem_filter.mpr
    ⟨hr,(hr'.pow_dvd_iff_le_factorization hu.ne').mpr h₀⟩
  exact hc ((residual_spec (positive (Nat.mul_pos hp hv))).mp (Nat.dvd_trans
    (span_shade_cover hp hi hx h₁) (Finset.dvd_prod_of_mem (fun r=>spanShade p x B r) hr)))

theorem span_price_card (hp : 0<p) (hx : 0<x) (hb : 1<B) (hi : i∣x)
    (hc : ¬a (p*i)∣spanPrice p x B*a x) :
    x/i≤B^(spanShort x B).card ∧ (x/i).primeFactors⊆spanShort x B := by
  have hv := Nat.pos_of_dvd_of_pos hi hx
  have hu := Nat.div_pos (Nat.le_of_dvd hx hi) hv
  have hv' : (x/i).primeFactors⊆x.primeFactors :=
    Nat.primeFactors_mono (Nat.div_dvd_of_dvd hi) hx.ne'
  have hm : (x/i).primeFactors⊆spanShort x B := by
    intro r hr
    obtain ⟨hr',hd,hn⟩ := Nat.mem_primeFactors.mp hr
    exact Finset.mem_filter.mpr ⟨hv' hr,Nat.lt_of_le_of_lt
      (Nat.le_self_pow (hr'.factorization_pos_of_dvd hn hd).ne' _)
      (span_price_restrict hp hx hb hi hc (hv' hr))⟩
  refine ⟨?_,hm⟩
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega) (Finset.card_le_card hm))
  conv => lhs;rw [Nat.prod_primeFactors_pow_factorization hu.ne']
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod' fun r hr=>(span_price_restrict hp hx hb hi hc (hv' hr)).le

end A211384Rounding
#print axioms A211384Rounding.Prior.span_price
#print axioms A211384Rounding.span_price_restrict
#print axioms A211384Rounding.span_price_card
