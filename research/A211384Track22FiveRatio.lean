import A211384Track22FiveExtra

/-!
# Removing the short interval for all pairs of prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem AboveTwo.five_ratio (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x q r t, LowFive n b x → IsPrime q → IsPrime r → 7≤q →
      q<r → x=q*(r*t) → w≤q*t → 5*q<2*r := by
  obtain ⟨u,hu⟩ := hg.space_from_previous b
  obtain ⟨v,hv⟩ := hg.low_previous b
  obtain ⟨w,hw⟩ := hg.five_scale b
  obtain ⟨z,hz⟩ := hg.triples.large_factor b (5*(u+v)+w+7)
  refine ⟨(u+v)*z+1,?_⟩
  intro n x q r t h hq hr hc hl he hh
  have h₁ := h.part (show q∣x from ⟨_,he⟩)
  have h₂ := h.part (show r∣x from ⟨q*t,he.trans (Nat.mul_left_comm ..)⟩)
  by_cases hu' : u+v≤q
  · have hn := h₂.below
    have ho := h₂.base_low (by omega)
    exact hu n q r h.prior (by omega) hl h₂.third hn
      (h₁.base_low (by omega)) ho h₁.low h₂.low
      (hv n r h.prior (by omega) (by omega) ho (no_three_prime hr))
      (hv n _ h.prior (by omega) hn h₂.low (no_three_pair fivePrime hr))
  apply Nat.lt_of_not_ge
  intro hs
  have ht := h.part (show t∣x by rw [he,←Nat.mul_assoc];exact Nat.dvd_mul_left ..)
  have ht' : z<t := Nat.lt_of_not_ge fun hm =>
    Nat.not_lt_of_le (Nat.mul_le_mul (by omega : q≤u+v) hm) (by omega)
  have hn := ht.below
  obtain ⟨s,hp,hd,hg'⟩ := hz n (5*t) h.prior (by omega) hn
    (by have := ht.odd;omega) ht.low
  have hd' : s∣t := (hp.coprime_of_not_dvd
    (by intro hi;have := Nat.le_of_dvd (by decide : 0<5) hi;omega : ¬s∣5)).dvd_of_dvd_mul_left hd
  apply Nat.not_lt_of_le hs
  apply hw n x q r s h hq hr hp hc hl (by omega) (by omega)
  · rw [he,Nat.mul_left_comm q r]
    exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hd') _
  rw [he]
  exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left r hd') _

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.five_ratio
