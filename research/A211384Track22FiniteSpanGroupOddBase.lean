import A211384Track22FiniteSpanGroupPeak
import A211384Track22OriginScalePeak

/-!
# Deleting the least prime at an odd high-slot base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem small_four_not_prime (hp : IsPrime p) (hv : 0<v) (h : SmallFour (p*v)) :
    1<v ∧ ¬IsPrime v := by
  obtain ⟨q,r,s,t,hq,hr,hs,ht,h₁,h₂,h₃⟩ := h
  have hh : ∀ r, Factor (p*v) r → r=p ∨ r∣v := by
    intro r hr
    by_cases he : r=p
    · exact .inl he
    exact .inr ((hr.coprime ⟨hp,Nat.dvd_mul_right ..⟩ he).dvd_of_dvd_mul_left hr.dvd)
  have h₄ := hh q hq
  have h₅ := hh r hr
  have h₆ := hh s hs
  have hq' := hq.prime.large
  have hr' := hr.prime.large
  have hs' := hs.prime.large
  have h₈ : v≠1 := by
    intro hv
    rw [hv] at h₄ h₅
    simp only [Nat.dvd_one] at h₄ h₅
    omega
  have h₉ : ¬IsPrime v := by
    intro hv
    exact (show False by
      have hq'' := h₄.imp_right (hv.factors _)
      have hr'' := h₅.imp_right (hv.factors _)
      have hs'' := h₆.imp_right (hv.factors _)
      omega)
  exact ⟨by omega,h₉⟩

theorem span_odd_remove (he : SpanAbove (p*v) p) (ho : ¬2∣p*v)
    (hv : 1<v) (hc : ¬IsPrime v) (hd : Removed p v d) :
    ∃ r, Factor (p*v) r ∧ p<r ∧ v=r*d ∧ 1<d ∧ p*d<v := by
  obtain ⟨r,hr,hp,hd⟩ := hd
  have h₁ : Factor (p*v) r := ⟨hr, Nat.dvd_mul_left_of_dvd ⟨d,hd⟩ _⟩
  have h₂ := hr.large
  have h₃ : r≠2 := by intro h₄;subst r;exact ho h₁.dvd
  have h₄ := he r h₁ (by omega)
  have h₅ := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
  have h₆ : d≠1 := by intro h₇;rw [h₇,Nat.mul_one] at hd;exact hc (hd.symm ▸ hr)
  exact ⟨r,h₁,by omega,hd,by omega,
    Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right (by omega : p<r) h₅) hd.symm⟩

end A211384Rounding
#print axioms A211384Rounding.small_four_not_prime
#print axioms A211384Rounding.span_odd_remove
