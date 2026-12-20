import A211384Track22FiniteSpanRiseLeast
import A211384Track22FiniteSpanGridSqrt

/-!
# Simultaneous size bounds for the opposite prime and a second prime dividing the base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z b : Nat}

theorem Peak.span_rise_joint (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hk : 0<k) (hl : z≤6^(k*k)) :
    q<24*6^(8*k) ∧
    ∃ r∈z.primeFactors,r≠q ∧ r<(24*6^(8*k))^3 := by
  have hq := h.span_grid_square_log hz hs hf hh hk hd hl
  refine ⟨hq,?_⟩
  let w := (24*6^(8*k))^3
  have hw : q^3<w := Nat.pow_lt_pow_left hq (by decide)
  by_contra! hg
  have hu : ∀ r∈z.primeFactors,r=q ∨ w≤r := by
    intro r hr
    by_cases he : r=q
    · exact .inl he
    exact .inr (hg r hr he)
  obtain ⟨v,hv,hv',_⟩ := h.span_rise_least hz hs hf hh hd (by omega : 0<w) hu hw
  have h₀ := Nat.lt_of_lt_of_le hv' (Nat.le_trans hl (Nat.pow_le_pow_left
    (by decide : 6≤2^3) _))
  rw [←Nat.pow_mul] at h₀
  have h₁ := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h₀
  have h₂ : v≤2*k := by nlinarith
  have h₃ : 2^(4*v)<24*6^(8*k) := by
    have h₄ := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4*v≤8*k))
      (Nat.pow_le_pow_left (by decide : 2≤6) _)
    have := Nat.pow_pos (by decide : 0<6) (n:=8*k)
    omega
  exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le h₃ (Nat.le_self_pow (by decide : 3≠0) _)) hv

theorem Peak.span_rise_sparse (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (h₀ : 6*Q q (z-1)≤Q q z*a (z-1)) (hk : 0<k)
    (hl : z≤6^(k*k)) (hn : ¬Nat.Prime z)
    (ht : ∀ r∈z.primeFactors,r=q ∨ (24*6^(8*k))^3≤r) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  have hd := (h.drop_high hz hs hf hh).resolve_right (Nat.not_lt_of_ge h₀)
  obtain ⟨r,hr,hr',hr''⟩ := (h.span_rise_joint hz hs hf hh hd hk hl).2
  exact Nat.not_le_of_gt hr'' ((ht _ hr).resolve_left hr')

end A211384Rounding
#print axioms A211384Rounding.Peak.span_rise_joint
#print axioms A211384Rounding.Peak.span_rise_sparse
