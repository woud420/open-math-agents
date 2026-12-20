import A211384Track22FiniteSpanGridThinBound

/-!
# Bound all sufficiently small odd divisors by the count of large prime factors
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {z B : Nat}

theorem SpanBurst.count (h : SpanBurst z t B) (hz : 0<z) (ht : 2≤t)
    (hk : 6^k*t≤B) :
    k<(spanTailSet z t).card := by
  obtain ⟨l,hl,he,p,hp,h₁⟩ := h
  have h₂ : k<l.length := by
    by_contra! hu
    exact Nat.not_lt_of_ge (Nat.le_trans (he _ hp).2.2
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu)) hk)) h₁
  have h₃ : l.toFinset ⊆ spanTailSet z t := by
    intro r hr
    obtain ⟨fp,ht',_⟩ := he _ (List.mem_toFinset.mp hr)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨prime_iff.mp fp.prime,fp.dvd,hz.ne'⟩,ht',by omega⟩
  have h₄ := Finset.card_le_card h₃
  rw [List.toFinset_card_of_nodup (hl.imp (fun {_ _} h=>Nat.ne_of_lt h))] at h₄
  exact Nat.lt_of_lt_of_le h₂ h₄

theorem Peak.span_thin_power (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (hd : Q 2 z*a (z-1)<6*Q 2 (z-1)) (hq : 24*B^8≤q) (hb : 6≤B) :
    (spanSmall z B).card ≤ 90*(spanTailSet z B).card ∧
    Nat.log 6 B < (spanTailSet z B).card := by
  have hq' : 24*(B^2)^4≤q := by rw [←Nat.pow_mul];exact hq
  have hb' : B≤B^2 := Nat.le_self_pow (by decide) _
  have hl := h.span_thin_bound hz hs hf hh hd
    (Nat.le_trans (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hb' 4)) hq') (by omega)
  have hw := (h.span_grid_burst hz hs hf hh (by omega) hb' hd hq').count
    (by omega) (by omega) (Nat.le_trans (Nat.mul_le_mul_right B (Nat.pow_log_le_self 6 (by omega)))
      (Nat.le_of_eq (Nat.pow_two B).symm))
  have h₀ := Nat.lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1<6) B)
    (Nat.pow_le_pow_left (by decide : 6≤2^3) _)
  rw [←Nat.pow_mul] at h₀
  have h₁ := Nat.log_lt_of_lt_pow (by omega : B≠0) h₀
  rw [←Nat.log2_eq_log_two] at h₁
  exact ⟨by omega,hw⟩

end A211384Rounding
#print axioms A211384Rounding.SpanBurst.count
#print axioms A211384Rounding.Peak.span_thin_power
