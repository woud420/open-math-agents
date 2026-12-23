import A211384Track22ActualShiftLate

/-!
# A uniform factor larger than any fixed constant at the last crossing
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem shift_dilated (p b : ℕ) (hp : 2 ≤ p) :
    ∃ w, ∀ q z c, Peak p q z → 2*(2*p+1)*(2*p+1) ≤ q → w ≤ z →
      Q p (q*z) < c → c ≤ Q p z →
      ∃ i, z < i ∧ Exit p (q*z) c i ∧ (q-2)*z < i ∧
        b*a (i/(2*p+1)) < a i-a (i-1) ∧ b*a (i/(2*p+1)) < modulus i := by
  obtain ⟨w,hw⟩ := uniform_quotients b
  refine ⟨w,?_⟩
  intro q z c h hq hz hd hc
  obtain ⟨u,hu,ho,ht,hv⟩ := shift_coefficient_close hp hq
  obtain ⟨i,hi,g,ha,hb⟩ := last_block h hd hc
  have hs : (q-2)*z < i := by
    by_cases he : p=2
    · exact hb he
    exact (Nat.mul_le_mul_right _ (show q-2 ≤ q-1 by omega)).trans_lt (ha he)
  have hx := h.base
  have hl := Nat.mul_le_mul_right z ht
  rw [Nat.mul_assoc,Nat.mul_assoc] at hl
  have hm := g.shift_double h.pair.left hx h.before hc (by omega) hu ho (hl.trans hs.le)
  have he := g.upto
  have hn := lt_index hp (show 0 < q*z by omega)
  rw [←Nat.mul_assoc] at hn
  have hj := lt_index hp (Nat.mul_pos hu (show 0 < z by omega))
  have hk := Nat.le_mul_of_pos_left z hu
  have hh := hw _ 2 (p*(u*z)) h.before (by decide) (by omega) (by omega)
  have h₁ := Nat.mul_le_mul_right z hv
  rw [Nat.mul_assoc] at h₁
  have h₂ : i/(2*p+1) ≤ u*z :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_div_le ..).trans (he.trans h₁)) (by omega)
  have h₃ := (Nat.mul_le_mul hh.le (term_mono h₂)).trans_lt hm
  have h₄ := step_le (show 3 ≤ i by omega)
  exact ⟨i,hi,g,hs,h₃,by omega⟩

theorem large_semiprime (k : ℕ) (hk : 0 < k) :
    ∃ w, ∀ n i, Prior n → i < n → w ≤ i → a (16*k)*a (i/k) < modulus i →
      ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r*s=i → r < k := by
  obtain ⟨w,hw⟩ := modulus_small_products k hk
  refine ⟨w,?_⟩
  intro n i h hi hi' ha r s hr hs hl he
  have hh := (Nat.le_mul_of_pos_left (a (i/k)) (positive (show 0 < 16*k by omega))).trans_lt ha
  have ht := hw n i h hi hi' hh r s hr hs hl he
  by_contra! hg
  have hx := Nat.mul_le_mul_right s hg
  rw [he,Nat.mul_comm] at hx
  have hy := Nat.le_div_iff_mul_le hk |>.mpr hx
  have hm := semi_mod (prime_iff.mpr hr) (prime_iff.mpr hs)
  rw [he] at hm
  exact ha.not_ge (hm.trans (Nat.mul_le_mul (term_mono ht.le) (term_mono hy)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.shift_dilated
#print axioms A211384Rounding.LastFall.large_semiprime
