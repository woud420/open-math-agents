import A211384Track22ActualForce
import A211384Track22Bridge

/-!
# A composite crossing at a small product with a bound on the modulus
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

structure AtComposite (b i t u : ℕ) : Prop where
  base : b^i < t
  comp : ¬ t.Prime
  low : Q b t ≤ u
  high : u < Q b (t-1)
  jump : 1 < a t-a (t-1)
  step : a t+a b ≤ (u+1)*(a t-a (t-1))
  size : a t < (u+1)*modulus t

theorem Passage.source (h : Passage b c i l r k j) (hb : 1 < b) (hi : 3 ≤ i)
    (hc : c ≤ a (b^i)^(i-3)) :
    ∃ t, b^k < t ∧ t ≤ b^j ∧ AtComposite b i t (R b j) ∧
      Exit b (b^j) (R b j+1) t ∧ R b j^(k-2) < c*a t := by
  obtain ⟨t,ht,ht',he,ha,hg,hm⟩ := h.crosses hb (by omega)
  have hk := h.starts
  have hb' := Nat.pow_le_pow_right (show 0 < b by omega) hk
  have h₁ := Nat.pow_le_pow_right (show 0 < b by omega) (show 1 ≤ i by omega)
  rw [Nat.pow_one] at h₁
  have h₂ := positive (show 0 < t by omega)
  have hh := hc.trans ((Nat.pow_le_pow_left (term_mono (hb'.trans ht.le)) (i-3)).trans
    (Nat.pow_le_pow_right h₂ (show i-3 ≤ k-3 by omega)))
  have hj := large_step hb (by omega) hh ha hg
  have hs := he.low t le_rfl ht'
  refine ⟨t,ht,ht',⟨by omega,?_,by omega,he.high,hj,hg,hm⟩,he,ha⟩
  intro hp
  have := prime_step (prime_iff.mpr hp) (by omega)
  omega

theorem composite_source (hb : 1 < b) (hi : 3 ≤ i) (hx : b^i ≤ x)
    (hy : x ≤ y) (hv : c*a (b^i) ≤ R b i^(i-2))
    (hc : c ≤ a (b^i)^(i-3)) (hs : a (x*y) ≤ c*a x*a y) :
    ∃ k j t, Passage b c i (Nat.log b x) (Nat.log b y) k j ∧
      b^(j+1) ≤ x*y ∧ b^k < t ∧ t ≤ b^j ∧ AtComposite b i t (R b j) ∧
      Exit b (b^j) (R b j+1) t ∧ R b j^(k-2) < c*a t := by
  obtain ⟨k,j,h,hh⟩ := passage hb (by omega) hx hy hv hs
  obtain ⟨t,ht⟩ := h.source hb hi hc
  exact ⟨k,j,t,h,hh,ht⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Passage.source
#print axioms A211384Rounding.LastFall.composite_source
