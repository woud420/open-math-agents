import A211384Track22RecoverScaleTransfer

/-!
# A simultaneous family of growth bounds before a first contact
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter

theorem scale_fixed (m c d : ℕ) (hd : 0 < d) :
    ∀ᶠ t : ℕ in atTop, ∃ b i, (b=2 ∨ b=3) ∧ 2 < i ∧ d*i ≤ t ∧
      c*t^m < Q b i^(m+1) := by
  obtain ⟨s,hs⟩ := eventually_atTop.mp (scale_choice m (c*(2*d)^m))
  filter_upwards [eventually_ge_atTop (d*(s+1))] with t ht
  have hh := (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm] : (s+1)*d ≤ t)
  have hl : t ≤ 2*d*(t/d) := by
    have h₁ := Nat.lt_mul_div_succ t hd
    have h₂ := Nat.mul_le_mul_left d (show t/d+1 ≤ 2*(t/d) by omega)
    exact (h₁.le.trans h₂).trans_eq (by ring)
  obtain ⟨p,i,hp,hi,hw,hq⟩ := hs (t/d) (by omega)
  refine ⟨p,i,hp,hi,?_,?_⟩
  · have he := Nat.mul_le_mul_right i (show 2 ≤ p by omega)
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp (by omega)
  · apply lt_of_le_of_lt _ hq
    rw [Nat.mul_assoc,←Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

theorem scale_power (m c p u v : ℕ) (hp : 2 ≤ p) (hu : 0 < u)
    (he : 3^u ≤ p^v) :
    ∀ᶠ t : ℕ in atTop, ∀ n z x y, FirstTie n z x y → p*t < n →
      c*t^(m*u) < Q p t^(v*(m+1)) := by
  have h₀ : 0 < p := by omega
  filter_upwards [scale_fixed m c (3*p^v) (by positivity)] with t ht
  intro n z x y h hn
  obtain ⟨b,i,hb,hi,hs,hq⟩ := ht
  rw [Nat.mul_assoc] at hs
  have hv := h.scale_transfer hp hi hb he hs hn
  have h₁ : c ≤ c^u := Nat.le_self_pow (by omega) c
  calc
    _ ≤ (c*t^m)^u := by
      rw [Nat.mul_pow,Nat.pow_mul]
      exact Nat.mul_le_mul_right _ h₁
    _ < (Q b i^(m+1))^u := Nat.pow_lt_pow_left hq (by omega)
    _ = (Q b i^u)^(m+1) := by rw [←Nat.pow_mul,Nat.mul_comm, Nat.pow_mul]
    _ ≤ Q p t^(v*(m+1)) := by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hv _

theorem scale_double (c : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n z x y, FirstTie n z x y → 2*t < n →
      c*t^3 < Q 2 t^5 := by
  filter_upwards [scale_power 24 (c^40) 2 5 8 (by decide) (by decide)
    (by decide)] with t ht
  intro n z x y h hn
  apply (Nat.pow_lt_pow_iff_left (by decide : 40 ≠ 0)).mp
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul]
  exact ht n z x y h hn

theorem scale_triple (m c : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n z x y, FirstTie n z x y → 3*t < n →
      c*t^m < Q 3 t^(m+1) := by
  simpa using scale_power m c 3 1 1 (by decide) (by decide) (by decide)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.scale_fixed
#print axioms A211384Rounding.LastFall.scale_power
#print axioms A211384Rounding.LastFall.scale_double
#print axioms A211384Rounding.LastFall.scale_triple
