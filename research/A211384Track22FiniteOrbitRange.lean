import A211384Track22FiniteOrbitRough
import A211384Track22FiniteJointLossOrbitFullLarge

/-!
# Uniform range for the seven primes after a large odd-side drop
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_range (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card=7) (hy : a (z-1)^11<a (2*z)^3) :
    ¬3∣z ∧ ∀ r∈z.primeFactors,r≤2^109 := by
  obtain ⟨hm,ha,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hq := h.pair.right.large
  have hn : z≤2*q*z := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨ht,p,hp,hh'⟩ := h.joint_full_large hz hs hf hh ho hl hy
  have he : p<2^18 := by
    by_contra! hv
    exact not_lt_of_ge (h.before.orbit_rough hn h.base hm ha hl
      (fun _ hr=>le_trans hv (hh' _ hr).1)) hy
  exact ⟨ht,h.joint_full_upper hz hs hf hh ho hl hy hp he.le⟩

theorem Peak.orbit_range_bound (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hl : z.primeFactors.card=7) (hy : a (z-1)^11<a (2*z)^3)
    (hu : ¬5∣z) (hb : 2^109≤b) (hq : orbitLimit b≤q) :
    z≤orbitLimit b^7 := by
  obtain ⟨ht,hr⟩ := h.orbit_range hz hs hf hh ho hl hy
  have h₀ : ∀ r∈z.primeFactors,7≤r := by
    intro r h₁
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h₁
    have := hp.two_le
    by_contra! hv
    interval_cases r <;> first | exact (by decide : ¬Nat.Prime _) hp | contradiction
  have h₁ := h.joint_hept_complete hz hs hf hh h₀ hl
  have h₂ := positive (Nat.sqrt_pos.mpr (by omega : 1≤z))
  have h₃ := le_trans (Nat.le_mul_of_pos_left _ h₂) h₁.le
  have h₄ := h.orbit_bound hz hs hf hh ho h₃ (fun r hh'=>le_trans (hr r hh') hb) hq
  rwa [hl] at h₄

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_range
#print axioms A211384Rounding.Peak.orbit_range_bound
