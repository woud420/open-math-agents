import A211384Track22FiniteOrbitLower
import A211384Track22FiniteJointLossOrbitSpineDescent

/-!
# Bounding all repeated prime powers in bounded supports
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_power_clash (hy : 0<y) (hl : y^27<k^16) (hu : k^3≤y^5) : False := by
  have h₁ := Nat.pow_lt_pow_left hl (by decide : (3:Nat)≠0)
  have h₂ := Nat.pow_le_pow_left hu 16
  rw [←Nat.pow_mul,←Nat.pow_mul] at h₁ h₂
  exact not_lt_of_ge (Nat.pow_le_pow_right hy (by decide : 5*16≤27*3))
    (lt_of_lt_of_le h₁ h₂)

def orbitLimit (b : Nat) := (b^1300)^8705

set_option exponentiation.threshold 10000 in
theorem Peak.orbit_bound (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ho : ¬2∣z) (hu : Q 2 z^3≤a (z-1)^5)
    (hb : ∀ r∈z.primeFactors, r≤b) (hq : orbitLimit b≤q) :
    z≤orbitLimit b^z.primeFactors.card := by
  have he := Nat.prod_factorization_pow_eq_self (by omega : z≠0)
  change ∏ r ∈ z.primeFactors, r^z.factorization r = z at he
  conv_lhs => rw [←he]
  rw [←Finset.prod_const]
  apply Finset.prod_le_prod'
  intro r hr
  have hr' := (Nat.mem_primeFactors.mp hr).1.two_le
  have h₀ : orbitLimit r≤orbitLimit b :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_left (hb r hr) 1300) 8705
  apply le_trans _ h₀
  unfold orbitLimit
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  by_contra! h₁
  have h₂ : orbitLimit r∣z := by
    unfold orbitLimit
    rw [←Nat.pow_mul]
    apply dvd_trans (pow_dvd_pow r h₁.le)
    conv_rhs => rw [←he]
    exact Finset.dvd_prod_of_mem (fun t=>t^z.factorization t) hr
  have h₃ := h.orbit_lower hz hs hf hh ho (Nat.pow_le_pow_left hr' 1300)
    (le_trans h₀ hq) h₂
  exact orbit_power_clash (positive (by omega)) h₃ hu

end A211384Rounding
#print axioms A211384Rounding.orbit_power_clash
#print axioms A211384Rounding.Peak.orbit_bound
