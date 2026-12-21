import A211384Track22FiniteOrbitCodeTrace

/-!
# Paying for two surviving primes with two earlier multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitCodeLoss (z b : Nat) := Nat.lcmUpto b^(z.log2+2)

theorem orbit_code_loss (z b : Nat) : 0<orbitCodeLoss z b :=
  Nat.pow_pos (Nat.lcmUpto_pos _)

theorem orbit_code_credit (hq : IsPrime q) (hz : 0<z) (b u : Nat) (hx : 0<x) (hd : x∣z) :
    ∃ v, v∣x ∧ (v=1 ∨ v∈orbitCodeSites q z b u) ∧
      (cofaceFree q z x).factorization u ≤
        (orbitCodeLoss z b).factorization u+(cofaceFree q z v).factorization u := by
  obtain ⟨v,hv,he,h₁⟩ := orbit_code_trace hq hz b u hx hd
  have h₂ : x.log2≤z.log2 := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (Nat.le_of_dvd hz hd)
  have h₃ := Nat.mul_le_mul_right ((Nat.lcmUpto b).factorization u)
    (show x.log2+2≤z.log2+2 by omega)
  refine ⟨v,hv,he,?_⟩
  rw [cofaceFree,joint_value_residual (positive (Nat.mul_pos (Nat.zero_lt_of_lt hq.large)
    hx)) (positive hz),orbitCodeLoss,joint_value_pow]
  omega

theorem orbit_code_pair (hq : IsPrime q) (hz : 0<z) (b : Nat) (hx : 0<x) (hd : x∣z)
    (ht : 0<t) (hu : (residual (Q q z) t).primeFactors⊆{u,v}) :
    ∃ y w,y∣x ∧ w∣x ∧ (y=1 ∨ y∈orbitCodeSites q z b u) ∧
      (w=1 ∨ w∈orbitCodeSites q z b v) ∧
      cofaceFree q z x∣t*orbitCodeLoss z b*Nat.lcm (cofaceFree q z y) (cofaceFree q z w) := by
  obtain ⟨y,hy,he,h₁⟩ := orbit_code_credit hq hz b u hx hd
  obtain ⟨w,hw,hf,h₂⟩ := orbit_code_credit hq hz b v hx hd
  have hp := Nat.zero_lt_of_lt hq.large
  have ha := coface_free_pos (z:=z) hp hx
  have hb := coface_free_pos (z:=z) hp (Nat.pos_of_dvd_of_pos hy hx)
  have hc := coface_free_pos (z:=z) hp (Nat.pos_of_dvd_of_pos hw hx)
  have hs := orbit_code_loss z b
  have h₃ := Nat.lcm_pos hb hc
  refine ⟨y,w,hy,hw,he,hf,?_⟩
  rw [←Nat.factorization_prime_le_iff_dvd ha.ne' (Nat.mul_pos (Nat.mul_pos ht hs) h₃).ne']
  intro r hr
  rw [origin_value_mul (Nat.mul_pos ht hs) h₃,origin_value_mul ht hs,origin_value_lcm hb hc]
  by_cases hl : (cofaceFree q z x).factorization r≤t.factorization r
  · omega
  have h₄ := q_pos hp hz
  have h₅ := joint_value_dvd ha h₄ (coface_free_dvd hp hz hd) r
  have h₆ : 1≤(residual (Q q z) t).factorization r := by
    rw [joint_value_residual h₄ ht];omega
  have h₇ := Nat.pos_of_dvd_of_pos (residual_dvd _ t) h₄
  have h₈ := hu (Nat.mem_primeFactors.mpr
    ⟨hr,by simpa using (hr.pow_dvd_iff_le_factorization h₇.ne').mpr h₆,h₇.ne'⟩)
  simp only [Finset.mem_insert,Finset.mem_singleton] at h₈
  rcases h₈ with rfl|rfl <;> omega

end A211384Rounding
#print axioms A211384Rounding.orbit_code_loss
#print axioms A211384Rounding.orbit_code_credit
#print axioms A211384Rounding.orbit_code_pair
