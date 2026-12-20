import A211384Track22FiniteGreedyOriginDamped

/-!
# A strict increase after discounting forces a large power in the current multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {B : Nat}

theorem origin_scaled_value (hp : 0<p) (hu : 0<u) (hz : 0<z) (hb : 0<B) (t : Nat) :
    (originScaled p z B u).factorization t = (a (p*u)).factorization t -
      (a z).factorization t - (u.log2+1)*B.factorization t := by
  rw [originScaled,joint_value_residual (coface_free_pos hp hu) (Nat.pow_pos hb),
    cofaceFree,joint_value_residual (positive (Nat.mul_pos hp hu)) (positive hz),
    Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

theorem origin_scaled_step (hp : IsPrime p) (hz : 0<z) (hb : 0<B)
    (hu : 0<u) (hd : u∣z)
    (hh : ∀ j, 0<j → j<u → j∣u → (originScaled p z B j).factorization t≤k)
    (he : k<(originScaled p z B u).factorization t) :
    B.factorization t<(multiplier (p*u)).factorization t := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hx := Nat.mul_pos hp' hu
  have hv : (modulus (p*u)).factorization t ≤
      k+(a z).factorization t+u.log2*B.factorization t := by
    apply origin_modulus_bound hx
    intro i hi hl h₁
    by_cases h₂ : p∣i
    · obtain ⟨j,rfl⟩ := h₂
      have hj := Nat.pos_of_mul_pos_left hi
      have hl' := Nat.lt_of_mul_lt_mul_left hl
      have hd' := Nat.dvd_of_mul_dvd_mul_left hp' h₁
      have hw := hh j hj hl' hd'
      rw [origin_scaled_value hp' hj hz hb] at hw
      have : (j.log2+1)*B.factorization t≤u.log2*B.factorization t :=
        Nat.mul_le_mul_right (B.factorization t) (tie_log_drop hj hl' hd')
      omega
    have hw := (hp.coprime_of_not_dvd h₂).symm.dvd_of_dvd_mul_left h₁
    have := joint_value_dvd (positive hi) (positive hz) (divides (Nat.dvd_trans hw hd)) t
    omega
  rw [origin_scaled_value hp' hu hz hb,←multiplier_eq hx,
    origin_value_mul (mul_pos_of_step hx) (modulus_pos _),Nat.add_mul,Nat.one_mul] at he
  omega

theorem origin_above_prime (hb : 0<B) (ht : IsPrime t) (hx : 0<x)
    (hh : B.factorization t<x.factorization t) :
    ∃ n,0<n ∧ t^n∣x ∧ ¬t^n∣B := by
  refine ⟨B.factorization t+1,Nat.succ_pos _,
    ((prime_iff.mp ht).pow_dvd_iff_le_factorization hx.ne').mpr hh,?_⟩
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization hb.ne']
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_scaled_step
#print axioms A211384Rounding.origin_above_prime
