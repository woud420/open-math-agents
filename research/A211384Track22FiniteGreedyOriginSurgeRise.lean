import A211384Track22FiniteGreedyOriginSurgeSupply

/-!
# One earlier multiplier lies on the full lifted layer and gives a rise at that prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem OriginRisingSupply.high (h : OriginRisingSupply p x t k w u) (hw : 0<w) :
    (a x).factorization t < (a (p*u)).factorization t := by
  have := h.2.2.1
  omega

theorem OriginRisingSupply.lifted (h : OriginRisingSupply p (q*i) t k w u)
    (hp : 0<p) (hq : 0<q) (hi : 0< i) (ht : IsPrime t) (hw : 0<w)
    (hk : (Q p i).factorization t≤k) :
    ¬u∣i ∧ t^w∣riseNum p q i ∧ t^w∣residual (a (p*u)) (a (p*i)) := by
  have hu := Nat.mul_pos hp h.1
  have hx := Nat.mul_pos hq hi
  have hv := h.2.2.1
  have hh := joint_value_dvd (positive hi) (positive hx) (divides (Nat.dvd_mul_left i q)) t
  have he := joint_value_dvd (positive hu) (positive (Nat.mul_pos hp hx)) (divides (Nat.mul_dvd_mul_left _ h.2.1)) t
  have h₁ : (a (p*i)).factorization t = (Q p i).factorization t + (a i).factorization t :=
    by rw [←quot p i,origin_value_mul (q_pos hp hi) (positive hi)]
  rw [←quot p (q*i),origin_value_mul (q_pos hp hx) (positive hx)] at he
  have h₂ := positive (Nat.mul_pos hp hi)
  refine ⟨?_,?_,?_⟩
  · intro hd
    have := joint_value_dvd (positive hu) h₂ (divides (Nat.mul_dvd_mul_left _ hd)) t
    omega
  · rw [riseNum,(prime_iff.mp ht).pow_dvd_iff_le_factorization
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos hp hx)).ne',
      joint_value_residual (q_pos hp hx) (q_pos hp hi)]
    omega
  rw [(prime_iff.mp ht).pow_dvd_iff_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive hu)).ne',
    joint_value_residual (positive hu) h₂]
  omega

theorem OriginRisingSupply.proper (h : OriginRisingSupply p x t k w u)
    (hp : 0<p) (hx : 0<x) (ht : IsPrime t) (hw : 0<w)
    (he : a (p*x)=modulus (p*x)) : u<x := by
  apply lt_of_le_of_ne (Nat.le_of_dvd hx h.2.1)
  rintro rfl
  have hh := multiplier_eq (Nat.mul_pos hp hx)
  rw [he] at hh
  have hu : multiplier (p*u)=1 := Nat.eq_of_mul_eq_mul_right (modulus_pos _)
    (hh.trans (Nat.one_mul _).symm)
  have h₁ := Nat.dvd_of_pow_dvd hw h.2.2.2.1
  rw [hu] at h₁
  exact Nat.not_le_of_gt ht.large (Nat.le_of_dvd (by decide) h₁)

end A211384Rounding
#print axioms A211384Rounding.OriginRisingSupply.lifted
#print axioms A211384Rounding.OriginRisingSupply.proper
