import A211384Track22FiniteTieSupplyTotal

/-!
# Balancing a reciprocal divisor cutoff with the logarithm of the growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_supply_small_root (hs : 0<s) (hh : 6^(2*s)<x) :
    ∃ w, x≤w^(2*s) ∧ (4*w)^s<x := by
  have he : ∃ w, x≤w^(2*s) := ⟨x,Nat.le_self_pow (by omega) _⟩
  obtain ⟨w,hw,ht⟩ := least_of_exists he
  have h₁ : 6<w := Nat.lt_of_not_ge
    (fun hu=>Nat.not_lt_of_ge (Nat.le_trans hw (Nat.pow_le_pow_left hu _)) hh)
  have h₂ : 4*w≤(w-1)^2 := by
    have := Nat.mul_le_mul_left (w-1) (by omega : 5≤w-1)
    rw [Nat.pow_two]
    omega
  refine ⟨w,hw,Nat.lt_of_le_of_lt (Nat.pow_le_pow_left h₂ s) ?_⟩
  rw [←Nat.pow_mul]
  exact Nat.lt_of_not_ge (ht _ (by omega))

theorem tie_supply_large_root (hx : 1<x) (hs : 0<s) (hw : (4*w)^(s*(s+1))<x)
    (ha : x≤y^s) :
    ∃ j, x≤j^(s+1) ∧ j*w*2≤y := by
  have he : ∃ j, x≤j^(s+1) := ⟨x,Nat.le_self_pow (by omega) _⟩
  obtain ⟨j,hj,ht⟩ := least_of_exists he
  have h₁ : 1<j := by
    by_contra! hh
    have := Nat.le_trans hj (Nat.pow_le_pow_left hh _)
    rw [Nat.one_pow] at this
    omega
  have h₂ := Nat.lt_of_not_ge (ht (j-1) (by omega))
  have h₃ : j*w*2≤4*w*(j-1) := by
    rw [show j*w*2=w*(j*2) by ac_rfl,Nat.mul_comm 4, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₄ := Nat.pow_le_pow_left h₃ (s*(s+1))
  rw [Nat.mul_pow (4*w),Nat.mul_comm s (s+1),Nat.pow_mul (j-1)] at h₄
  rw [Nat.mul_comm s (s+1)] at hw
  have h₅ := Nat.lt_of_le_of_lt h₄
    (Nat.mul_lt_mul_of_lt_of_le hw (Nat.pow_le_pow_left h₂.le s) (Nat.pow_pos (by omega)))
  rw [←Nat.pow_succ'] at h₅
  have h₆ := Nat.pow_le_pow_left ha (s+1)
  rw [←Nat.pow_mul,Nat.mul_comm s] at h₆
  refine ⟨j,hj,?_⟩
  exact Nat.le_of_not_lt (fun hh=>Nat.not_lt_of_ge
    (Nat.pow_le_pow_left hh.le _) (Nat.lt_of_lt_of_le h₅ h₆))

end A211384Rounding
#print axioms A211384Rounding.tie_supply_small_root
#print axioms A211384Rounding.tie_supply_large_root
