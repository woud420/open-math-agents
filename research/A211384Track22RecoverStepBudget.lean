import A211384Track22RecoverStepPlan

/-!
# The cost inequality rules out a small doubling quotient
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

variable {Y F G M A B H L m c₀ : ℕ}

theorem step_raw_price (hu : 1024 ≤ u) (hv : 0 < v)
    (hk : k ≤ 2*u) (hl : l+2 ≤ 6*u) (hr : r+1 ≤ 2*u)
    (ha : x ≤ v) :
    4*(2*k*(3+(4*v+x)*((l+2)*(r+1)+1))) ≤ v*u^8 := by
  have h₀ : 1 ≤ u^2 := Nat.pow_pos (by omega : 0 < u)
  have h₁ := Nat.mul_le_mul hl hr
  have h₂ := Nat.mul_le_mul (show 4*v+x ≤ 5*v by omega)
    (show (l+2)*(r+1)+1 ≤ 13*u^2 by linarith)
  have h₃ := Nat.mul_le_mul_left v h₀
  have h₄ := Nat.mul_le_mul (show 2*k ≤ 4*u by omega) (show
    3+(4*v+x)*((l+2)*(r+1)+1) ≤ 68*v*u^2 by linarith)
  have h₅ := Nat.mul_le_mul_left (v*u^3) (show 1088 ≤ u^5 from
    (by decide : 1088 ≤ 1024^5).trans (Nat.pow_le_pow_left hu _))
  linarith

theorem StepPlan.breaks (h : StepPlan k m t Y (2^(8*L)) G M H s n c₀)
    (ha : Anchor A B (2^(8*L)) G Y M)
    (hl : 10 ≤ L) (hk : k < 2^(L+1)) (ht : t+8*L ≤ k)
    (hc : BinaryCap r (2^(m+(k+t)))) :
    2^(k-t-8*L) < r^(m+1) := by
  have h₀ : 0 < 2 := by decide
  have hr : 2 ≤ r := by
    have hh := hc 2 (by decide) (Nat.pow_le_pow_right h₀ (show 1 ≤ m+(k+t) by omega))
    rw [show Q 2 2=2 by decide] at hh
    exact hh
  by_contra! he
  have hr' := Nat.log_mono_right (b:=2) ((Nat.le_pow (by omega : 0 < m+1)).trans he)
  rw [Nat.log_pow (by decide)] at hr'
  have hp := h.room
  have hd : 4*2^k ≤ 2^(8*L)*(4*2^(k-8*L)) := by
    rw [Nat.mul_left_comm (2^(8*L)),←Nat.pow_add,show 8*L+(k-8*L)=k by omega]
  have hu : 4*2^(k-8*L) ≤ 2^k := by
    rw [show 4=2^2 by decide,←Nat.pow_add]
    exact Nat.pow_le_pow_right h₀ (by omega)
  have hv : 2^t*r^(m+1) ≤ 2^(k-8*L) := by
    refine (Nat.mul_le_mul_left _ he).trans_eq ?_
    rw [←Nat.pow_add,show t+(k-t-8*L)=k-8*L by omega]
  have hh := h.force ha (by positivity) hd hu hc hr
  have h₁ : 1024 ≤ 2^L := Nat.pow_le_pow_right h₀ hl
  rw [Nat.pow_succ'] at hk
  have h₂ := step_raw_price h₁ (Nat.pow_pos h₀)
    (by omega : k ≤ 2*2^L) (by omega : k+t+2 ≤ 6*2^L)
    (by omega : Nat.log 2 r+1 ≤ 2*2^L) hv
  rw [←Nat.pow_mul,←Nat.pow_add,show k-8*L+L*8=k by omega] at h₂
  have h₃ : 4*2^(k-2)=2^k := by
    rw [show 4=2^2 by decide,←Nat.pow_add,show 2+(k-2)=k by omega]
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_raw_price
#print axioms A211384Rounding.LastFall.StepPlan.breaks
