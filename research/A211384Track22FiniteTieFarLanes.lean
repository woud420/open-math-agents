import A211384Track22FiniteTieFourResult

/-!
# Three shifted intervals starting at a fixed fraction of the index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_lane_full (hr : 120≤r) (hi : r<s) (hj : s<t) :
    ∃ j k m, 0<j ∧ ¬2∣j ∧ t≤120*j ∧ 2*(j*s)≤k*t ∧ SmallLane r s t k m := by
  let j := (t-1)/120*2+1
  let k := (s-1)/20*2+1
  let m := (r-1)/6*2+1
  have h₁ : 0<j ∧ ¬2∣j ∧ t≤120*j ∧ 40*j≤t := by unfold j;omega
  have h₂ : 0<k ∧ ¬2∣k ∧ s≤18*k ∧ 8*k≤s := by unfold k; omega
  have h₃ : 0<m ∧ ¬2∣m ∧ r≤4*m ∧ 6*m≤5*r := by unfold m; omega
  have h₄ := Nat.mul_le_mul_right s h₁.2.2.2
  have h₅ := Nat.mul_le_mul_right t h₂.2.2.1
  rw [Nat.mul_assoc,Nat.mul_comm t s] at h₄
  rw [Nat.mul_assoc] at h₅
  have h₆ := Nat.mul_le_mul_right r h₂.2.2.2
  have h₇ := Nat.mul_le_mul_right s h₃.2.2.1
  rw [Nat.mul_assoc,Nat.mul_comm s r] at h₆
  rw [Nat.mul_assoc] at h₇
  have h₈ := Nat.le_mul_of_pos_left s h₁.1
  refine ⟨j,k,m,h₁.1,h₁.2.1,h₁.2.2.1,by omega,?_⟩
  unfold SmallLane
  rw [Nat.mul_assoc 2]
  omega

theorem tie_lane_first (hr : 3≤r) (hh : r≤120) (hs : 2*r≤s) :
    ∃ j, 0<j ∧ ¬2∣j ∧ s≤1440*j ∧ 2*(j*r)≤s := by
  obtain ⟨j,hj,ho,h₁,h₂⟩ := interp_odd_near (by omega : 0<r) (by omega : 0<(s+5)/6)
  have h₃ := Nat.mul_le_mul_left j hh
  rw [Nat.mul_comm j 120] at h₃
  by_cases hu : 8*r≤s
  · have h₄ : s≤1440*j := by omega
    exact ⟨j,hj,ho,h₄,by omega⟩
  exact ⟨1,by decide,by decide,by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.tie_lane_full
#print axioms A211384Rounding.tie_lane_first
