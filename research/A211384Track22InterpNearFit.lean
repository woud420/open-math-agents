import A211384Track22InterpShiftNear

/-!
# Fitting two costs when the odd factors differ by less than a factor of two
-/
namespace A211384Rounding

variable {q r s x y z n w d i j k m : Nat}

theorem interp_near_fit (hx : 5≤x) (hq : 3≤q) (hr : 5≤r) (hs : r+2≤s)
    (hi : s<2*r) :
    ∃ j w k, 0<j ∧ ¬2∣j ∧ 1<w ∧ 0<k ∧ w≤(r-1)*x ∧ s*x≤k*w ∧
      r*(q*x)≤j*w ∧ k*(j*w)≤(2*s-1)*(q*x) := by
  obtain ⟨j,hj,ho,h₀,h₁⟩ := interp_odd_near (by omega : 0<r-1)
    (Nat.mul_pos (by omega : 0<r) (by omega : 0<q))
  have h₂ : 3*j≤5*q := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm j r] at h₁
    have h₂ := Nat.le_mul_of_pos_left j (by omega : 0<r)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm j r] at h₀
    have h₃ := Nat.mul_le_mul_left r (show q≤j by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0<r);omega)
    have h₄ := Nat.mul_le_mul_right (j-q-2) (show 4≤r-1 by omega)
    rw [Nat.mul_sub (r-1),Nat.mul_sub (r-1),Nat.mul_comm _ 2,Nat.sub_mul,Nat.sub_mul,
      Nat.one_mul,Nat.one_mul] at h₄
    omega
  have h₃ := Nat.mul_le_mul_right x (by omega : 7≤s)
  have h₄ := Nat.mul_le_mul_left q hx
  rw [Nat.mul_comm q 5] at h₄
  have h₅ := Nat.mul_le_mul_right x h₀
  rw [Nat.mul_assoc r q,Nat.mul_assoc j] at h₅
  have h₆ := Nat.le_mul_of_pos_right q (by omega : 0<x)
  have h₇ := Nat.mul_le_mul_right (s*x+2) h₂
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_add q,Nat.mul_comm q 2,Nat.mul_left_comm q s] at h₇
  have h₈ := Nat.mul_le_mul_right (q*x) (by omega : 7≤s)
  have h₉ : ∃ k, 2≤k ∧ k≤3 ∧ s≤k*(r-1) ∧ k*r+1≤2*s-1 := by
    by_cases hv : s≤2*(r-1)
    · exact ⟨2,by omega,by omega,hv,by omega⟩
    exact ⟨3,by omega,by omega,by omega,by omega⟩
  obtain ⟨k,hk,hk',hl,hu⟩ := h₉
  obtain ⟨u,_,hu',hu''⟩ := ceil_mul hj (Nat.mul_pos (by omega : 0<r) (by omega : 0<q*x))
  obtain ⟨v,_,hv',hv''⟩ := ceil_mul (by omega : 0<k) (by omega : 0<s*x)
  rw [Nat.mul_comm u] at hu' hu''
  rw [Nat.mul_comm v] at hv' hv''
  have h₀' := Nat.mul_le_mul_right x hl
  rw [Nat.mul_assoc] at h₀'
  have h₁' := Nat.mul_le_mul_right (q*x) hu
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h₁'
  have h₂' : u≤(r-1)*x := by
    apply Nat.le_of_not_lt
    intro hh
    have := Nat.mul_le_mul_left j (show (r-1)*x+1≤u by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have h₃' : v≤(r-1)*x := by
    apply Nat.le_of_not_lt
    intro hh
    have := Nat.mul_le_mul_left k (show (r-1)*x+1≤v by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    omega
  have h₄' : 1<v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=k)
    rw [Nat.mul_one]
    omega
  refine ⟨j,max u v,k,hj,ho,by omega,by omega,by omega,?_,?_,?_⟩
  · exact Nat.le_trans hv' (Nat.mul_le_mul_left _ (by omega))
  · exact Nat.le_trans hu' (Nat.mul_le_mul_left _ (by omega))
  rcases Nat.le_total u v with hh|hh
  · rw [Nat.max_eq_right hh,Nat.mul_left_comm]
    have := Nat.mul_le_mul_left j (by omega : k*v≤s*x+2)
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  rw [Nat.max_eq_left hh]
  have := Nat.mul_le_mul_left k (Nat.le_of_lt hu'')
  rw [Nat.mul_add] at this
  have := Nat.mul_le_mul_right j hk'
  omega

end A211384Rounding
#print axioms A211384Rounding.interp_near_fit
