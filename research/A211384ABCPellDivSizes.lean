import A211384ABCPellDivForm

/-!
# Coefficient and resultant bounds
-/

namespace A211384ABC.DivGap
open CubicSplit
set_option maxHeartbeats 1800000

variable {K : ℕ} {D s R j u v g : ℤ}

theorem small_coeff (hk : 100≤K) (hd : D.natAbs≤K) (hs : s.natAbs≤K)
    (hr : R.natAbs≤K) (hj : j.natAbs≤K) :
    (2*D*s).natAbs≤K^3 ∧ (-2*D*(s+R)).natAbs≤K^3 ∧ (-j).natAbs≤K^3 ∧
    (2*D*R).natAbs≤K^3 ∧ (D*R+2*j).natAbs≤K^3 := by
  have hk₀ : 2≤K := by omega
  have hk₁ : K≤K^2 := Nat.le_self_pow (by decide) _
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Int.natAbs_mul,Int.natAbs_mul]
    change 2*D.natAbs*s.natAbs≤K^3
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul hk₀ hd) hs
  · simp only [Int.natAbs_mul,Int.natAbs_neg]
    apply (Nat.mul_le_mul_left _ (Int.natAbs_add_le ..)).trans
    change 2*D.natAbs*(s.natAbs+R.natAbs)≤K^3
    calc
      _ ≤ 2*K*(K+K) := by gcongr
      _ = 4*K^2 := by ring
      _ ≤ _ := by rw [pow_succ' K 2];gcongr;omega
  · rw [Int.natAbs_neg]
    exact hj.trans (Nat.le_self_pow (by decide) _)
  · rw [Int.natAbs_mul,Int.natAbs_mul]
    change 2*D.natAbs*R.natAbs≤K^3
    rw [pow_succ,pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul hk₀ hd) hr
  apply (Int.natAbs_add_le ..).trans
  simp only [Int.natAbs_mul]
  change D.natAbs*R.natAbs+2*j.natAbs≤K^3
  calc
    _ ≤ K*K+2*K^2 := by gcongr;omega
    _ = 3*K^2 := by ring
    _ ≤ _ := by rw [pow_succ' K 2];gcongr;omega

theorem small_res (hk : 100≤K) (hd : D.natAbs≤K) (hs : s.natAbs≤K)
    (hr : R.natAbs≤K) (hj : j.natAbs≤K) :
    (res D s R j).natAbs≤K^10 := by
  obtain ⟨ha,hb,hc,hm,hn⟩ := small_coeff hk hd hs hr hj
  rw [show res D s R j=(2*D*s)*(D*R+2*j)^2-(-2*D*(s+R))*(D*R+2*j)*(2*D*R)+
      (-j)*(2*D*R)^2 by unfold res;ring]
  apply (Int.natAbs_add_le ..).trans
  apply (Nat.add_le_add_right (Int.natAbs_sub_le ..) _).trans
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul (_*(D*R+2*j)),Int.natAbs_mul (-2*D*(s+R)),
    Int.natAbs_mul (-j),Int.natAbs_pow]
  calc
    _ ≤ K^3*(K^3)^2 + K^3*K^3*K^3 + K^3*(K^3)^2 := by gcongr
    _ = 3*K^9 := by ring
    _ ≤ _ := by rw [pow_succ' K 9];gcongr;omega

theorem first_coeff (hk : 100≤K) (hd : D.natAbs≤K) (hs : s.natAbs≤K)
    (hr : R.natAbs≤K) (hj : j.natAbs≤K) :
    (A D s).natAbs≤K^8 ∧ (B D s R j).natAbs≤K^8 ∧ j.natAbs≤K^8 ∧
      (2*B D s R j).natAbs≤K^8 ∧ (3*j).natAbs≤K^8 ∧
      (R-s).natAbs≤K^8 ∧ (-s).natAbs≤K^8 := by
  have hk₁ : K≤K^2 := Nat.le_self_pow (by decide) _
  have hk₂ : K^3≤K^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb : (B D s R j).natAbs≤4*K^2 := by
    apply (Int.natAbs_sub_le ..).trans
    apply (Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans
    simp only [Int.natAbs_mul]
    change D.natAbs*R.natAbs+2*D.natAbs*s.natAbs+j.natAbs≤4*K^2
    calc
      _ ≤ K*K+2*K*K+K^2 := by gcongr;omega
      _ = _ := by ring
  have h₀ := (small_coeff hk hd hs hr hj).1
  have h₁ : 8*K^2≤K^3 := by rw [pow_succ' K 2];gcongr;omega
  unfold A
  simp only [neg_mul,Int.natAbs_neg]
  refine ⟨h₀.trans hk₂,by omega,by omega,?_,?_,?_,by omega⟩
  · rw [Int.natAbs_mul]
    change 2*(B D s R j).natAbs≤K^8
    omega
  · rw [Int.natAbs_mul]
    change 3*j.natAbs≤K^8
    omega
  exact (Int.natAbs_sub_le ..).trans (by omega)

theorem second_coeff (hk : 100≤K) (hd : D.natAbs≤K) (hs : s.natAbs≤K)
    (hr : R.natAbs≤K) (hj : j.natAbs≤K) :
    (D*C₃ D s R j).natAbs≤K^8 ∧ (D*C₂ D s R j).natAbs≤K^8 ∧
    (D*C₁ D s R j).natAbs≤K^8 ∧ (D*C₀ R j).natAbs≤K^8 := by
  have hk₁ : K^4≤K^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hk₂ : 26*K^5≤K^7 := calc
    _ ≤ K*K^5 := by gcongr;omega
    _ = K^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨?_,?_,?_,?_⟩ <;> rw [Int.natAbs_mul,pow_succ' K 7] <;> apply Nat.mul_le_mul hd
  · unfold C₃
    apply (Int.natAbs_add_le ..).trans
    apply (Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow]
    norm_num
    calc
      _ ≤ 4*K*K^2*K+6*K^2*K*K^2+8*K^2*K^2*K := by gcongr
      _ = 4*K^4+14*K^5 := by ring
      _ ≤ _ := by omega
  · unfold C₂
    apply (Int.natAbs_sub_le ..).trans
    apply (Nat.add_le_add_right (Int.natAbs_sub_le ..) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le ..) _) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Int.natAbs_sub_le ..) _) _) _).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow]
    norm_num
    calc
      _ ≤ 6*K*K*K*K+4*K*K^2*K+6*K^2*K*K^2+6*K^2*K^2*K+4*K^2*K^3 := by gcongr
      _ = 10*K^4+16*K^5 := by ring
      _ ≤ _ := by omega
  · unfold C₁
    apply (Int.natAbs_add_le ..).trans
    apply (Nat.add_le_add_right (Int.natAbs_add_le ..) _).trans
    apply (Nat.add_le_add_right (Nat.add_le_add_right (Int.natAbs_sub_le ..) _) _).trans
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg]
    norm_num
    calc
      _ ≤ K*K*K*K+4*K*K^2*K+K^2*K^2*K+2*K*K^2 := by gcongr
      _ = 5*K^4+K^5+2*K^3 := by ring
      _ ≤ _ := by have : K^3≤K^4 := Nat.pow_le_pow_right (by omega) (by decide);omega
  · simp only [C₀,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_pow]
    calc
      _ ≤ K*K^2 := by gcongr
      _ = K^3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end A211384ABC.DivGap

#print axioms A211384ABC.DivGap.second_coeff
