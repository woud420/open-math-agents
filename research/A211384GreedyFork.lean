import A211384GreedyShared

/-!
# Descent at the two overlapping divisor pairs
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem fork_descent {d q k : ℕ} (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) :
    let K := mult k d
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    let V := mult (k-1) q
    let D := a q-a (q-1)
    L≤K → V≤U → U*D+1<2*L → Earlier (k*d) := by
  intro K L U V D hK hU hs
  obtain ⟨_,_,_,_,h₀,h₁,_⟩ := shared_terms hk (by omega) he hu
  have h₂ := Nat.mul_le_mul_right (a d) hK
  have h₃ := Nat.mul_le_mul_right (a q) hU
  have h₄ : L*(a d-a (d-1))≤U*D+1 := by
    change L*a d+_ = K*a d+L*(a d-a (d-1)) at h₀
    change U*a q+_ = V*a q+U*D+1 at h₁
    omega
  have h₅ := increasing (show d-1<d by omega)
  have h₆ : a d=a (d-1)+1 := by
    by_contra! h
    have h₇ := Nat.mul_le_mul_left L (show 2≤a d-a (d-1) by omega)
    rw [mul_comm _ 2] at h₇
    omega
  exact ⟨d,by nlinarith,by omega,hc,by omega,by omega,h₆⟩

theorem prime_fork {d q k : ℕ} (hk : 2≤k) (hd : 26≤d) (hc : ¬d.Prime)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) (hp : q.Prime)
    (hmin : ¬Earlier (k*d)) :
    let K := mult k d
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    let V := mult (k-1) q
    let G := a d-a (d-1)
    (K<L ∧ a d+k≤L*G) ∨
      (U<V ∧ a q+U+1≤window k d) := by
  intro K L U V G
  obtain ⟨h₀,_,h₁,h₂,_,_,h₃,h₄⟩ := shared_terms hk (by omega) he hu
  have h₅ := (factor_indices hk (by omega) he).1
  have h₆ : a q-a (q-1)=1 := by rw [OMA.A211384.prime_increment _ (by omega) hp];omega
  by_cases h : K<L
  · have h₇ : L*G=(a (k*d)-a (left k d))+(L-K)*a d := h₃ h.le
    have h₈ := Nat.le_mul_of_pos_left (a d) (show 0<L-K by omega)
    exact .inl ⟨h,by omega⟩
  have h₇ : U<V := by
    by_contra! h'
    apply hmin
    apply fork_descent hk hd hc he hu (by omega) h'
    rw [h₆,mul_one]
    omega
  have h₈ := h₄ h₇
  rw [h₆,mul_one] at h₈
  exact .inr ⟨h₇,h₈.trans h₂⟩

#print axioms fork_descent
#print axioms prime_fork
end A211384Greedy
