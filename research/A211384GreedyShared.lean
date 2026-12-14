import A211384GreedyRemainder

/-!
# Two products with a common earlier multiple
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem factor_indices {d q k : ℕ} (hk : 2≤k) (hd : 2≤d)
    (he : k*d-1=(k-1)*q) :
    d<q ∧ left k d=left (k-1) q ∧ k*d=left k d+k := by
  have h₀ : k*d=left k d+k := by
    rw [left,←Nat.mul_succ,show (d-1).succ=d by omega]
  have h₁ : d<q := by
    by_contra! h
    have h₂ := Nat.mul_le_mul_left (k-1) h
    rw [←he,Nat.sub_mul,one_mul] at h₂
    omega
  exact ⟨h₁,by change left k d=(k-1)*(q-1);rw [Nat.mul_sub,mul_one,←he];omega,h₀⟩

theorem shared_terms {d q k : ℕ} (hk : 2≤k) (hd : 3≤d)
    (he : k*d-1=(k-1)*q) (hu : Bad (k*d)) :
    let K := mult k d
    let L := mult k (d-1)
    let U := mult (k-1) (q-1)
    let V := mult (k-1) q
    let T := a (k*d)-a (left k d)
    let G := a d-a (d-1)
    let D := a q-a (q-1)
    U<L ∧ V<K ∧ k≤T ∧ T≤window k d ∧
      L*a d+T=K*a d+L*G ∧ U*a q+T=V*a q+U*D+1 ∧
      (K≤L → L*G=T+(L-K)*a d) ∧
      (U<V → a q+U*D+1≤T) := by
  intro K L U V T G D
  obtain ⟨h₀,h₁,h₂⟩ := factor_indices hk (by omega) he
  have h₃ := increasing (show d-1<q-1 by omega)
  have h₄ := increasing (show d-1<d by omega)
  have h₅ := increasing (show q-1<q by omega)
  have h₆ : 0<U := (show 0<k-1 by omega).trans_le (mult_lower (by omega) _)
  have h₇ : 0<V := (show 0<k-1 by omega).trans_le (mult_lower (by omega) _)
  have h₈ : a (left k d)=U*a (q-1) := by rw [h₁];exact mult_eq ..
  have h₉ : a (left k d)=L*a (d-1) := mult_eq ..
  have h₁₀ : a (k*d)=V*a q+1 := by rw [hu.2.2.2.2,he,mult_eq]
  have h₁₁ : a (k*d)=K*a d := mult_eq ..
  have h₁₂ : a (left k d)+T=a (k*d) :=
    Nat.add_sub_of_le (increasing (show left k d < k*d by omega)).le
  have h₁₃ : U<L := by
    refine Nat.lt_of_mul_lt_mul_right (show U*a (d-1)<L*a (d-1) from ?_)
    rw [←h₉,h₈]
    exact Nat.mul_lt_mul_of_pos_left h₃ h₆
  have h₁₄ : V<K := by
    have := Nat.mul_lt_mul_of_pos_left (increasing h₀) h₇
    exact Nat.lt_of_mul_lt_mul_right (show V*a d<K*a d by omega)
  have h₁₅ : a (left k d)+L*G=L*a d := by
    rw [h₉,←mul_add,show a (d-1)+G=a d from Nat.add_sub_of_le h₄.le]
  have h₁₆ : a (left k d)+U*D=U*a q := by
    rw [h₈,←mul_add,show a (q-1)+D=a q from Nat.add_sub_of_le h₅.le]
  obtain ⟨h₁₇,h₁₈,_⟩ := window_test hd hk hu
  refine ⟨h₁₃,h₁₄,h₁₇,h₁₈,by omega,by omega,?_,?_⟩
  · intro h
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (a d) h
    omega
  intro h
  have h₁₉ := Nat.mul_le_mul_right (a q) (show U+1≤V by omega)
  rw [add_mul,one_mul] at h₁₉
  omega

#print axioms shared_terms
end A211384Greedy
