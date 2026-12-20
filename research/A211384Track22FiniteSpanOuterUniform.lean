import A211384Track22FiniteSpanOuter

/-!
# Four shifts including the least odd prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_outer_universal (hp : 3≤p) (ht : 14*p≤t) (hu : 14*(p*p)≤u) :
    ∃ k, 0<k ∧ p*t≤k*u ∧ 7*(p*k)≤t := by
  have hp' := Nat.mul_pos (by omega : 0<p) (by omega : 0<p)
  obtain ⟨k,hk,h₁,h₂⟩ := ceil_mul (by omega : 0<u)
    (Nat.mul_pos (by omega : 0<p) (by omega : 0<t))
  refine ⟨k,hk,h₁,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<u)
  have ha := Nat.mul_lt_mul_of_pos_left h₂ (by omega : 0<p)
  have hb := Nat.mul_le_mul_right t hu
  have hc := Nat.mul_le_mul_right u ht
  rw [Nat.mul_add,←Nat.mul_assoc p p,←Nat.mul_assoc p k] at ha
  rw [Nat.mul_assoc 14,Nat.mul_comm u t] at hb
  rw [Nat.mul_assoc 14] at hc
  rw [Nat.mul_assoc 7]
  omega

theorem span_outer_universal_fit (hp : 3≤p) (hr : 5≤r) (hs : 7≤s) (ho : ¬2∣s)
    (hk : 7*(p*k)≤t) :
    ∃ l j m, 0<l ∧ p*k*s≤l*t ∧ 0<j ∧ p≤3*j ∧ 2*j≤p ∧
      0<m ∧ p*l*r≤m*j*s ∧ 3*(m*j)<p*r := by
  obtain ⟨l,hl,h₁,h₂⟩ := ceil_mul (by decide : 0<7) (by omega : 0<s)
  rw [Nat.mul_comm l] at h₁ h₂
  have h₃ := Nat.mul_le_mul_left (p*k) h₁
  rw [Nat.mul_left_comm _ 7,←Nat.mul_assoc] at h₃
  let j := p/2
  have hj : 0<j ∧ p≤3*j ∧ 2*j≤p := by unfold j;omega
  obtain ⟨m,hm,ha,hb⟩ := ceil_mul (Nat.mul_pos hj.1 (by omega : 0<s))
    (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) hl) (by omega : 0<r))
  rw [←Nat.mul_assoc] at ha hb
  refine ⟨l,j,m,hl,Nat.le_trans h₃ (by rw [Nat.mul_comm l t];exact Nat.mul_le_mul_right l hk),
    hj.1,hj.2.1,hj.2.2,hm,ha,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=s)
  have hc := Nat.mul_le_mul_left (p*r) (by by_cases hi : l≤2 <;> by_cases ht : s≤8 <;> omega : 13*l≤3*s)
  rw [Nat.mul_left_comm _ 13,Nat.mul_left_comm _ 3,Nat.mul_right_comm p r l] at hc
  have hd := Nat.mul_le_mul_right s (Nat.mul_le_mul (by omega : 2*j≤p)
    (by omega : 5≤r))
  rw [Nat.mul_assoc 2,Nat.mul_comm j 5,Nat.mul_assoc 2,Nat.mul_assoc 5] at hd
  rw [Nat.mul_assoc 3]
  omega

end A211384Rounding
#print axioms A211384Rounding.span_outer_universal
#print axioms A211384Rounding.span_outer_universal_fit
