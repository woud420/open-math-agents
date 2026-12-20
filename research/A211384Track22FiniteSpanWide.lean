import A211384Track22FiniteSpanEdge

/-!
# A wide second prime leaves room for three quotient intervals
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem span_wide_fit (hp : 5≤p) (hr : 4*(p-1)<r) (hs : r<s) :
    ∃ j m, (0<j ∧ p≤3*j ∧ 2*j≤p ∧ 0<m ∧ p*p*r≤m*j*s ∧ 3*(m*j)<p*r) := by
  let j := p/2
  have hj : 0<j ∧ p≤3*j ∧ 2*j≤p := by unfold j;omega
  obtain ⟨m,hm,ha,hb⟩ := ceil_mul (Nat.mul_pos hj.1 (by omega : 0<s))
    (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<p)) (by omega : 0<r))
  rw [←Nat.mul_assoc] at ha hb
  refine ⟨j,m,hj.1,hj.2.1,hj.2.2,hm,ha,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a:=s)
  have hc := Nat.mul_le_mul_left (p*r) (by omega : 18*p≤5*s)
  rw [Nat.mul_left_comm _ 18,Nat.mul_left_comm _ 5,Nat.mul_right_comm p r p] at hc
  have hd := Nat.mul_le_mul_right s (Nat.mul_le_mul (by omega : 2*j≤p)
    (by omega : 17≤r))
  rw [Nat.mul_assoc 2,Nat.mul_comm j 17,Nat.mul_assoc 2,Nat.mul_assoc 17] at hd
  rw [Nat.mul_assoc 3]
  omega

end A211384Rounding
#print axioms A211384Rounding.span_wide_fit
