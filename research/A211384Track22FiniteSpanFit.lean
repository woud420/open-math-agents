import A211384Track22FiniteSpanThird

/-!
# Selecting the two shifts at an odd prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

def SpanFit (p r s j k m : Nat) :=
  0<j ∧ p≤3*j ∧ 2*j≤p ∧ 0<k ∧ 0<m ∧ p*k*r≤m*j*s ∧ 18*(m*j)≤5*(p*r)

theorem span_fit (hp : 3≤p) (hi : p<r) (hh : r<s)
    (hk : 0<k) (he : 18*(p*k*r+(p/2)*s)≤5*(p*r*s)) :
    ∃ m, SpanFit p r s (p/2) k m := by
  have hj : 0<p/2 := by omega
  obtain ⟨m,hm,ha,hb⟩ := ceil_mul (Nat.mul_pos hj (by omega : 0<s))
    (Nat.mul_pos (Nat.mul_pos (by omega : 0<p) hk) (by omega : 0<r))
  rw [←Nat.mul_assoc] at ha hb
  refine ⟨m,hj,by omega,by omega,hk,hm,ha,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0<s)
  rw [Nat.mul_assoc,Nat.mul_assoc 5]
  omega

theorem span_fit_six (hp : 5≤p) (hi : p<r) (hh : r<s)
    (hr : 11≤r) (hs : 13≤s) (ht : 6*p≤t) :
    ∃ j k m, SpanFit p r s j k m ∧ p*s≤k*t := by
  let k := (s+5)/6
  have hk : 0<k ∧ s≤6*k ∧ 6*k≤s+5 := by unfold k;omega
  have ha := Nat.mul_le_mul_left (p*r) hk.2.2
  rw [Nat.mul_left_comm,Nat.mul_add] at ha
  have hb := Nat.mul_le_mul_left (p*r) hs
  rw [Nat.mul_comm _ 13] at hb
  have hc := Nat.mul_le_mul_right s (Nat.mul_le_mul_left p hr)
  rw [Nat.mul_comm p 11,Nat.mul_assoc 11] at hc
  have hd := Nat.mul_le_mul_right s (by omega : 2*(p/2)≤p)
  rw [Nat.mul_assoc 2] at hd
  have h₁ : 18*(p*k*r+(p/2)*s)≤5*(p*r*s) := by
    rw [Nat.mul_right_comm p k]
    omega
  obtain ⟨m,hm⟩ := span_fit (by omega) hi hh hk.1 h₁
  refine ⟨p/2,k,m,hm,?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left p hk.2.1)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : p*(6*k)=k*(6*p))) (Nat.mul_le_mul_left _ ht)

end A211384Rounding
#print axioms A211384Rounding.span_fit
#print axioms A211384Rounding.span_fit_six
