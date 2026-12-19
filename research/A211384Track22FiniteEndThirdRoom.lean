import A211384Track22FiniteLossPrice

/-!
# Placing two squares when the cofactor is smaller than both odd primes
-/
namespace A211384Rounding

variable {p q x b c : Nat}

theorem third_room (hx : 32≤x) (hp : x<p) (hq : p<q) :
    ∃ m i, ¬2∣m ∧ p≤m ∧ m<2*p ∧ 2 ≤ i ∧ p*i<2*q ∧
      2*(q*x)+2*m≤m*(i*x) ∧ m*m≤(2*p-m)*(q*x) := by
  let i := (2*q-1)/p
  have hi : p*i<2*q := by have := Nat.mul_div_le (2*q-1) p;unfold i;omega
  have hl : 2*q≤p*i+p := by
    have := Nat.div_add_mod (2*q-1) p
    have := Nat.mod_lt (2*q-1) (by omega : 0<p)
    unfold i
    omega
  have hv : 2 ≤ i := (Nat.le_div_iff_mul_le (by omega : 0<p)).mpr (by omega)
  let m := 2*p-(2*(p/8)+1)
  have hm : ¬2∣m ∧ p≤m ∧ m<2*p ∧ 5*p≤8*(m-p) ∧ p≤8*(2*p-m) := by
    unfold m
    omega
  refine ⟨m,i,hm.1,hm.2.1,hm.2.2.1,hv,hi,?_,?_⟩
  · have h₁ := Nat.mul_le_mul_left (m-p) hv
    rw [Nat.mul_comm _ 2,Nat.sub_mul] at h₁
    have h₂ := Nat.mul_le_mul_right i hm.2.1
    have h₃ := Nat.mul_le_mul_right x (show 8*q+p≤4*(m*i) by omega)
    rw [Nat.add_mul,Nat.mul_assoc 8,Nat.mul_assoc 4,Nat.mul_assoc m] at h₃
    have h₄ := Nat.mul_le_mul_left p hx
    rw [Nat.mul_comm p 32] at h₄
    omega
  have h₁ := Nat.mul_le_mul (by omega : m≤2*p) (by omega : m≤2*q)
  rw [Nat.mul_mul_mul_comm] at h₁
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_right q hm.2.2.2.2) hx
  rw [Nat.mul_assoc (8*_) q,Nat.mul_assoc 8,Nat.mul_comm _ 32] at h₂
  omega

theorem EndCost.third_room_gain (he : EndCost p q x c) (h : Prior (2*(p*(q*x))))
    (hx : 32≤x) (hp : x<p) (ho : ¬2∣p) (hq : p<q) :
    ∃ d, x≤2*d ∧ 2*d<2*(p*(q*x)) ∧ Q 2 d≤c^2 := by
  obtain ⟨m,i,hm,h₁,h₂,hi,h₃,h₄,h₅⟩ := third_room hx hp hq
  obtain ⟨d,hd,h₆,h₇⟩ := ceil_mul (by omega : 0<m)
    (Nat.mul_pos (by omega : 0<q) (by omega : 0<x))
  rw [Nat.mul_comm d] at h₆ h₇
  have h₈ : m*(m*d)<2*(p*(q*x)) := by
    have ha := Nat.mul_lt_mul_of_pos_left h₇ (by omega : 0<m)
    rw [Nat.mul_add] at ha
    rw [Nat.sub_mul,Nat.mul_assoc] at h₅
    have := Nat.mul_le_mul_right (q*x) (Nat.le_of_lt h₂)
    rw [Nat.mul_assoc] at this
    omega
  have hv : x≤2*d := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<q)
    rw [←Nat.mul_assoc]
    exact Nat.le_trans h₆ (Nat.mul_le_mul_right _ (by omega))
  have hh : 2*d ≤ i*x := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<m)
    rw [Nat.mul_left_comm]
    omega
  have ht := Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right h₃ (by omega : 0<x)) (by omega : 0<p)
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm p 2] at ht
  have ha := Nat.le_mul_of_pos_left (i*x) (by omega : 0<p)
  have hb := Nat.le_mul_of_pos_left (p*(i*x)) (by omega : 0<p)
  refine ⟨d,hv,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (positive hd)
  rw [quot]
  exact he.compare (by omega) (by omega) (by omega)
    (h.end_repeat ho (by omega) (by omega) hh ht)
    (h.end_square hm (by omega) h₆ h₈)

end A211384Rounding
#print axioms A211384Rounding.third_room
#print axioms A211384Rounding.EndCost.third_room_gain
