import A211384Track21ThreeRepeat

/-!
# A modular obstruction at the square preceding a first decrease at a prime cube
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


theorem First.cube_floor (h : First p p p) :
    142642<p ∧ 2^122≤ mult 2 p ∧
    mult 2 p*a p≤3*mult p (p-1) := by
  have hp := h.hp.pos
  have hn := h.far le_rfl
  have h₀ : 5≤p := by
    by_contra! hh
    have := Nat.mul_le_mul (show p≤4 by omega) (show p≤4 by omega)
    omega
  have h₁ := h.five_floor h₀ le_rfl
  have h₂ := Nat.le_mul_of_pos_right (p*p) hp
  have h₃ := high_binary h.prior (by omega : 120000≤p)
    (Nat.mul_lt_mul_of_pos_right (by omega : 2<p*p) hp)
  have ho := h.hp.eq_two_or_odd
  have h₄ := even_row h.prior hp (by omega) (by omega : 0<p-1) (by omega)
    ((Nat.mul_lt_mul_of_pos_left (by omega : p-1<p) hp).trans_le h₂)
  rw [mult_eq p (p-1),←mul_assoc,←mul_assoc] at h₄
  exact ⟨h₁,h₃,Nat.le_of_mul_le_mul_right h₄ (pos _ (by omega))⟩

theorem First.cube_order (h : First p p p) :
    mult p (p-1)≤ mult p (p*p-1) ∧ mult p (p*p-1)≤ mult p (p*p) ∧
      mult p (p*p)< mult p p := by
  have hp := h.cube_floor.1
  have hn := h.far le_rfl
  have ho := h.hp.eq_two_or_odd
  have hs : (p+1)*(p-1)=p*p-1 := by
    rw [mul_comm,Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have h₀ := mono_product h.prior h.hp.pos (by omega : 1<p-1)
    (by omega : 0<p+1) (.inl (by omega))
    (by rw [mul_assoc,mul_assoc,hs];exact Nat.mul_lt_mul_of_pos_left (by omega) h.hp.pos)
  rw [hs] at h₀
  exact ⟨h₀,h.cube_predecessor (by omega) (dvd_refl _),h.hd⟩

theorem First.cube_gap_divisor (h : First p p p) :
    mult p (p-1) ∣ (mult p (p*p-1)-mult p (p-1))*
      ((mult p p- mult p (p-1))*a p - (a (p*p)-a (p*p-1))) := by
  have hp := h.cube_floor.1
  have hn := h.far le_rfl
  have hs : (p+1)*(p-1)=p*p-1 := by
    rw [mul_comm,Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have hd : p-1∣p*p-1 := ⟨p+1,by rw [mul_comm (p-1)];exact hs.symm⟩
  have h₁ := term_dvd (Nat.mul_dvd_mul_left p hd)
  rw [mult_eq p (p-1),mult_eq p (p*p-1)] at h₁
  have h₂ := (dvd_mul_right (mult p (p-1)) _).trans h₁
  have h₃ := Nat.dvd_sub h₂ (dvd_mul_right (mult p (p-1)) (a (p*p-1)))
  rw [←Nat.sub_mul] at h₃
  have h₄ := (h.cube_order.1.trans h.cube_order.2.1).trans h.hd.le
  have h₅ := increasing (by omega : p*p-1<p*p)
  have h₆ : (mult p p- mult p (p-1))*a p - (a (p*p)-a (p*p-1)) =
      a (p*p-1)-mult p (p-1)*a p := by
    rw [Nat.sub_mul,←mult_eq]
    omega
  rw [h₆,Nat.mul_sub]
  exact Nat.dvd_sub h₃ (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

end A211384Track20
#print axioms A211384Track20.First.cube_floor
#print axioms A211384Track20.First.cube_order
#print axioms A211384Track20.First.cube_gap_divisor
