import A211384Track21ThreeCost
import A211384Track21Grid

/-!
# A bound at every divisor of pz-1 when the two multipliers coincide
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


theorem First.repeat_cost (h : First p p z) (hz : 3≤z)
    (hw : mult p z≤ mult p (p*z-1)) :
    mult p z- mult p (p*z)<pitch p z := by
  have hp := h.hp.pos
  have hn := Nat.le_mul_of_pos_left z hp
  have h₀ := Nat.mul_le_mul_right (a (p*z-1)) hw
  rw [←mult_eq] at h₀
  have h₁ := h₀.trans_lt (increasing (Nat.mul_lt_mul_of_pos_left
    (show p*z-1<p*z by omega) hp))
  rw [mult_eq p (p*z)] at h₁
  have h₂ := Nat.mul_le_mul_left (mult p z) (greedy _ (by omega : 3≤p*z))
  rw [Nat.mul_sub] at h₂
  have h₃ := Nat.mul_lt_mul_of_pos_right h.hd (pos _ (Nat.mul_pos hp (by omega : 0<z)))
  have h₄ : (mult p z- mult p (p*z))*a (p*z)< mult p z*M (p*z) := by
    rw [Nat.sub_mul]
    omega
  rw [mult_eq p z,←pitch_eq h.hp.one_lt hz,mul_left_comm (mult p z)] at h₄
  exact Nat.lt_of_mul_lt_mul_right h₄

theorem First.repeat_predecessor (h : First p p z) (hz : 3≤z)
    (ht : 1<t) (he : t∣p*z-1) :
    mult p t< mult p z ∨
      (mult p z- mult p (p*z)<pitch p z ∧ ¬pitch p z∣mult p (p*z)) := by
  have hp := h.hp.pos
  have hn := Nat.le_mul_of_pos_left z hp
  obtain ⟨m,hm⟩ := he
  have hm' := Nat.pos_of_mul_pos_left (by omega : 0<t*m)
  have ho : ¬2∣p := by have := h.hp.eq_two_or_odd;have := h.ho;omega
  have hw := mono_product h.prior hp ht hm' (.inl ho)
    (by rw [mul_assoc,mul_assoc,mul_comm m,←hm];exact Nat.mul_lt_mul_of_pos_left (by omega) hp)
  rw [mul_comm m,←hm] at hw
  rcases lt_or_ge (mult p t) (mult p z) with hd|hd
  · exact .inl hd
  have hh := h.repeat_cost hz (hd.trans hw)
  exact .inr ⟨hh,fun hv => hh.not_ge (Nat.le_of_dvd (Nat.sub_pos_of_lt h.hd)
    (Nat.dvd_sub (pitch_dvd h.hp.one_lt hz) hv))⟩

theorem First.cube_predecessor (h : First p p p) (ht : 1<t) (he : t∣p*p-1) :
    mult p t≤ mult p (p*p) := by
  have hp := h.hp.pos
  have hz : 3≤p := by have := h.ho;have := h.hp.two_le;omega
  have hn := Nat.le_mul_of_pos_left p hp
  obtain ⟨m,hm⟩ := he
  have hm' := Nat.pos_of_mul_pos_left (by omega : 0<t*m)
  have ho : ¬2∣p := by have := h.hp.eq_two_or_odd;omega
  have hw := mono_product h.prior hp ht hm' (.inl ho)
    (by rw [mul_assoc,mul_assoc,mul_comm m,←hm];exact Nat.mul_lt_mul_of_pos_left (by omega) hp)
  rw [mul_comm m,←hm] at hw
  have hb := A211384Prong.power_modulus h.hp 1
  rw [show p^(1+1)=p*p by ring,pow_one] at hb
  have h₀ := Nat.mul_le_mul_left (mult p p) ((greedy _ (by omega : 3≤p*p)).trans hb)
  rw [←mult_eq] at h₀
  have h₁ := (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h.hd)).trans h₀
  have h₂ := increasing (Nat.mul_lt_mul_of_pos_left (show p*p-1<p*p by omega) hp)
  rw [mult_eq p (p*p-1),mult_eq p (p*p)] at h₂
  apply hw.trans
  by_contra! hh
  have h₃ := (Nat.mul_le_mul_right (a (p*p-1)) hh).trans_lt h₂
  rw [Nat.mul_sub] at h₁
  simp only [Nat.succ_mul] at h₁ h₃
  omega

theorem First.cube_adjacent (h : First p p p) :
    mult p (p-1)≤ mult p (p*p) ∧ mult p (p+1)≤ mult p (p*p) ∧
      a (p+1)< mult p p*(a (p+1)-a p) := by
  have hp : 3≤p := by have := h.ho;have := h.hp.two_le;omega
  have hs : p*p-1=(p-1)*(p+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have h₀ := h.cube_predecessor (by omega : 1<p-1) (by rw [hs];exact dvd_mul_right ..)
  have h₁ := h.cube_predecessor (by omega : 1<p+1) (by rw [hs];exact dvd_mul_left ..)
  have h₃ := h.three_cost (by omega : 1*p<p+1) (by nlinarith) (by decide)
    (.inr (by decide)) h₁
  rw [one_mul,factorG,Nat.gcd_self] at h₃
  exact ⟨h₀,h₁,h₃⟩

end A211384Track20
#print axioms A211384Track20.First.repeat_cost
#print axioms A211384Track20.First.repeat_predecessor
#print axioms A211384Track20.First.cube_predecessor
#print axioms A211384Track20.First.cube_adjacent
