import A211384EdgeExchange
import A211384GlobalAmplify

/-!
# Uniform bounds after removing any one proper divisor

One of the two lcms P of a(2s), s a proper divisor of m, or M(2m−1)
must be large even after cancelling any single contributing term.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Drop
open A211384Global
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000

theorem residual_power {s p b N : ℕ} (hs : 0< s) (hp : 2≤p)
    (hN : (p/2)*s≤N) (h : a N≤b*a s)
    (ho : ¬2∣p) :
    p^186<4^186*b^133 ∧ (121≤p → 3*p<b*2) := by
  have h₀ := hN
  have h₁ : ∀ C : ℕ, Scale (p/2) C → C≤b := by
    intro C hc
    exact Nat.le_of_mul_le_mul_right ((hc s hs).trans
      ((increasing.monotone h₀).trans h)) (pos _ hs)
  obtain ⟨C,hc,h₂⟩ := scaled_power (show 0<p/2 by omega)
  have h₃ : p^186<(2*(p/2+1))^186 :=
    Nat.pow_lt_pow_left (by omega) (by decide)
  rw [mul_pow] at h₃
  have h₄ := h₃.trans_le (Nat.mul_le_mul_left _ h₂)
  rw [←mul_assoc,←mul_pow] at h₄
  refine ⟨h₄.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h₁ C hc) 133)),?_⟩
  intro hp'
  have := h₁ _ (scaled_linear (show 60≤p/2 by omega))
  omega

def overhead (p b : ℕ) : Prop := p^186<4^186*b^133 ∧ (121≤p → 3*p<b*2)

theorem pressure_lower {m : ℕ} (hm : 13≤ m)
    (ha : a (2*m)=2*a (2*m-1)+1) (h : a (m-1)+1<pool m) :
    ∀ p s : ℕ, 2≤p → m=p*s →
      ∃ b, pool m=a (2*s)*b ∧ mult 2 (2*s)<b ∧ overhead p b := by
  intro p s hp he
  have hs : 0< s := Nat.pos_of_mul_pos_left (show 0<p*s by omega)
  have hd : s∈m.properDivisors := Nat.mem_properDivisors.mpr
    ⟨by rw [he];exact dvd_mul_left ..,by rw [he];simpa using Nat.mul_lt_mul_of_pos_right (show 1<p by omega) hs⟩
  have h₀ := increasing.monotone (small_proper hm ha hd)
  have h₁ : a (2*s)∣pool m := Finset.dvd_lcm (f:=fun i => a (2*i)) hd
  obtain ⟨b,hb⟩ := h₁
  have h₂ : ¬2∣p := fun h => (half_facts hm ha).1 (h.trans (by rw [he];exact dvd_mul_right ..))
  have h₃ : mult 2 (2*s)<b := by
    apply Nat.lt_of_mul_lt_mul_right (show mult 2 (2*s)*a (2*s)<b*a (2*s) from ?_)
    rw [←mult_eq,show 2*(2*s)=4*s by omega,mul_comm b,←hb]
    omega
  refine ⟨b,hb,h₃,?_⟩
  have h₄ : (p/2)*(2*s)≤ m-1 := by
    rw [←mul_assoc,mul_comm _ 2]
    exact Nat.le_sub_one_of_lt (by rw [he];exact Nat.mul_lt_mul_of_pos_right (by omega) hs)
  exact residual_power (by omega) hp h₄ (by rw [mul_comm,←hb];omega) h₂

theorem pressure_upper {m : ℕ} (hm : 13≤ m) (h : a m≤2*M (2*m-1)) :
    ∀ p s : ℕ, 2≤p → 2*m-1=p*s →
      ∃ b, M (2*m-1)=a s*b ∧ overhead p (2*b) := by
  intro p s hp he
  have hs : 0< s := Nat.pos_of_mul_pos_left (show 0<p*s by omega)
  have hd : s∈(2*m-1).properDivisors := Nat.mem_properDivisors.mpr
    ⟨by rw [he];exact dvd_mul_left ..,by rw [he];simpa using Nat.mul_lt_mul_of_pos_right (show 1<p by omega) hs⟩
  have h₀ : a s∣M (2*m-1) := Finset.dvd_lcm (f:=a) hd
  obtain ⟨b,hb⟩ := h₀
  have h₁ : ¬2∣p := fun h => (show ¬2∣2*m-1 by omega)
    (h.trans (by rw [he];exact dvd_mul_right ..))
  refine ⟨b,hb,?_⟩
  have h₂ := Nat.mul_le_mul_right s (show 2*(p/2)≤p by omega)
  rw [mul_assoc 2] at h₂
  apply residual_power hs hp (show (p/2)*s≤ m by omega) _ h₁
  rw [mul_assoc,mul_comm b,←hb]
  exact h

theorem global_edge {m : ℕ} (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hM : a (2*m)=M (2*m)) :
    (∀ p s : ℕ, 2≤p → m=p*s →
      ∃ b, pool m=a (2*s)*b ∧ mult 2 (2*s)<b ∧ overhead p b) ∨
    (∀ p s : ℕ, 2≤p → 2*m-1=p*s →
      ∃ b, M (2*m-1)=a s*b ∧ overhead p (2*b)) := by
  rcases half_margin hm ha with h|h
  · exact .inr (pressure_upper hm (by omega))
  left
  apply pressure_lower hm ha
  rw [pool_eq (by omega),mul_comm]
  have h₄ : 0<carry 2 m := Nat.pos_of_dvd_of_pos
    ((dvd_mul_left (carry 2 m) (M m)).trans (at_dilation (by decide)))
    (modulus_pos (by omega))
  exact h.2.trans_le (Nat.mul_le_mul_right _ (Nat.le_of_dvd h₄ (odd_step (by omega) hM)))

#print axioms global_edge
end A211384Edge
