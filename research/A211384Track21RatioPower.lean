import A211384Track21RatioSupport

/-!
# A large jump at a repeated prime forces growth after the base
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem flat_predecessor (he : ¬Decrease N) (ht : p*q*z<N)
    (hp : p.Prime) (hq : q.Prime) (hz : 1<z) (ho : ¬2∣q)
    (hf : mult q (p*z)=mult q z) (hj : 2*a (p*q*z-1)<a (p*q*z))
    (hx : z<x) (hd : x∣p*z-1) :
    2*(a z*a (p*z-1))<a x*a (p*z) := by
  obtain ⟨m,hm⟩ := hd
  have h₀ := Nat.mul_le_mul hp.two_le hz
  have hm₀ := Nat.pos_of_mul_pos_left (show 0<x*m by omega)
  have h₁ : q*(p*z-1)<p*q*z := by
    rw [mul_comm p q,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hq.pos
  have h₂ := mono_product he hq.pos (hz.trans hx) hm₀ (.inl ho)
    (by rw [mul_assoc,mul_comm m,←hm];exact h₁.trans ht)
  rw [mul_comm m,←hm] at h₂
  have h₃ := (Nat.mul_le_mul_right (a (p*z-1)) h₂)
  rw [←mult_eq q (p*z-1)] at h₃
  have h₄ := (Nat.mul_le_mul_left 2 (h₃.trans
    (increasing.monotone (show q*(p*z-1)≤p*q*z-1 by omega)))).trans_lt hj
  have h₅ : a (p*q*z)=mult q z*a (p*z) := by
    rw [mul_comm p q,mul_assoc,mult_eq q (p*z),hf]
  rw [h₅] at h₄
  have h₆ := increasing (Nat.mul_lt_mul_of_pos_left hx hq.pos)
  rw [mult_eq q z,mult_eq q x] at h₆
  have h₇ := (Nat.mul_lt_mul_of_pos_left h₄ (pos _ (by omega : 0<z)))
  have h₈ := Nat.mul_le_mul_right (a (p*z)) h₆.le
  rw [←mul_assoc (a z) (mult q z),mul_comm (a z) (mult q z)] at h₇
  have h₉ := h₇.trans_le h₈
  rw [mul_left_comm (a z),mul_left_comm (a z),mul_left_comm 2 (mult q x),
    mul_assoc (mult q x)] at h₉
  exact Nat.lt_of_mul_lt_mul_left h₉

theorem flat_power_growth (he : ¬Decrease N) (ht : p*q*z<N)
    (hp : p.Prime) (hq : q.Prime) (hz : 1<z) (ho : ¬2∣q)
    (hf : mult q (p*z)=mult q z) (hj : 2*a (p*q*z-1)<a (p*q*z))
    (hx : z<x) (hd : x∣p*z-1) (hs : z=p^k) :
    2*((p-1)*a z)<p*a x := by
  have h₀ := flat_predecessor he ht hp hq hz ho hf hj hx hd
  have h₁ := Nat.mul_le_mul hp.two_le hz
  have h₂ : M (p*z)≤a z := by
    rw [hs,←pow_succ']
    exact A211384Prong.power_modulus hp k
  have h₃ := (greedy _ (by omega : 3≤p*z)).trans h₂
  have h₄ := Nat.mul_le_mul_right (a z) (mult_lower (by omega : 0<z) p)
  rw [←mult_eq] at h₄
  have h₅ := Nat.mul_le_mul_left p (show a (p*z)≤a (p*z-1)+a z by omega)
  rw [mul_add] at h₅
  have h₆ : (p-1)*a (p*z)≤p*a (p*z-1) := by rw [Nat.sub_mul,one_mul];omega
  have h₇ : 2*(a z*((p-1)*a (p*z)))<p*(a x*a (p*z)) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (a z) h₆))
    rw [mul_left_comm (a z) p,mul_left_comm 2 p]
    exact Nat.mul_lt_mul_of_pos_left h₀ hp.pos
  rw [mul_left_comm (a z),←mul_assoc (p-1),←mul_assoc 2,←mul_assoc p] at h₇
  exact Nat.lt_of_mul_lt_mul_right h₇

end A211384Track20
#print axioms A211384Track20.flat_predecessor
#print axioms A211384Track20.flat_power_growth
