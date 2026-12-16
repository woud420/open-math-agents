import A211384SuperTripleUniform

/-!
# The four comparisons needed at an even triple
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform
variable {s k : ℕ}

theorem balance_Q (hx : 0<x) (hy : 0<y) (h : Balanced k x y B) :
    Q k x * Q k y * a (x*y) ≤ B*a k*a (k*x*y) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (apos hx) (apos hy))
  rw [show Q k x * Q k y * a (x*y)*(a x*a y) =
    Q k x*a x*(Q k y*a y)*a (x*y) by ring,mul_Q,mul_Q]
  exact h.trans_eq (by unfold singles;ring)

theorem even_total (hq : q.Prime) (hr : r.Prime) (hq' : 3≤q)
    (h : a (4*(q*r)) ≤ G*M (2*q*r)) :
    a (4*(q*r)) ≤ G*(Q 2 q*Q 2 r*a (q*r)) := by
  have h₀ := hq.eq_two_or_odd
  have h₁ := (show 3∣a 2 by decide).trans (term_dvd (by omega : 2∣q-1))
  have h₂ := OMA.A211384.prime_increment q hq' hq
  have h₃ := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3∣a q by omega)
  rw [show 4*(q*r)=2*(2*q*r) by ring] at h ⊢
  have h₄ := (paid Nat.prime_two hq hr h).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left G (cost_le Nat.prime_two hq hr)))
  unfold singles pairs overlap at h₄
  rw [show a 2=3 by decide,h₃.gcd_eq_one,Nat.gcd_one_left,mul_one] at h₄
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (apos hq.pos) (apos hr.pos))
  have h₅ := Nat.mul_le_mul_left (a (2*(2*q*r)))
    (Nat.mul_le_mul_right (a r) (Nat.le_mul_of_pos_left (a q) (by decide : 0<3)))
  exact (h₅.trans h₄).trans_eq (by rw [←mul_Q 2 q,←mul_Q 2 r];ring)

theorem stack (hq : 0<q) (hr : 0<r) (hs : 0<s) (ht : 0<t) (hs' : 2*s+1≤2*r) (hy : Nat.Prime (2*s+1))
    (hs₀ : 2*t*r≤q*s)
    (h₁ : Balanced 2 t r B) (h₂ : Balanced 2 q s B) (h₃ : Balanced 2 q (2*s+1) B) :
    (Q 2 q)^2 * Q 2 r * Q 2 t * Q 4 s * a (t*r) ≤ 54*B^3*a (4*(q*r)) := by
  have h₄ := balance_Q ht hr h₁
  have h₅ := balance_Q hq hs h₂
  have h₆ := balance_Q hq (by omega : 0<2*s+1) h₃
  rw [show a 2=3 by decide] at h₄ h₅ h₆
  have h₈ := increasing.monotone hs₀
  have h₉ := increasing.monotone (Nat.mul_le_mul_left (2*q) hs')
  rw [show 2*q*(2*r)=4*(q*r) by ring] at h₉
  have hj : Q 2 (2*s) ≤ 2 * Q 2 (2*s+1) := by
    apply Nat.le_of_mul_le_mul_right _ (apos (by omega : 0<2*s))
    rw [mul_Q]
    have hz : a (2*s+1) ≤ 2*a (2*s) := by
      rw [OMA.A211384.prime_increment _ (by omega) hy,Nat.add_sub_cancel]
      have := apos (show 0<2*s by omega)
      omega
    have h := Nat.mul_le_mul_left (Q 2 (2*s+1)) hz
    rw [mul_Q,←mul_assoc,mul_comm _ 2] at h
    exact (increasing.monotone (by omega)).trans h
  have hk := Nat.mul_le_mul (Nat.mul_le_mul_left (Q 2 q) hj)
    (increasing.monotone (Nat.mul_le_mul_left q (by omega : 2*s≤2*s+1)))
  rw [show Q 2 q*(2*Q 2 (2*s+1))*a (q*(2*s+1)) =
       2*(Q 2 q*Q 2 (2*s+1)*a (q*(2*s+1))) by ring] at hk
  have h₁₀ : Q 4 s=Q 2 s*Q 2 (2*s) := by
    apply Nat.eq_of_mul_eq_mul_right (apos hs)
    rw [mul_Q,mul_comm (Q 2 s),mul_assoc,mul_Q,mul_Q,←mul_assoc]
    rfl
  rw [h₁₀]
  rw [show 2*q*s=q*(2*s) by ring] at h₅
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (apos (Nat.mul_pos hq hs))
    (apos (Nat.mul_pos hq (by omega : 0<2*s))))
  have hc := Nat.mul_le_mul (Nat.mul_le_mul
    (h₄.trans (Nat.mul_le_mul_left _ h₈)) h₅) (hk.trans (Nat.mul_le_mul_left 2
      (h₆.trans (Nat.mul_le_mul_left _ h₉))))
  convert hc using 1 <;> ring

end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.stack
#print axioms SuperGrowth.Triple.Uniform.even_total
