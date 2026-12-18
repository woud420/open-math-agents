import A211384Track21QuadAdvance
import A211384Direct20Record

/-!
# A comparison using a slightly smaller multiplier at the same width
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


open A211384Direct20
set_option exponentiation.threshold 5000

theorem odd_shift_upper (h : Aligned n p q l V) (he : ¬Decrease n)
    (hr : l%4=1) (hl : 5≤l) :
    mult (l-2) (4*(q-p)) ≤ V := by
  let s := (l+3)/4
  have hs : 4*s=l+3 := by unfold s;omega
  have ht := h.grid_gap.1
  have hx : s*(4*(q-p))=(l+3)*(q-p) := by rw [←mul_assoc,mul_comm s 4,hs]
  have hu : (l-2)*(s*(4*(q-p)))≤l*((l+1)*(q-p)) := by
    rw [hx,←mul_assoc,←mul_assoc]
    apply Nat.mul_le_mul_right
    rw [Nat.sub_mul,mul_add,mul_add,mul_add]
    omega
  have h₀ := mono_product he (by omega : 0<l-2) (by omega : 1<4*(q-p))
    (by omega : 0< s) (.inl (by omega))
    (by rw [mul_assoc];exact hu.trans_lt (by rw [←mul_assoc,mul_comm l];exact h.grid_gap.2))
  have h₁ := increasing.monotone hu
  rw [mult_eq (l-2),mult_eq l, (width_start h he).across] at h₁
  apply h₀.trans
  have hl' : (l+1)*(q-p)≤ s*(4*(q-p)) := by
    rw [hx];exact Nat.mul_le_mul_right _ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (pos _ (Nat.mul_pos (Nat.succ_pos l) (Nat.sub_pos_of_lt h.order)))
  exact (Nat.mul_le_mul_left _ (increasing.monotone hl')).trans h₁

theorem odd_shift_clash (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤1250000) (hl : 5≤l)
    (hr : mult r j≤V) (hj : j≤4*(q-p)) (hx : 7*(l*(q-p))≤2*(r*j)) :
    False := by
  have ho := (small_width_prime h he ht).2.1
  have h₀ : 5000000<l*(q-p) := by
    by_contra! hh
    have hg := (long_gap h he).1
    have hm := strict_two_large (by omega : 8645≤q-p)
      (Nat.mul_le_mul_right _ (by omega : 3≤l)) hh
    rw [←h.cofactor.1,(h.doubling he).2.2 (by omega)] at hm
    omega
  have hu : 4*(l*(q-p))<n := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right (q-p) (Nat.mul_le_mul_right l (by omega : 4≤l+1))).trans_lt h.grid_gap.2
  have h₁ := seven_halves he hu h₀.le hx
  have ha := (Nat.mul_le_mul hr (increasing.monotone hj))
  rw [←mult_eq] at ha
  have h₂ := Nat.mul_le_mul_right (a (q-p)) (early_q4 (long_gap h he).1 ht)
  rw [←mult_eq] at h₂
  have h₃ := ha.trans (Nat.mul_le_mul_left _ h₂)
  rw [mult_eq l,(width_start h he).low,mul_left_comm] at h₁
  exact h₁.not_ge h₃

theorem odd_shift_small (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p≤1250000) : l=5 := by
  obtain ⟨hp,hr,hl⟩ := small_width_prime h he ht
  have hg := (long_gap h he).1
  by_cases hh : 16≤l
  · apply False.elim
    apply odd_shift_clash h he ht hl (odd_shift_upper h he hr hl) le_rfl
    rw [←mul_assoc,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₁ : l≠9 := by rintro rfl;exact (by decide : ¬Nat.Prime 9) hp
  by_contra hn
  have hl' : l=13 := by omega
  have hi : 2∣q-p := by
    have := h.odd
    have := h.order
    have := h.left.eq_two_or_odd
    have := h.right.eq_two_or_odd
    omega
  obtain ⟨d,hd⟩ := hi
  have h₂ := h.cofactor.1
  have h₃ := h.cofactor.2.1
  rw [hl'] at h₂ h₃
  have h₄ := multiple_record h he (dvd_refl l) (by omega : 1<7*d)
    (.inl (by omega)) (by omega : p-1≤4*(7*d)) (by omega)
  rw [(width_start h he).low] at h₄
  exact odd_shift_clash h he ht hl h₄ (by omega) (by rw [hl'];omega)

end A211384Track20
#print axioms A211384Track20.odd_shift_upper
#print axioms A211384Track20.odd_shift_clash
#print axioms A211384Track20.odd_shift_small
