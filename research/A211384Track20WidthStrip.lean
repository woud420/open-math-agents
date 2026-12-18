import A211384Track20WidthDivisor
import A211384Direct20Split

/-!
# Removing one odd factor from an exact interval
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
open A211384Reflect19 A211384Direct20
variable {l V s : ℕ}

structure ExactWidth (n l V t : ℕ) : Prop where
  height : 2≤l
  width : 2≤t
  top : l*(l+1)*t<n
  low : mult l t=V
  high : mult (l+1) t=V+1
  across : mult l ((l+1)*t)=V

theorem ExactWidth.side (f : ExactWidth n l V t) (he : ¬Decrease n)
    (hr : r∣l+1) (ho : ¬2∣r) : mult r (l*t)=mult r t := by
  have hl := f.height
  have ht := f.width
  obtain ⟨s,hs⟩ := hr
  have hp : 0<r*s := by omega
  have hr₀ := Nat.pos_of_mul_pos_right hp
  have hs₀ := Nat.pos_of_mul_pos_left hp
  have h₀ := f.top
  have h₁ : mult l t≤ mult l (r*t) := mono_product he (by omega) ht hr₀ (.inr ho) (by
    have := Nat.le_mul_of_pos_right r hs₀
    exact (Nat.mul_le_mul_right t (Nat.mul_le_mul_left l (by omega : r≤l+1))).trans_lt h₀)
  have h₂ : mult l (r*t)≤ mult l ((l+1)*t) := by
    rw [hs,mul_comm r s,mul_assoc s]
    apply mono_product he (by omega) (ht.trans (Nat.le_mul_of_pos_left _ hr₀)) hs₀
    · by_cases he' : 2∣s
      · have : 2∣l+1 := by rw [hs];exact dvd_mul_of_dvd_right he' _
        omega
      exact .inr he'
    rw [hs] at h₀
    convert h₀ using 1
    ring
  have h₃ := factor_identity l r (by omega : 0<t)
  rw [show mult l (r*t)=mult l t by rw [f.low] at h₁;rw [f.across] at h₂;rw [f.low];omega,
    mul_comm (mult r t)] at h₃
  exact Nat.eq_of_mul_eq_mul_left ((by omega : 0<l).trans_le (mult_lower (by omega : 0<t) _)) h₃

theorem ExactWidth.strip (f : ExactWidth n l V (r*d)) (he : ¬Decrease n)
    (hr : r∣l+1) (ho : ¬2∣r) (hd : 2≤d) : ExactWidth n l V d := by
  have hl := f.height
  have h₀ := f.top
  have hr₀ := Nat.pos_of_dvd_of_pos hr (by omega : 0<l+1)
  have hs : (l+1)*(r*d)<n := by
    rw [mul_assoc] at h₀
    exact (Nat.le_mul_of_pos_left _ (by omega : 0<l)).trans_lt h₀
  have h₁ : mult r (l*d)≤ mult r (r*d) := by
    rw [←f.side he hr ho,mul_left_comm l r]
    refine mono_product he hr₀ (hd.trans (Nat.le_mul_of_pos_left d (by omega : 0<l))) hr₀ (.inl ho) ?_
    have ht := (Nat.mul_le_mul_right (r*d) (Nat.mul_le_mul_left l
      (Nat.le_of_dvd (by omega : 0<l+1) hr))).trans_lt h₀
    rwa [show r*r*(l*d)=l*r*(r*d) by ring]
  have h₂ : mult r (r*d)≤ mult r ((l+1)*d) := by
    obtain ⟨s,hs'⟩ := hr
    have hsp : 0<s := Nat.pos_of_mul_pos_left (by omega : 0<r*s)
    rw [hs',mul_comm r s,mul_assoc]
    apply mono_product he hr₀ f.width hsp (.inl ho)
    rw [←hs'];exact hs
  obtain ⟨h₃,h₄,_,_⟩ := (row_compare he (by omega) hd hr₀ hs f.low f.high).2.2.resolve_left
    ((h₁.trans h₂).not_gt)
  have ht := (Nat.mul_le_mul_left (l*(l+1)) (Nat.le_mul_of_pos_left d hr₀)).trans_lt h₀
  refine ⟨hl,hd,ht,h₃,h₄,?_⟩
  have h₅ := mono_product he (by omega : 0<l) hd (by omega : 0<l+1) (by omega) ht
  have h₆ := mono_product he (by omega : 0<l) (hd.trans (Nat.le_mul_of_pos_left d (by omega : 0<l+1)))
    hr₀ (.inr ho) (by convert h₀ using 1;ring)
  rw [mul_left_comm r,f.across] at h₆
  omega

end A211384Track20
#print axioms A211384Track20.ExactWidth.side
#print axioms A211384Track20.ExactWidth.strip
