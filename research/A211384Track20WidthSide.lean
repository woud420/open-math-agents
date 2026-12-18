import A211384Track20WidthLocal

/-!
# Equalities at every odd divisor on the reduced interval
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

theorem odd_subrow (he : ¬Decrease n) (hd : 2≤d) (hs : 0< s)
    (ho : ¬2∣s) (ht : 2*s*d<n) (hf : mult 2 (s*d)=mult 2 d)
    (hr : r∣s) : mult 2 (r*d)=mult 2 d := by
  have hp := Nat.pos_of_dvd_of_pos hr hs
  have h₀ := mono_product he (by decide : 0<2) hd hp (.inr (fun hh => ho (hh.trans hr)))
    ((Nat.mul_le_mul_right d (Nat.mul_le_mul_left 2 (Nat.le_of_dvd hs hr))).trans_lt ht)
  obtain ⟨x,hx⟩ := hr
  have hx₀ := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hx' : ¬2∣x := fun h => ho (by rw [hx];exact dvd_mul_of_dvd_right h _)
  have h₁ := mono_product he (by decide : 0<2) (hd.trans (Nat.le_mul_of_pos_left d hp)) hx₀
    (.inr hx') (by rw [hx] at ht;convert ht using 1;ring)
  rw [mul_left_comm x,←mul_assoc r,←hx,hf] at h₁
  exact le_antisymm h₁ h₀

theorem ExactWidth.binary (f : ExactWidth n l V d) (he : ¬Decrease n)
    (hf : (2∣l ∧ s∣l+1) ∨ (2∣l+1 ∧ s∣l)) :
    mult 2 (s*d)=mult 2 d := by
  have hl := f.height
  have hd := f.width
  have ht := f.top
  rcases hf with ⟨h₂,hf⟩|⟨h₂,hf⟩
  · have h₀ := equal_subrow he hd (by omega : 0<l+1) (by omega) (by omega : 0<l)
      (by rwa [←mul_assoc]) (f.low.trans f.across.symm) h₂
    exact odd_subrow he hd (by omega : 0<l+1) (by omega)
      ((Nat.mul_le_mul_right d (Nat.mul_le_mul_right _ hl)).trans_lt ht) h₀.symm hf
  have h₀ := factor_identity l (l+1) (by omega : 0<d)
  rw [f.low,f.across,mul_comm _ V] at h₀
  have hv : 0<V := by rw [←f.low];exact (by omega : 0<l).trans_le (mult_lower (by omega) _)
  have h₁ := Nat.eq_of_mul_eq_mul_left hv h₀
  have h₃ := equal_subrow he hd (by omega : 0<l) (by omega) (by omega : 0<l+1)
    (by rw [←mul_assoc,mul_comm (l+1)];exact ht) h₁.symm h₂
  rw [mul_comm l (l+1)] at ht
  exact odd_subrow he hd (by omega : 0<l) (by omega)
    ((Nat.mul_le_mul_right d (Nat.mul_le_mul_right _ (by omega : 2≤l+1))).trans_lt ht) h₃.symm hf

end A211384Track20
#print axioms A211384Track20.odd_subrow
#print axioms A211384Track20.ExactWidth.binary
