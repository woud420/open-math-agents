import A211384Track20Replace

/-!
# An exact unit-step test with no quotient alignment at the smaller index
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
open A211384Reflect19
variable {l s V : ℕ}

/-- In a short final interval, an earlier unit step forces exact
quotient equality at the last pair of multiples. -/
theorem final_iff (hd : 26≤d) (hn : ¬d.Prime) (hk : 2≤k)
    (ha : mult k d≤a (d-1))
    (hw : a (k*d)≤a (k*(d-1))+a (d-1)) :
    Bad d ↔ mult k (d-1)=mult k d ∧ a (k*d)<a (k*(d-1))+2*mult k d := by
  have h₀ := increasing (show d-1<d by omega)
  have h₁ := increasing (Nat.mul_lt_mul_of_pos_left (show d-1<d by omega) (by omega : 0<k))
  have h₂ := mult_lower (show 0<d by omega) k
  have h₃ := pos _ (by omega : 0<d-1)
  have h₄ := mult_eq k d
  have h₅ := mult_eq k (d-1)
  constructor
  · intro h
    rw [h.2.2.2.2,mul_add,mul_one] at h₄
    rcases lt_trichotomy (mult k d) (mult k (d-1)) with hh|hh|hh
    · have := Nat.mul_le_mul_right (a (d-1)) hh
      rw [Nat.succ_mul] at this
      omega
    · rw [hh] at h₄
      exact ⟨hh.symm,by omega⟩
    have := Nat.mul_le_mul_right (a (d-1)) hh
    rw [Nat.succ_mul] at this
    omega
  rintro ⟨h,h'⟩
  rw [h] at h₅
  have hx : a d<a (d-1)+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=mult k d)
    rw [mul_add,mul_two]
    omega
  exact ⟨by omega,hn,by omega,by omega,by omega⟩

end A211384Track20
#print axioms A211384Track20.final_iff
