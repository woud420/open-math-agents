import A211384Track20SplitPower

/-!
# A prime power divisor cannot exceed its cofactor at the preceding even term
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
variable {j e L W : ℕ}

theorem split_factor (hr : r.Prime) (hj : j%2=1) (hr' : r%3=2)
    (hq : q.Prime) (hw : 10≤W) (ht : r^j<W^2) (hW : r∣W)
    (hx : q^e*x=r^j*((W+1)*(W-1))) : q^e ≤ x := by
  have hj' : 0<j := by omega
  by_cases h : q=r
  · subst q
    have hd : r^e∣r^j*((W+1)*(W-1)) := by rw [←hx];exact dvd_mul_right ..
    have h₀ : r^e∣r^j := by
      have h₁ : ¬r∣W^2-1 := by
        intro hh
        have h₂ : r∣W^2 := by exact dvd_pow hW (by decide)
        have hv := Nat.dvd_sub h₂ hh
        rw [show W^2-(W^2-1)=1 by have := Nat.pow_le_pow_left hw 2;omega] at hv
        exact hr.not_dvd_one hv
      rw [show (W+1)*(W-1)=W^2-1 by simpa using (Nat.pow_two_sub_pow_two W 1).symm] at hd
      exact (hr.coprime_pow_of_not_dvd h₁).symm.dvd_of_dvd_mul_right hd
    have h₁ := Nat.le_of_dvd (Nat.pow_pos hr.pos) h₀
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=e) hr.pos)
    rw [hx,show (W+1)*(W-1)=W^2-1 by simpa using (Nat.pow_two_sub_pow_two W 1).symm]
    exact Nat.mul_le_mul h₁ (by omega)
  have h₀ : ¬q∣r := fun hd => h ((Nat.prime_dvd_prime_iff_eq hq hr).mp hd)
  have hc : (q^e).Coprime (r^j) := ((hq.coprime_iff_not_dvd.mpr h₀).pow_left _).pow_right _
  have h₁ := neighbours_bound (e:=e) hq (by omega : 1<W)
    (hc.dvd_of_dvd_mul_left (by rw [←hx];exact dvd_mul_right ..))
  have h₂ : r≤r^j := by simpa using Nat.pow_le_pow_right hr.pos (show 1≤j by omega)
  have h₃ := hr.two_le
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=e) hq.pos)
  rw [hx]
  rcases h₁ with h'|⟨rfl,h'⟩
  · have h₄ := Nat.mul_le_mul_left (W+1) (show W+1≤r^j*(W-1) by
      have := Nat.mul_le_mul_right (W-1) (show 2≤r^j by omega);omega)
    rw [mul_left_comm] at h₄
    exact (Nat.mul_le_mul h' h').trans h₄
  have h₅ : 5≤r := by omega
  have h₄ := Nat.mul_le_mul_left (W+1) (show 4*(W+1)≤r^j*(W-1) by
    have := Nat.mul_le_mul_right (W-1) (show 5≤r^j by omega);omega)
  rw [mul_left_comm (W+1) (r^j)] at h₄
  apply (Nat.mul_le_mul h' h').trans
  exact le_trans (le_of_eq (by ring)) h₄

end A211384Track20
#print axioms A211384Track20.split_factor
