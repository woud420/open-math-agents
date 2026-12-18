import A211384Track20CubeLeft

/-!
# A uniform obstruction before a cube, with no divisibility requirement at the upper index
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
variable {g L X Y R S A I : ℕ}

theorem square_loss (hd : 2≤d) (hs : d^3≤n)
    (hg : g=a d-a (d-1)) (hg₀ : 2≤g)
    (he : g^3*a n≤a d^3) :
    g^3+2*g+1≤a (d^2)-a (d^2-1) ∧
    g^3+2*g+1≤M (d^2) ∧
    g^2+1≤(a d).gcd (a (d^2-1)) ∧
    g^2+1≤(a (d-1)).gcd (a (d^2)) := by
  have h₀ := square_lcm hd hs hg hg₀ he
  have h₁ : g^3+2*g<a (d^2)-a (d^2-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    exact lt_of_lt_of_le (by ring_nf;omega) h₀
  refine ⟨h₁,(show g^3+2*g+1≤_ from h₁).trans (greedy _ (by nlinarith)),?_,cubic_right hd hs hg hg₀ he⟩
  rw [Nat.gcd_comm]
  exact cubic_left hd hs hg hg₀ he

theorem descent_cube (hd : 26≤d) (hc : ¬d.Prime) (hs : d^3≤n)
    (hg : g=a d-a (d-1)) (he : g^3*a n≤a d^3)
    (hb : M (d^2)≤g^3+2*g ∨
          (a (d^2)).gcd (a (d^2-1))≤g^3+2*g ∨
          (a d).gcd (a (d^2-1))≤g^2 ∨
          (a (d-1)).gcd (a (d^2))≤g^2) :
    Bad d ∧ Earlier n := by
  have h₀ := increasing (show d-1<d by omega)
  have h₁ : g=1 := by
    by_contra h
    obtain ⟨_,h₂,h₃,h₄⟩ := square_loss (by omega) hs hg (by omega) he
    rcases hb with hh|hh|hh|hh
    · omega
    · let R := (a (d-1)).gcd (a (d^2))
      let S := (a d).gcd (a (d^2-1))
      have h₅ := term_dvd (dvd_pow_self d (by decide : 2≠0))
      have h₆ : d-1∣d^2-1 := by simpa using Nat.sub_dvd_pow_sub_pow d 1 2
      have h₇ : R.gcd S∣g := by
        rw [hg]
        exact Nat.dvd_sub ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))
          ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
      have h₈ : R.lcm S∣(a (d^2)).gcd (a (d^2-1)) :=
        Nat.lcm_dvd (Nat.dvd_gcd (Nat.gcd_dvd_right ..) ((Nat.gcd_dvd_left ..).trans (term_dvd h₆)))
          (Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans h₅) (Nat.gcd_dvd_right ..))
      have h₉ := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (pos _ (by nlinarith : 0<d^2))) h₈
      have h₁₀ := Nat.mul_le_mul (Nat.le_of_dvd (by omega : 0<g) h₇) (h₉.trans hh)
      rw [Nat.gcd_mul_lcm] at h₁₀
      have h₁₁ := (Nat.mul_le_mul (show g^2+1≤R from h₄) (show g^2+1≤S from h₃)).trans h₁₀
      ring_nf at h₁₁
      omega
    · omega
    · omega
  have h₂ : Bad d := ⟨by omega,hc,by omega,by omega,by omega⟩
  have h₃ := Nat.pow_lt_pow_right (by omega : 1<d) (by decide : 1<3)
  rw [pow_one] at h₃
  exact ⟨h₂,d,by omega,h₂⟩

end A211384Track20
#print axioms A211384Track20.square_loss
#print axioms A211384Track20.descent_cube
