import A211384Track22RecoverSmoothCost

/-!
# Every divisor on the high side of the three-unit gap must avoid common factors
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem BestTie.center_gcd (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (he : a (x+1)=2*a (x-1))
    (hi : i ∣ x+1) (hj : j ∣ x+3) : Nat.gcd (a i) (a j) ∣ 3 := by
  have hg := (h.center_price hp hq he).1
  have ha := (Nat.gcd_dvd_left (a i) (a j)).trans (divides hi)
  have hb := (Nat.gcd_dvd_right (a i) (a j)).trans (divides hj)
  have hh := Nat.dvd_sub hb ha
  rw [hg,he,Nat.add_sub_cancel_left] at hh
  exact hh

theorem check_factor_obstruction (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (he : a (x+1)=2*a (x-1))
    (hi : i ∣ x+1) (hj : j ∣ x+3)
    (h₁ : 1 ≤ i) (h₂ : i ≤ 4096) (h₃ : 1 ≤ j) (h₄ : j ≤ 4096)
    (hg : ¬ Nat.gcd (valuesAt i) (valuesAt j) ∣ 3) : False := by
  rw [table_sound i h₁ h₂,table_sound j h₃ h₄] at hg
  exact hg (h.center_gcd hp hq he hi hj)

theorem BestTie.center_residue (h : BestTie n z x (x+2))
    (hp : x.Prime) (hq : (x+2).Prime) (he : a (x+1)=2*a (x-1)) :
    (108 ∣ x+1 → ¬14 ∣ x+3) ∧ (144 ∣ x+1 → ¬10 ∣ x+3) ∧
    (12 ∣ x+1 → ¬22 ∣ x+3) ∧ (24 ∣ x+1 → ¬26 ∣ x+3) := by
  refine ⟨fun hi hj => ?_,fun hi hj => ?_,fun hi hj => ?_,fun hi hj => ?_⟩ <;>
    exact check_factor_obstruction h hp hq he hi hj (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.BestTie.center_gcd
#print axioms A211384Rounding.LastFall.check_factor_obstruction
#print axioms A211384Rounding.LastFall.BestTie.center_residue
