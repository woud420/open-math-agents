import A211384GreedyShift

/-!
# A second unit step or growth between the two adjacent blocks
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem block_transfer {u v r s X Y g : ℕ}
    (h₀ : u*X=v*Y+1) (h₁ : r*X=s*Y+g) :
    r ≡ g*u [MOD Y] ∧ s ≡ g*v [MOD X] := by
  have h₂ : X.Coprime Y := by
    have h : (u*X).Coprime (v*Y) := by rw [h₀];simp
    exact (h.of_dvd_left (dvd_mul_left ..)).of_dvd_right (dvd_mul_left ..)
  have h₃ : g*(u*X)=g*v*Y+g := by rw [h₀];ring
  have h₄ : r*X ≡ g*u*X [MOD Y] := by
    rw [h₁,mul_assoc,h₃]
    simp [Nat.ModEq]
  have h₅ : s*Y+g ≡ g*v*Y+g [MOD X] := by
    rw [←h₁,←h₃,←mul_assoc]
    exact (dvd_mul_left X r).modEq_zero_nat.trans
      (dvd_mul_left X (g*u)).modEq_zero_nat.symm
  exact ⟨Nat.ModEq.cancel_right_of_coprime (by simpa [Nat.Coprime,Nat.gcd_comm] using h₂) h₄,
    Nat.ModEq.cancel_right_of_coprime (by simpa [Nat.Coprime,Nat.gcd_comm] using h₂.symm)
      (Nat.ModEq.add_right_cancel' g h₅)⟩

theorem repeat_growth {u v r s X Y g m : ℕ}
    (h₀ : u*X=v*Y+1) (h₁ : r*X=s*Y+g)
    (hg : 2≤g) (hm : g≤m) :
    2*u≤r ∨ Y+r≤m*u := by
  have h₂ := (block_transfer h₀ h₁).1
  have h₃ := Nat.mul_le_mul_right u hg
  rcases le_or_gt (g*u) r with h|h
  · exact .inl (h₃.trans h)
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₂)
  have h₅ := Nat.mul_le_mul_right u hm
  right;omega

#print axioms block_transfer
#print axioms repeat_growth
end A211384Greedy
