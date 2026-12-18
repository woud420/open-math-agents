import A211384Direct23Descent

/-!
# The unique residue and its sharp intervals

The residue t determined by earlier data is unique. Ruling out
all quotients at or below L forces a rise by at least the distance
to the next residue. The second bound then yields a smaller unit step.
-/

namespace A211384Direct23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22
variable {J L c : ℕ}

theorem fits_unique (hd : 3≤d) (hu : Bad (2*d)) (hj : J∣M (2*d-1))
    (hf : Fits d J L u) (hg : Fits d J L v) : u=v := by
  have h₀ := grid hd hu hj hf
  have h₁ := grid hd hu hj hg
  exact (Nat.ModEq.add_left_cancel' _ (h₀.symm.trans h₁)).eq_of_lt_of_lt hf.1 hg.1

theorem fits_exists (hd : 3≤d) (hu : Bad (2*d)) (hj : J∣M (2*d-1)) (L : ℕ) :
    ∃! t, Fits d J L t := by
  let R := stride 2 d
  let P := R*J
  have h₀ : R∣mult 2 d := stride_dvd (by decide) (by omega)
  have h₁ : 0<R := Nat.pos_of_dvd_of_pos h₀
    ((by decide : 0<2).trans_le (mult_lower (by omega) _))
  have h₂ : 0<P := Nat.mul_pos h₁ (Nat.pos_of_dvd_of_pos hj (modulus_pos (by omega)))
  let t := (L+P-mult 2 d%P)%P
  have h₃ : L ≡ mult 2 d+t [MOD P] := by
    have h₄ : L ≡ L+P [MOD P] := by
      simpa only [add_zero] using ((dvd_refl P).modEq_zero_nat.add_left L).symm
    have h₅ : L+P=mult 2 d%P+(L+P-mult 2 d%P) := by have := Nat.mod_lt (mult 2 d) h₂;omega
    exact h₄.trans (h₅ ▸ (Nat.mod_modEq _ P).add (Nat.mod_modEq _ P).symm)
  have h₄ : Fits d J L t := by
    refine ⟨Nat.mod_lt _ h₂,?_,?_⟩
    · have h₅ := h₀.modEq_zero_nat.add_right t
      rw [zero_add] at h₅
      exact (h₃.of_dvd (dvd_mul_right ..)).trans h₅
    have h₅ := (h₃.of_dvd (dvd_mul_left J R)).mul_right (a d)
    rw [add_mul,←mult_eq] at h₅
    exact h₅.trans (by simpa only [add_comm 1] using
      (((meeting (by omega) hu).2.of_dvd hj).add_right (t*a d)))
  exact ⟨t,h₄,fun _ hg => fits_unique hd hu hj hg h₄⟩

theorem stronger (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hj : J∣M (2*d-1)) (hf : Fits d J (mult 2 (d-1)) t)
    (hg : mult 2 (d-1)*(a d-a (d-1))< t*a d+floorGap d)
    (ht : M (2*d-1)+1<(stride 2 d*J-t)*a d+2*mult 2 (d-1)) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 (d-1)+(stride 2 d*J-t)≤ mult 2 d := by
  have h₀ := descent hd hn hu hj hf hg ht
  have h₁ := neighbors (by omega) hu hj hf
  obtain ⟨h₂,_,_,_⟩ := data (by omega) hu
  rw [prior_eq hu,mult_eq 2 (d-1)] at h₂
  have h₃ := floor_le (by omega) hu
  rw [Nat.mul_sub] at hg
  refine ⟨h₀.1,h₀.2,h₁.resolve_left ?_⟩
  intro hh
  have h₄ := Nat.mul_le_mul_right (a d) hh
  rw [add_mul] at h₄
  omega

end A211384Direct23
#print axioms A211384Direct23.fits_exists
#print axioms A211384Direct23.stronger
