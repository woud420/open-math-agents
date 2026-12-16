import A211384SuperTripleGridRigid

/-!
# A uniform restriction to four third differences and one fourth difference
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k D : ℕ}


variable {w X Y Z i j : ℕ}


/-- At least one of these five pure or mixed differences is negative
at an earlier index, with the base at least D. -/
def SignChange (N D : ℕ) : Prop :=
  (∃ u v w d, Scale u ∧ Scale v ∧ Scale w ∧ factors d ∧ D≤d ∧ u*v*w*d<N ∧ ¬Third u v w d 1) ∨
    ∃ j, D≤3^j ∧ 3^(j+4)<N ∧ U (j+1)<U j

theorem sign_of_bad (h : ¬Profile N D) : SignChange N D := by
  unfold Profile at h
  push Not at h
  exact .inl h

theorem five (hD : 0<D) (hg : 0<G) :
    Rigid ∨ ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      a (2*(p*q*r)) ≤ G*M (p*q*r) → SignChange (2*(p*q*r)) D := by
  rcases seed_or_rigid D with h|⟨i,hi,hu⟩
  · exact .inl h
  right
  have hd : D≤3^i := hi.trans (Nat.lt_pow_self (by decide : 1<3)).le
  rcases lt_or_gt_of_ne hu with h|h
  · filter_upwards [eventually_gt_atTop (3^(i+3))] with p hp₀ q r hpq hqr hp hq hr ha
    have ht := (Nat.le_mul_of_pos_right p hq.pos).trans (Nat.le_mul_of_pos_right _ hr.pos)
    exact sign_of_bad (negative hD hd h (hp₀.trans_le (ht.trans
      (Nat.le_mul_of_pos_left _ (by decide)))))
  filter_upwards [force_fourth hD hg hd le_rfl h] with p hp₀ q r hpq hqr hp hq hr ha
  by_cases hf : Profile (2*(p*q*r)) D
  · obtain ⟨j,hj,ht,he⟩ := hp₀ q r hpq hqr hp hq hr ha hf
    exact .inr ⟨j,hd.trans (Nat.pow_le_pow_right (by decide) hj),ht,he⟩
  exact sign_of_bad hf

theorem five_drop (hD : 0<D) :
    Rigid ∨ ∀ᶠ p : ℕ in atTop, ∀ q r : ℕ, p≤q → q≤r → p.Prime → q.Prime → r.Prime →
      Q 2 (p*q*r)=2 → 2<Q 2 (p*q*r-1) → SignChange (2*(p*q*r)) D := by
  rcases five hD (by decide : 0<4) with h|h
  · exact .inl h
  right
  filter_upwards [h] with p h q r hpq hqr hp hq hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  exact h q r hpq hqr hp hq hr (two_m (by omega) hv hw)

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.five
#print axioms SuperGrowth.Triple.Uniform.Grid.five_drop
