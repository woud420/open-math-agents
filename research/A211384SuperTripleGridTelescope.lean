import A211384SuperTripleGridMain

/-!
# A telescoping inequality for three multiplicative differences
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k : ℕ}


/-- A scale used by the smooth grid. -/
def Scale (x : ℕ) := x=3 ∨ x=5

theorem Scale.factors (hx : Scale x) : factors x := by
  rcases hx with rfl|rfl
  · exact Narrow.three
  exact ⟨0,1,by decide⟩

theorem Scale.bounds (hx : Scale x) : 1<x ∧ x≤5 := by
  rcases hx with rfl|rfl <;> decide

theorem split_scale (hx : factors x) (h₀ : x≠1) :
    ∃ u v, Scale u ∧ factors v ∧ x=u*v := by
  obtain ⟨i,j,rfl⟩ := hx
  cases i with
  | zero =>
    cases j with
    | zero => simp at h₀
    | succ j => exact ⟨5,_,.inr rfl,⟨0,j,rfl⟩,by rw [pow_succ'];ring⟩
  | succ i => exact ⟨3,_,.inl rfl,⟨i,j,rfl⟩,by rw [pow_succ',mul_assoc]⟩

noncomputable def E (x y z d : ℕ) : ℝ :=
  (f (x*y*d) + f (x*z*d) + f (y*z*d) + f d) -
    (f (x*y*z*d) + f (x*d) + f (y*d) + f (z*d))

theorem rotate (x y z d : ℕ) : E x y z d = E y z x d := by
  simp only [E,mul_left_comm,mul_comm]
  ring

theorem split (x y z d u : ℕ) :
    E (u*x) y z d = E u y z d + E x y z (u*d) := by
  simp only [E,mul_left_comm,mul_comm]
  ring

theorem one (y z d : ℕ) : E 1 y z d = 0 := by
  simp only [E,one_mul]
  ring

/-- Progress along any axis consumes one unit of the finite starting range. -/
theorem finite_step (D : ℕ) (hu : 1<u) (hd : 0<d) :
    D-d + D*(D-u*d) ≤ D*(D-d) := by
  have h : d<u*d := by simpa using Nat.mul_lt_mul_of_pos_right hu hd
  by_cases he : d<D
  · have h₀ : D-u*d+1≤D-d := by omega
    have h₁ := Nat.mul_le_mul_left D h₀
    rw [mul_add,mul_one] at h₁
    omega
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt he),
    Nat.sub_eq_zero_of_le ((le_of_not_gt he).trans h.le)]
  simp

variable {D : ℕ} {A : ℝ}

theorem extend (ha : 0≤A) (hx : factors x) (hd : factors d)
    (ht : x*y*z*d<N)
    (hs : ∀ u e, Scale u → factors e → u*y*z*e<N →
      E u y z e ≤ A * ((D-e : ℕ) : ℝ)) :
    E x y z d ≤ A*D * ((D-d : ℕ) : ℝ) := by
  induction x using Nat.strong_induction_on generalizing d with
  | ind x ih =>
    by_cases h₀ : x=1
    · rw [h₀,one]
      positivity
    obtain ⟨u,v,hu,hv,rfl⟩ := split_scale hx h₀
    have hl : v<u*v := by simpa using Nat.mul_lt_mul_of_pos_right hu.bounds.1 hv.pos
    have h₁ := ih v hl hv (mulFactors hu.factors hd)
      (by rwa [show v*y*z*(u*d) = u*v*y*z*d by ring])
    have h₂ := hs u d hu hd (by
      have h := (Nat.le_mul_of_pos_right _ hv.pos).trans_lt
        (show u*y*z*d*v<N by rwa [show u*y*z*d*v=u*v*y*z*d by ring])
      exact h)
    have h₃ := finite_step D hu.bounds.1 hd.pos
    have h₄ : ((D-d : ℕ) : ℝ) + D*((D-u*d : ℕ) : ℝ) ≤ D*((D-d : ℕ) : ℝ) := by
      exact_mod_cast h₃
    rw [split]
    exact (add_le_add h₂ h₁).trans (by
      simpa only [mul_add,mul_assoc] using mul_le_mul_of_nonneg_left h₄ ha)

theorem telescope (ha : 0≤A) (hx : factors x) (hy : factors y) (hz : factors z)
    (hd : factors d) (ht : x*y*z*d<N)
    (hs : ∀ u v w e, Scale u → Scale v → Scale w → factors e → u*v*w*e<N →
      E u v w e ≤ A * ((D-e : ℕ) : ℝ)) :
    E x y z d ≤ A*D*D*D * ((D-d : ℕ) : ℝ) := by
  apply extend (by positivity) hx hd ht
  intro u d₁ hu hd₁ ht₁
  rw [rotate]
  apply extend (by positivity) hy hd₁ (by rwa [show y*z*u*d₁ = u*y*z*d₁ by ring])
  intro v d₂ hv hd₂ ht₂
  rw [rotate]
  apply extend ha hz hd₂ (by rwa [show z*u*v*d₂ = v*z*u*d₂ by ring])
  intro w e hw he ht'
  exact hs _ _ _ _ hw hu hv he ht'

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.telescope
