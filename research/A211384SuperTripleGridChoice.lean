import A211384SuperTripleGridLift
import A211384SuperTriplePowers

/-!
# Odd smooth triples and local inequalities strictly below 2pqr
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}


namespace Uniform.Grid

open Narrow
variable {u v m n k : ℕ}


theorem mulFactors (hx : factors x) (hy : factors y) : factors (x*y) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  refine ⟨i+k,j+l,?_⟩
  rw [pow_add,pow_add]
  ring

theorem choose_far :
    ∀ᶠ p : ℕ in atTop, (∃ v, factors v ∧ Far p (225*v)) ∧ ∃ n, factors n ∧ Far p n := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (smooth_cell (i:=59) (by decide) (by decide))
  filter_upwards [eventually_ge_atTop (225*t),eventually_ge_atTop 14000] with p hp hp'
  obtain ⟨v,hv,hl,hu⟩ := ht (p/225) (by omega)
  obtain ⟨n,hn,hl',hu'⟩ := ht p (by omega)
  exact ⟨⟨v,hv,by constructor <;> omega⟩,n,hn,by constructor <;> omega⟩

/-- A short list of tests on products of powers of 3 and 5. -/
def Failure (N p B : ℕ) : Prop :=
  (∃ x y z, factors x ∧ factors y ∧ factors z ∧ 1<x ∧ 1<y ∧ 1<z ∧ x*y*z<N ∧
    ¬Balanced x y z B) ∨
  (∃ x d, (x=3 ∨ x=5) ∧ factors d ∧ p≤388*d ∧ x*x*d<N ∧ ¬Second x x d B) ∨
    ∃ x d, (x=3 ∨ x=5) ∧ factors d ∧ p≤388*d ∧ 3*x*x*d<N ∧ ¬Third 3 x x d B

theorem tests (hf : ¬Failure N p B) (hu : factors v) (hl : p≤388*v)
    (ht : 2025*v<N) : Local v B := by
  have hs : ∀ x d, (x=3 ∨ x=5) → factors d → p≤388*d → x*x*d<N → Second x x d B :=
    fun x d hx hd hd' he => Classical.byContradiction fun hh =>
      hf (.inr (.inl ⟨x,d,hx,hd,hd',he,hh⟩))
  have ht' : ∀ x d, (x=3 ∨ x=5) → factors d → p≤388*d → 3*x*x*d<N → Third 3 x x d B :=
    fun x d hx hd hd' he => Classical.byContradiction fun hh =>
      hf (.inr (.inr ⟨x,d,hx,hd,hd',he,hh⟩))
  have h₃ := mulFactors Narrow.three hu
  have h₅ := mulFactors (show factors 5 from ⟨0,1,by decide⟩) hu
  have h₉ := mulFactors (show factors 9 from ⟨2,0,by decide⟩) hu
  have h₁₅ := mulFactors (show factors 15 from ⟨1,1,by decide⟩) hu
  have h₂₅ := mulFactors (show factors 25 from ⟨0,2,by decide⟩) hu
  have h₇₅ := mulFactors (show factors 75 from ⟨1,2,by decide⟩) hu
  exact ⟨hs 3 _ (.inl rfl) hu hl (by omega),hs 3 _ (.inl rfl) h₃ (by omega) (by omega),
    hs 3 _ (.inl rfl) h₉ (by omega) (by omega),hs 5 _ (.inr rfl) h₃ (by omega) (by omega),
    hs 5 _ (.inr rfl) h₁₅ (by omega) (by omega),ht' 3 _ (.inl rfl) h₂₅ (by omega) (by omega),
    ht' 5 _ (.inr rfl) hu hl (by omega),ht' 5 _ (.inr rfl) h₅ (by omega) (by omega),
    ht' 3 _ (.inl rfl) h₇₅ (by omega) (by omega)⟩

end Uniform.Grid
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Grid.choose_far
#print axioms SuperGrowth.Triple.Uniform.Grid.tests
