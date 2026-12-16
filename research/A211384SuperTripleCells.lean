import A211384SuperTripleGap
import A211384SuperTriplePrimeBlocks

/-!
# Prime scales for the paired comparisons
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

variable {m s u v : ℕ}

/-- A prime multiple of the base cell fits into a prescribed interval
of width p/100. -/
theorem hundredth_prime {i : ℕ} (hi : 0 < i) :
    ∀ᶠ p : ℕ in atTop, ∃ y, y.Prime ∧ i*p≤100*y ∧ 100*y≤(i+1)*p := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (prime_cell (by omega : 0<2*i+1))
  filter_upwards [eventually_ge_atTop (200*(m+2*i+1))] with p hp
  let d := p/200
  have hd : m+2*i+1 ≤ d := by unfold d;omega
  have hl : p < 200*d+200 := by unfold d;omega
  have hu : 200*d ≤ p := by unfold d;omega
  obtain ⟨y,hy,hy₁,hy₂⟩ := hm d (by omega)
  exact ⟨y,hy,by nlinarith [Nat.mul_le_mul_left i hl.le],
    by nlinarith [Nat.mul_le_mul_left (i+1) hu]⟩

/-- A fifth row lands between 0.35pr and 0.37pr. -/
theorem fifth_cell
    (h : (90*r ≤ 100*s ∧ 100*s ≤ 91*r ∧ 39*p ≤ 100*u ∧ 100*u ≤ 40*p) ∨
         (130*r ≤ 100*s ∧ 100*s ≤ 131*r ∧ 27*p ≤ 100*u ∧ 100*u ≤ 28*p)) :
    35*(p*r) ≤ 100*(u*s) ∧ 100*(u*s) ≤ 37*(p*r) := by
  rcases h with ⟨hl,hh,hl',hh'⟩|⟨hl,hh,hl',hh'⟩ <;>
    constructor <;> nlinarith [Nat.mul_le_mul hl hl',Nat.mul_le_mul hh hh']

/-- A doubling row lands between 1.85pr and 1.96pr. -/
theorem double_cell
    (h : (90*r ≤ 100*t ∧ 100*t ≤ 91*r ∧ 210*p ≤ 100*v ∧ 100*v ≤ 211*p) ∨
         (170*r ≤ 100*t ∧ 100*t ≤ 171*r ∧ 111*p ≤ 100*v ∧ 100*v ≤ 112*p) ∨
         (320*r ≤ 100*t ∧ 100*t ≤ 321*r ∧ 60*p ≤ 100*v ∧ 100*v ≤ 61*p)) :
    185*(p*r) ≤ 100*(v*t) ∧ 100*(v*t) ≤ 196*(p*r) := by
  rcases h with ⟨hl,hh,hl',hh'⟩|⟨hl,hh,hl',hh'⟩|⟨hl,hh,hl',hh'⟩ <;>
    constructor <;> nlinarith [Nat.mul_le_mul hl hl',Nat.mul_le_mul hh hh']

theorem link_cells (hp : 0<p) (hr : 0<r)
    (h : a (4*(p*r))*a r ≤ C*(a (2*r)*a (p*r)))
    (hm : 34*(p*r) ≤ 100*m ∧ 100*m ≤ 35*(p*r))
    (hs : 35*(p*r) ≤ 100*(u*s) ∧ 100*(u*s) ≤ 37*(p*r))
    (ht : 185*(p*r) ≤ 100*(v*t) ∧ 100*(v*t) ≤ 196*(p*r))
    (h₁ : Q 3 m ≤ B*Q 3 (3*m))
    (h₂ : Q 5 s ≤ B*Q 5 (u*s)) (h₃ : Q 2 t ≤ B*Q 2 (v*t)) :
    a (5*s)*a (2*t)*a r^2 ≤ B^3*C^2*a (2*r)^2*a s*a t :=
  pair_link hp hr h (by omega) (by omega) (by omega) (by omega) (by omega) h₁ h₂ h₃

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.hundredth_prime
#print axioms SuperGrowth.Triple.link_cells
