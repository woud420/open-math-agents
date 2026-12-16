import A211384SuperTripleRatio
import A211384SuperTriplePlateauMoreBasic

/-!
# Quotient falls between prime bases at arbitrary intermediate scales
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Interior

variable {n m u v w i j k K b c : ℕ}

def Fall (n p b c C : ℕ) : Prop :=
  b < c ∧ n < p*b ∧ p*c < 2*n ∧ C*Q p c < Q p b

theorem compare (hv : Q 2 n = 2) (ho : b<c)
    (hl : n<p*b) (hu : p*c<2*n) (h : 2*C*a b < a c) :
    Fall n p b c C := by
  refine ⟨ho,hl,hu,?_⟩
  have h₁ := increasing hl
  have h₂ := increasing hu
  rw [←mul_Q 2 n,hv] at h₂
  have h₃ := h₂.trans (Nat.mul_lt_mul_of_pos_left h₁ (by decide))
  have h₄ := Nat.mul_le_mul_left (Q p c) h.le
  rw [mul_Q] at h₄
  rw [←mul_Q p b] at h₃
  apply Nat.lt_of_mul_lt_mul_left (a := 2*a b)
  convert h₄.trans_lt h₃ using 1 <;> ring

/-- Two bands of base indices. All choices in the applicable band work. -/
def Band (n x p C i j : ℕ) : Prop :=
  ∀ b c, i*x ≤ 10*b → 10*b ≤ (i+1)*x → j*x ≤ 10*c → 10*c ≤ (j+1)*x →
    Fall n p b c C

theorem first_band (hv : Q 2 n = 2) (hn₀ : 0<n) (hx : 0<x) (hn : n ≤ x*y)
    (hn' : 100*(x*y) ≤ 101*n) (hp : 2100*y ≤ 2000*p) (hp' : 2000*p ≤ 2101*y)
    (hh : 2*C*a (11*x/10) < a (17*x/10)) :
    Band n x p C 10 17 := by
  intro b c hb hb' hc hc'
  apply compare hv (by omega)
  · have := Nat.mul_le_mul hp hb
    nlinarith only [this,hn,hn₀]
  · have := Nat.mul_le_mul hp' hc'

    nlinarith only [this,hn',hn₀]
  exact (Nat.mul_le_mul_left _ (increasing.monotone (by omega : b ≤ 11*x/10))).trans_lt
    (hh.trans_le (increasing.monotone (by omega)))

theorem second_band (hv : Q 2 n = 2) (hn₀ : 0<n) (hx : 0<x) (hn : n ≤ x*y)
    (hn' : 100*(x*y) ≤ 101*n) (hp : 1280*y ≤ 2000*p) (hp' : 2000*p ≤ 1281*y)
    (hh : 2*C*a (17*x/10) < a (29*x/10)) :
    Band n x p C 16 29 := by
  intro b c hb hb' hc hc'

  apply compare hv (by omega)
  · nlinarith only [Nat.mul_le_mul hp hb,hn,hn₀]
  · nlinarith only [Nat.mul_le_mul hp' hc',hn',hn₀]
  exact (Nat.mul_le_mul_left _ (increasing.monotone (by omega : b ≤ 17*x/10))).trans_lt
    (hh.trans_le (increasing.monotone (by omega)))

end Interior

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Interior.first_band
#print axioms SuperGrowth.Triple.Interior.second_band
