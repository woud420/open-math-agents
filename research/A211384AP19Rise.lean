import A211384AP19Count
import A211384Dyn19Growth
import A211384Edge18Least

/-!
# Uniform growth at ratio twelve fifths from the prime certificate
-/
namespace A211384AP19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}


theorem rise (h : window 0 13000) {m n : ℕ} (hm : 155 ≤ m) (hn : 12*m ≤ 5*n) :
    6*a m < a n := by
  rcases le_total m (2^127) with hf|hf
  · exact A211384Dyn19.growth hm hf (by omega)
  obtain ⟨f,hf'⟩ := supply h hf (k:=3) (by decide)
  have good (i : Fin 3) : A211384Dyn19.Good (f i) ∧ m<f i ∧ 2*f i<n := by
    obtain ⟨hp,hl,hu,hr⟩ := hf' i
    exact ⟨⟨hp,by omega,by omega⟩,hl,by omega⟩
  obtain ⟨ha,hl,_⟩ := good 0
  obtain ⟨hb,_,_⟩ := good 1
  obtain ⟨hc,_,hu⟩ := good 2
  have h₁ := f.strictMono (by decide : (0 : Fin 3)<1)
  have h₂ := f.strictMono (by decide : (1 : Fin 3)<2)
  by_contra! hh
  have hg (j : Fin 3) : a (2*f j)=3*a (f j) ∧ a (2*(f j-1)) ≤ 2*a (f j-1) := by
    obtain ⟨h₀,h₃,h₄⟩ := good j
    exact A211384Dyn19.gap h₀ (by omega) (by have := increasing h₃;have := increasing h₄;omega)
  obtain ⟨hx,_⟩ := hg 0
  obtain ⟨hy,hy'⟩ := hg 1
  obtain ⟨hz,hz'⟩ := hg 2
  have := increasing hl
  have := increasing (show f 1-1<f 1 by omega)
  have := increasing (show f 2-1<f 2 by omega)
  have := increasing.monotone (show 2*f 0≤2*(f 1-1) by omega)
  have := increasing.monotone (show 2*f 1≤2*(f 2-1) by omega)
  have := increasing hu
  omega

end A211384AP19
#print axioms A211384AP19.rise
