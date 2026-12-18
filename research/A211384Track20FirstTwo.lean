import A211384Track20FirstBoth

/-!
# Every pair of primes larger than the next base forces a jump within two steps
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
theorem fit_two (hx : 3<x) (hp : x≤p) (hq : x≤q) (hz : x=z+2) :
    ∃ i y : ℕ, 0< i ∧ 0<y ∧ (¬2∣p → ¬2∣i) ∧
      p*z≤ i*x ∧ q*z≤y*x ∧ i*y*x<p*q*z := by
  let u := p/x
  let v := 2*q/x
  have hu : 1≤u := Nat.div_pos hp (by omega)
  have hv : 2≤v := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hu₀ := Nat.div_add_mod p x
  have hv₀ := Nat.div_add_mod (2*q) x
  have hu₁ := Nat.mod_lt p (by omega : 0<x)
  have hv₁ := Nat.mod_lt (2*q) (by omega : 0<x)
  change x*u+_=p at hu₀
  change x*v+_=2*q at hv₀
  have hu₂ := Nat.mul_le_mul_right u hx
  have hv₂ := Nat.mul_le_mul_right v hx
  let i := p-2*u
  let y := q-v
  have hi : p=i+2*u := by unfold i;omega
  have hy : q=y+v := by unfold y;omega
  have hi₀ : 0< i := by omega
  have hy₀ : 0<y := by omega
  refine ⟨i,y,hi₀,hy₀,by omega,?_,?_,?_⟩
  · subst x
    linarith only [congrArg (fun w => w*(z+2)) hi,hu₀,Nat.zero_le (p%(z+2))]
  · subst x
    linarith only [congrArg (fun w => w*(z+2)) hy,hv₀,Nat.zero_le (2*q%(z+2))]
  have hs := Nat.mul_lt_mul_of_pos_right hu₁ (show 0<2*z by omega)
  have hr := (Nat.mul_le_mul_left (p%x) (show 2*q%x≤2*z by omega)).trans_lt hs
  have ht := Nat.mul_le_mul_left (x*z) (show 2≤u*v by
    simpa using Nat.mul_le_mul hu hv)
  rw [show x*z*2=x*(2*z) by ring] at ht
  have hw := hr.trans_le ht
  have h₁ := congrArg (fun w => w*(2*q%x)) hu₀
  have h₂ := congrArg (fun w => p*w) hv₀
  have h₃ := congrArg (fun w => x*u*w) hv₀
  have h₄ := congrArg (fun w => w*y*x) hi
  have h₅ := congrArg (fun w => p*w*x) hy
  have h₆ := congrArg (fun w => 2*u*w*x) hy
  subst x
  linarith only [hw,h₁,h₂,h₃,h₄,h₅,h₆]

theorem First.two (h : First p q z) (hp : z+1<p) (hq : z+1<q) :
    factorG p q z*a z<(factorG p q z-1)*a (z+2) := by
  have hz := h.hz
  have ho := h.hp.eq_two_or_odd
  obtain ⟨i,y,hi,hy,ho',ha,hb,hu⟩ := fit_two (by omega : 3<z+2) hp hq rfl
  exact (h.right (by omega) hi hy (.inl (ho' (by omega))) hu ha hb).2

end A211384Track20
#print axioms A211384Track20.fit_two
#print axioms A211384Track20.First.two
