import A211384Track20FirstSqueeze

/-!
# Choosing an odd multiplier at the adjacent base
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
theorem fit_adjacent (hx : 1<x) (hp : 2*x≤p) (hq : x≤q) (hz : x=z+1) :
    ∃ i y : ℕ, 0< i ∧ 0<y ∧ (¬2∣p → ¬2∣i) ∧
      p*z≤ i*x ∧ q*z≤y*x ∧ i*y*x<p*q*z := by
  let u := p/(2*x)
  let v := q/x
  have hu : 0<u := Nat.div_pos hp (by omega)
  have hv : 0<v := Nat.div_pos hq (by omega)
  have hu₀ := Nat.div_add_mod p (2*x)
  have hv₀ := Nat.div_add_mod q x
  have hu₁ := Nat.mod_lt p (by omega : 0<2*x)
  have hv₁ := Nat.mod_lt q (by omega : 0<x)
  change 2*x*u+_=p at hu₀
  change x*v+_=q at hv₀
  have hu₂ := Nat.mul_le_mul_right u (show 4≤2*x by omega)
  have hv₂ := Nat.mul_le_mul_right v hx
  let i := p-2*u
  let y := q-v
  have hi : p=i+2*u := by unfold i;omega
  have hy : q=y+v := by unfold y;omega
  have hi₀ : 0< i := by omega
  have hy₀ : 0<y := by omega
  refine ⟨i,y,hi₀,hy₀,by omega,?_,?_,?_⟩
  · rw [hz] at *
    linarith only [congrArg (fun w => w*(z+1)) hi,hu₀,Nat.zero_le (p%(2*(z+1)))]
  · rw [hz] at *
    linarith only [congrArg (fun w => w*(z+1)) hy,hv₀,Nat.zero_le (q%(z+1))]
  have hs := Nat.mul_lt_mul_of_pos_right hu₁ (show 0<z by omega)
  have hr := (Nat.mul_le_mul_left (p%(2*x)) (show q%x≤z by omega)).trans_lt hs
  have ht := Nat.mul_le_mul_left (2*x*z) (show 1≤u*v from Nat.mul_pos hu hv)
  rw [mul_one] at ht
  have hw := hr.trans_le ht

  have h₁ := congrArg (fun w => w*(q%x)) hu₀
  have h₂ := congrArg (fun w => p*w) hv₀
  have h₃ := congrArg (fun w => 2*x*u*w) hv₀
  have h₄ := congrArg (fun w => w*y*x) hi
  have h₅ := congrArg (fun w => p*w*x) hy
  have h₆ := congrArg (fun w => 2*u*w*x) hy
  subst x
  linarith only [hw,h₁,h₂,h₃,h₄,h₅,h₆]

end A211384Track20
#print axioms A211384Track20.fit_adjacent
