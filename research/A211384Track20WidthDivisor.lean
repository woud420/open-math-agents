import A211384Track20Width
import A211384Aligned24Residue

/-!
# Restrictions at the two ends of an aligned prime gap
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
open A211384Reflect19
variable {l V : ℕ}

theorem width_exact (h : Aligned n p q l V) (he : ¬Decrease n) :
    a (p-1)=V*a (q-p) ∧ a (q-1)=(V+1)*a (q-p) ∧
      a (p-1)+a (q-p)=a (p-1+(q-p)) := by
  have h₀ := h.order
  have h₁ := h.odd
  obtain ⟨_,hs,ht⟩ := h.grid_split he
  refine ⟨by rw [h.cofactor.1,mult_eq,hs],by rw [h.cofactor.2.1,mult_eq,ht],?_⟩
  rw [show p-1+(q-p)=q-1 by omega]
  exact (long_gap h he).2.2.2

theorem width_remainder (h : Aligned n p q l V) (he : ¬Decrease n)
    (hy : q-p<y) (hnd : ¬ y∣q-1)
    (hd : a (q-p)<Nat.gcd (V*a (q-p)) (a y) ∨
      a (q-p)<Nat.gcd ((V+1)*a (q-p)) (a y)) :
    (p-1)%y+(q-p)<y := by
  obtain ⟨hp,hq,hs⟩ := width_exact h he
  rw [←hp,←hq] at hd
  rcases hd with hd|hd
  · exact Aligned.short_residue hs hy hd
  have hx := h.order
  have h₀ := h.odd
  by_contra! hh
  let i := p-1+(y-(p-1)%y)
  have hz := Nat.mod_lt (p-1) (show 0<y by omega)
  have hi : p-1< i ∧ i≤q-1 := by unfold i;omega
  have h₁ : y∣i := by
    refine ⟨(p-1)/y+1,?_⟩
    have := Nat.mod_add_div (p-1) y
    unfold i;rw [mul_add,mul_one];omega
  by_cases hx' : i=q-1
  · have h₂ : y∣q-1 := hx' ▸ h₁
    exact hnd h₂
  have h₂ := increasing hi.1
  have h₃ := increasing (show i<q-1 by omega)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) (Nat.dvd_sub
    (Nat.gcd_dvd_left (a (q-1)) (a y)) ((Nat.gcd_dvd_right _ _).trans (term_dvd h₁)))
  have := (long_gap h he).2.2.2
  omega

end A211384Track20
#print axioms A211384Track20.width_exact
#print axioms A211384Track20.width_remainder
