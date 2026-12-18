import A211384Track21TripleFourScale

/-!
# A lower bound from rounded multiples of four thirds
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


theorem fit_four_thirds (hp : p.Prime) (hs : 7≤p) (hu : p≤162) (hq : 152≤q) (hz : 142643≤z) :
    ∃ i y t : ℕ, 0< i ∧ ¬2∣i ∧ 0<y ∧ q*z≤ i*t ∧ p*z≤y*(3*t) ∧
      i*y*(3*t)<q*p*z ∧ 3*t≤4*z := by
  obtain ⟨i,hi,ho,ha,hb⟩ := odd_round (by decide : 0<1333) (1000*q)
  let t := z+z/3
  let y := p/4+1
  have ht : 1333*z≤1000*t := by unfold t;omega
  have ht' : 3*t≤4*z := by unfold t;omega
  have h₀ : 4*y≤p+3 := by unfold y;have := hp.eq_two_or_odd;omega
  have h₁ : 0<y := by unfold y;omega
  have h₂ : p+1≤4*y := by unfold y;omega
  have h₃ : 13*(3*y)≤12*p := by
    by_cases hx : 13≤p
    · omega
    have hp' : p=7 ∨ p=11 := by
      by_contra! hh
      have := hp.eq_two_or_odd
      have : p=9 := by omega
      subst p
      revert hp
      decide
    omega
  have h₄ : 1000*p≤3999*y := by
    omega
  refine ⟨i,y,t,hi,ho,h₁,?_,?_,?_,ht'⟩
  · have h₅ := Nat.mul_le_mul_right z ha
    have h₆ := Nat.mul_le_mul_left i ht
    linarith only [h₅,h₆]
  · have h₅ := Nat.mul_le_mul_right z h₄
    have h₆ := Nat.mul_le_mul_left y ht
    linarith only [h₅,h₆]
  have h₅ : 100*i≤77*q := by omega
  have h₆ := Nat.mul_le_mul h₅ h₃
  have h₇ := Nat.mul_le_mul_right z h₆
  have h₈ := Nat.mul_le_mul_left (i*y) ht'
  have h₉ := Nat.mul_pos (Nat.mul_pos (by omega : 0<q) hp.pos) (by omega : 0<z)
  linarith only [h₇,h₈,h₉]

theorem First.four_thirds_floor (h : First p q z) (hp : 7≤p) (hq : p≤q)
    (hl : 152≤q) : 1250000<z := by
  by_cases hu : 163≤p
  · exact h.boost_floor hu hq
  by_contra! hh
  have hz := h.five_floor (by omega) hq
  obtain ⟨i,y,t,hi,ho,hy,ha,hb,hc,hd⟩ := fit_four_thirds h.hp hp (by omega) hl hz
  have hy' := (Nat.mul_le_mul_right z hl).trans ha
  have ht := Nat.lt_of_mul_lt_mul_left (show i*0< i*t by rw [mul_zero];omega)
  have h₁ := (h.swap.dilate (by omega) hi hy (.inl ho) hc ha hb rfl).1
  have h₂ : 3*(i*t)<q*p*z := by
    apply lt_of_le_of_lt _ hc
    rw [show i*y*(3*t)=y*(3*(i*t)) by ring]
    exact Nat.le_mul_of_pos_left _ hy
  have h₃ := long_four h.swap.prior h₂.le (by omega) hh (by omega)
    (by intro;omega) (by intro;omega)
  exact h₁.not_ge ((increasing.monotone hd).trans h₃)

end A211384Track20
#print axioms A211384Track20.fit_four_thirds
#print axioms A211384Track20.First.four_thirds_floor
