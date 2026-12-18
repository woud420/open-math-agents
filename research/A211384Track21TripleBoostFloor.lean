import A211384Track21TripleBoost
import A211384Track21TripleProduct

/-!
# An enlarged lower bound for all sufficiently large primes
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


theorem fit_31 (hp : 163≤p) (hq : p≤q) (hz : 142643≤z) :
    ∃ i y t : ℕ, 0< i ∧ ¬2∣i ∧ 0<y ∧ q*z≤ i*t ∧ p*z≤y*(3*t) ∧
      i*y*(3*t)<q*p*z ∧ 10*(3*t)≤31*z := by
  obtain ⟨i,hi,ho,ha,hb⟩ := odd_round (by decide : 0<1033) (1000*q)
  obtain ⟨y,hy,hc,hd⟩ := triple_cover (by decide : 0<3099) (by omega : 0<1000*p)
  let t := z+z/30
  have ht : 1033*z≤1000*t := by unfold t;omega
  have ht' : 10*(3*t)≤31*z := by unfold t;omega
  refine ⟨i,y,t,hi,ho,hy,?_,?_,?_,ht'⟩
  · have h₁ := Nat.mul_le_mul_right z ha
    have h₂ := Nat.mul_le_mul_left i ht
    linarith only [h₁,h₂]
  · have h₁ := Nat.mul_le_mul_right z hc
    have h₂ := Nat.mul_le_mul_left y ht
    linarith only [h₁,h₂]
  have h₁ := Nat.mul_le_mul hb.le hd.le
  have h₂ := Nat.mul_le_mul (show 163≤q by omega) hp
  have h₃ := Nat.mul_le_mul_right p (show 163≤q by omega)
  have h₄ := Nat.mul_le_mul_left q hp
  have h₅ : 31*(i*y)<10*(q*p) := by linarith only [h₁,h₂,h₃,h₄]
  have h₆ := Nat.mul_lt_mul_of_pos_right h₅ (by omega : 0<z)
  have h₇ := Nat.mul_le_mul_left (i*y) ht'
  linarith only [h₆,h₇]

set_option exponentiation.threshold 5000 in
theorem First.boost_floor (h : First p q z) (hp : 163≤p) (hq : p≤q) :
    1250000<z := by
  by_contra! hh
  have hz := h.five_floor (by omega) hq
  obtain ⟨i,y,t,hi,ho,hy,ha,hb,hc,hd⟩ := fit_31 hp hq hz
  have hl := (by decide : 19470000≤163*142643).trans ((Nat.mul_le_mul (hp.trans hq) hz).trans ha)
  have ht := Nat.lt_of_mul_lt_mul_left
    (show i*0< i*t by rw [mul_zero];omega)
  have h₁ := (h.swap.dilate (by omega) hi hy (.inl ho) hc ha hb rfl).1
  have h₂ : 3*(i*t)<q*p*z := by
    apply lt_of_le_of_lt _ hc
    rw [show i*y*(3*t)=y*(3*(i*t)) by ring]
    exact Nat.le_mul_of_pos_left _ hy
  have h₃ := Nat.mul_le_mul_right (a z) (boosted_late h.swap.prior h₂.le hl).le
  exact (h₃.trans_lt h₁).not_ge (boosted_early (by omega) hh hd)

theorem First.boost_general (h : First p q z) (hp : 163≤p) (hq : 163≤q) :
    1250000<z := by
  rcases le_total p q with hl|hl
  · exact h.boost_floor hp hl
  exact h.swap.boost_floor hq hl

end A211384Track20
#print axioms A211384Track20.fit_31
#print axioms A211384Track20.First.boost_floor
#print axioms A211384Track20.First.boost_general
