import A211384Track21RatioStep
import A211384Track21Far
import A211384Track21TripleMillionFive
import A211384Track21TriplePowerFinal

/-!
# An earlier decrease with no earlier exception must pass all rounding tests
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


/-- The final composite at or before z. -/
def lastComposite (z : ℕ) := if z.Prime then z-1 else z

theorem lastComposite_spec (hz : 27≤z) :
    26≤lastComposite z ∧ lastComposite z≤z ∧ ¬(lastComposite z).Prime := by
  unfold lastComposite
  split
  · rename_i hp
    have := hp.eq_two_or_odd
    refine ⟨by omega,by omega,fun hh => ?_⟩
    have := hh.eq_two_or_odd
    omega
  exact ⟨by omega,le_rfl,by assumption⟩

theorem First.last_descent (h : First p q z) (hz : 27≤z) (hd : d∣a (lastComposite z))
    (hf : ¬stepFits p q z (factorG p q z) (fromStep (lastComposite z) d z)) :
    Bad (lastComposite z) ∧ Earlier (p*q*z) := by
  obtain ⟨hi,hl,hc⟩ := lastComposite_spec hz
  exact h.step_descent hi hc hl hd hf

theorem First.all_steps (h : First p q z) (hl : p*q*z<N) (hn : ¬Earlier N)
    (hi : 26≤ i) (hc : ¬i.Prime) (hu : i≤z) (hd : d∣a i) :
    stepFits p q z (factorG p q z) (fromStep i d z) := by
  by_contra hh
  obtain ⟨_,j,hj,hb⟩ := h.step_descent hi hc hu hd hh
  exact hn ⟨j,hj.trans hl,hb⟩

theorem residual_decrease (he : Decrease N) (hn : ¬Earlier N) :
    ∃ p q z, First p q z ∧ p≤q ∧ p*q*z<N ∧ 105105≤z ∧ 5000000<q*z ∧
      (p=5 → 350000<z) ∧ (∀ i : ℕ, z=q^i → 1250000<z) ∧
      (∀ i d : ℕ, 26≤ i → ¬i.Prime → i≤z → d∣a i →
        stepFits p q z (factorG p q z) (fromStep i d z)) := by
  obtain ⟨r,s,z,h,hl,hz,_⟩ := strong_iff.mp he
  obtain ⟨p,q,h,ho,hl⟩ : ∃ p q, First p q z ∧ p≤q ∧ p*q*z<N := by
    rcases le_total r s with ho|ho
    · exact ⟨r,s,h,ho,hl⟩
    exact ⟨s,r,h.swap,ho,by rwa [mul_comm s r]⟩
  refine ⟨p,q,z,h,ho,hl,hz,h.far ho,?_,?_,fun _ _ hi hc hu hd =>
    h.all_steps hl hn hi hc hu hd⟩
  · rintro rfl
    exact h.five_unconditional ho
  intro i hi
  subst z
  exact h.power_final ho

theorem decrease_last_descent (he : Decrease N)
    (ht : ∀ p q z, First p q z → p≤q → p*q*z<N → 105105≤z → 5000000<q*z →
      (p=5 → 350000<z) → (∀ i : ℕ, z=q^i → 1250000<z) →
      ∃ d, d∣a (lastComposite z) ∧
        ¬stepFits p q z (factorG p q z) (fromStep (lastComposite z) d z)) : Earlier N := by
  by_contra hn
  obtain ⟨p,q,z,h,ho,hl,hz,hw,hf,hp,ha⟩ := residual_decrease he hn
  obtain ⟨d,hd,hb⟩ := ht p q z h ho hl hz hw hf hp
  obtain ⟨hi,hu,hc⟩ := lastComposite_spec (by omega : 27≤z)
  exact hb (ha _ d hi hc hu hd)

end A211384Track20
#print axioms A211384Track20.lastComposite_spec
#print axioms A211384Track20.First.last_descent
#print axioms A211384Track20.First.all_steps
#print axioms A211384Track20.residual_decrease
#print axioms A211384Track20.decrease_last_descent
