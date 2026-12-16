import A211384Dual18Class
import A211384TriOnly

/-!
# The necessary alternatives at the first doubling quotient two
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y u v t C K : ℕ} {S : Finset ℕ}

/-- A pair whose common part grows by at least K, using only
deletions with complementary factor at least eight. -/
def Grows (d K : ℕ) : Prop :=
  ∃ p∈largeRows d, ∃ q∈largeRows d, p≠q ∧ K≤gain (d/p) (d/q)

theorem small_iff : ¬Grows d K ↔ Small d K (largeRows d) := by
  unfold Grows Small
  push Not
  rfl

theorem Obstruction.grows (h : Obstruction d t C S) (ht : 0<t) : Grows d 5 := by
  obtain ⟨p,hp,q,hq,hpq,h₀⟩ := h.large_pair ht
  exact ⟨p,h.large hp,q,h.large hq,hpq,h₀⟩

theorem second_no_growth (hf : A211384Jump17.Failure 2 7 3 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) (hs : ¬Grows d 5) :
    a d=2*M d ∧ mult 2 (d-1)=3 ∧
    (∀ p∈largeRows d, mult 2 (d/p)=3 ∨ mult 2 (d/p)=4) ∧
    ∃ p∈largeRows d, mult 2 (d/p)=4 := by
  have hd := low_double hf.start hv
  rcases first hf hv he with ⟨_,S,h⟩|⟨ha,hw,hh⟩
  · exact (hs (h.grows (by decide))).elim
  have h₀ : Family d 4 (largeRows d) :=
    stripped hd hv (by omega) he (by rw [mult_eq,hv,ha,←mul_assoc];exact dvd_refl _)
  have h₁ := small_iff.mp hs
  have hu := low_rows hf (by decide)
  exact ⟨ha,hw,(fun _ hp => h₀.classify h₁ hu hp),h₀.minimalFour h₁ (Finset.Subset.refl _) hu⟩

theorem odd_six (hf : A211384Jump17.Failure 2 7 3 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) (hs : ¬Grows d 5) :
    ¬2∣d ∧ ∀ p∈d.primeFactors, 2500000<d/p ∧
      (mult 2 (d/p)=3 ∨ mult 2 (d/p)=4) := by
  have hd := low_double hf.start hv
  have hw := hf.prior (d-1) (by omega) (by omega)
  have h₀ := (second_no_growth hf hv he hs).2.2.1
  have ho : ¬2∣d := by
    intro hd'
    have hp : 2∈largeRows d := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd',by omega⟩,by omega⟩
    have := h₀ _ hp
    have hl := half_nine (m:=d/2) (by omega)
      (by rw [Nat.mul_div_cancel' hd'];exact hv) (by rwa [show 4*(d/2)=2*d by omega])
    omega
  refine ⟨ho,?_⟩
  intro p hp
  have hx := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  have hy : ¬2∣d/p := fun hh => ho (hh.trans hx)
  have hb : 8≤d/p := by
    by_contra! hh
    have := small_rows hd hv (by omega) he hp hh
    omega
  have hz := h₀ _ (Finset.mem_filter.mpr ⟨hp,hb⟩)
  refine ⟨?_,hz⟩
  by_contra! hh
  have h₁ : 155≤d/p := by
    by_contra! h'
    have h₂ : ∀ i : Fin 155, 8≤ i.val → ¬2∣i.val → 6≤table5 (2*i.val)/table5 i.val := by
      decide +kernel
    have h₃ := h₂ ⟨d/p,h'⟩ hb hy
    change 6≤table5 (2*(d/p))/table5 (d/p) at h₃
    unfold mult at hz
    rw [←table_eq (2*(d/p)) (by omega) (by omega),
      ←table_eq (d/p) (by omega) (by omega)] at hz
    omega
  have hf' := initial_forty h₁ hh
  rw [mult_eq] at hf'
  rcases hz with hz|hz <;> rw [hz] at hf' <;> omega

theorem first_below_four (hf : A211384Jump17.Failure 2 8 4 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) :
    a d=M d ∧ 2*a (d-1)<a d ∧ Grows d 5 ∧ ∃ S, Obstruction d 2 4 S := by
  obtain ⟨ha,hb,S,hc⟩ := first_case hf hv he
  exact ⟨ha,hb,hc.grows (by decide),S,hc⟩

end A211384Dual18
#print axioms A211384Dual18.first_below_four
#print axioms A211384Dual18.odd_six
