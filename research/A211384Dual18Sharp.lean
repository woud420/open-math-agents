import A211384Dual18Ladder

/-!
# If no pair grows sevenfold, every complementary factor exceeds 2500000
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t : ℕ} {S : Finset ℕ}

theorem Six.excludes (h : Six d d.primeFactors) (hp : p∈d.primeFactors)
    (he : d/p=15 ∨ d/p=21) : False := by
  have h₀ : mult 2 (d/p)=6 ∧ 3∣d/p ∧ ¬24∣a (d/p) := by
    rcases he with hx|hx <;> rw [hx] <;> decide +kernel
  have h₁ := Nat.prime_of_mem_primeFactors hp
  have h₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₃ : 3∣d := h₀.2.1.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp))
  have h₄ : d.primeFactors.card ≤ 3 := by
    have hd : 0<d/p := row_pos hp
    have hh := Nat.primeFactors_mul h₁.ne_zero hd.ne'
    rw [h₂,h₁.primeFactors] at hh
    rw [hh]
    have h₅ := Finset.card_union_le ({p} : Finset ℕ) (d/p).primeFactors
    rw [Finset.card_singleton] at h₅
    have h₆ : (d/p).primeFactors.card=2 := by
      rcases he with hx|hx <;> rw [hx] <;> decide +kernel
    omega
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk,hl⟩ := h.ladder
  have h₅ : i≠p := fun hh => by have := hl.qx;rw [hh] at this;omega
  have h₆ : j≠p := fun hh => by have := hl.qy;rw [hh] at this;omega
  have h₇ : k=p := by
    by_contra hne
    have ht : ({i,j,k,p} : Finset ℕ) ⊆ d.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with hx|hx|hx|hx <;> subst x <;> assumption
    have hc := Finset.card_le_card ht
    simp [hij,hik,hjk,h₅,h₆,hne] at hc
    omega
  subst k
  have h₈ (x : ℕ) (hx : x∈d.primeFactors) (hx' : x≠3) : 3∣d/x := by
    have hz := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hx)
    have h₉ : 3∣x*(d/x) := by rw [hz];exact h₃
    exact (Nat.prime_three.dvd_mul.mp h₉).resolve_left fun hh =>
      hx' ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hx)).mp hh).symm
  have h₉ := hl.eight_dvd (row_pos hi) (row_pos hj) (row_pos hp)
    (by by_cases hh : i=3
        · exact .inr (h₈ j hj (by omega))
        exact .inl (h₈ i hi hh))
  have h₁₀ := hl.three_dvd (row_pos hi) (row_pos hp)
  omega

theorem sharp (hf : A211384Jump17.Failure 2 8 4 d)
    (hv : mult 2 d=2) (he : ¬Earlier (2*d)) (hs : ¬Grows d 7) :
    ¬2∣d ∧ Triad d d.primeFactors ∧
      (∀ p∈d.primeFactors, 2500000<d/p ∧
        (mult 2 (d/p)=4 ∨ mult 2 (d/p)=5 ∨ mult 2 (d/p)=6)) ∧
      ∃ p∈d.primeFactors, ∃ q∈d.primeFactors, ∃ r∈d.primeFactors,
        p≠q ∧ p≠r ∧ q≠r ∧ Ladder (d/p) (d/q) (d/r) := by
  obtain ⟨ho,h,h₁,h₂⟩ := odd_seven hf hv he hs
  refine ⟨ho,h₁,?_,h.ladder⟩
  intro p hp
  refine ⟨?_,h.all_rows hp⟩
  exact ((h₂ p hp).resolve_left (fun hh => h.excludes hp (.inl hh))).resolve_left
    (fun hh => h.excludes hp (.inr hh))

end A211384Dual18
#print axioms A211384Dual18.sharp
