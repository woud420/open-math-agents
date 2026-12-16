import A211384Dual18Cycle

/-!
# Removing the row at six before choosing a minimal family
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
variable {d p q r x y u v t k : ℕ} {S : Finset ℕ}

def largeRows (d : ℕ) := d.primeFactors.filter fun p => 8≤d/p

theorem small_rows (hd : 2500000<d) (hv : mult 2 d=2) (hw : 2 < mult 2 (d-1))
    (he : ¬Earlier (2*d)) (hp : p∈d.primeFactors) (hl : d/p<8) : d/p=6 := by
  have h₀ := row_pos hp
  have h₁ := Nat.prime_of_mem_primeFactors hp
  have h₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₃ := drop_two (by omega) hv hw
  have h₄ : d/p≠1 := by
    intro hh
    rw [hh,mul_one] at h₂
    exact h₃.2.2.1 p 1 h₁ (by simpa using h₂.symm)
  have h₅ : d/p≠2 ∧ d/p≠4 := by
    have hh (i : ℕ) (hi : i≤1) (hi' : d/p=2*2^i) : False := by
      have eq : d=2*(2^i*p) := by
        rw [←mul_assoc,←hi',mul_comm];exact h₂.symm
      subst d
      apply he
      rw [show 2*(2*(2^i*p))=4*(2^i*p) by omega]
      exact binary_descent h₁ (by omega) (by omega) hv hw
    exact ⟨hh 0 (by decide),hh 1 (by decide)⟩
  by_contra h₆
  have h₇ : (d/p).Prime := by interval_cases d/p <;> first | decide | omega
  have h₈ := h₃.2.2.2 _ _ h₁ h₇ h₂.symm
  rw [←h₂] at h₈
  rcases Nat.prime_two.dvd_mul.mp h₈ with hh|hh
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h₁).mp hh
    rw [←this] at h₂ hl
    omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h₇).mp hh
  omega

theorem strip_six (hd : 2500000<d) (h6 : 6∣d) : a 6∣basis d (largeRows d) := by
  have h₂ : 2∣d := (by decide : 2∣6).trans h6
  have h₃ : 3∣d := (by decide : 3∣6).trans h6
  have hr : 2 ∈ largeRows d :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h₂,by omega⟩,by omega⟩
  have hs : 3 ∈ largeRows d :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h₃,by omega⟩,by omega⟩
  have ht : a 3 ∣ basis d (largeRows d) :=
    (term_dvd ((Nat.dvd_div_iff_mul_dvd h₂).mpr h6)).trans (Finset.dvd_lcm hr)
  have hu : a 2 ∣ basis d (largeRows d) :=
    (term_dvd ((Nat.dvd_div_iff_mul_dvd h₃).mpr h6)).trans (Finset.dvd_lcm hs)
  exact (by decide : a 6 ∣ (a 3).lcm (a 2)).trans (Nat.lcm_dvd ht hu)

theorem stripped (hd : 2500000<d) (hv : mult 2 d=2) (hw : 2 < mult 2 (d-1))
    (he : ¬Earlier (2*d)) (ha : a (2*d)∣t*M d) : Family d t (largeRows d) := by
  obtain ⟨p,q,hp,_,_,hl,_⟩ := joint32 (by omega) hv hw he
  refine ⟨Finset.filter_subset ..,⟨p,Finset.mem_filter.mpr ⟨hp,by omega⟩⟩,?_⟩
  intro r hr
  refine ((full (by omega) ha).cover r (Finset.mem_filter.mp hr).1).trans
    (Nat.mul_dvd_mul_left _ ?_)
  rw [basis_eq (by omega)]
  apply from_cofactors (by omega)
  intro s hs
  by_cases hx : 8≤d/s
  · exact Finset.dvd_lcm (Finset.mem_filter.mpr ⟨hs,hx⟩)
  have h₀ := small_rows hd hv hw he hs (by omega)
  have h₁ := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hs)
  rw [h₀] at h₁ ⊢
  exact strip_six hd h₁

theorem four_option (hl : 8≤x) (hu : mult 2 x=4) :
    x=8 ∨ x=18 ∨ (2500000<x ∧ ¬x.Prime) := by
  by_cases hx : 155≤x
  · refine .inr (.inr ⟨?_,?_⟩)
    · by_contra! h
      have := initial_forty hx h
      rw [mult_eq,hu] at this
      omega
    intro hp
    have := prime_multiple hp (by omega)
    omega
  have ht : ∀ i : Fin 155, 8 ≤ i.val → table5 (2*i.val)/table5 i.val=4 →
      i.val=8 ∨ i.val=18 := by decide +kernel
  unfold mult at hu
  rw [←table_eq (2*x) (by omega) (by omega),←table_eq x (by omega) (by omega)] at hu
  exact (ht ⟨x,by omega⟩ hl hu).imp_right Or.inl

end A211384Dual18
#print axioms A211384Dual18.stripped
#print axioms A211384Dual18.four_option
