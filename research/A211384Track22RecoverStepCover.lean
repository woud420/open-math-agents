import A211384Track22RecoverStepMiss

/-!
# Cover prime inputs using the missed set and disjoint jump counts
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {N J D M : ℕ} {α : Type} {S : Finset α} {K L : α → ℕ}

structure StepScale (k l J d b w N : ℕ) : Prop where
  left : 0 < l
  inner : J*l + 12*l ≤ J*k
  outer : k*N ≤ l*(N+d)
  width : k*N ≤ w
  top : ∀ p, p.Prime → p ∣ k → p ≤ b
  bottom : ∀ p, p.Prime → p ∣ l → p ≤ b

def fitted (k l J N : ℕ) :=
  N.primesLE.filter fun p => 3 ≤ p ∧ stepHit k l J p ∧ a (k*p/l) < 2*a p

theorem StepScale.control (h : StepScale k l J d b w N)
    (hj : 12 ≤ J) (hc : ScaleCap b r w) (hr : 0 < r) :
    #(fitted k l J N) ≤ (k+l)*(r*Nat.log 2 (a w)+r) := by
  have hl := h.left
  have hk : 0 < k := by
    have := h.inner
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.mul_zero] at this
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.add_le_add
    (Nat.card_divisors_le_self k) (Nat.card_divisors_le_self l)))
  apply step_fit_count (f:=fun p => k*p/l) hc hr hk hl h.top h.bottom
  intro p hp
  obtain ⟨ha,hp',hh,ht⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := Nat.mem_primesLE.mp ha
  obtain ⟨hv,hu,hg⟩ := step_residue hj hl h.inner hh
  exact ⟨hp',(Nat.mul_le_mul_left _ hx).trans h.width,prime_step (prime_iff.mpr hy) hp',
    by have := Nat.mod_le (k*p/l) 12;omega,hu,hg,ht,dilated_step hv⟩

theorem StepScale.band (h : StepScale k l J d b w N)
    (hp : p ≤ N) : k*p/l ≤ p+d := by
  have hh := h.outer
  rcases le_or_gt k l with hu|hu
  · exact le_trans (Nat.div_le_of_le_mul (Nat.mul_le_mul_right p hu)) (Nat.le_add_right ..)
  have hb := Nat.mul_le_mul_right (N-p) hu.le
  rw [Nat.mul_sub,Nat.mul_sub] at hb
  have hx := Nat.mul_le_mul_left k hp
  have hy := Nat.mul_le_mul_left l hp
  rw [Nat.mul_add] at hh
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_add]
  omega

theorem prime_cover (hx : ∀ i ∈ S, StepScale (K i) (L i) J d b w N)
    (hw : N+d ≤ w) (hn : ¬N.Prime) :
    N.primesLE ⊆ range 3 ∪ unfitted S K L J N ∪ bandHeavy N w d 1 ∪
      S.biUnion (fun i => fitted (K i) (L i) J N) := by
  intro p hp
  obtain ⟨hp',hu⟩ := Nat.mem_primesLE.mp hp
  simp only [mem_union,mem_range]
  by_cases h₁ : p < 3
  · exact .inl (.inl (.inl h₁))
  by_cases h₂ : 2*a p ≤ a (p+d)
  · exact .inl (.inr (mem_filter.mpr ⟨mem_Icc.mpr (by omega),by simpa using h₂,by omega⟩))
  by_cases he : ∃ i ∈ S, stepHit (K i) (L i) J p
  · obtain ⟨i,hi,hh⟩ := he
    have := term_mono ((hx i hi).band hp')
    exact .inr (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hp,by omega,hh,by omega⟩⟩)
  have hn' : p < N := lt_of_le_of_ne hp' (by rintro rfl; contradiction)
  refine .inl (.inl (.inr (mem_filter.mpr ⟨mem_range.mpr hn',sum_eq_zero ?_⟩)))
  intro i hi
  exact if_neg (fun h' => he ⟨i,hi,h'⟩)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepScale.control
#print axioms A211384Rounding.LastFall.StepScale.band
#print axioms A211384Rounding.LastFall.prime_cover
