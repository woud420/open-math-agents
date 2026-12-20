import A211384Track22FiniteSpanProjectPeak
import A211384Track22FiniteSlotRoot
import A211384Track22FiniteShareAll
import A211384Track22OriginSpanLimit

/-!
# Retaining a square root term in a two-colour cover
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem span_chain_root
    (ho : ∀ i∈l, ∀ j∈l, i<j → 2*i≤j)
    (hi : ∀ i∈l, 6≤ i ∧ 2*i≤z-1) (hl : l.Nonempty) :
    (∏ i∈l,Q 2 i)*a (l.min' hl)≤a (z-1) := by
  have hm := hi _ (l.min'_mem hl)
  apply span_project_chain _ ho (by omega)
  exact fun i he=>⟨Finset.min'_le l i he,(hi i he).2⟩

theorem SpanWidth.root (h : SpanWidth l 2) (hh : SpanSheet z l) (hz : 27≤z)
    (he : a (2*z)=modulus (2*z)) :
    Q 2 z*a (Nat.sqrt z)≤a (z-1)^2 := by
  obtain ⟨f,hf,hg⟩ := h.color (by intro i hi;have := (hh.2 _ hi).1;omega)
  let S := fun i=>l.filter (fun j=>f j=i)
  let P := fun i=>∏ j∈S i,Q 2 j
  have ha : ∀ i∈l,f i∈Finset.range 2 := fun i hi=>Finset.mem_range.mpr (hf i hi)
  have hp : (∏ i∈l,Q 2 i)=P 0*P 1 := by
    rw [←Finset.prod_fiberwise_of_maps_to ha]
    simp [Finset.prod_range_succ,S,P]
  have hs : ∀ i, P i≤a (z-1) ∧ ∀ hm : (S i).Nonempty, P i*a ((S i).min' hm)≤a (z-1) := by
    intro i
    have h₁ : ∀ d∈S i, 6≤d ∧ 2*d≤z-1 := fun d hd=>hh.2 d (Finset.mem_filter.mp hd).1
    have h₂ : ∀ d∈S i, ∀ j∈S i, d<j → 2*d≤j := by
      intro d hd j hj
      obtain ⟨hd,h₃⟩ := Finset.mem_filter.mp hd
      obtain ⟨hj,h₄⟩ := Finset.mem_filter.mp hj
      exact hg _ hd _ hj (h₃.trans h₄.symm)
    refine ⟨?_,fun hm=>span_chain_root h₂ h₁ hm⟩
    have hw := span_project_chain (l:=S i) (b:=1) (z:=z-1)
      (by intro d hd;have := h₁ d hd;omega) h₂ (by omega)
    rwa [show a 1=1 by decide,Nat.mul_one] at hw
  have ht := hh.quot hz he
  rw [hp] at ht
  apply Nat.le_trans (Nat.mul_le_mul_right _ ht)
  rw [Nat.pow_two]
  have hv := term_mono (show Nat.sqrt z≤z-1 by
    have := Nat.sqrt_lt_self (by omega : 1<z);omega)
  by_cases h₀ : (S 0).Nonempty
  · by_cases h₁ : (S 1).Nonempty
    · let d := (S 0).min' h₀
      let i := (S 1).min' h₁
      obtain ⟨hd,hf⟩ := Finset.mem_filter.mp ((S 0).min'_mem h₀)
      obtain ⟨hi,hf'⟩ := Finset.mem_filter.mp ((S 1).min'_mem h₁)
      have hd' : d≠i := fun ht=>by
        change f d=0 at hf
        change f i=1 at hf'
        rw [ht] at hf
        omega
      have hx : 0<z := by omega
      have hu := (hh.1 d).mp hd
      have hw := (hh.1 i).mp hi
      have hb : z≤d*i := by
        rcases Nat.lt_or_gt_of_ne hd' with hl|hl
        · have := tie_gap_pair hx hw hu hl
          rw [Nat.mul_assoc] at this
          omega
        rw [Nat.mul_comm]
        have := tie_gap_pair hx hu hw hl
        rw [Nat.mul_assoc] at this
        omega
      have hr := slot_root_aux (Nat.pos_of_dvd_of_pos hu.dvd hx) (Nat.pos_of_dvd_of_pos hw.dvd hx) hb
      apply Nat.le_trans (Nat.mul_le_mul_left _ hr)
      rw [Nat.mul_mul_mul_comm]
      exact Nat.mul_le_mul ((hs 0).2 h₀) ((hs 1).2 h₁)
    have he : P 1=1 := by simp [P,Finset.not_nonempty_iff_eq_empty.mp h₁]
    rw [he,Nat.mul_one]
    exact Nat.mul_le_mul (hs 0).1 hv
  have he : P 0=1 := by simp [P,Finset.not_nonempty_iff_eq_empty.mp h₀]
  rw [he,Nat.one_mul]
  exact Nat.mul_le_mul (hs 1).1 hv

end A211384Rounding
#print axioms A211384Rounding.span_chain_root
#print axioms A211384Rounding.SpanWidth.root
