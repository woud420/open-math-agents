import A211384Track22RecoverStepProducts

/-!
# Selecting the denominators after fixing a common numerator
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {P U V : Finset ℕ} {Y F G M A B D J N H R c₀ : ℕ}

structure StepSelection (P U : Finset ℕ) (S : Finset (Finset ℕ)) (H F R s : ℕ) : Prop where
  top : U ⊆ P
  length : #U=s
  card : #S=R
  lower : ∀ V ∈ S, V ⊆ P ∧ #V=s
  close : ∀ V ∈ S, stepProd H V ≤ stepProd H U ∧
    F*stepProd H U ≤ F*stepProd H V+stepProd H V
  shared : ∀ V ∈ S, ∀ W ∈ S, U ∩ V = U ∩ W

theorem StepPool.select (h : StepPool P Y b) (hb : b^(H*s) < 2^c₀)
    (hm : c₀*(2*F+1)*(2^s*R) < (#P).choose s) :
    ∃ U S, StepSelection P U S H F R s := by
  have hh (i) (hi : i ∈ P.powersetCard s) :
      0 < stepProd H i ∧ stepProd H i < 2^c₀ := by
    obtain ⟨ha,he⟩ := mem_powersetCard.mp hi
    obtain ⟨hp,hb'⟩ := h.bound ha H
    rw [he] at hb'
    exact ⟨hp,hb'.trans_lt hb⟩
  obtain ⟨T,ht,hl,hc⟩ := step_cluster (stepProd H) hh (by rw [card_powersetCard];exact hm)
  obtain ⟨U,hu,he⟩ := T.exists_max_image (stepProd H)
    (card_pos.mp (Nat.zero_lt_of_lt hl))
  obtain ⟨hu',hs⟩ := mem_powersetCard.mp (ht hu)
  have hf (V) (_ : V ∈ T) : U ∩ V ∈ U.powerset :=
    mem_powerset.mpr inter_subset_left
  obtain ⟨W,hw,hw',hg⟩ := step_fiber (fun V => U ∩ V) hf (by rw [card_powerset,hs];exact hl)
  obtain ⟨S,hs',hs''⟩ := exists_subset_card_eq hw'.le
  have ha : S ⊆ T := hs'.trans hw
  exact ⟨U,S,hu',hs,hs'',fun V hv => mem_powersetCard.mp (ht (ha hv)),
    fun V hv => ⟨he V (ha hv),hc U hu V (ha hv)⟩,
    fun V hv W hw => hg V (hs' hv) W (hs' hw)⟩

variable {S : Finset (Finset ℕ)}

theorem StepSelection.fresh (h : StepSelection P U S H F R s) (hi : V ∈ S)
    {W : Finset ℕ} (hj : W ∈ S) (he : V ≠ W) : ∃ p ∈ W, p ∉ U ∧ p ∉ V := by
  have hl := (h.lower V hi).2
  have hr := (h.lower W hj).2
  obtain ⟨p,hp,hn⟩ := not_subset.mp (show ¬W ⊆ V from
    fun ht => he (eq_of_subset_of_card_le ht (by omega)).symm)
  have hh : p ∉ U := by
    intro hu
    have hx := mem_inter.mpr (show p ∈ U ∧ p ∈ W from ⟨hu,hp⟩)
    rw [h.shared W hj V hi] at hx
    exact hn (mem_inter.mp hx).2
  exact ⟨p,hp,hh,hn⟩

theorem step_choose (hc : s*c+s ≤ n) : c^s ≤ n.choose s := by
  have he := Nat.pow_sub_le_descFactorial n s
  rw [Nat.descFactorial_eq_factorial_mul_choose] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos s)
  refine le_trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)) ?_
  rw [←Nat.mul_pow]
  exact (Nat.pow_le_pow_left (by omega) _).trans he

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.StepPool.select
#print axioms A211384Rounding.LastFall.StepSelection.fresh
#print axioms A211384Rounding.LastFall.step_choose
