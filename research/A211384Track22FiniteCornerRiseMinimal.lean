import A211384Track22FiniteCornerRiseInsert

/-!
# Each row of a minimal violation has its own denominator contribution
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

structure RiseMinimal (p q z m : Nat) (l : Finset Nat) : Prop where
  rows : ∀ i∈l, CornerIndex z i ∧ 1< i
  mult : 0<m
  fails : m*riseFloor p q z l<debtLCM p q l
  prior : ∀ e : Finset Nat, e ⊂ l → debtLCM p q e ≤ m*riseFloor p q z e

theorem rise_minimum (hl : ∀ i∈l, CornerIndex z i ∧ 1< i)
    (hm : 0<m) (hf : m*riseFloor p q z l<debtLCM p q l) :
    ∃ e⊆l, RiseMinimal p q z m e := by
  let P := fun n=>∃ e : Finset Nat, e⊆l ∧ e.card=n ∧ m*riseFloor p q z e<debtLCM p q e
  have hv : ∃ n, P n := ⟨_,l,Finset.Subset.refl _,rfl,hf⟩
  obtain ⟨_,⟨e,he,rfl,hg⟩,ht⟩ := least_of_exists hv
  refine ⟨e,he,fun _ hi=>hl _ (he hi),hm,hg,?_⟩
  intro s hs
  apply Nat.le_of_not_lt
  intro hh
  exact ht _ (Finset.card_lt_card hs) ⟨s,Finset.Subset.trans hs.1 he,rfl,hh⟩

theorem RiseMinimal.used (h : RiseMinimal p q z m l) : l.Nonempty := by
  by_contra! he
  have ht := h.fails
  rw [he,riseFloor,debtLCM,Finset.lcm_empty,Finset.lcm_empty,Nat.mul_one] at ht
  exact Nat.not_le_of_gt ht h.mult

theorem RiseMinimal.each (h : RiseMinimal p q z m l) (hp : 0<p) (hq : 0<q)
    (hi : i∈l) : RiseCollision p q z i (l.erase i) := by
  have hv := h.prior _ (Finset.erase_ssubset hi)
  have hh := h.fails
  have ht := (h.rows _ hi).1.1
  rw [←Finset.insert_erase hi,rise_insert_lcm hp hq ht,rise_insert_debt hp ht,
    Nat.mul_left_comm m] at hh
  exact Nat.lt_of_not_ge fun he=>Nat.not_le_of_gt hh (Nat.mul_le_mul he hv)

end A211384Rounding
#print axioms A211384Rounding.rise_minimum
#print axioms A211384Rounding.RiseMinimal.used
#print axioms A211384Rounding.RiseMinimal.each
