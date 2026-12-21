import A211384Track22FiniteGreedyOriginWideDebtBudget

/-!
# Selecting incomparable sources while avoiding the lower divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L V : Finset Nat}

def OriginOuterMinimal (L : Finset Nat) (x q u : Nat) :=
  OriginEligible L q u ∧ ¬u∣x ∧ ∀ v,OriginEligible L q v → ¬v∣x → v∣u → u≤v

theorem origin_outer_minimal (hh : OriginEligible L q u) (hx : ¬u∣x) (hd : u∣r) :
    ∃ v,OriginOuterMinimal L x q v ∧ v∣r := by
  classical
  have h₁ : ∃ v,OriginEligible L q v ∧ ¬v∣x ∧ v∣r := ⟨u,hh,hx,hd⟩
  obtain ⟨h₂,h₃,h₄⟩ := Nat.find_spec h₁
  exact ⟨_,⟨h₂,h₃,fun _ he hm h=>Nat.find_min' h₁ ⟨he,hm,Nat.dvd_trans h h₄⟩⟩,h₄⟩

theorem origin_outer_select (hl : ∀ r∈L,0<r ∧ r<n ∧ r∣n)
    (hv : V⊆L) (hk : 2*k<V.card)
    (hh : ∀ r∈V,∃ d,OriginOuterMinimal L x q d ∧ d∣r) :
    OriginOuterCommon n x k q := by
  classical
  choose! f hf using hh
  have hc : V.card≤2*(V.image f).card := by
    apply Finset.card_le_mul_card_image
    intro d hd
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
    apply le_trans _ (origin_many_few (hf _ hr).1.1.2.1)
    apply Finset.card_le_card
    intro s hs
    obtain ⟨hs,he⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hv hs,he ▸ (hf _ hs).2⟩
  refine ⟨V.image f,by omega,?_,?_⟩
  · intro d hd
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨h₁,h₂,h₃⟩ := hl _ (hv hr)
    obtain ⟨h₄,h₅⟩ := hf _ hr
    exact ⟨h₄.1.1,lt_of_le_of_lt (Nat.le_of_dvd h₁ h₅) h₂,
      Nat.dvd_trans h₅ h₃,h₄.2.1,h₄.1.2.2⟩
  intro d hd e he hh
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
  exact Nat.le_antisymm (Nat.le_of_dvd (hf _ hs).1.1.1 hh)
    ((hf _ hs).1.2.2 _ (hf _ hr).1.1 (hf _ hr).1.2.1 hh)

end A211384Rounding
#print axioms A211384Rounding.origin_outer_minimal
#print axioms A211384Rounding.origin_outer_select
