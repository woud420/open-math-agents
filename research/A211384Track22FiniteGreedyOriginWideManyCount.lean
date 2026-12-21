import A211384Track22FiniteGreedyOriginWideManyMinimal

/-!
# One common prime power on an antichain of earlier greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L V : Finset Nat}

def OriginManyPack (n b k : Nat) :=
  ∃ t w,∃ T : Finset Nat,Nat.Prime t ∧ 0<w ∧ b<t^w ∧ k<T.card ∧
    (∀ d∈T,0<d ∧ d<n ∧ d∣n ∧ t^w∣multiplier d) ∧
    (∀ d∈T,∀ e∈T,d∣e → d=e)

theorem origin_many_select (hl : ∀ r∈L,0<r ∧ r<n ∧ r∣n)
    (hv : V⊆L) (hk : 2*k<V.card)
    (hh : ∀ r∈V,∃ d,OriginMinimal L q d ∧ d∣r) :
    ∃ T : Finset Nat,k<T.card ∧ (∀ d∈T,0<d ∧ d<n ∧ d∣n ∧ q∣multiplier d) ∧
      (∀ d∈T,∀ e∈T,d∣e → d=e) := by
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
      Nat.dvd_trans h₅ h₃,h₄.1.2.2⟩
  intro d hd e he hh
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp he
  exact Nat.le_antisymm (Nat.le_of_dvd (hf _ hs).1.1.1 hh)
    ((hf _ hs).1.2 _ (hf _ hr).1.1 hh)

end A211384Rounding
#print axioms A211384Rounding.origin_many_select
