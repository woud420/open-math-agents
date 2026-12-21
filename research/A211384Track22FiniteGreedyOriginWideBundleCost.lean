import A211384Track22FiniteGreedyOriginWideBundleFive

/-!
# Charging each deletion only for four companions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

def originBundleCost (K : Finset Nat) (n r : Nat) :=
  ∏ S∈(K.erase r).powersetCard 4,a (n/(∏ t∈insert r S,t))

theorem OriginBundles.cost (o : OriginBundles p z k K) (hp : 3375≤p)
    (hz : 0<z) (hr : r∈K) :
    0<originBundleCost K (p*p*z) r ∧
      originBundleCost K (p*p*z) r≤a (z-1)^((k-1).choose 4) := by
  have h₁ : ∀ S∈(K.erase r).powersetCard 4,0<p*p*z/(∏ t∈insert r S,t) ∧
      p*p*z/(∏ t∈insert r S,t)<z := by
    intro S hs
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hs
    have ht : r∉S := fun h=>Finset.notMem_erase _ _ (hs h)
    apply o.small hp hz
    · exact Finset.insert_subset hr (hs.trans (Finset.erase_subset ..))
    rw [Finset.card_insert_of_notMem ht,hc]
  refine ⟨Finset.prod_pos (fun _ h=>positive (h₁ _ h).1),?_⟩
  have h₂ := Finset.card_powersetCard 4 (K.erase r)
  rw [Finset.card_erase_of_mem hr,o.size] at h₂
  rw [←h₂]
  exact Finset.prod_le_pow_card _ _ _ fun _ h=>term_mono (Nat.le_sub_one_of_lt (h₁ _ h).2)

theorem OriginBundles.cost_dvd (o : OriginBundles p z k K) (hr : r∈K)
    (hd : d∣p*p*z/r)
    (hc : 4<(K.filter (fun s=>d∣p*p*z/s)).card) :
    a d∣originBundleCost K (p*p*z) r := by
  let L := K.filter (fun s=>d∣p*p*z/s)
  have h₁ : r∈L := Finset.mem_filter.mpr ⟨hr,hd⟩
  have h₂ : 4≤(L.erase r).card := by rw [Finset.card_erase_of_mem h₁];exact Nat.le_sub_one_of_lt hc
  obtain ⟨S,hs,hs'⟩ := Finset.exists_subset_card_eq h₂
  have h₃ : S∈(K.erase r).powersetCard 4 :=
    Finset.mem_powersetCard.mpr ⟨hs.trans (Finset.erase_subset_erase _ (Finset.filter_subset ..)),hs'⟩
  apply Nat.dvd_trans _ (Finset.dvd_prod_of_mem (fun S=>a (p*p*z/(∏ t∈insert r S,t))) h₃)
  apply divides
  have h₄ : insert r S⊆L := Finset.insert_subset h₁ (hs.trans (Finset.erase_subset ..))
  have h₅ : insert r S⊆K := h₄.trans (Finset.filter_subset ..)
  apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_mul_left_of_dvd (o.dvd h₅) (p*p))).mpr
  rw [Nat.mul_comm]
  have h₆ := Nat.dvd_mul_left_of_dvd (o.admissible _ hr).2.2.1 (p*p)
  apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans hd (Nat.div_dvd_of_dvd h₆))).mp
  apply origin_bundle_dvd (fun _ h₁ _ h₂=>o.coprime _ (h₅ h₁) _ (h₅ h₂))
  intro t ht
  have h₇ := Nat.dvd_mul_left_of_dvd (o.admissible _ (h₅ ht)).2.2.1 (p*p)
  rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans hd (Nat.div_dvd_of_dvd h₆)),Nat.mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd h₇).mp (Finset.mem_filter.mp (h₄ ht)).2

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.cost
#print axioms A211384Rounding.OriginBundles.cost_dvd
