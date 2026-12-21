import A211384Track22FiniteGreedyOriginWideTallSheet

/-!
# Every tall divisor belongs to at most four rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S : Finset Nat}

theorem OriginBundles.tall_count (o : OriginBundles p z k K) (hp : 3375≤p)
    (hz : 0<z) (hl : z≤d) :
    (K.filter (fun s=>d∣p*p*z/s)).card≤4 := by
  by_contra! h
  obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq h
  have h₅ : S⊆K := hs.trans (Finset.filter_subset ..)
  obtain ⟨hv,hu⟩ := o.small hp hz h₅ hc
  apply Nat.not_lt_of_ge hl
  apply lt_of_le_of_lt _ hu
  apply Nat.le_of_dvd hv
  apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_mul_left_of_dvd (o.dvd h₅) (p*p))).mpr
  rw [Nat.mul_comm]
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  have hd := (Finset.mem_filter.mp (hs hr)).2
  have h₆ := Nat.dvd_mul_left_of_dvd (o.admissible _ (h₅ hr)).2.2.1 (p*p)
  apply (Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans hd (Nat.div_dvd_of_dvd h₆))).mp
  apply origin_bundle_dvd (fun _ h₁ _ h₂=>o.coprime _ (h₅ h₁) _ (h₅ h₂))
  intro t ht
  have h₇ := Nat.dvd_mul_left_of_dvd (o.admissible _ (h₅ ht)).2.2.1 (p*p)
  rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans hd (Nat.div_dvd_of_dvd h₆)),Nat.mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd h₇).mp (Finset.mem_filter.mp (hs ht)).2

theorem OriginBundles.tall_image (o : OriginBundles p z k K) (hp : 3375≤p)
    (hz : 0<z) (hs : S⊆K) {f : Nat→Nat}
    (hv : ∀ r∈S,z≤f r ∧ f r∣p*p*z/r) :
    S.card≤4*(S.image f).card := by
  apply Finset.card_le_mul_card_image
  intro d hd
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hd
  apply le_trans _ (o.tall_count hp hz (hv _ hr).1)
  apply Finset.card_le_card
  intro s h
  obtain ⟨h,he⟩ := Finset.mem_filter.mp h
  exact Finset.mem_filter.mpr ⟨hs h,he ▸ (hv _ h).2⟩

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.tall_count
#print axioms A211384Rounding.OriginBundles.tall_image
