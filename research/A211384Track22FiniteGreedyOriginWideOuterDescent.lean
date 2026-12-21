import A211384Track22FiniteGreedyOriginWideOuterProduct

/-!
# A log-free descent test for the discrepancy outside the first p layer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Peak.origin_outer_product (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p*p<r^3)
    (hk : 4≤k) (hl : k≤K.card) (hi : k*k+1≤ i) (ha : 24*(i*i)≤p) :
    a z^4*a (p*z)^(k-4)*a (z-1)^((2*(i-k*k)-1)*k)<originDebtQ p (p*z)^4 := by
  obtain ⟨J,hJ,hj⟩ := Finset.exists_subset_card_eq hl
  have o : OriginManyDeletes p z J := origin_many_interval
    (fun _ h₁ _ h₂=>he _ (hJ h₁) _ (hJ h₂)) (fun _ h₁=>hr _ (hJ h₁))
  have hp := h.pair.left.large
  have hz' := lt_of_le_of_lt (Nat.le_mul_of_pos_left p (show 0<p by omega))
    (origin_many_fraction (by omega : 0<z) (by omega : 3≤J.card) o)
  obtain ⟨hL,f⟩ := o.image h hz' (by omega : 0< i) ha
  rw [←hj,←hL]
  apply f.column h hz hs hf hh (by rwa [hL,hj]) (by omega)
  intro x hx
  obtain ⟨r,h₁,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h₂,h₃,h₄,h₅⟩ := hr _ (hJ h₁)
  have hv := Nat.mul_le_mul hk hk
  have hp' := Nat.mul_le_mul (show 17≤ i by omega) (show 17≤ i by omega)
  exact h.origin_outer_small (by omega) hz' h₄ h₂ h₃ h₅

theorem Peak.origin_outer_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p*p<r^3)
    (hk : 4≤k) (hl : k≤K.card) (hi : k*k+1≤ i) (ha : 24*(i*i)≤p)
    (hv : originDebtQ p (p*z)^4≤a z^4*a (p*z)^(k-4)*a (z-1)^((2*(i-k*k)-1)*k)) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_le_of_gt
    (h.origin_outer_product hz hs hf hh he hr hk hl hi ha) hv

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_outer_product
#print axioms A211384Rounding.Peak.origin_outer_descent
