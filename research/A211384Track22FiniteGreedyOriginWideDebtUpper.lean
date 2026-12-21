import A211384Track22FiniteGreedyOriginWideDebtImage

/-!
# Aggregate recurrence outside the entire previous prime column
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {L K : Finset Nat}

theorem OriginManyRows.upper (o : OriginManyRows p z i L) (h : Peak p p z)
    (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hi : L.card*L.card+1≤ i) (hk : 0<k) (hl : 8*k≤L.card)
    (hu : ∀ r∈L,a (Nat.gcd r (p*z))^2≤a (p*z)*a (z-1))
    (hb : 0<c) (he : OriginOuterCeiling (p*p*z) (p*z) k c) :
    a (z-1)^(i-(L.card*L.card+1))<c^((p*p*z).log2+1) := by
  by_contra! hn
  let C := fun r=>originOuterCost L z (p*z) r*c^((p*p*z).log2+1)
  have hc : ∀ r∈L,0<C r ∧ C r^2≤a (z-1)^(2*i)*a (p*z) := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := origin_many_cost h.base L r
    have h₃ := positive (Nat.gcd_pos_of_pos_left (p*z) (o.row _ hr).1)
    exact ⟨Nat.mul_pos (Nat.mul_pos h₁ h₃) (Nat.pow_pos hb),
      origin_outer_charge h₂ (hu _ hr) hn hi (positive (by omega))⟩
  obtain ⟨t,ht,h₁⟩ := o.quarter h hz hs hf hh hc (by omega : 0<2*k) (by omega)
  have h₂ := origin_outer_select (q:=t^(c.factorization t+1)) (x:=p*z) o.row
    (Finset.filter_subset ..) h₁ (fun r hr=>o.outer_above h hb (Finset.mem_filter.mp hr).1
      ht (Finset.mem_filter.mp hr).2)
  have h₃ := he t _ ht (Nat.succ_pos _) h₂
  rw [ht.pow_dvd_iff_le_factorization hb.ne'] at h₃
  omega

theorem Peak.origin_outer_total (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p*p<r^3)
    (hk : 0<k) (hl : 8*k≤K.card) (hi : 64*(k*k)+1≤ i) (ha : 24*(i*i)≤p) :
    a (z-1)^(i-(64*(k*k)+1))<originOuterShare (p*p*z) (p*z) k^((p*p*z).log2+1) := by
  obtain ⟨J,hJ,hj⟩ := Finset.exists_subset_card_eq hl
  have o : OriginManyDeletes p z J := origin_many_interval
    (fun _ h₁ _ h₂=>he _ (hJ h₁) _ (hJ h₂)) (fun _ h₁=>hr _ (hJ h₁))
  have hp := h.pair.left.large
  have hz' := lt_of_le_of_lt (Nat.le_mul_of_pos_left p (show 0<p by omega))
    (origin_many_fraction (by omega : 0<z) (by omega : 3≤J.card) o)
  obtain ⟨hL,f⟩ := o.image h hz' (by omega : 0< i) ha
  let L := J.image (fun r=>p*p*z/r)
  have ht : L.card*L.card=64*(k*k) := by unfold L;rw [hL,hj];ring
  rw [←ht]
  apply f.upper h hz hs hf hh (by rw [ht];exact hi) hk (by omega) _
    (origin_outer_share_pos (by positivity) _ _) (origin_outer_share_ceiling _ _ _)
  intro x hx
  obtain ⟨r,h₁,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨h₂,h₃,h₄,h₅⟩ := hr _ (hJ h₁)
  have hv := Nat.mul_pos hk hk
  have hp' := Nat.mul_le_mul (show 65≤ i by omega) (show 65≤ i by omega)
  exact h.origin_outer_small (by omega) hz' h₄ h₂ h₃ h₅

end A211384Rounding
#print axioms A211384Rounding.OriginManyRows.upper
#print axioms A211384Rounding.Peak.origin_outer_total
