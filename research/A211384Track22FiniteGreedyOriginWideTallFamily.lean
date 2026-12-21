import A211384Track22FiniteGreedyOriginWideTallThreshold

/-!
# One prime of a sparse residual carries many independent multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S : Finset Nat}

theorem origin_tall_family {P : Nat→Nat→Prop} (hh : ∀ r∈K,∃ t∈S,P r t)
    (hk : k*S.card<K.card) :
    ∃ t∈S,∃ T⊆K,k<T.card ∧ ∀ r∈T,P r t := by
  classical
  choose! f hf using hh
  have h₁ : K.image f⊆S := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
    exact (hf _ hr).1
  by_contra! h
  apply Nat.not_le_of_gt hk
  apply le_trans _ (Nat.mul_le_mul_left _ (Finset.card_le_card h₁))
  apply Finset.card_le_mul_card_image
  intro t ht
  by_contra! h'
  obtain ⟨r,hr,he⟩ := h t (h₁ ht) _ (Finset.filter_subset ..) h'
  obtain ⟨hr',hr₁⟩ := Finset.mem_filter.mp hr
  rw [←hr₁] at he
  exact he (hf _ hr').2

theorem OriginBundles.priority (o : OriginBundles p z k K)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hp : 3375≤p) (ha : 24*(i*i)≤p) (hk : 5≤k) (hi : 0< i)
    (hc : 0<c) (hb : 0<b)
    (hv : (a (z-1)*b^((p*p).log2+1))^(residual (Q p (p*z)) c).primeFactors.card*c≤a (z-1)^i)
    (hl : 4*m*(residual (Q p (p*z)) c).primeFactors.card<k) :
    ∃ t∈(residual (Q p (p*z)) c).primeFactors,
      ∃ w,0<w ∧ b<t^w ∧ OriginHeightCommon (p*p*z) (p*z) z m (t^w) := by
  let L := (residual (Q p (p*z)) c).primeFactors
  let B := a (z-1)*b^((p*p).log2+1)
  have h₁ (r : Nat) (hr : r∈K) : ∃ t∈L,
      B<t^((a (p*p*z/r)).factorization t-(a (p*z)).factorization t) := by
    have h₂ := o.tall_gain h hz hs hf hh hp ha hk hi hr
    have h₃ := lt_of_le_of_lt (Nat.mul_le_mul_right _ hv) h₂
    rw [Nat.mul_assoc _ c] at h₃
    have hd := o.tall_row (by omega) (by omega) hr
    obtain ⟨t,ht,he⟩ := origin_tall_large (Nat.mul_pos hc
      (positive (by positivity : 0<p*z)))
      (Nat.pos_of_dvd_of_pos (residual_dvd _ _) (q_pos (by omega) (by positivity)))
      (positive hd.1) h₃ (origin_tall_residual (by omega) (by omega) hd.2.2 hd.1)
      (Nat.mul_pos (positive (by omega : 0<z-1)) (Nat.pow_pos hb)) le_rfl
    rw [origin_value_mul hc (positive (by positivity : 0<p*z))] at he
    exact ⟨t,ht,lt_of_lt_of_le he (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp ht).1.pos
      (by omega))⟩
  obtain ⟨t,ht,S,hs,hk,he⟩ := origin_tall_family (k:=4*m) h₁ (by rw [o.size];exact hl)
  have ht' := (Nat.mem_primeFactors.mp ht).1
  obtain ⟨w,hw,hw',hw''⟩ := origin_tall_threshold ht' hb
  refine ⟨t,ht,w,hw,hw',o.tall_select hp (by omega) hs hk ?_⟩
  intro r hr
  obtain ⟨h₂,h₃,_⟩ := o.tall_row (by omega) (by omega) (hs hr)
  exact origin_tall_threshold_trace ht' h.base h₂ (by positivity)
    (lt_trans h₃ (origin_tall_depth (by omega) (by omega))) hw hw'' (he _ hr)

end A211384Rounding
#print axioms A211384Rounding.origin_tall_family
#print axioms A211384Rounding.OriginBundles.priority
