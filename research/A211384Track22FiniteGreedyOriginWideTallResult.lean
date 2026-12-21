import A211384Track22FiniteGreedyOriginWideTallTrace

/-!
# A logarithmic-depth lower bound from the prime factors of the small terms
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem OriginBundles.tall_total (o : OriginBundles p z k K)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hp : 3375≤p) (ha : 24*(i*i)≤p) (hk : 0<m) (hl : 24*m≤k)
    (hw : 0<w) (he : ∀ r∈K,∀ d,0<d → d∣p*p*z/r → d<z → a d∣w)
    (hv : w≤a (z-1)^s) (hi : s+1≤ i)
    (hc : 0<c) (hg : OriginHeightCeiling (p*p*z) (p*z) z m c) :
    a (z-1)^(i-(s+1))<c^((p*p).log2+1) := by
  by_contra! hn
  let C := fun r=>originHeightCost w (p*p*z/r) (p*z)*c^((p*p).log2+1)
  have hz' := o.fraction hp (by omega : 0<z) (by omega)
  have h₁ : ∀ r∈K,0<C r ∧ C r^3≤a (z-1)^(3*i)*a (p*z)^2 := by
    intro r hr
    obtain ⟨_,h₁,h₂,h₃⟩ := o.admissible _ hr
    have h₄ := h.origin_bundle_small hp hz' h₂ h₁ h₃
    exact ⟨Nat.mul_pos (Nat.mul_pos hw (positive (Nat.gcd_pos_of_pos_left _
      (o.tall_row (by omega) (by omega) hr).1))) (Nat.pow_pos hc),
      origin_height_cube h₄ hv hn hi (positive (by omega))⟩
  obtain ⟨t,ht,h₂⟩ := o.sixth h hz hs hf hh h₁ hp (by omega) ha (by omega : 0<4*m) (by omega)
  have h₃ := o.tall_select (q:=t^(c.factorization t+1)) (x:=p*z) hp (by omega)
    (Finset.filter_subset ..) h₂ (fun r hr=>o.tall_trace (by omega) (by omega)
      (Finset.mem_filter.mp hr).1 hw hc ht (he _ (Finset.mem_filter.mp hr).1)
      (Finset.mem_filter.mp hr).2)
  have h₄ := hg t _ ht (Nat.succ_pos _) h₃
  rw [ht.pow_dvd_iff_le_factorization hc.ne'] at h₄
  omega

theorem Peak.origin_height_share (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1))
    (hp : 3375≤p) (ha : 24*(i*i)≤p) (hm : 0<m)
    (hv : (p/3)^(24*m)≤originBundlePart p z)
    (hi : (originSmallPart (p*p*z) z).primeFactors.card+1≤ i) :
    a (z-1)^(i-((originSmallPart (p*p*z) z).primeFactors.card+1))<
      originHeightShare (p*p*z) (p*z) z m^((p*p).log2+1) := by
  obtain ⟨K,o⟩ := origin_bundle_primes (by omega) hv
  have hn : 0<p*p*z := by positivity
  apply o.tall_total h hz hs hf hh hp ha hm le_rfl (origin_small_part_pos _ _) _
    (origin_small_part_bound h.base _) hi (origin_height_share_pos hn _ _ _)
    (origin_height_share_ceiling _ _ _ _)
  intro r hr d _ hd hl
  exact origin_small_part_dvd hn (Nat.dvd_trans hd
    (o.tall_row (by omega) (by omega) hr).2.2) hl

end A211384Rounding
#print axioms A211384Rounding.OriginBundles.tall_total
#print axioms A211384Rounding.Peak.origin_height_share
