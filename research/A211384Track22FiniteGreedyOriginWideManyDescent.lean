import A211384Track22FiniteGreedyOriginWideManySources

/-!
# Descent test with no restriction on pair intersections or the total number of deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Peak.origin_many_deletions (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (ho : OriginManyDeletes p z K)
    (hk : 0<k) (hl : 4*k≤K.card) (ha : 24*((16*(k*k)+1)*(16*(k*k)+1))≤p)
    (hb : Nat.lcmUpto b^((p*p*z).log2+1)≤a (z-1)) :
    OriginManyPack (p*p*z) b k := by
  obtain ⟨J,hJ,hc⟩ := Finset.exists_subset_card_eq hl
  have o : OriginManyDeletes p z J := ⟨fun _ hr=>ho.1 _ (hJ hr),
    fun _ hr _ ht _ hv=>ho.2 _ (hJ hr) _ (hJ ht) _ (hJ hv)⟩
  have hp := h.pair.left.large
  have hz' := lt_of_le_of_lt (Nat.le_mul_of_pos_left p (show 0<p by omega))
    (origin_many_fraction (by omega : 0<z) (by omega : 3≤J.card) o)
  obtain ⟨L,hL,f⟩ := o.build h hz' (Nat.succ_pos _) ha
  exact f.many h hz hs hf hh (by rw [hL,hc,Nat.succ_eq_add_one];exact le_of_eq (by ring)) hk (by omega) hb

theorem Peak.origin_many_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p*p<r^3)
    (hk : 0<k) (hl : 4*k≤K.card) (ha : 24*((16*(k*k)+1)*(16*(k*k)+1))≤p)
    (hb : Nat.lcmUpto b^((p*p*z).log2+1)≤a (z-1))
    (hv : ¬OriginManyPack (p*p*z) b k) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>hv
    (h.origin_many_deletions hz hs hf hh (origin_many_interval he hr) hk hl ha hb)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_many_deletions
#print axioms A211384Rounding.Peak.origin_many_descent
