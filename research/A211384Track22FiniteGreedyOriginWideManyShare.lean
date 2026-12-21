import A211384Track22FiniteGreedyOriginWideManyExact

/-!
# A lower bound on the recurrent part of the earlier greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K : Finset Nat}

theorem Peak.origin_many_share (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (ho : OriginManyDeletes p z K)
    (hk : 0<k) (hl : 4*k≤K.card) (hi : 16*(k*k)≤ i) (ha : 24*(i*i)≤p) :
    a (z-1)^(i-16*(k*k))<originManyShare (p*p*z) k^((p*p*z).log2+1) := by
  have hp := h.pair.left.large
  exact h.origin_many_total hz hs hf hh ho hk hl hi ha
    (origin_many_share_pos (by positivity) k) (origin_many_share_ceiling _ _)

theorem Peak.origin_many_share_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (he : ∀ r∈K,∀ s∈K,r≠s → Nat.Coprime r s)
    (hr : ∀ r∈K,1<r ∧ 3*r≤p ∧ r∣z ∧ p*p<r^3)
    (hk : 0<k) (hl : 4*k≤K.card) (hi : 16*(k*k)≤ i) (ha : 24*(i*i)≤p)
    (hv : originManyShare (p*p*z) k^((p*p*z).log2+1)≤a (z-1)^(i-16*(k*k))) :
    FailedComposite p p z ∧ Earlier (p*p*z) :=
  h.test_descent (by omega) hn fun hf=>Nat.not_le_of_gt
    (h.origin_many_share hz hs hf hh (origin_many_interval he hr) hk hl hi ha) hv

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_many_share
#print axioms A211384Rounding.Peak.origin_many_share_descent
