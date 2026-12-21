import A211384Track22FiniteGreedyOriginRectifyDelta

/-!
# No coprimality restriction on the base is needed for simultaneous multiplier collisions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_rect_second (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hh : originQuadRest q b i t l<originQuadHit q b i t)
    (hw : originQuadRest q b i t l<((l.erase i).lcm (originReduced p q z b)).factorization t) :
    OriginQuadPair q p z b t l i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨j,hj,hne,hd,hx⟩ := origin_rect_other hp' hq hz hl hw
  rw [Nat.mul_comm p q] at hx
  apply origin_rect_cross hq hp hz hl hi ht (Nat.le_refl _) hh hj hne hx
  intro he
  have hv := (prime_rows_iff hz).mp (hl hj)
  have hv' := origin_leaf_positive hq' hz (Finset.Subset.trans (Finset.erase_subset i l) hl) b
  rw [originReduced,if_pos he] at hd
  exact Nat.not_le_of_gt hd (joint_value_dvd (origin_leaf_point hq' hv.1.1 b)
    hv' (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne,hj⟩)) t)

theorem origin_rect_duo (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q)
    (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hd : t∣originRectPrivate p q z b l i) :
    OriginQuadPair p q z b t l i ∨ OriginQuadPair q p z b t l i := by
  rcases origin_rect_valuation hp hq hz hl hi ht hd with h|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hx := ((prime_rows_iff hz).mp (hl hi)).1
    have hv : originQuadHit 1 b i t≤(originFull z b).factorization t := by
      unfold originQuadHit originLeafD
      rw [Nat.one_mul]
      exact joint_value_dvd (origin_full_pos hx.1 b) (origin_full_pos hz b)
        (origin_leaf_mono hx.2.2 hz b) t
    exact .inl (origin_quad_meet hp hq hne hz hl hi ht (max_lt_iff.mp h).2
      (lt_of_le_of_lt hv (max_lt_iff.mp h).1))
  · exact .inl (origin_rect_first hp hq hne hz hl hi ht h₁ h₂)
  exact .inr (origin_rect_second hp hq hz hl hi ht h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.origin_rect_duo
