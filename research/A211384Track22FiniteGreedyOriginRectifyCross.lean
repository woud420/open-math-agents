import A211384Track22FiniteGreedyOriginRectifyChoice

/-!
# A chosen opposite source at a strictly higher valuation level
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_rect_cross (hp : IsPrime p) (hq : IsPrime q)
    (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hk : originQuadRest p b i t l≤k) (hh : k<originQuadHit p b i t)
    (hj : j∈l) (hne : j≠i) (hw : k<originQuadHit (p*q) b j t) (he : ¬q∣z/j) :
    OriginQuadPair p q z b t l i := by
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨u,hu⟩ := origin_quad_source (Nat.mul_pos hp' hi'.1) hh
  obtain ⟨v,hv⟩ := origin_quad_source (Nat.mul_pos (Nat.mul_pos hp' hq')
    ((prime_rows_iff hz).mp (hl hj)).1.1) hw
  obtain ⟨n,hn,hb,h₁,h₂⟩ := origin_quad_shared hu hv ht
  have hj' := ((prime_rows_iff hz).mp (hl hj)).1
  have hu' := hu.exclusive hp' hz hl hk
  have hv' := hv.exclusive hp' hz hl hk
  have h₀ : ∀ w, w∣p*i → w∣p*q*j → w∣p*j := by
    intro w h₃ h₄
    have h₅ := Nat.pos_of_dvd_of_pos h₃ (Nat.mul_pos hp' hi'.1)
    have h₆ : residual w (p*j)∣q :=
      (residual_spec h₅).mpr (by rw [←Nat.mul_assoc,Nat.mul_comm q];exact h₄)
    have h₇ : residual w (p*j)∣z/j :=
      (residual_spec h₅).mpr (by
        rw [Nat.mul_left_comm,Nat.div_mul_cancel hj'.2.2]
        exact Nat.dvd_trans h₃ (Nat.mul_dvd_mul_left _ hi'.2.2))
    have h₈ := (hq.factors _ h₆).resolve_right (fun h=>he (h ▸ h₇))
    have h₉ := (residual_spec h₅).mp (dvd_of_eq h₈)
    simpa using h₉
  exact ⟨u,v,n,hu.1,hv.1,⟨hu.2.1,hu'⟩,.inr ⟨j,hj,hne,hv.2.1⟩,
    fun h=>hu' j hj hne (h₀ _ hu.2.1 (Nat.dvd_trans h hv.2.1)),
    fun h=>hv' j hj hne (h₀ _ (Nat.dvd_trans h hu.2.1) hv.2.1),
    hn,hb,h₁,h₂,lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos hp' hi'.1) hu.2.1)
      (Nat.mul_lt_mul_of_le_of_lt (Nat.le_mul_of_pos_right _ hq') hi'.2.1 (Nat.mul_pos hp' hq')),
    lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hp' hq') hj'.1) hv.2.1)
      (Nat.mul_lt_mul_of_pos_left hj'.2.1 (Nat.mul_pos hp' hq'))⟩

theorem origin_rect_other (hp : 0<p) (hq : IsPrime q) (hz : 0<z) (hl : l⊆primeRows z)
    (hh : k<((l.erase i).lcm (originReduced p q z b)).factorization t) :
    ∃ j∈l,j≠i ∧ k<(originReduced p q z b j).factorization t ∧ k<originQuadHit (p*q) b j t := by
  have hv : ∃ j∈l.erase i,k<(originReduced p q z b j).factorization t := by
    by_contra! he
    apply Nat.not_le_of_gt hh
    apply origin_value_bound _ he
    intro j hj
    have hx := (prime_rows_iff hz).mp (hl (Finset.mem_erase.mp hj).2)
    exact origin_reduced_pos hp hq hx.1 hx.2 b
  obtain ⟨j,hj,hd⟩ := hv
  obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
  have hx := (prime_rows_iff hz).mp (hl hj')
  exact ⟨j,hj',hne,hd,lt_of_lt_of_le hd (joint_value_dvd (origin_reduced_pos hp hq hx.1 hx.2 _)
    (origin_leaf_point (Nat.mul_pos hp (Nat.zero_lt_of_lt hq.large)) hx.1.1 b)
    (origin_reduced_dvd hp hq hx.1 hx.2 b) t)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_rect_cross
#print axioms A211384Rounding.origin_rect_other
