import A211384Track22FiniteGreedyOriginRectifyPick

/-!
# Every private difference comes from overlap or from another lifted nonexceptional row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_rect_choice {Z C R : Nat}
    (hc : y≤C) (hd : x≤C ∨ x≤Z)
    (ht : C-R < x-max Z i + (y-j)) :
    (max Z (max i j) < min x y) ∨ (max Z i < x ∧ max Z i < R) ∨ (j<y ∧ j<R) := by
  omega

variable {l : Finset Nat}

theorem origin_base_lcm (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z) (b : Nat) :
    l.lcm (originBaseD p z b) = residual (l.lcm (originLeafD p b)) (originFull z b) := by
  have hv := origin_leaf_positive hp hz hl b
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    exact corner_restrict (origin_leaf_point hp ((prime_rows_iff hz).mp (hl hi)).1.1 b) hv
      (Finset.dvd_lcm hi) (Nat.dvd_refl _)
  rw [residual_spec hv]
  apply Finset.lcm_dvd
  intro i hi
  rw [←residual_spec (origin_leaf_point hp ((prime_rows_iff hz).mp (hl hi)).1.1 b)]
  exact Finset.dvd_lcm (f:=originBaseD p z b) hi

theorem origin_base_value (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (b t : Nat) :
    (originDelta (originBaseD p z b) l i).factorization t =
      originQuadHit p b i t-max ((originFull z b).factorization t) (originQuadRest p b i t l) := by
  have hv := ((prime_rows_iff hz).mp (hl hi)).1.1
  have hh := Finset.Subset.trans (Finset.erase_subset i l) hl
  have hx := origin_leaf_positive hp hz hh b
  rw [originDelta,origin_base_lcm hp hz hh,joint_value_residual (origin_base_pos hp hv z b)
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) hx),originBaseD,
    joint_value_residual (origin_leaf_point hp hv b) (origin_full_pos hz b),
    joint_value_residual hx (origin_full_pos hz b)]
  unfold originQuadHit originQuadRest
  omega

theorem origin_rect_compare (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hi : CornerIndex z i) (b t : Nat) :
    originQuadHit q b i t≤(originReduced p q z b i).factorization t ∧
    (originQuadHit p b i t≤(originReduced p q z b i).factorization t ∨
      originQuadHit p b i t≤(originFull z b).factorization t) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  unfold originReduced
  split
  next h =>
    exact ⟨Nat.le_refl _,.inr (joint_value_dvd (origin_leaf_point hp' hi.1 b)
      (origin_full_pos hz b) (origin_leaf_mono (Nat.dvd_trans (Nat.mul_dvd_mul_right h _)
        (dvd_of_eq hi.complement.2.2)) hz b) t)⟩
  split
  next h =>
    rw [origin_value_lcm (origin_full_pos hz b) (origin_leaf_point hp' hi.1 b)]
    exact ⟨le_trans (joint_value_dvd (origin_leaf_point hq' hi.1 b)
      (origin_full_pos hz b) (origin_leaf_mono (Nat.dvd_trans (Nat.mul_dvd_mul_right h _)
        (dvd_of_eq hi.complement.2.2)) hz b) t) (le_max_left ..),.inl (le_max_right ..)⟩
  exact ⟨origin_leaf_order (Nat.dvd_mul_left ..) (Nat.mul_pos hp' hq') hi.1 b t,
    .inl (origin_leaf_order (Nat.dvd_mul_right ..) (Nat.mul_pos hp' hq') hi.1 b t)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_base_value
#print axioms A211384Rounding.origin_rect_choice
#print axioms A211384Rounding.origin_rect_compare
