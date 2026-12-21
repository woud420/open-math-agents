import A211384Track22FiniteGreedyOriginRectifyCross

/-!
# Lifting the three private alternatives to actual earlier charges
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_rect_valuation (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hd : t∣originRectPrivate p q z b l i) :
    let R:=((l.erase i).lcm (originReduced p q z b)).factorization t
    let Z:=(originFull z b).factorization t
    let I:=originQuadRest p b i t l
    let J:=originQuadRest q b i t l
    let X:=originQuadHit p b i t
    let Y:=originQuadHit q b i t
    max Z (max I J)<min X Y ∨ (max Z I<X ∧ max Z I<R) ∨ (J<Y ∧ J<R) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hu := origin_rect_pos hp' hq hz hl b
  have hv := origin_rect_pos hp' hq hz (Finset.Subset.trans (Finset.erase_subset i l) hl) b
  have h₁ : 0<originDelta (originBaseD p z b) l i :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hu.1)
  have h₂ := origin_quad_delta hq' hz hl hi b
  have h₃ : 0<originDelta (originReduced p q z b) l i :=
    Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hu.2)
  rw [originRectPrivate,(prime_iff.mp ht).dvd_iff_one_le_factorization
    (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.mul_pos h₁ h₂)).ne',
    joint_value_residual (Nat.mul_pos h₁ h₂) h₃,
    origin_value_mul h₁ h₂,origin_base_value hp' hz hl hi,
    origin_quad_value hq' hz hl hi,originDelta,
    joint_value_residual (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hu.2) hv.2] at hd
  have hh := origin_rect_compare hp hq hz ((prime_rows_iff hz).mp (hl hi)).1 b t
  exact origin_rect_choice hh.1 hh.2 (by omega)

theorem origin_rect_first (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l) (ht : IsPrime t)
    (hh : max ((originFull z b).factorization t) (originQuadRest p b i t l)<originQuadHit p b i t)
    (hw : max ((originFull z b).factorization t) (originQuadRest p b i t l)<
      ((l.erase i).lcm (originReduced p q z b)).factorization t) :
    OriginQuadPair p q z b t l i := by
  have hp' := Nat.zero_lt_of_lt hp.large
  obtain ⟨j,hj,hne',hd,hx⟩ := origin_rect_other hp' hq hz hl hw
  apply origin_rect_cross hp hq hz hl hi ht (le_max_right ..) hh hj hne' hx
  intro he
  have hv := (prime_rows_iff hz).mp (hl hj)
  have hu : ¬p∣z/j := by
    intro hu
    exact hne (((hv.2.factors p hu).resolve_left (Nat.ne_of_gt hp.large)).trans
      ((hv.2.factors q he).resolve_left (Nat.ne_of_gt hq.large)).symm)
  have hv' := origin_leaf_positive hp' hz (Finset.Subset.trans (Finset.erase_subset i l) hl) b
  rw [originReduced,if_neg hu,if_pos he,
    origin_value_lcm (origin_full_pos hz b) (origin_leaf_point hp' hv.1.1 b)] at hd
  exact Nat.not_le_of_gt hd (max_le_max (Nat.le_refl _) (joint_value_dvd (origin_leaf_point hp' hv.1.1 b)
    hv' (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne',hj⟩)) t))

end A211384Rounding
#print axioms A211384Rounding.origin_rect_first
#print axioms A211384Rounding.origin_rect_valuation
