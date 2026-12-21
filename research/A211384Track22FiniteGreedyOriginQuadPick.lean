import A211384Track22FiniteGreedyOriginQuadCover

/-!
# Selecting several indispensable earlier rows even with all four terms damped
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OriginQuadSet (p q z b d k : Nat) (l : Finset Nat) :=
  l⊆primeRows z ∧ 2≤l.card ∧
    OriginQuadMin (originLeafD p b) (originLeafD q b)
      (originLeafD (p*q) b) (originLeafD 1 b) (originWeight z d k)
      (originQuadD b (p*q*z)*originQuadD b z) d l

theorem Peak.origin_quad (h : Peak p q z) (hz : 27≤z) (hn : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hd : 0<d) (hw : originQuadBill p q z b d k≤d*slots p q z) :
    ∃ l,OriginQuadSet p q z b d k l := by
  have hz' := Nat.zero_lt_of_lt h.base
  obtain ⟨ha,hb,hc⟩ := h.step_resets (by omega) (by omega) hs hf
  have hu := Nat.mul_lt_mul_of_pos_left (origin_quad_cover h.pair.left h.pair.right h.base ha hb hc b) hd
  have hv : OriginQuad (originLeafD p b) (originLeafD q b)
      (originLeafD (p*q) b) (originLeafD 1 b) (originWeight z d k)
      (originQuadD b (p*q*z)*originQuadD b z) d (primeRows z) := by
    unfold OriginQuad
    have ht := le_trans (Nat.mul_le_mul_right _ (origin_all_weight hz' d k)) hw
    apply Nat.lt_of_mul_lt_mul_right (a:=originQuadD b (p*z)*originQuadD b (q*z))
    rw [←Nat.mul_assoc d (slots p q z)] at hu
    have hh := lt_of_le_of_lt (Nat.mul_le_mul_right _ ht) hu
    unfold originQuadCost at hh
    convert hh using 1 <;> ac_rfl
  obtain ⟨l,hl,ht⟩ := origin_quad_min ((h.origin_caps_nonempty hz hs hf).mono
    (Finset.filter_subset ..)) hv
  refine ⟨l,hl,ht.width ?_,ht⟩
  intro i hi
  have hr := ((prime_rows_iff hz').mp (hl hi)).2.large
  have h₀ := h.origin_quad_cell hn (hl hi) b
  unfold originWeight
  convert Nat.mul_le_mul (Nat.le_mul_of_pos_right d
    (Nat.pow_pos (n:=k) (Nat.zero_lt_of_lt hr))) h₀ using 1; ac_rfl

def originQuadPrivate (p q b : Nat) (l : Finset Nat) (i : Nat) :=
  residual (originDelta (originLeafD p b) l i*originDelta (originLeafD q b) l i)
    (originDelta (originLeafD (p*q) b) l i*originDelta (originLeafD 1 b) l i)

theorem OriginQuadSet.large {l : Finset Nat} (h : OriginQuadSet p q z b d k l)
    (hp : 0<p) (hq : 0<q) (hz : 0<z) (hi : i∈l) :
    originWeight z d k i < originQuadPrivate p q b l i := by
  have hu := origin_leaf_positive hp hz h.1 b
  have hv := origin_leaf_positive hq hz h.1 b
  have hx := origin_leaf_positive (Nat.mul_pos hp hq) hz h.1 b
  have hy := origin_leaf_positive (by decide : 0<1) hz h.1 b
  have ht := h.2.2.row hi h.2.1 hu hv hx hy
  have he := Nat.zero_lt_of_lt ht
  apply Nat.lt_of_mul_lt_mul_right (a:=originDelta (originLeafD (p*q) b) l i*originDelta (originLeafD 1 b) l i)
  refine lt_of_lt_of_le ht ?_
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) he)
    (Nat.mul_pos (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hx))
      (Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi) hy))))
      ((residual_spec he).mp (Nat.dvd_refl _))

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_quad
#print axioms A211384Rounding.OriginQuadSet.large
