import A211384Track22FiniteGreedyOriginPanelWitness

/-!
# The two exact lower contributions beat the full upper by the slot factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_crown_positive (hp : 0<p) (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z) :
    0<l.lcm (originCrown p q) := by
  apply Nat.pos_of_ne_zero
  rw [Finset.lcm_ne_zero_iff]
  exact fun _ hi=>(positive (Nat.mul_pos (Nat.mul_pos hp hq)
    ((prime_rows_iff hz).mp (hl hi)).1.1)).ne'

theorem origin_panel_cover (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (hc : a (q*z)=modulus (q*z)) (b : Nat) :
    slots p q z * (primeRows z).lcm (originCrown p q) <
      ((primeRows z).lcm (originLowD p z b)*(primeRows z).lcm (originLeafD q b))*
        originCombined p q z b := by
  have hz' := Nat.zero_lt_of_lt hz
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hu := Nat.mul_lt_mul_of_pos_right (coface_price hq.large hp.large hz').1
    (positive (Nat.mul_pos hq' hz'))
  rw [slots_swap,Nat.mul_assoc] at hu
  have hx : 0<K p (q*z) := by
    rw [face_new_exact hp hq hz ha hb hc]
    exact face_new_pos hp.large hq' hz' (Finset.Subset.refl _)
  have hv := Nat.le_of_dvd (Nat.mul_pos hx (positive (Nat.mul_pos hq' hz')))
    (origin_crown_bound hp hq hz ha hb hc)
  apply lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) hu)
  rw [face_old_exact hp hz ha hb,origin_term_recover hq hz ha hc]
  have h₁ := origin_damped_all hp' hz' (Finset.Subset.refl _) (Nat.lcmUpto b)
  have h₂ := origin_leaf_positive hq' hz' (Finset.Subset.refl _) b
  unfold originCombined originLowD
  rw [Nat.mul_mul_mul_comm _ _ (Nat.lcmUpto b^(z.log2+1))]
  exact Nat.mul_le_mul (Nat.le_of_dvd (Nat.mul_pos h₁.1 (Nat.pow_pos (Nat.lcmUpto_pos _))) h₁.2)
    (Nat.le_of_dvd (Nat.mul_pos h₂ (Nat.pow_pos (Nat.lcmUpto_pos _))) (origin_leaf_bound hq' hz' b))

theorem Peak.origin_panel_cell (h : Peak p q z) (hn : ¬Nat.Prime z)
    (hi : i∈primeRows z) (b : Nat) :
    originLowD p z b i*originLeafD q b i≤originCrown p q i := by
  have hz := Nat.zero_lt_of_lt h.base
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hv := (prime_rows_iff hz).mp hi
  have hx := rise_cut_large h.base (fun h=>hn (prime_iff.mp h)) hv
  have hu := h.before p q i h.pair hx (Nat.mul_lt_mul_of_pos_left hv.1.2.1 (Nat.mul_pos hp hq))
  have hh : cofaceFree p z i∣Q p i := by
    rw [←hv.1.complement.2.2,coface_free_eq hp hv.1.1]
    exact residual_dvd ..
  have ha := le_trans (Nat.le_of_dvd (q_pos hp hv.1.1)
    (Nat.dvd_trans (origin_damped_dvd (B:=Nat.lcmUpto b) hp hv.1.1) hh)) hu
  rw [originCrown,Nat.mul_assoc,←quot p (q*i)]
  exact Nat.mul_le_mul ha (Nat.le_of_dvd (positive (Nat.mul_pos hq hv.1.1))
    (origin_leaf_dvd hq hv.1.1))

end A211384Rounding
#print axioms A211384Rounding.origin_panel_cover
#print axioms A211384Rounding.Peak.origin_panel_cell
