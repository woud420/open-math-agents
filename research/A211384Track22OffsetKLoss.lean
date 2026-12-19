import A211384Track22OffsetKSplit

/-!
# An exact lower bound for the adjacent growth forced by the quotient loss
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.offset_scaled (h : Prior (p*q*z)) (hz : 3≤z) (hk : 1<k)
    (hd : 1<d) (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q) :
    G p q z*(Q k d*a z)<H p q z*a t := by
  have hh := h.offset_ratio (by omega) hk hd ht hp hq
  have hb := Nat.lt_trans (by omega : 1<z) (lt_index hk (by omega))
  have h₀ := Nat.mul_le_mul_right t (Nat.mul_le_mul_left 6 (by omega : 2≤k))
  have h₁ := Nat.mul_le_mul_right (d*t) (Nat.mul_le_mul_left 4 (by omega : 2≤k))
  have h₂ := Nat.le_mul_of_pos_left t (by omega : 0<d)
  have he : Q k d*(a (p*z)*a (q*z))=L p q z*(G p q z*(Q k d*a z)) := by
    rw [show L p q z*(G p q z*(Q k d*a z))=Q k d*((G p q z*L p q z)*a z) by ac_rfl,
      pair_eq,←quot p z,←quot q z]
    ac_rfl
  have he' : a (p*q*z)*a t=L p q z*(H p q z*a t) := by
    rw [←top_value (by omega : 1<p) (by omega : 1<q) hz]
    ac_rfl
  rw [he,he'] at hh
  exact Nat.lt_of_mul_lt_mul_left hh

theorem Prior.offset_gain (h : Prior (p*q*z)) (hz : 3≤z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q) :
    G p q z*a (k*z)<H p q z*a t := by
  have hh := h.offset_scaled hz hk (by omega : 1<z) ht hp hq
  rw [quot] at hh
  exact hh

theorem Peak.offset_large (h : Peak p q z) (hz : 3≤z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q) :
    (G p q z-H p q z)*a t<G p q z*(a t-a (k*z)) ∧
    (G p q z-H p q z)*a t<G p q z*modulus t := by
  have hh := h.before.offset_gain hz hk ht hp hq
  have hm := (drop_iff h.pair.left.large h.pair.right.large hz).mp h.loss
  have ha := Nat.mul_le_mul_right (a t) (Nat.le_of_lt hm)
  have hb := Nat.lt_trans h.base (lt_index hk (by omega))
  have hc := step_le (by omega : 3≤t)
  rw [show t-1=k*z by omega] at hc
  have hi : (G p q z-H p q z)*a t<G p q z*(a t-a (k*z)) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    omega
  exact ⟨hi,Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ (by omega))⟩

theorem Peak.offset_reset (h : Peak p q z) (hz : 3≤z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(z*t)≤q)
    (hl : 2*H p q z≤G p q z) : 2*a (k*z)<a t ∧ a t=modulus t := by
  have hh := h.before.offset_gain hz hk ht hp hq
  have hi := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) hh
  rw [Nat.mul_comm 2 (H ..),Nat.mul_assoc] at hi
  have hm := Nat.lt_of_mul_lt_mul_left hi
  have hb := Nat.lt_trans h.base (lt_index hk (by omega))
  have hc := step_le (by omega : 3≤t)
  rw [show t-1=k*z by omega] at hc
  have he := recurrence (by omega : 3≤t)
  rw [show t-1=k*z by omega,Nat.div_eq_of_lt (by omega),Nat.one_mul] at he
  exact ⟨hm,he⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_scaled
#print axioms A211384Rounding.Prior.offset_gain
#print axioms A211384Rounding.Peak.offset_large
#print axioms A211384Rounding.Peak.offset_reset
