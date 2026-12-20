import A211384Track22OriginSharpCancel

/-!
# Covering the extra term by growth inside the binary block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def RowPaid (p q z : Nat) :=
  previousRow p q z*a (z-1)≤a (p*z-1)*a (q*z-1)

theorem RowPaid.swap (h : RowPaid p q z) : RowPaid q p z := by
  unfold RowPaid previousRow at *
  rwa [Nat.mul_comm q p,Nat.mul_comm (Q q (z-1)),Nat.mul_comm (a (q*z-1))]

theorem Peak.row_paid (h : Peak 2 q z) (hz : 27≤z) : RowPaid 2 q z := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hn := lt_index (by decide : 1<2) (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  rw [←Nat.mul_assoc] at hn
  have ht := h.before.halving_binary h.pair.right (by omega) (by omega : 26≤z-1)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le ..)) hn)
  have hv := Nat.mul_le_mul_right (a (z-1)) ht
  have he : Q 2 (z-1)*a (z-1)+1≤a (2*z-1) := by
    rw [quot];have := gap (by omega : 2*(z-1)≤2*z-1);omega
  have hb : Q q (z-1)*a (z-1)≤a (q*z-1) := by
    rw [quot];exact term_mono (prev_index hq h.base)
  unfold RowPaid previousRow
  rw [Nat.add_mul]
  exact Nat.le_trans (Nat.add_le_add_left hv _) (Nat.le_trans
    (Nat.le_of_eq (by grind)) (Nat.mul_le_mul he hb))

def SharpPrice (p q z : Nat) :=
  4*slots p q z*Q p z*(a (z-1)+2)^2 <
    (a (z-1)+2+2*slots p q z)*Q p (q*z)*a z

theorem Peak.sharp_left (h : Peak p q z) (hz : 27≤z)
    (hs : ridgeBound (a (p*z-1)) (a (q*z-1)) (K p z) (K q z)
      ((test p q z).first (a (z-1)+2)) (T p q z) ((test p q z).left))
    (hf : (test p q z).fits (a (z-1)+2))
    (hj : 2≤slots p q z) (hlp : RowPaid p q z) : SharpPrice p q z := by
  have hc := h.crossing (by omega)
  have hb : 0<a (z-1)+2 := by omega
  have hp := pitch_pos hc.hp (by omega : 0<z)
  obtain ⟨hl,hr,_⟩ := hc.ridge_reset hb (.inl hs) hf
  have hg : G p q z∣K p z := by rw [←reset_quotient hl];exact Nat.gcd_dvd_left ..
  let U := (test p q z).first (a (z-1)+2)
  have hu : 2*K p z≤U := by
    apply Nat.le_of_not_lt
    intro ht
    have := (h.step_first (by omega) (.inl hs) hf ht).1
    omega
  have ha : T p q z*ridgePrice (a (p*z-1)) (a (q*z-1)) (K p z) (K q z) U <
      G p q z*previousRow p q z*(U-K p z) := hs.2.1 hu
  have hx : a (p*z-1)<U*(a (z-1)+2) := step_side_above hp hb hg
  have ht : previousRow p q z≤Q p (q*z)*K q z*a z := by
    rw [←reset_quotient hr,Nat.mul_assoc (Q p (q*z)),quot,quot,←Nat.mul_assoc p q]
    exact hc.previous_bound
  rw [Nat.mul_assoc (G ..)] at ha
  have h₁ := price_sharp_cancel hlp (positive (by
    have := lt_index hc.hp (by omega : 0<z);omega : 0<p*z-1)) (area_scale hc.gpos hc.available ha) ht
  have h₂ := step_base_size (by omega : 26≤z)
  have h₃ := price_sharp_combine (by omega) hj (Nat.le_of_lt hx) (by omega) h₁
  unfold SharpPrice
  rw [reset_quotient hl]
  apply Nat.lt_of_mul_lt_mul_right (a:=U-K p z)
  rw [show 4*slots p q z*K p z*(a (z-1)+2)^2*(U-K p z)=
    slots p q z*(4*K p z*(U-K p z))*(a (z-1)+2)^2 by ac_rfl]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (price_square hu)))
    (Nat.lt_of_lt_of_le h₃ (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.RowPaid.swap
#print axioms A211384Rounding.Peak.row_paid
#print axioms A211384Rounding.Peak.sharp_left
