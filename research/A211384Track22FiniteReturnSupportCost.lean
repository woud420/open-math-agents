import A211384Track22FiniteReturnTriple

/-!
# Concentrating the least-prime quotient forces two earlier rapid increases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_210 (h : Prior n) (hw : 0<w) (hx : x=105*w) (hn : 2*x≤n)
    (hv : a (2*x-1)<b*(Q 2 (35*w)*Q 2 (21*w)*Q 2 (15*w))) :
    a (21*w)*a (15*w)<b*a (30*w) ∧ a (21*w)*a (35*w)<b*a (42*w) := by
  constructor
  · have ha := h.product (by decide : 0<2) (by decide : 0<3)
      (by omega : 1<24*w) (.inr (by decide)) (by omega)
    have hb := Nat.le_trans (Nat.mul_le_mul
      (term_mono (by omega : 2*(21*w)≤2*(24*w))) (term_mono (by omega : 2*(35*w)≤3*(24*w))))
      (Nat.le_trans ha (Nat.mul_le_mul (term_mono (by omega : 2*(3*(24*w))≤2*x-1))
        (term_mono (by omega : 24*w≤35*w))))
    rw [←quot 2 (35*w),←quot 2 (21*w),←Nat.mul_assoc] at hb
    have hp := Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right hb (positive (by omega))) hv
    have ht := Nat.mul_lt_mul_of_pos_right hp (positive (by omega : 0<15*w))
    rw [show 30*w=2*(15*w) by omega,←quot 2 (15*w)]
    apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 (21*w)*Q 2 (35*w))
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))
  · have ha := h.product (by decide : 0<2) (by decide : 0<5)
      (by omega : 1<15*w) (.inr (by decide)) (by omega)
    have hb := Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 2*(35*w)≤5*(15*w))))
      (Nat.le_trans ha (Nat.mul_le_mul_right _ (term_mono (by omega : 2*(5*(15*w))≤2*x-1))))
    rw [←quot 2 (15*w),←quot 2 (35*w),Nat.mul_right_comm (Q 2 (15*w))] at hb
    have hb' := Nat.le_of_mul_le_mul_right hb (positive (by omega : 0<15*w))
    have hh' := Nat.lt_of_le_of_lt hb' hv
    have ht := Nat.mul_lt_mul_of_pos_left hh' (positive (by omega : 0<21*w))
    rw [show 42*w=2*(21*w) by omega,←quot 2 (21*w)]
    apply Nat.lt_of_mul_lt_mul_left (a:=Q 2 (15*w)*Q 2 (35*w))
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl))
      (Nat.lt_of_lt_of_le ht (Nat.le_of_eq (by ac_rfl)))

theorem return_leftover (hp : 0<p) (hx : 0<x) (hb : 0<b) :
    0<residual (Q p x) b ∧ residual (Q p x) b ∣ Q p x ∧
    Q p x∣b*residual (Q p x) b ∧ a (p*x)≤b*(residual (Q p x) b*a x) := by
  have hd := residual_dvd (Q p x) b
  have hh := Nat.pos_of_dvd_of_pos hd (q_pos hp hx)
  have hl : Q p x∣b*residual (Q p x) b := by
    rw [Nat.mul_comm]
    exact (residual_spec (q_pos hp hx)).mp (Nat.dvd_refl _)
  refine ⟨hh,hd,hl,?_⟩
  rw [←Nat.mul_assoc,←quot p x]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos hb hh) hl)

theorem Peak.return_two_support (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (he : z=r*x) (ht : TieLeast r z)
    (hb : 0<b) (hv : b≤3) :
    3≤(residual (Q r x) b).primeFactors.card := by
  subst z
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hv' := lt_index ht.1.large hx
  have hu := h.modulus_square_high hz hs hf hh
  rw [←ha] at hu
  obtain ⟨_,hd,_,hc⟩ := return_leftover (Nat.zero_lt_of_lt ht.1.large) hx hb
  by_contra! hj
  have hi := ht.return_two h.before hx hn (h.high_slot (by omega) hs hf hh).2.1 ha hd (by omega)
  rw [Nat.mul_comm,show a 2=3 by decide] at hi
  rw [←Nat.mul_assoc] at hc
  rw [Nat.pow_two] at hu
  exact Nat.not_lt_of_ge (Nat.mul_le_mul (le_trans (Nat.mul_le_mul_right _ hv) hi)
    (term_mono (by omega : x≤r*x-1))) (Nat.lt_of_lt_of_le hu hc)

theorem Peak.return_three_support (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1)) (he : z=r*x) (ht : TieLeast r z)
    (hb : 0<b) (hv : b≤a r) (hw : (residual (Q r x) b).primeFactors.card≤3) :
    ∃ w,14≤w ∧ r=2 ∧ x=105*w ∧ z=210*w ∧
      residual (Q r x) b∣Q 2 (35*w)*Q 2 (21*w)*Q 2 (15*w) ∧
      a (21*w)*a (15*w)<b*a (30*w) ∧ a (21*w)*a (35*w)<b*a (42*w) := by
  subst z
  have hn := Nat.le_mul_of_pos_left (r*x) (Nat.mul_pos
    (Nat.zero_lt_of_lt h.pair.left.large) (Nat.zero_lt_of_lt h.pair.right.large))
  have hh' := h.high_slot (by omega) hs hf hh
  have ha := (h.step_resets (by omega) (by omega) hs hf).1
  have hx := Nat.pos_of_mul_pos_left (by omega : 0<r*x)
  have hv' := lt_index ht.1.large hx
  have hu := h.modulus_square_high hz hs hf hh
  rw [←ha] at hu
  obtain ⟨_,hd,_,hc⟩ := return_leftover (Nat.zero_lt_of_lt ht.1.large) hx hb
  obtain ⟨w,hw,rfl,hx',hl⟩ := ht.return_three h.before hx hn hh'.2.1 ha hd hw
    (Nat.lt_of_lt_of_le hu hc) hv
  have := hh'.1
  refine ⟨w,by omega,rfl,hx',by omega,hl,?_⟩
  have hd := Nat.le_of_dvd (by repeat' first|apply Nat.mul_pos | apply q_pos | omega) hl
  have hh₁ := Nat.lt_of_lt_of_le hu (le_trans hc (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)))
  rw [Nat.pow_two,←Nat.mul_assoc] at hh₁
  have hh₂ := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hh₁
    (Nat.mul_le_mul_left _ (term_mono (by omega : x≤2*x-1))))
  exact h.before.return_210 (by omega) hx' hn hh₂

end A211384Rounding
#print axioms A211384Rounding.Prior.return_210
#print axioms A211384Rounding.return_leftover
#print axioms A211384Rounding.Peak.return_two_support
#print axioms A211384Rounding.Peak.return_three_support
