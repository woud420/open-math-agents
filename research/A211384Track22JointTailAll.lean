import A211384Track22JointTailFiveLinks

/-!
# A fixed exponent for every prime divisor of an odd multiple of three or five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_all_five (h : Prior (2*(5*t))) (hq : IsPrime q) (ht : q∣t)
    (ho : ¬2∣5*t) (hu : ¬3∣t) (hc : JointLow b (5*t)) (hd : 1<d) (hb : 3≤b)
    (hs : 400*d≤q) (hm : a (5*t)≤b*modulus (5*t)) : Q 2 d≤b^11 := by
  obtain ⟨r,w,hr,hl,rfl,ha⟩ := tail_largest (by omega) hq ht
  have hw := Nat.pos_of_mul_pos_left (by omega : 0<r*w)
  have hv := Nat.le_mul_of_pos_right r hw
  have ho' : ¬2∣5*w := fun he => ho (by
    rw [Nat.mul_left_comm 5 r];exact Nat.dvd_mul_left_of_dvd he _)
  apply Nat.le_of_not_lt
  intro hg
  obtain ⟨he,ht'⟩ := h.tail_five_full hr (by omega) hu hc hd hb (by omega) hg hw
  have hf := h.tail_five_step (by omega) ho' hu hc
  have hh := Nat.lt_of_lt_of_le hg
    (h.tail_witness (by decide : 3≤5) (by omega : 0<r) (by omega) hd (by omega))
  have hk := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 9≤11))
    (Nat.le_of_lt hh)
  have hi := h.tail_sorted (by omega) fivePrime hr (by omega) (by decide) hw
    (Nat.pow_pos (by omega)) he hf (by rw [←Nat.pow_mul];exact hk) ha ht' hm
  rw [←Nat.pow_mul,←Nat.pow_two,←Nat.pow_add] at hi
  exact Nat.not_le_of_lt hh hi

theorem tail_factor_in (hq : IsPrime q) (hl : p<q) (ht : q∣p*t) (hp : 0<p) : q∣t :=
  (hq.coprime_of_not_dvd (Nat.not_dvd_of_pos_of_lt hp hl)).dvd_of_dvd_mul_left ht

theorem Prior.tail_all (h : Prior (2*x)) (ho : ¬2∣x) (ht : 3∣x ∨ 5∣x)
    (hc : JointLow b x) (hd : 1<d) (hb : 3≤b) (hq : IsPrime q)
    (he : q∣x) (hs : 400*d≤q) (hm : a x≤b*modulus x) : Q 2 d≤b^23 := by
  by_cases hh : 3∣x
  · obtain ⟨t,rfl⟩ := hh
    exact h.tail_all_three hq (tail_factor_in hq (by omega) he (by decide))
      ho hc hd hb (by omega) hm
  obtain ⟨t,rfl⟩ := ht.resolve_left hh
  exact Nat.le_trans (h.tail_all_five hq (tail_factor_in hq (by omega) he (by decide))
    ho (by omega) hc hd hb hs hm) (Nat.pow_le_pow_right (by omega) (by decide))

theorem Peak.tail_every (h : Peak 2 q z) (ho : ¬2∣q*z) (ht : 3∣q*z ∨ 5∣q*z)
    (hd : 1<d) (hg : Q 2 z^23<Q 2 d) (hm : a (q*z)≤Q 2 z*modulus (q*z))
    (hr : IsPrime r) (he : r∣q*z) : r<400*d := by
  have hc := h.joint_all (fun hh => ho (Nat.dvd_mul_left_of_dvd hh _)) (Nat.le_refl _)
  have hh := h.before
  rw [Nat.mul_assoc] at hh
  exact Nat.lt_of_not_ge fun hs => Nat.not_le_of_lt hg
    (hh.tail_all ho ht hc hd (h.tail_base (Nat.le_refl _)) hr he hs hm)

theorem Peak.tail_every_reset (h : Peak 2 q z) (ho : ¬2∣q*z) (ht : 3∣q*z ∨ 5∣q*z)
    (hd : 1<d) (hg : Q 2 z^23<Q 2 d)
    (hs : share 2 q z (a (z-1)+2)) (hf : (test 2 q z).fits (proposal a z 1 z))
    (hr : IsPrime r) (he : r∣q*z) : r<400*d := by
  have hz := h.base
  have hv : ¬2∣z := fun hh => ho (Nat.dvd_mul_left_of_dvd hh _)
  have hm := ((h.crossing (by omega)).triple_reset hs hf).2.2.2
  exact h.tail_every ho ht hd hg
    (Nat.le_trans (Nat.le_of_eq hm) (Nat.le_mul_of_pos_left _ (q_pos (by decide) (by omega))))
    hr he

theorem Peak.tail_every_previous (h : Peak 2 q z) (ho : ¬2∣q*z) (ht : 3∣q*z ∨ 5∣q*z)
    (hd : 1<d) (hg : Q 2 z^23<Q 2 d) (hr : IsPrime r) (he : r∣q*z)
    (hl : 400*d≤r) : Q 2 (q*z-1)≤Q 2 (q*z) := by
  have hv := Nat.le_of_dvd (Nat.mul_pos (by have := h.pair.right.large;omega : 0<q)
    (by have := h.base;omega : 0<z)) he
  apply Nat.le_of_not_lt
  intro hh
  have hm := step_small (by omega : 3≤q*z) (Nat.le_refl _) hh
  exact Nat.not_lt_of_ge hl (h.tail_every ho ht hd hg
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.le_of_lt h.loss))) hr he)

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_all_five
#print axioms A211384Rounding.Prior.tail_all
#print axioms A211384Rounding.Peak.tail_every
#print axioms A211384Rounding.Peak.tail_every_reset
#print axioms A211384Rounding.Peak.tail_every_previous
