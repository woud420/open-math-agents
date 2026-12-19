import A211384Track22JointTailLength

/-!
# An explicit cost of a predecessor increase at a semiprime and at five times a semiprime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_semi (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hl : 3≤r) (hn : 2*(q*r)<n) (hc : Q 2 (q*r)≤b)
    (hd : 1<d) (hh : 4*d≤q) (hg : b*a r<Q 2 d) : Q 2 (q*r-1)≤b := by
  have hs := Nat.mul_le_mul hq.large hr.large
  have hv := h.tail_witness hl (by omega : 0<q) (by rw [Nat.mul_comm];omega) hd hh
  apply Nat.le_of_not_lt
  intro he
  have hm := step_small (by omega) hc he
  have hi := Nat.le_trans hm (Nat.mul_le_mul_left _ (semi_mod hq hr))
  have hj : Q r q≤b*a r := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
    rw [quot,Nat.mul_comm r q,Nat.mul_assoc,Nat.mul_comm (a r)]
    exact hi
  omega

theorem single_deletion (hr : IsPrime r) (he : r≠p) :
    ∀d, d∈[1] ↔ Removed p r d := by
  intro d
  rw [List.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨r,hr,he,by rw [Nat.mul_one]⟩
  intro hd
  rcases hr.factors d hd.dvd with hh|hh
  · exact hh
  have := hr.large
  have := hd.lt (by omega)
  omega

theorem Prior.tail_factor (h : Prior n) (hq : IsPrime q) (hr : IsPrime r)
    (hl : 7≤r) (hn : 2*(5*(q*r))<n) (hc : JointLow b (5*(q*r)))
    (hd : 1<d) (hh : 4*d≤q) (hs : 20≤q)
    (hg : b*Q 5 r*b^3<Q 2 d) : Q 2 (5*(q*r)-1)≤b := by
  have hv := Nat.le_mul_of_pos_right q (by omega : 0<r)
  have hu := h.tail_witness (by decide : 3≤5) (by omega : 0<q) (by omega) hd hh
  have hb := hc (5*(q*r)) (by omega) (Nat.dvd_refl _)
  have ha := hc q (by omega) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)
  have ht : TailLinks 5 q r (b^3) := by
    intro j y hj hy hi
    have hk : j=1 := List.mem_singleton.mp ((single_deletion hr (by omega) _).mpr hj)
    have hk' : y=r := by
      rcases hy with hy|hy
      · have : y=1 := List.mem_singleton.mp ((single_deletion hr (by omega) _).mpr hy)
        omega
      exact hy
    rw [hk,hk',Nat.mul_one]
    exact h.five_transfer (by omega) (by omega) hn ha hb
      (by rw [Nat.mul_comm q r];exact fits_product hs hl)
  apply Nat.le_of_not_lt
  intro he
  have hm := step_small (by omega) hb he
  have hi := h.tail_bound (by omega) fivePrime hq (by omega) (by decide) (by omega)
    (by simp) (single_deletion hr (by omega)) ht hm
  rw [show ([1] : List Nat).length=1 from rfl,Nat.pow_one] at hi
  omega

theorem Prior.tail_space (h : Prior n) (ht : ¬3∣y) (hl : 2*x<y) (hn : 2*(5*y)<n)
    (hx : Q 2 x≤b) (hx' : Q 2 (5*x)≤b) (ha : Q 2 (y-1)≤b) (ha' : Q 2 (5*y-1)≤b)
    (hd : 1<d) (hh : 12*d≤x) (hg : b*b<Q 2 d) : 5*x<2*y := by
  apply Nat.lt_of_not_ge
  intro he
  by_cases hv : 3∣y-1
  · have hb := h.low_div hv (by decide) (by omega) (by omega) ha
    exact Nat.not_le_of_lt hg (h.joint_ceiling (by omega) (by omega) (by omega) hb hx hd
      (by omega))
  have hm : y%3=2 := by omega
  have hv' : 3∣5*y-1 := ⟨5*(y/3)+3,by omega⟩
  have hb := h.low_div hv' (by decide) (by omega) (by omega) ha'
  exact Nat.not_le_of_lt hg (h.joint_ceiling (by omega) (by omega) (by omega) hb hx' hd
    (by omega))

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_semi
#print axioms A211384Rounding.single_deletion
#print axioms A211384Rounding.Prior.tail_factor
#print axioms A211384Rounding.Prior.tail_space
