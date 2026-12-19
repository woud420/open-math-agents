import A211384Track22JointTailWidth

/-!
# Propagation through the proper divisors at five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_range (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (hs : 20≤q) (hb : 3≤b) (hc : JointLow b (5*(q*w))) (hd : 1<d)
    (hh : 8*d≤q) (hg : b^11<Q 2 d) (hr : IsPrime r) (hl : 7≤r)
    (hw : r<w) (hrw : r∣w) (ha : 10*r≤q) :
    Q 2 (q*r-1)≤b ∧ Q 2 (5*(q*r)-1)≤b := by
  have he := Nat.mul_lt_mul_of_pos_left hw (by omega : 0<q)
  have hv := Nat.le_mul_of_pos_right q (by omega : 0<r)
  have hz := hc.part (Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_left q hrw))
  have h₁ := hz (5*(q*r)) (by omega) (Nat.dvd_refl _)
  have h₂ := hz q (by omega) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)
  have h₃ := hz (q*r) (by omega) (Nat.dvd_mul_left ..)
  constructor
  · apply h.tail_semi_free hq hr hl (by omega) h₃ hd hh hs
    apply Nat.lt_of_le_of_lt _ hg
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by omega : 0<b) (by decide : 3≤11))
    rw [Nat.pow_succ',Nat.pow_two]
    exact Nat.mul_le_mul_right _ hb
  have hi := (h.tail_part (by omega) hrw).tail_five_order ha (by omega) hb hz
    (Nat.lt_of_lt_of_le hg
      (h.tail_witness (by decide : 3≤5) (by omega : 0<q) (by omega) hd (by omega)))
  apply Nat.le_of_not_lt
  intro ht
  have hm := step_small (by omega) h₁ ht
  have hj := h.five_transfer (by omega : 1<q) (by omega : 0<q*r)
    (by omega) h₂ h₁ (by rw [Nat.mul_comm q r];exact fits_product hs hl)
  have hk := three_upper fivePrime hq hr hm
  rw [Nat.mul_comm (Q 5 q)] at hk
  have := square_cancel (q_pos (by decide) (by omega)) hj hk
  exact Nat.not_le_of_lt hi (Nat.le_trans this (Nat.le_of_eq (by ac_rfl)))

theorem Prior.tail_wide_ratio (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣5*w) (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w)))
    (hz : JointSparse (5*w)) (hd : 1<d) (hh : 8*d≤q) (hs : 20≤q)
    (hb : 3≤b) (ha : WideTail 5 q w) (hg : b^11<Q 2 d)
    (hx : Removed 5 w x) (hy : Removed 5 w y) (hl : x<y) : 10*x<y := by
  have hw : 0<w := by omega
  rcases hz.tail ho (by decide) hx hy hl with he|he
  · omega
  obtain ⟨r,s,t,hr,hu,hn,hs',hv,hx',hy',he'⟩ := hx.common hy hw hl
  have hw' : w=r*(t*s) := by rw [he',hx',Nat.mul_assoc]
  have hrw : r∣w := ⟨_,hw'⟩
  have hsw : s∣w := by rw [he'];exact Nat.dvd_mul_left ..
  have hr' := tail_seven (by omega) (fun hh => ht (Nat.dvd_mul_left_of_dvd hh _))
    hr hn hrw
  have h' : 2*r<s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    rw [Nat.mul_assoc,←hx',←hy']
    omega
  have hi := Nat.le_mul_of_pos_right r hv
  have hl' : s<w := by
    rw [he']
    exact lt_index (by omega) (by omega)
  obtain ⟨hu',ht'⟩ := h.tail_range hq hs hb hc hd hh hg hu (by omega) hl' hsw (ha s hu hs' hsw)
  have h₀ := Nat.mul_lt_mul_of_pos_left hl' (by omega : 0<q)
  have h₁ := Nat.mul_lt_mul_of_pos_left h' (by omega : 0<q)
  rw [Nat.mul_left_comm q 2] at h₁
  have h₂ := Nat.mul_le_mul_left q hr'
  rw [Nat.mul_comm q 7] at h₂
  have h₃ := hc (q*r) (by omega)
    (Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hrw) 5)
  have h₄ := hc (5*(q*r)) (by omega)
    (Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_left q hrw))
  have h₅ : ¬3∣q*s := fun he => ht (Nat.dvd_trans he (Nat.mul_dvd_mul_left q hsw))
  have hj := h.tail_space h₅ h₁ (by omega) h₃ h₄ hu' ht' hd (by omega) (Nat.lt_of_le_of_lt
    (by rw [←Nat.pow_two];exact Nat.pow_le_pow_right (by omega) (by decide)) hg)
  rw [Nat.mul_left_comm 5 q,Nat.mul_left_comm 2 q] at hj
  have hk := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left hj) hv
  rw [Nat.mul_assoc,Nat.mul_assoc 2,←hx',←hy'] at hk
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_range
#print axioms A211384Rounding.Prior.tail_wide_ratio
