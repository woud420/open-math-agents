import A211384Track22JointTailLimit

/-!
# Ruling out a pair of close prime deletions without a bound on their sizes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Prior.tail_five_before (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (hr : IsPrime r) (hs : 20≤q) (hl : 7≤r) (hh : 10*w≤q) (hw : r<w) (hd : r∣w)
    (hc : JointLow b (5*(q*w))) (hb : 3≤b) (hg : b^11<Q 5 q) : Q 2 (5*(q*r)-1)≤b := by
  have ht := Nat.mul_lt_mul_of_pos_left hw (by omega : 0<q)
  have hv := Nat.le_mul_of_pos_right q (by omega : 0<r)
  have hu := hc.part (Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_left q hd))
  have he := (h.tail_part (by omega) hd).tail_five_order (by omega) (by omega) hb hu hg
  have h₁ := hu (5*(q*r)) (by omega) (Nat.dvd_refl _)
  have h₂ := hu q (by omega) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)
  apply Nat.le_of_not_lt
  intro hi
  have hm := step_small (by omega) h₁ hi
  have ha := h.five_transfer (by omega : 1<q) (by omega : 0<q*r)
    (by omega) h₂ h₁ (by rw [Nat.mul_comm q r];exact fits_product hs hl)
  have hh' := three_upper fivePrime hq hr hm
  rw [Nat.mul_comm (Q 5 q)] at hh'
  have := square_cancel (q_pos (by decide) (by omega)) ha hh'
  exact Nat.not_le_of_lt he (Nat.le_trans this (Nat.le_of_eq (by ac_rfl)))

theorem Prior.tail_straight (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣5*w) (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w)))
    (hz : JointSparse (5*w)) (hd : 1<d) (hh : 8*d≤q) (hs : 20≤q)
    (hb : 3≤b) (ha : 10*w≤q) (hg : b^11<Q 2 d)
    (hx : Removed 5 w x) (hy : Removed 5 w y) (hl : x<y) : 10*x<y := by
  have hw : 0<w := by omega
  rcases hz.tail ho (by decide) hx hy hl with he|he
  · omega
  obtain ⟨r,s,t,hr,hu,hn,_,hv,hx',hy',he'⟩ := hx.common hy hw hl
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
  have h₀ := Nat.mul_lt_mul_of_pos_left hl' (by omega : 0<q)
  have h₁ := Nat.mul_lt_mul_of_pos_left h' (by omega : 0<q)
  rw [Nat.mul_left_comm q 2] at h₁
  have h₂ := Nat.mul_le_mul_left q hr'
  rw [Nat.mul_comm q 7] at h₂
  have hd' := Nat.mul_dvd_mul_left q hsw
  have h₃ := hc (q*r) (by omega)
    (Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hrw) 5)
  have h₄ := hc (5*(q*r)) (by omega)
    (Nat.mul_dvd_mul_left 5 (Nat.mul_dvd_mul_left q hrw))
  have h₅ := hc (q*s) (by omega) (Nat.dvd_mul_left_of_dvd hd' 5)
  have hs' := Nat.pow_le_pow_right (by omega : 0<b) (by decide : 3≤11)
  rw [show b^3=(b*b)*b by rw [Nat.pow_succ,Nat.pow_two]] at hs'
  have hh' := Nat.mul_le_mul_left (b*b) hb
  rw [Nat.mul_comm _ 3] at hh'
  have h₆ := h.tail_semi_free hq hu (by omega) (by omega) h₅ hd hh hs (by omega)
  have h₇ := h.tail_five_before hq hu hs (by omega) ha hl' hsw hc hb
    (Nat.lt_of_lt_of_le hg (h.tail_witness (by decide : 3≤5) (by omega) (by omega) hd (by omega)))
  have ht' : ¬3∣q*s := fun he => ht (Nat.dvd_trans he hd')
  have hj := h.tail_space ht' h₁ (by omega) h₃ h₄ h₆ h₇ hd (by omega) (by omega)
  rw [Nat.mul_left_comm 5 q,Nat.mul_left_comm 2 q] at hj
  have hk := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left hj) hv
  rw [Nat.mul_assoc,Nat.mul_assoc 2,←hx',←hy'] at hk
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_five_before
#print axioms A211384Rounding.Prior.tail_straight
