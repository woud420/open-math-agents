import A211384Track22JointTailFiveSpace

/-!
# Fivefold quotient transfer without any prime gap assumption
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_five_pair (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣q*w) (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w)))
    (hd : 1<d) (hb : 3≤b) (hs : 400*d≤q) (hg : b^11<Q 2 d)
    (hx : Removed 5 (q*w) x) (hy : Removed 5 (q*w) y)
    (hl : x<y) (hu : q≤y) (hi : 8≤x) : Q 5 x*Q 5 x≤b^3*Q 5 y := by
  have hw : 0<q*w := Nat.lt_of_not_ge (fun he => ho (by omega))
  have hv := hy.lt hw
  have h₁ := hc x (by omega) (Nat.dvd_mul_left_of_dvd hx.dvd _)
  have h₂ := hc y (by omega) (Nat.dvd_mul_left_of_dvd hy.dvd _)
  have h₃ := hc (5*x) (by omega) (Nat.mul_dvd_mul_left _ hx.dvd)
  have h₄ := hc (5*y) (by omega) (Nat.mul_dvd_mul_left _ hy.dvd)
  apply h.five_transfer (by omega) (by omega) (by omega) h₁ h₄
  by_cases he : 10*x≤y
  · exact tail_fits_big hi he
  have ht' := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0<b)
    (by decide : 4≤11)) hg
  have hj : 2*x<y := Nat.lt_of_not_ge fun hu' => by
    have := h.tail_near hd ht' h₃ h₄ (by omega) (by omega) (by omega)
    omega
  obtain ⟨r,s,t,hr,hu',hn,_,hv',hx',hy',he'⟩ := hx.common hy hw hl
  have hw' : q*w=r*(s*t) := by rw [he',hx',Nat.mul_assoc,Nat.mul_comm t s]
  have hrw : r∣q*w := ⟨_,hw'⟩
  have hsw : s∣q*w := by rw [he'];exact Nat.dvd_mul_left ..
  have hr' := tail_seven ho ht hr hn hrw
  have h' : 2*r<s := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    rw [Nat.mul_assoc,←hx',←hy']
    omega
  have hh := Nat.mul_lt_mul_of_pos_right
    (h.tail_five_ratio hq ht hc hd hb hs hg hu' hr' h' hrw hsw hw' hv') hv'
  rw [Nat.mul_assoc,Nat.mul_assoc 2,←hx',←hy'] at hh
  have hk := h.tail_near hd ht' h₃ h₂ (by omega) (by omega) (by omega)
  have hl' := h.tail_near hd ht' h₂ h₃ (by omega) (by omega) (by omega)
  exact fits_close (by omega) (by omega) (by omega)

theorem Prior.tail_five_full (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣q*w) (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w)))
    (hd : 1<d) (hb : 3≤b) (hs : 400*d≤q) (hg : b^11<Q 2 d)
    (hw : 0<w) : TailLinks 5 q w (b^3) ∧ TailBridge 5 q w (b^3) := by
  have ho' : ¬2∣5*w := by have : ¬2∣w := fun he => ho (Nat.dvd_mul_left_of_dvd he _);omega
  have hv := h.tail_five_step (by omega) ho' ht hc
  constructor
  · intro x y hx hy hl
    rcases hy with hy|hy
    · have hh := Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos hx.dvd hw)
      have he := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<q)
      exact h.tail_five_pair hq ho ht hc hd hb hs hg (hx.grow q) (hy.grow q) he
        (by omega) (by omega)
    obtain ⟨r,hr,hn,hrw⟩ := hx
    rw [hy,hrw]
    exact hv _ _ hr hn (by rw [←hrw];exact Nat.dvd_refl _)
  intro x hx hl
  have hw' : Removed 5 (q*w) w := ⟨q,hq,by omega,rfl⟩
  by_cases hi : 8≤w
  · rcases hx with hx|hx
    · exact h.tail_five_pair hq ho ht hc hd hb hs hg hw' (hx.grow q) hl
        (Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos hx.dvd hw)) hi
    subst x
    exact h.joint_five_transfer (by omega) ht hc hw'
      (tail_fits_big hi (Nat.mul_le_mul_right _ (by omega)))
  have hx' := Nat.pos_of_mul_pos_left (by omega : 0<q*x)
  have ha := Nat.le_mul_of_pos_right q hx'
  have hf := h.tail_witness (by decide : 3≤5) (by omega : 0<q*x)
    (by have hl : x≤w := by rcases hx with hx|hx;exact Nat.le_of_lt (hx.lt hw);omega
        have := Nat.mul_le_mul_left q hl
        omega) hd (by omega)
  have hl' := Nat.le_trans (bounded_transfer (p:=5) hw (by omega : w≤7))
    (Nat.le_trans (by decide +kernel : a (5*7)≤3^6) (Nat.pow_le_pow_left hb _))
  have hk := Nat.mul_le_mul hl' hl'
  rw [←Nat.pow_add] at hk
  have hu := Nat.mul_le_mul_left (b^3) (Nat.le_trans (Nat.le_of_lt hg) hf)
  rw [←Nat.pow_add] at hu
  exact Nat.le_trans hk (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide)) hu)

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_five_pair
#print axioms A211384Rounding.Prior.tail_five_full
