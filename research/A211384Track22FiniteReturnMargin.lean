import A211384Track22FiniteReturnDiagonal

/-!
# Quantifying excess over an eightfold jump away from exact halving
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_margin {g h u v : ℕ} (hu : 0<u)
    (hj : g≤2*t) (hk : h≤t) (he : h*u=g*v) (hn : u≠2*v)
    (hb : b*residual u v≤y) (hr : 16*t^2*y<g*h*x) :
    8*(y+b)<x := by
  have hd : Nat.gcd u v∣u := Nat.gcd_dvd_left ..
  have hd' : Nat.gcd u v∣2*v := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right ..) _
  have hp := Nat.mul_le_mul_right (Nat.gcd u v) hb
  rw [Nat.mul_assoc,residual_mul] at hp
  have ht : 8*(y+b)*(g*h)*u≤16*t^2*y*u := by
    rcases Nat.lt_or_gt_of_ne hn with hv|hv
    · have ha := Nat.le_of_dvd (Nat.sub_pos_of_lt hv) (Nat.dvd_sub hd' hd)
      have hl : u*(y+b)≤2*v*y := by
        have := Nat.mul_le_mul_left y ha
        rw [Nat.mul_sub] at this
        have := Nat.sub_add_cancel (Nat.mul_le_mul_left y hv.le)
        linarith
      have := Nat.mul_le_mul_left (8*g*h) hl
      have he' := congrArg (fun i=>16*i*h*y) he
      have := Nat.mul_le_mul_right (16*u*y) (Nat.pow_le_pow_left hk 2)
      linarith
    · have ha := Nat.le_of_dvd (Nat.sub_pos_of_lt hv) (Nat.dvd_sub hd hd')
      have hl : 2*v*(y+b)≤u*y := by
        have := Nat.mul_le_mul_left y ha
        rw [Nat.mul_sub] at this
        have := Nat.sub_add_cancel (Nat.mul_le_mul_left y hv.le)
        have := Nat.mul_le_mul_left b hv.le
        linarith
      have := Nat.mul_le_mul_left (4*g^2) hl
      have he' := congrArg (fun i=>8*i*g*(y+b)) he
      have := Nat.mul_le_mul_right (4*u*y) (Nat.pow_le_pow_left hj 2)
      linarith
  apply Nat.lt_of_mul_lt_mul_right (a:=g*h*u)
  have := Nat.lt_of_le_of_lt ht (Nat.mul_lt_mul_of_pos_right hr hu)
  linarith

theorem Peak.return_margin (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hn : Q p z≠2*Q p (q*z)) (hb : b*lossDiv p q z≤a (z-1)-1)
    (hl : 3≤b) : 8*((a (z-1)-1)+b)<a z := by
  have hc := h.crossing (by omega)
  have hp := hc.hp
  have hq := hc.hq
  rcases h.all_risk hz hs hf with ha|ha
  · have hr := hc.slot_risk_half (.inl ha)
    have hv := hc.loss_slots
    obtain ⟨hj,hm,ht⟩ := ha
    rw [hj,hm,Nat.one_mul] at hv
    have he : NearHalf p q z (a (z-1)-1) := by
      refine ⟨hj,hm,hv,?_⟩
      have hd : 0<deleted p q z :=
        Nat.pos_of_mul_pos_right (b:=H p q z) (by
          rw [delete_quot hp hq (by omega)]
          exact q_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
      have hu := Nat.mul_lt_mul_of_pos_left ht hd
      have hv := Nat.mul_le_mul_left (deleted p q z)
        (Nat.mul_le_mul_right (a (z-1)-1) (Nat.mul_le_mul_left 2 (top_bound hp hq hc.hz hc.drop)))
      have he : deleted p q z*G p q z=Q p z := residual_mul ..
      rw [←delete_quot hp hq (by omega),←he]
      linarith
    exact (hn (he.exact (by omega) hb)).elim
  · apply A211384Rounding.return_margin (q_pos (by omega) (by omega)) hc.joint_half
      (top_bound hp hq hc.hz hc.drop) _ hn hb ha
    have he : deleted p q z*G p q z=Q p z := residual_mul ..
    rw [←delete_quot hp hq (by omega),←he]
    ac_rfl

end A211384Rounding
#print axioms A211384Rounding.return_margin
#print axioms A211384Rounding.Peak.return_margin
