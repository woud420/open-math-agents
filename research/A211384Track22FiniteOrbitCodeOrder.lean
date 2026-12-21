import A211384Track22FiniteOrbitCodeFull

/-!
# Bounding the product of the two actual deletion sizes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_charge (hq : 0<q) (_hz : 0<z)
    (hx : CornerIndex z x) (hy : CornerIndex z y) (ht : 0<t)
    (hd : Q q z∣t*Nat.lcm (cofaceFree q z x) (cofaceFree q z y)) :
    a (q*z)*1≤t*a z*(a (q*x)*a (q*y)) := by
  rw [Nat.mul_one,←quot,Nat.mul_right_comm t]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd
    (Nat.mul_pos ht (Nat.mul_pos (positive (Nat.mul_pos hq hx.1)) (positive (Nat.mul_pos hq hy.1))))
    (Nat.dvd_trans hd (Nat.mul_dvd_mul_left t
      (Nat.lcm_dvd (Nat.dvd_mul_right_of_dvd (residual_dvd ..) _)
        (Nat.dvd_mul_left_of_dvd (residual_dvd ..) _)))))

theorem Peak.orbit_code_order (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*a (z-1)<a (z-1)^(i-2))
    (hx : CornerIndex z x) (hy : CornerIndex z y)
    (hd : Q q z∣t*Nat.lcm (cofaceFree q z x) (cofaceFree q z y))
    (ho : z/x≤z/y) :
    1<z/x ∧ z/x<z/y ∧ z/y<q ∧ (z/x)*(z/y)<2*q ∧ Nat.Coprime (z/x) (z/y) := by
  have hz' : 0<z := by omega
  have hy' := positive (by omega : 0<z-1)
  have he : 1< i-2 := Nat.lt_of_not_ge fun hh'=>not_lt_of_ge (le_trans
    (by simpa using Nat.pow_le_pow_right hy' hh') (Nat.le_mul_of_pos_left _ ht)) hl
  obtain ⟨ha,_⟩ := h.orbit_code_full hz hs hf hh hi hp hq hw ht hl hx hy hd
  have hc := orbit_code_lcm hz' hx hy ha
  have hm : z/y<q := (Nat.div_lt_iff_lt_mul hy.1).mpr
    (h.orbit_code_full hz hs hf hh hi hp hq hw ht hl hy hx (by rwa [Nat.lcm_comm])).2
  have hr : 1<z/x := by
    apply Nat.lt_of_mul_lt_mul_right (a:=x)
    rw [Nat.one_mul,Nat.div_mul_cancel hx.2.2]
    exact hx.2.1
  have hs' : z/x<z/y := lt_of_le_of_ne ho (fun h₁=>by
    have h₂ := hc.gcd_eq_one
    rw [←h₁,Nat.gcd_self] at h₂
    omega)
  refine ⟨hr,hs',hm,?_,hc⟩
  by_contra! hn
  have ha' := h.orbit_code_fit hi hp hq hw (Nat.div_dvd_of_dvd hx.2.2)
    (Nat.div_dvd_of_dvd hy.2.2) hr hs' hm hc hn
  rw [Nat.div_div_self hx.2.2 hz'.ne',Nat.div_div_self hy.2.2 hz'.ne'] at ha'
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hb := orbit_code_charge hq' hz' hx hy ht hd
  have hj := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hj
  have hk := orbit_trim_family hy' (positive (Nat.mul_pos hq' hz')) (by omega) hj.le ha' hb
  rw [Nat.mul_one] at hk
  apply not_lt_of_ge (le_trans _ (Nat.mul_le_mul_right _ hk)) hl
  rw [←Nat.pow_succ,show (i-(1+2)).succ=i-2 by omega]

end A211384Rounding
#print axioms A211384Rounding.orbit_code_charge
#print axioms A211384Rounding.Peak.orbit_code_order
