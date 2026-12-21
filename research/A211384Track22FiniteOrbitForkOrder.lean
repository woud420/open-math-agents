import A211384Track22FiniteOrbitForkSpan

/-!
# Bounding the combined deletion size at earlier rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_fork_charge (hq : 0<q) (hz : 0<z) (hy : 0<y)
    (hx : 0<x) (hw : 0<w) (ht : 0<t)
    (hd : cofaceFree q z y∣t*Nat.lcm (cofaceFree q z x) (cofaceFree q z w)) :
    a (q*y)*1≤t*a z*(a (q*x)*a (q*w)) := by
  rw [Nat.mul_one,Nat.mul_right_comm t]
  apply Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos ht
    (Nat.mul_pos (positive (Nat.mul_pos hq hx)) (positive (Nat.mul_pos hq hw)))) (positive hz))
  exact (residual_spec (positive (Nat.mul_pos hq hy))).mp (Nat.dvd_trans hd
    (Nat.mul_dvd_mul_left t (Nat.lcm_dvd (Nat.dvd_mul_right_of_dvd (residual_dvd ..) _)
      (Nat.dvd_mul_left_of_dvd (residual_dvd ..) _))))

theorem Peak.orbit_fork_order (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hd : 0<d) (he : z=d*y) (hg : 300*i*d≤q)
    (ht : 0<t) (hl : t*a (z-1)<a (z-1)^(i-2))
    (hx : CornerIndex y x) (hv : CornerIndex y w)
    (ha : cofaceFree q z y∣t*Nat.lcm (cofaceFree q z x) (cofaceFree q z w))
    (ho : y/x≤y/w) :
    1<y/x ∧ y/x<y/w ∧ y/w≤q*y/(z-1) ∧ (y/x)*(y/w)≤2*(q*y/(z-1)) ∧
      Nat.Coprime (y/x) (y/w) := by
  have hy := Nat.pos_of_mul_pos_left (show 0<d*y by omega)
  have hq' := Nat.zero_lt_of_lt h.pair.right.large
  have hy' := positive (by omega : 0<z-1)
  have hj : 1< i-2 := Nat.lt_of_not_ge fun hh'=>not_lt_of_ge (le_trans
    (by simpa using Nat.pow_le_pow_right hy' hh') (Nat.le_mul_of_pos_left _ ht)) hl
  obtain ⟨h₀,h₁⟩ := h.orbit_fork_span hz hs hf hh hi hp hq hw hd he hg ht hl hx hv ha
  have hc := orbit_code_lcm hy hx hv h₀
  have hr : 1<y/x := by
    apply Nat.lt_of_mul_lt_mul_right (a:=x)
    rw [Nat.one_mul,Nat.div_mul_cancel hx.2.2]
    exact hx.2.1
  have hs' : y/x<y/w := lt_of_le_of_ne ho (fun h₂=>by
    have h₃ := hc.gcd_eq_one
    rw [←h₂,Nat.gcd_self] at h₃
    omega)
  have hr' := (Nat.div_mul_cancel hx.2.2).symm
  have hw' := (Nat.div_mul_cancel hv.2.2).symm
  refine ⟨hr,hs',orbit_fork_inside hz hw' h₁,?_,hc⟩
  by_contra! hn
  have ha' := h.orbit_fork_compare hz hi hp hq hw hd he hg hr' hw' hr hs' h₁ hn
  have hb := orbit_fork_charge hq' (by omega) hy hx.1 hv.1 ht ha
  have hm := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at hm
  have hk := orbit_trim_family hy' (positive (Nat.mul_pos hq' hy)) (by omega) hm.le ha' hb
  rw [Nat.mul_one] at hk
  apply not_lt_of_ge (le_trans _ (Nat.mul_le_mul_right _ hk)) hl
  rw [←Nat.pow_succ,show (i-(1+2)).succ=i-2 by omega]

end A211384Rounding
#print axioms A211384Rounding.orbit_fork_charge
#print axioms A211384Rounding.Peak.orbit_fork_order
