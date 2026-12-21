import A211384Track22FiniteOrbitCodeProper

/-!
# Rounding arbitrary coprime complementary divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_lcm (hz : 0<z) (hx : CornerIndex z x) (hy : CornerIndex z y)
    (he : Nat.lcm x y=z) : Nat.Coprime (z/x) (z/y) := by
  have hu : Nat.gcd (z/x) (z/y)∣z :=
    Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.div_dvd_of_dvd hx.2.2)
  have hv : x∣z/Nat.gcd (z/x) (z/y) := by
    rw [Nat.dvd_div_iff_mul_dvd hu,Nat.mul_comm,←Nat.dvd_div_iff_mul_dvd hx.2.2]
    exact Nat.gcd_dvd_left ..
  have hw : y∣z/Nat.gcd (z/x) (z/y) := by
    rw [Nat.dvd_div_iff_mul_dvd hu,Nat.mul_comm,←Nat.dvd_div_iff_mul_dvd hy.2.2]
    exact Nat.gcd_dvd_right ..
  have hd := Nat.lcm_dvd hv hw
  rw [he,Nat.dvd_div_iff_mul_dvd hu,Nat.mul_comm,←Nat.dvd_div_iff_mul_dvd (Nat.dvd_refl _),
    Nat.div_self hz] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem orbit_code_round (hz : q<z) (hd : d∣z)
    (hm : q<u*d) : q*(z/d)≤u*(z-1) := by
  have h₁ := Nat.pos_of_dvd_of_pos hd (show 0<z by omega)
  apply Nat.le_of_mul_le_mul_left _ h₁
  rw [Nat.mul_left_comm,Nat.mul_div_cancel' hd,←Nat.mul_assoc d,Nat.mul_comm d u]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (show q+1≤u*d by omega))
  rw [Nat.succ_mul]
  conv_lhs => rw [show z=(z-1)+1 by omega,Nat.mul_succ]
  omega

theorem Peak.orbit_code_fit (h : Peak p q z)
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (hr : r∣z) (hs : s∣z) (hl : 1<r) (he : r<s) (hm : s<q)
    (hc : Nat.Coprime r s) (hn : 2*q≤r*s) :
    a z^i*(a (q*(z/r))*a (q*(z/s)))≤a (z-1)^(i+1)*a (q*z) := by
  have hz := h.base
  have h₀ := Nat.le_of_dvd (by omega : 0<z) (hc.mul_dvd_of_dvd_of_dvd hr hs)
  have hq' := h.pair.right.large
  have hp' := h.pair.left.large
  have h₁ := Nat.le_mul_of_pos_left i hi
  obtain ⟨u,v,hu,hv,ho,ha,hb,hc⟩ := orbit_final_round (by omega : 300≤q) hl he hm hn
  have h₂ : 5*(u*(v*(z-1)))≤4*(q*z) := by
    rw [←Nat.mul_assoc u v,←Nat.mul_assoc,←Nat.mul_assoc 4]
    exact Nat.mul_le_mul hc (Nat.sub_le _ _)
  have h₃ : u*(v*(z-1))<p*q*z := by
    rw [Nat.mul_assoc]
    exact lt_of_le_of_lt (by omega : u*(v*(z-1))≤q*z) (lt_index hp' (by positivity))
  have h₄ := h.before.origin_short_product hu hv (by omega : 1<z-1) (.inl ho) h₃
    (orbit_code_round (by omega) hr ha) (orbit_code_round (by omega) hs hb) le_rfl le_rfl
  apply le_trans (Nat.mul_le_mul_left _ h₄)
  rw [←Nat.mul_assoc,Nat.pow_succ,Nat.mul_right_comm (a (z-1)^i)]
  exact Nat.mul_le_mul_right _ (h.orbit_final_run hi hp hq hw h₂)

end A211384Rounding
#print axioms A211384Rounding.orbit_code_lcm
#print axioms A211384Rounding.orbit_code_round
#print axioms A211384Rounding.Peak.orbit_code_fit
