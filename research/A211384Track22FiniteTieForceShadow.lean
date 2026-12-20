import A211384Track22FiniteTieForceShade

/-!
# Combining quotient repetitions with the total deletion weight
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_shadow_price (h : Prior n) (hp : IsPrime p)
    (hx : 0<x) (hs : SmallFour (p*x)) (hv : x≤v) (hn : v<n) (t : Nat) :
    tieShadow p x (tieThreshold p t)^t≤a v^tieTotal x := by
  rw [tieShadow,tieTotal,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro r hr
  rw [←Nat.pow_mul,Nat.mul_comm _ t,Nat.pow_mul]
  exact Nat.pow_le_pow_left (h.tie_shade_price hp hx hs hv hn hr) _

theorem tie_shade_cover (hp : 0<p) (hi : i∣x) (hx : 0<x) (hr : r∈tieVisible x w i) :
    tieAt p x i∣tieShade p x w r := by
  obtain ⟨_,he,hd⟩ := Finset.mem_filter.mp hr
  have hv := Nat.pos_of_dvd_of_pos hi hx
  apply (residual_spec (positive (Nat.mul_pos hp hv))).mpr
  rw [tieShade,if_pos he]
  apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hd))
  rw [←quot]
  exact Nat.mul_dvd_mul_left _ (divides (Nat.div_dvd_of_dvd he))

theorem tie_shadow_cover (hp : 0<p) (hi : i∣x) (hx : 0<x)
    (hl : (w.factorial^w*i)^(k+1)<x^k) :
    tieAt p x i^(tieTotal x)∣tieShadow p x w^(2*(k+1)) := by
  have ht := tie_visible_weight hi hx w hl
  apply Nat.dvd_trans (Nat.pow_dvd_pow (tieAt p x i) ht.le)
  rw [Nat.mul_comm (2*(k+1)),Nat.pow_mul]
  apply pow_dvd_pow_of_dvd
  rw [←Finset.prod_pow_eq_pow_sum]
  apply Nat.dvd_trans _ (show (∏ r ∈ tieVisible x w i, tieShade p x w r^tieWeight x r)∣
      tieShadow p x w from
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..))
  exact Finset.prod_dvd_prod_of_dvd _ _ fun _ hr=>pow_dvd_pow_of_dvd
    (tie_shade_cover hp hi hx hr) _

def tieBudget (p x k t : Nat) :=
  tieRoot (tieTotal x) (tieShadow p x (tieThreshold p (2*(k+1)*t))^(2*(k+1)))

theorem tie_reservoir_pos (hp : 0<p) (hx : 0<x) (k t : Nat) :
    0<tieBudget p x k t :=
  (tie_root_charge (Nat.pow_pos (tie_shadow_pos hp hx _)) _).1

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_shadow_price
#print axioms A211384Rounding.tie_shade_cover
#print axioms A211384Rounding.tie_shadow_cover
#print axioms A211384Rounding.tie_reservoir_pos
