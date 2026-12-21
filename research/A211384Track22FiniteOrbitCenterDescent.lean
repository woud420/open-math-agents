import A211384Track22FiniteOrbitCenterBoth

/-!
# Descent from the combined slot bound using only the two full quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem Peak.orbit_center_high (h : Peak p q z)
    (hl : ∀ r∈l, OrbitRow p z r) (hk : 0<k)
    (hp : (∏ r∈l,r)^k<p) (hq : (∏ r∈l,r)^k<q)
    (hh : a (z-1)<2*(slots p q z+1)) (hz : 27≤z) :
    a (z-1)^(l.card*k)*orbitCharge z l^k < 3^(l.card*k)*(Q q z*Q p z) := by
  have ht := h.orbit_center_slots hl hk hp hq
  have he := above (by omega : 1<z-1)
  have hv := Nat.pow_le_pow_left (show a (z-1)≤3*slots p q z by omega) (l.card*k)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hv)
  rw [Nat.mul_pow,Nat.mul_assoc,Nat.pow_mul (slots ..),←Nat.mul_pow]
  exact Nat.mul_lt_mul_of_pos_left ht (Nat.pow_pos (by decide))

theorem Peak.orbit_center_descent (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hl : ∀ r∈l, OrbitRow p z r) (hk : 0<k)
    (hp : (∏ r∈l,r)^k<p) (hq : (∏ r∈l,r)^k<q)
    (ht : 3^(l.card*k)*(Q q z*Q p z)≤a (z-1)^(2*(l.card*k))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  have hu := h.orbit_center_high hl hk hp hq hh hz
  have ha := h.modulus_square_high hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at ha
  have hv : a (z-1)^l.card≤orbitCharge z l := by
    rw [orbitCharge,←Finset.prod_const]
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨hr,hd,_,_,_⟩ := hl r hr
    have hx := Nat.div_lt_self (by omega : 0<z) hr.large
    have hy := Nat.div_pos (Nat.le_of_dvd (by omega : 0<z) hd) (Nat.zero_lt_of_lt hr.large)
    apply Nat.le_of_mul_le_mul_right _ (positive hy)
    rw [quot,Nat.mul_div_cancel' hd]
    exact le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : z/r≤z-1)))
      (by rw [←sq];exact ha.le)
  apply not_lt_of_ge _ hu
  rw [show 2*(l.card*k)=l.card*k+l.card*k by omega,Nat.pow_add] at ht
  exact le_trans ht (Nat.mul_le_mul_left _ (by rw [Nat.pow_mul];exact Nat.pow_le_pow_left hv _))

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_center_high
#print axioms A211384Rounding.Peak.orbit_center_descent
