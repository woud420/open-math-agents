import A211384Track22FiniteGreedyOriginOrbitPart

/-!
# A single target's valuation accounts for the entire exterior demand
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f : Nat→Nat}

theorem origin_orbit_quot_pos (hp : 0<p) (hj : 0<j) (i : Nat) : 0<originOrbitQuot p i j :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (positive (Nat.mul_pos hp hj))

theorem origin_orbit_meet_pos (hp : 0<p) (hj : 0<j) (i : Nat) : 0<originOrbitMeet p i j :=
  Nat.gcd_pos_of_pos_left _ (origin_orbit_quot_pos hp hj i)

theorem OriginOrbitMap.value (hf : OriginOrbitMap p z f) (hp : 0<p) (hz : 0<z)
    (hi : i∈originCaps p z) (t : Nat) :
    (originOutsideLoss p z i).factorization t ≤
      (originOrbitQuot p i (f t)^2).factorization t ∧
    (originOutsideLoss p z i).factorization t ≤
      (lossDiv p p (f t)*originOrbitMeet p i (f t)^2).factorization t := by
  have hv : ∀ j∈originCaps p z,0<j := fun _ hj=>((origin_caps_iff hz).mp hj).1.1.1
  have hi' := hv i hi
  have ht := Nat.mul_pos hp hp
  have h₀ : 0<1 := by decide
  have h₁ := origin_outside_pos hz hp p i
  have h₂ := origin_outside_pos hz ht p i
  have h₃ := origin_outside_pos hz h₀ p i
  have hj := (hf t).1
  have hu := (hf t).2
  have ha : (originCapsLcm p z p).factorization t ≤ (a (p*f t)).factorization t :=
    origin_value_bound (f:=originLeaf p) (fun _ hj=>positive (Nat.mul_pos hp (hv _ hj))) hu
  let j := f t
  have hj' := hv j hj
  have hm := origin_orbit_meet_pos hp hj' i
  have he := loss_pos (q:=p) hp hj'
  have hq := origin_orbit_quot_pos hp hj' i
  have hx := joint_value_dvd (positive hi') (positive (Nat.mul_pos hp hi'))
    (divides (Nat.dvd_mul_left ..)) t
  have hu' : ∀ q,0<q → (a (q*j)).factorization t≤(originCapsLcm p z q).factorization t :=
    fun q hq=>joint_value_dvd (positive (Nat.mul_pos hq hj')) (origin_caps_lcm_pos hz p hq)
      (Finset.dvd_lcm (f:=originLeaf q) hj) t
  have hc := hu' _ ht
  have hd' := hu' _ h₀
  have hs := origin_value_mul (q_pos hp (Nat.mul_pos hp hi')) (positive (Nat.mul_pos hp hi')) t
  rw [quot,←Nat.mul_assoc] at hs
  rw [Nat.one_mul] at hd'
  change _≤(originOrbitQuot p i j^2).factorization t ∧
    _≤(lossDiv p p j*originOrbitMeet p i j^2).factorization t
  simp only [originOutsideLoss,joint_value_residual (Nat.pow_pos h₁) (Nat.mul_pos h₂ h₃),
    origin_value_mul he (Nat.pow_pos hm),origin_loss_value hp hj']
  simp only [pow_two,origin_value_mul h₁ h₁,origin_value_mul h₂ h₃,origin_value_mul hm hm,
    origin_value_mul hq hq]
  simp only [originOrbitMeet,
    Nat.factorization_gcd hq.ne' (q_pos hp (Nat.mul_pos hp hi')).ne',Finsupp.inf_apply]
  unfold originOutside originOrbitQuot
  simp only [joint_value_residual (origin_caps_lcm_pos hz p hp) (positive (Nat.mul_pos hp hi')),
    joint_value_residual (origin_caps_lcm_pos hz p ht) (positive (Nat.mul_pos ht hi')),
    Nat.one_mul,joint_value_residual (origin_caps_lcm_pos hz p h₀) (positive hi'),
    joint_value_residual (positive (Nat.mul_pos hp hj')) (positive (Nat.mul_pos hp hi'))]
  change _≤(a (p*j)).factorization t at ha
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_orbit_quot_pos
#print axioms A211384Rounding.origin_orbit_meet_pos
#print axioms A211384Rounding.OriginOrbitMap.value
