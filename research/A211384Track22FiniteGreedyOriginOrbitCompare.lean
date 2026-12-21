import A211384Track22FiniteGreedyOriginOrbitTriple

/-!
# Subtracting the two sides before taking the positive part
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {f : Nat→Nat}

theorem OriginOrbitMap.compare (hf : OriginOrbitMap p z f) (hp : 0<p) (hz : 0<z)
    (hi : i∈originCaps p z) (t : Nat) :
    (originOutsideLoss p z i).factorization t ≤
      ((Q p (f t)).factorization t+(Q p (p*i)).factorization t)-
        ((Q p i).factorization t+(Q p (p*f t)).factorization t) := by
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
  have hu' : ∀ q,0<q → (a (q*j)).factorization t≤(originCapsLcm p z q).factorization t :=
    fun q hq=>joint_value_dvd (positive (Nat.mul_pos hq hj')) (origin_caps_lcm_pos hz p hq)
      (Finset.dvd_lcm (f:=originLeaf q) hj) t
  have hc := hu' _ ht
  have hd' := hu' _ h₀
  have hs := origin_value_mul (q_pos hp (Nat.mul_pos hp hi')) (positive (Nat.mul_pos hp hi')) t
  rw [quot,←Nat.mul_assoc] at hs
  rw [Nat.one_mul] at hd'
  change _≤((Q p j).factorization t+(Q p (p*i)).factorization t)-
    ((Q p i).factorization t+(Q p (p*j)).factorization t)
  have hb := origin_value_mul (q_pos hp hi') (positive hi') t
  rw [quot] at hb
  have hb' := origin_value_mul (q_pos hp hj') (positive hj') t
  rw [quot] at hb'
  have hs' := origin_value_mul (q_pos hp (Nat.mul_pos hp hj')) (positive (Nat.mul_pos hp hj')) t
  rw [quot,←Nat.mul_assoc] at hs'
  rw [originOutsideLoss,joint_value_residual (Nat.pow_pos h₁) (Nat.mul_pos h₂ h₃),
    pow_two,origin_value_mul h₁ h₁,origin_value_mul h₂ h₃]
  unfold originOutside
  rw [joint_value_residual (origin_caps_lcm_pos hz p hp) (positive (Nat.mul_pos hp hi')),
    joint_value_residual (origin_caps_lcm_pos hz p ht) (positive (Nat.mul_pos ht hi')),
    Nat.one_mul,joint_value_residual (origin_caps_lcm_pos hz p h₀) (positive hi')]
  change _≤(a (p*j)).factorization t at ha
  omega

end A211384Rounding
#print axioms A211384Rounding.OriginOrbitMap.compare
