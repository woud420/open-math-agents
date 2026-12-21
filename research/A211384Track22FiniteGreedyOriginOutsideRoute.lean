import A211384Track22FiniteGreedyOriginOutside

/-!
# The other prime deletions must supply the missing levels by earlier denominators or collisions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originOutsideEarlier (p z i : Nat) := ((originCaps p z).erase i).lcm (lossDiv p p)
def originOutsideMeet (p z i : Nat) := Nat.gcd (originOutside p z p i) (Q p (p*i))

theorem origin_outside_earlier_pos (hp : 0<p) (hz : 0<z) (i : Nat) :
    0<originOutsideEarlier p z i := Nat.pos_of_ne_zero
      (Finset.lcm_ne_zero_iff.mpr (fun _ hj=>(loss_pos hp
        ((origin_caps_iff hz).mp (Finset.mem_erase.mp hj).2).1.1.1).ne'))

theorem origin_outside_meet_pos (hp : 0<p) (hz : 0<z) (i : Nat) :
    0<originOutsideMeet p z i := Nat.gcd_pos_of_pos_left _ (origin_outside_pos hz hp p i)

theorem origin_outside_route (hp : 0<p) (hz : 0<z) (hi : i∈originCaps p z) :
    originOutsideLoss p z i∣originOutsideEarlier p z i*originOutsideMeet p z i^2 := by
  have hv : ∀ j∈originCaps p z,0<j := fun _ hj=>((origin_caps_iff hz).mp hj).1.1.1
  have hi' := hv i hi
  have ht := Nat.mul_pos hp hp
  have h₀ : 0<1 := by decide
  have he := origin_outside_earlier_pos hp hz i
  have hm := origin_outside_meet_pos hp hz i
  have h₁ := origin_outside_pos hz hp p i
  have h₂ := origin_outside_pos hz ht p i
  have h₃ := origin_outside_pos hz h₀ p i
  apply (Nat.factorization_prime_le_iff_dvd (origin_outside_loss_pos hp hz i).ne'
    (Nat.mul_pos he (Nat.pow_pos hm)).ne').mp
  intro t _
  obtain ⟨j,hj,hu⟩ := Finset.exists_max_image (originCaps p z)
    (fun j=>(a (p*j)).factorization t) ⟨i,hi⟩
  have ha : (originCapsLcm p z p).factorization t ≤ (a (p*j)).factorization t :=
    origin_value_bound (f:=originLeaf p) (fun _ hj=>positive (Nat.mul_pos hp (hv _ hj))) hu
  by_cases hn : j=i
  · subst j
    have hw := joint_value_residual (origin_caps_lcm_pos hz p hp)
      (positive (Nat.mul_pos hp hi')) t
    have hs : (originOutside p z p i).factorization t=0 := hw.trans (Nat.sub_eq_zero_of_le ha)
    rw [originOutsideLoss,joint_value_residual (Nat.pow_pos h₁) (Nat.mul_pos h₂ h₃),
      pow_two,origin_value_mul h₁ h₁,hs]
    omega
  have hj' := hv j hj
  have hd : (lossDiv p p j).factorization t ≤ (originOutsideEarlier p z i).factorization t :=
    joint_value_dvd (loss_pos hp hj') he (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hn,hj⟩)) t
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
  rw [origin_loss_value hp hj'] at hd
  rw [origin_value_mul he (Nat.pow_pos hm),originOutsideLoss,
    joint_value_residual (Nat.pow_pos h₁) (Nat.mul_pos h₂ h₃),pow_two,pow_two,
    origin_value_mul h₁ h₁,origin_value_mul h₂ h₃,origin_value_mul hm hm,originOutsideMeet,
    Nat.factorization_gcd h₁.ne' (q_pos hp (Nat.mul_pos hp hi')).ne',Finsupp.inf_apply]
  unfold originOutside
  rw [joint_value_residual (origin_caps_lcm_pos hz p hp) (positive (Nat.mul_pos hp hi')),
    joint_value_residual (origin_caps_lcm_pos hz p ht) (positive (Nat.mul_pos ht hi')),
    Nat.one_mul,joint_value_residual (origin_caps_lcm_pos hz p h₀) (positive hi')]
  change _≤_+ (min _ _+min _ _)
  omega

end A211384Rounding
#print axioms A211384Rounding.origin_outside_route
