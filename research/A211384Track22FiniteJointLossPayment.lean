import A211384Track22FiniteJointLossNet

/-!
# Counting rows once and the remaining pairs by their two prime indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointLow (f g : Nat → Nat) (k r : Nat) := if f r^k≤g r then f r else 1

theorem joint_low_dvd {f g : Nat → Nat} (h : f r^k≤g r) : f r∣jointLow f g k r := by
  rw [jointLow,if_pos h]

theorem joint_low_bound {f g : Nat → Nat} (h : 0<g r) : jointLow f g k r^k≤g r := by
  unfold jointLow
  split
  · assumption
  rw [Nat.one_pow]
  exact h

theorem joint_low_pos {f g : Nat → Nat} (h : 0<f r) : 0<jointLow f g k r := by
  unfold jointLow
  split <;> omega

def jointThreshold (p q z k b : Nat) :=
  ∏ r∈jointFront p z,jointLow (jointRow p q z b) (fun _=>z) k r

def jointSmall (p q z k b : Nat) :=
  ∏ r∈jointFront p z,∏ s∈jointFront q z,jointLow (jointNet p q z b r) (r*·) k s

theorem joint_threshold_pos (hp : 0<p) (hq : 0<q) :
    0<jointThreshold p q z k b :=
  Finset.prod_pos fun _ hr=>joint_low_pos (joint_row_pos hp hq hr)

theorem joint_small_pos (hp : 0<p) (hq : 0<q) :
    0<jointSmall p q z k b :=
  Finset.prod_pos fun _ hr=>Finset.prod_pos fun _ hs=>joint_low_pos (joint_net_pos hp hq hr hs)

theorem joint_threshold_bound (hz : 0<z) :
    jointThreshold p q z k b^k≤z^z.primeFactors.card := by
  apply le_trans _ (Nat.pow_le_pow_right hz (Finset.card_le_card
    (show jointFront p z⊆z.primeFactors from Finset.filter_subset _ _)))
  rw [jointThreshold,←Finset.prod_pow,←Finset.prod_const]
  exact Finset.prod_le_prod' fun _ _=>joint_low_bound hz

theorem joint_front_bound (hz : 0<z) : (∏ r∈jointFront p z,r)≤z :=
  Nat.le_of_dvd hz (Nat.dvd_trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd z))

theorem joint_small_bound (hz : 0<z) :
    jointSmall p q z k b^k≤z^z.primeFactors.card*z^z.primeFactors.card := by
  have hu : ∀ r∈jointFront p z, 0<r := fun _ hr=>
    (Nat.mem_primeFactors.mp (joint_front_mem hr).1).1.pos
  have hv : ∀ s∈jointFront q z, 0<s := fun _ hs=>
    (Nat.mem_primeFactors.mp (joint_front_mem hs).1).1.pos
  have hm : jointSmall p q z k b^k≤∏ r∈jointFront p z,∏ s∈jointFront q z,r*s := by
    rw [jointSmall,←Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro r hr
    rw [←Finset.prod_pow]
    exact Finset.prod_le_prod' fun s hs=>joint_low_bound (Nat.mul_pos (hu _ hr) (hv _ hs))
  apply le_trans hm
  have h₁ : ∀ r : Nat, (∏ s∈jointFront q z,r*s)=r^(jointFront q z).card*(∏ s∈jointFront q z,s) := by
    intro r
    rw [Finset.prod_mul_distrib (f:=fun _=>r) (g:=fun s=>s),Finset.prod_const]
  simp_rw [h₁]
  rw [Finset.prod_mul_distrib (f:=fun r=>r^(jointFront q z).card)
    (g:=fun _=>∏ s∈jointFront q z,s),Finset.prod_const,Finset.prod_pow]
  exact Nat.mul_le_mul
    (le_trans (Nat.pow_le_pow_left (joint_front_bound hz) _)
      (Nat.pow_le_pow_right hz (Finset.card_le_card (Finset.filter_subset _ _))))
    (le_trans (Nat.pow_le_pow_left (joint_front_bound hz) _)
      (Nat.pow_le_pow_right hz (Finset.card_le_card (Finset.filter_subset _ _))))

end A211384Rounding
#print axioms A211384Rounding.joint_threshold_pos
#print axioms A211384Rounding.joint_small_pos
#print axioms A211384Rounding.joint_threshold_bound
#print axioms A211384Rounding.joint_small_bound
