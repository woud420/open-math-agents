import A211384Track22RecoverPriorExcess
import A211384Track22FiniteJointLossOrigin

/-!
# Counting simultaneous exceptional factors above arbitrary polynomial thresholds
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Filter Finset

def priorRows (p q z c m : ℕ) :=
  ∏ r ∈ jointFront p z, jointLow (jointRow p q z c) (fun _ => z^m) 1 r

def priorCells (p q z c m : ℕ) :=
  ∏ r ∈ jointFront p z, ∏ s ∈ jointFront q z,
    jointLow (jointNet p q z c r) (fun s => (r*s)^m) 1 s

def priorCost (p q z c m : ℕ) :=
  (priorRows p q z c m * priorRows q p z c m * priorCells p q z c m) * c

def priorTotal (p q z c m : ℕ) :=
  priorCost p q z c m * (jointFar p z * jointFar q z)

variable {m : ℕ}

theorem prior_rows_pos (hp : 0<p) (hq : 0<q) : 0 < priorRows p q z c m :=
  prod_pos fun _ hr => joint_low_pos (joint_row_pos hp hq hr)

theorem prior_cost_pos (hp : 0<p) (hq : 0<q) (hc : 0<c) : 0 < priorCost p q z c m :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (prior_rows_pos hp hq) (prior_rows_pos hq hp))
    (prod_pos fun _ hr => prod_pos fun _ hs => joint_low_pos (joint_net_pos hp hq hr hs))) hc

theorem prior_total_dvd (p q z c m : ℕ) : c ∣ priorTotal p q z c m :=
  Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)

theorem prior_low {f g : ℕ → ℕ} (h : 0 < g r) : jointLow f g 1 r ≤ g r := by
  simpa only [pow_one] using joint_low_bound (f:=f) (k:=1) h

theorem prior_rows_bound (hz : 0<z) :
    priorRows p q z c m ≤ z^(m*#z.primeFactors) := by
  rw [Nat.pow_mul]
  apply le_trans _ (Nat.pow_le_pow_right (Nat.pow_pos hz) (card_le_card
    (show jointFront p z ⊆ z.primeFactors from filter_subset _ _)))
  rw [← prod_const]
  exact prod_le_prod' fun _ _ => prior_low (Nat.pow_pos hz)

theorem prior_cells_bound (hz : 0<z) :
    priorCells p q z c m ≤ z^(2*m*#z.primeFactors) := by
  have hu : ∀ r ∈ jointFront p z, 0<r := fun _ hr =>
    (Nat.mem_primeFactors.mp (joint_front_mem hr).1).1.pos
  have hv : ∀ s ∈ jointFront q z, 0<s := fun _ hs =>
    (Nat.mem_primeFactors.mp (joint_front_mem hs).1).1.pos
  have hm : priorCells p q z c m ≤ (∏ r ∈ jointFront p z, ∏ s ∈ jointFront q z, r*s)^m := by
    rw [priorCells,←prod_pow]
    apply prod_le_prod'
    intro r hr
    rw [←prod_pow]
    exact prod_le_prod' fun s hs => prior_low (Nat.pow_pos (Nat.mul_pos (hu _ hr) (hv _ hs)))
  apply le_trans hm
  rw [show 2*m*#z.primeFactors = (#z.primeFactors+#z.primeFactors)*m by ring,
    Nat.pow_mul,Nat.pow_add]
  apply Nat.pow_le_pow_left
  have h₁ : ∀ r : ℕ, (∏ s ∈ jointFront q z,r*s)=r^#(jointFront q z)*(∏ s ∈ jointFront q z,s) := by
    intro r
    rw [prod_mul_distrib (f:=fun _=>r) (g:=fun s=>s),prod_const]
  simp_rw [h₁]
  rw [prod_mul_distrib (f:=fun r=>r^#(jointFront q z))
    (g:=fun _=>∏ s ∈ jointFront q z,s),prod_const,prod_pow]
  exact Nat.mul_le_mul
    (le_trans (Nat.pow_le_pow_left (joint_front_bound hz) _)
      (Nat.pow_le_pow_right hz (card_le_card (filter_subset _ _))))
    (le_trans (Nat.pow_le_pow_left (joint_front_bound hz) _)
      (Nat.pow_le_pow_right hz (card_le_card (filter_subset _ _))))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_rows_pos
#print axioms A211384Rounding.LastFall.prior_cost_pos
#print axioms A211384Rounding.LastFall.prior_total_dvd
#print axioms A211384Rounding.LastFall.prior_low
#print axioms A211384Rounding.LastFall.prior_rows_bound
#print axioms A211384Rounding.LastFall.prior_cells_bound
