import A211384Track22RecoverPriorPowerShare

/-!
# Every pair of supporting deletions has an exceptional residual
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset Filter

variable {m : ℕ}

theorem prior_dvd_low {f g : ℕ → ℕ} (h : f r ≤ g r) : f r ∣ jointLow f g 1 r :=
  joint_low_dvd (by rwa [pow_one])

theorem prior_grid (hp : 0<p) (hq : 0<q)
    (hr : r∈jointFront p z) (hs : s∈jointFront q z)
    (he : ¬jointCell p q z r s∣priorTotal p q z c m) :
    z^m < jointRow p q z c r ∧ z^m < jointRow q p z c s ∧ (r*s)^m < jointNet p q z c r s := by
  have hh : ¬jointNet p q z c r s ∣ priorRows p q z c m * priorRows q p z c m *
      priorCells p q z c m := by
    intro ht
    exact he (Nat.dvd_mul_right_of_dvd ((residual_spec (joint_cell_pos hp hq
      (joint_front_mem hr).1 (joint_front_mem hs).1)).mp ht) _)
  refine ⟨?_,?_,?_⟩
  · by_contra! h₁
    apply hh
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_mul_right_of_dvd
    exact Nat.dvd_trans (joint_net_row hs) (Nat.dvd_trans
      (prior_dvd_low (g:=fun _=>z^m) h₁)
      (dvd_prod_of_mem (jointLow (jointRow p q z c) (fun _=>z^m) 1) hr))
  · by_contra! h₁
    apply hh
    rw [joint_net_swap]
    apply Nat.dvd_mul_right_of_dvd
    apply Nat.dvd_mul_left_of_dvd
    exact Nat.dvd_trans (joint_net_row hr) (Nat.dvd_trans
      (prior_dvd_low (g:=fun _=>z^m) h₁)
      (dvd_prod_of_mem (jointLow (jointRow q p z c) (fun _=>z^m) 1) hs))
  by_contra! h₁
  apply hh
  apply Nat.dvd_mul_left_of_dvd
  let f := fun r=>jointLow (jointNet p q z c r) (fun s => (r*s)^m) 1
  exact Nat.dvd_trans (prior_dvd_low (g:=fun s => (r*s)^m) h₁)
    (Nat.dvd_trans (dvd_prod_of_mem (f r) hs)
      (dvd_prod_of_mem (fun r=>∏ s∈jointFront q z,f r s) hr))

def PriorGrid (p q z c m w i j : ℕ) :=
  ∀ r∈(z/i).primeFactors, ∀ s∈(z/j).primeFactors,
    r∈jointFront p z ∧ s∈jointFront q z ∧ w∣jointNet p q z c r s ∧
    z^m < jointRow p q z c r ∧ z^m < jointRow q p z c s ∧ (r*s)^m < jointNet p q z c r s

theorem prior_grid_all (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hj : CornerIndex z j)
    (hw : 1<w) (he : w∣originJoint p q z (priorTotal p q z c m) i j) :
    PriorGrid p q z c m w i j := by
  intro r hr s hs
  have ht := (joint_cover hi hr).1
  have hu := (joint_cover hj hs).1
  have hd : ¬jointCell p q z r s∣priorTotal p q z c m := by
    intro hd
    have hv := Nat.dvd_trans he (joint_cover_net hp hq hi hj hr hs (Nat.dvd_refl _))
    have hl : jointNet p q z (priorTotal p q z c m) r s∣1 :=
      (residual_spec (joint_cell_pos hp hq ht hu)).mpr (by rwa [Nat.one_mul])
    exact (Nat.ne_of_gt hw) (Nat.eq_one_of_dvd_one (Nat.dvd_trans hv hl))
  have h₁ := joint_extra hp hq ht hu (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _) hd
  have h₂ := joint_extra hq hp hu ht (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _)
    (c:=priorTotal p q z c m) (by rwa [joint_cell_swap])
  exact ⟨h₁,h₂,Nat.dvd_trans he (joint_cover_net hp hq hi hj hr hs (prior_total_dvd ..)),
    prior_grid hp hq h₁ h₂ hd⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.prior_dvd_low
#print axioms A211384Rounding.LastFall.prior_grid
#print axioms A211384Rounding.LastFall.prior_grid_all
