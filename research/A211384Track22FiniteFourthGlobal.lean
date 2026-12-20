import A211384Track22FiniteFourthLog

/-!
# A fixed power of the entire base at one exceptional deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.root_scale (h : Prior n) (hz : 1<z) (hn : z≤n)
    (hl : i=Nat.log 2 (Nat.sqrt z)) (hh : j=Nat.log 2 i+1) (hj : 12≤j)
    (hg : d≤z.primeFactors.card) (ha : b=25344) :
    z^(2*d)≤a (Nat.sqrt z)^b := by
  have hp : 0< i := by
    by_contra! he
    rw [show i=0 by omega,Nat.log_zero_right] at hh
    omega
  have hi : 2^(j-1)≤ i := by rw [hh,Nat.add_sub_cancel];exact Nat.pow_log_le_self _ hp.ne'
  have hu : z<2^(3*i) := by
    have hw : Nat.sqrt z<2^(i+1) := by rw [hl];exact Nat.lt_pow_succ_log_self (by decide) _
    have hv : 2≤ i := le_trans (show 2^1≤2^(j-1) from
      Nat.pow_le_pow_right (by decide) (by omega)) hi
    apply lt_of_lt_of_le (Nat.lt_succ_sqrt z) (le_trans (Nat.mul_self_le_mul_self hw) _)
    rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc := fourth_count (by omega) hu hj hi
  exact root_power_save ha (by omega) hu le_rfl (le_trans (Nat.mul_le_mul_left _ hg) hc)
    (h.dilation_log (lt_of_lt_of_le (Nat.sqrt_lt_self hz) hn) hl hh hj)

theorem root_find {A R : Nat} (hp : 0<p) (_hz : 1<z) (ha : 0<A)
    (ht : z^(2*(rungFront p z k).card)≤R^A)
    (hw : ∀ r∈rungFront p z k,spanRisePart p z r^A≤z) :
    ∃ d, RungEarly p z k d ∧ 0<d ∧ d^2≤R := by
  let D := ∏ r∈rungFront p z k,spanRisePart p z r
  have hd : 0<D := Finset.prod_pos (fun _ hr=>Nat.pos_of_dvd_of_pos (residual_dvd ..)
    (positive (Nat.mul_pos hp (tie_mass_div (Finset.mem_filter.mp hr).1).1)))
  refine ⟨D,?_,hd,?_⟩
  · intro r hr hv hn
    exact (residual_spec (positive (Nat.mul_pos hp (tie_mass_div hr).1))).mp
      (Finset.dvd_prod_of_mem (spanRisePart p z) (Finset.mem_filter.mpr ⟨hr,hv,hn⟩))
  have hu : D^A≤z^(rungFront p z k).card := by
    unfold D
    rw [←Finset.prod_pow,←Finset.prod_const]
    exact Finset.prod_le_prod' hw
  apply Nat.le_of_not_lt
  intro he
  have hh := Nat.pow_lt_pow_left he ha.ne'
  rw [←Nat.pow_mul,Nat.mul_comm 2 A,Nat.pow_mul] at hh
  rw [Nat.mul_comm 2,Nat.pow_mul] at ht
  exact Nat.not_le_of_gt hh (le_trans (Nat.pow_le_pow_left hu 2) ht)

end A211384Rounding
#print axioms A211384Rounding.Prior.root_scale
#print axioms A211384Rounding.root_find
