import A211384Track22FiniteGreedyOriginIntervalsResult

/-!
# Retaining the full greedy multiplier at large steps while paying once for incomparable overlaps
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originRaw (b u : Nat) := if b<multiplier u then multiplier u else 1

def originPartners (x u : Nat) := x.properDivisors.filter (fun v=>¬u∣v ∧ ¬v∣u)

def originShareBill (x b u : Nat) :=
  ∏ v∈originPartners x u,Nat.gcd (originRaw b u) (originRaw b v)

def originRawBill (x b : Nat) := ∏ u∈x.properDivisors,originShareBill x b u

def originTrim (x b u : Nat) := residual (originRaw b u) (originShareBill x b u)

theorem origin_raw_pos (b u : Nat) : 0<originRaw b u := by
  unfold originRaw;split <;> omega

theorem origin_raw_step (hu : 0<u) (b : Nat) :
    originRaw b u∣multiplier u ∧ multiplier u∣originRaw b u*Nat.lcmUpto b := by
  unfold originRaw
  split
  · exact ⟨Nat.dvd_refl _,Nat.dvd_mul_right ..⟩
  next h =>
    rw [Nat.one_mul]
    exact ⟨one_dvd _,tie_lcm_dvd (mul_pos_of_step hu) (Nat.le_of_not_lt h)⟩

theorem origin_share_pos (x b u : Nat) : 0<originShareBill x b u :=
  Finset.prod_pos fun _ _=>Nat.gcd_pos_of_pos_left _ (origin_raw_pos b u)

theorem origin_raw_bill_pos (x b : Nat) : 0<originRawBill x b :=
  Finset.prod_pos fun _ _=>origin_share_pos ..

theorem origin_trim_pos (x b u : Nat) : 0<originTrim x b u :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (origin_raw_pos ..)

theorem origin_raw_deduct (x b u : Nat) :
    originTrim x b u∣originRaw b u ∧ originRaw b u∣originTrim x b u*originShareBill x b u :=
  ⟨residual_dvd ..,(residual_spec (origin_raw_pos b u)).mp (Nat.dvd_refl _)⟩

theorem origin_trim_coprime (hu : u∈x.properDivisors) (hv : v∈x.properDivisors)
    (hne : ¬u∣v) (hne' : ¬v∣u) (b : Nat) :
    Nat.Coprime (originTrim x b u) (originTrim x b v) := by
  have hm : Nat.gcd (originRaw b u) (originRaw b v) ∣ originShareBill x b u :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hv,hne,hne'⟩)
  have hn : Nat.gcd (originRaw b v) (originRaw b u) ∣ originShareBill x b v :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hu,hne',hne⟩)
  have hh : Nat.Coprime (residual (originRaw b u) (originRaw b v))
      (residual (originRaw b v) (originRaw b u)) := by
    unfold residual
    rw [Nat.gcd_comm (originRaw b v)]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (origin_raw_pos b u))
  apply Nat.Coprime.of_dvd_left _ (Nat.Coprime.of_dvd_right _ hh)
  · rw [originTrim,residual_spec (origin_raw_pos ..)]
    exact Nat.dvd_trans (dvd_of_eq (residual_mul _ _).symm) (Nat.mul_dvd_mul_left _ hm)
  rw [originTrim,residual_spec (origin_raw_pos ..)]
  exact Nat.dvd_trans (dvd_of_eq (residual_mul _ _).symm) (Nat.mul_dvd_mul_left _ hn)

end A211384Rounding
#print axioms A211384Rounding.origin_trim_coprime
#print axioms A211384Rounding.origin_raw_step
