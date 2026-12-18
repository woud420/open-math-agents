import A211384Track21TripleRepeated

/-!
# Adjacent doubling estimates from earlier terms
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19


def checkShift (u : ℕ) : List ℕ → Bool
  | [] => decide (1250000≤u)
  | v::vs =>
    decide (500≤u ∧ u≤v ∧ v≤1250000 ∧ 0<readTerm (2*v+500) ∧
      readTerm (2*v+500)*table5 (2*v) < readTerm (4*u-500)*table5 u) &&
    checkShift v vs

theorem checkedShift {xs : List ℕ} (hc : checkShift u xs=true)
    (hl : u≤z) (hu : z<1250000)
    (ha : 2*(z-1)≤t) (hb : t≤2*(z+1)) :
    mult 2 z< mult 2 t := by
  induction xs generalizing u with
  | nil =>
    have := of_decide_eq_true (show decide (1250000≤u)=true from hc)
    omega
  | cons v vs ih =>
    rw [checkShift,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hh,hv,hv',hd,hr⟩,hc⟩ := hc
    by_cases hz : z≤v
    · have hn : readTerm (4*u-500)≠0 := by intro h;rw [h,zero_mul] at hr;omega
      rw [table_eq (2*v) (by omega) (by omega),table_eq u (by omega) (by omega),
        readTerm_eq (by omega : 0<2*v+500) (by omega) hd.ne',
        readTerm_eq (by omega : 0<4*u-500) (by omega) hn] at hr
      have h₀ := (Nat.mul_le_mul (increasing.monotone (show t≤2*v+500 by omega))
        (increasing.monotone (show 2*z≤2*v by omega))).trans_lt (hr.trans_le
          (Nat.mul_le_mul (increasing.monotone (show 4*u-500≤2*t by omega))
            (increasing.monotone hl)))
      rw [mul_comm (a t),mult_eq 2 z,mult_eq 2 t,mul_right_comm (mult 2 t)] at h₀
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h₀)
    exact ih hc (by omega)

set_option maxHeartbeats 220000000 in
theorem shift_two (hl : 105000≤z) (hu : z<1250000)
    (ha : 2*(z-1)≤t) (hb : t≤2*(z+1)) :
    mult 2 z< mult 2 t :=
  checkedShift (xs:=[115000,131000,146000,179000,188000,221000,246000,
    275000,323500,363000,396000,463000,510000,570500,582500,676000,740000,
    827500,939000,1110500,1192500,1250000]) (by decide +kernel) hl hu ha hb

theorem First.double_two (h : First 2 q q) : 1250000<q := by
  have hz := h.double_top.binary_floor
  have hq := h.hq.eq_two_or_odd
  by_contra! hu
  have hh : q<1250000 := by omega
  have he : q*q-1=(q-1)*(q+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  by_cases hc : 4∣q+1
  · have hm : ((q-1)/2)*(2*(q+1))=q*q-1 := by
      rw [←mul_assoc,show (q-1)/2*2=q-1 by omega,he]
    exact (h.power_one (by omega) hm (.inr (by omega))).not_ge
      (shift_two (by omega) hh (by omega) le_rfl).le
  have hm : ((q+1)/2)*(2*(q-1))=q*q-1 := by
    rw [←mul_assoc,show (q+1)/2*2=q+1 by omega,mul_comm,he]
  exact (h.power_one (by omega) hm (.inr (by omega))).not_ge
    (shift_two (by omega) hh le_rfl (by omega)).le

theorem First.double_all (h : First p q q) (hq : p≤q) : 1250000<q := by
  by_cases hp : p=2
  · subst p
    exact h.double_two
  exact h.double_odd (by have := h.hp.two_le;omega) hq

end A211384Track20
#print axioms A211384Track20.checkedShift
#print axioms A211384Track20.shift_two
#print axioms A211384Track20.First.double_two
#print axioms A211384Track20.First.double_all
