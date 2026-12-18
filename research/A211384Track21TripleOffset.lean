import A211384Track21TripleShift

/-!
# A comparison at twice a square plus a small offset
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


def checkOffset (u : ℕ) : List ℕ → Bool
  | [] => decide (1250000≤u)
  | v::vs =>
    decide (500≤u ∧ u≤v ∧ v≤1250000 ∧ 0<readTerm (2*v+8000) ∧
      readTerm (2*v+8000)*table5 (2*v) < readTerm (4*u)*table5 u) &&
    checkOffset v vs

theorem checkedOffset {xs : List ℕ} (hc : checkOffset u xs=true)
    (hl : u≤z) (hu : z<1250000)
    (ha : 2*z≤t) (hb : t≤2*z+8000) :
    mult 2 z< mult 2 t := by
  induction xs generalizing u with
  | nil =>
    have := of_decide_eq_true (show decide (1250000≤u)=true from hc)
    omega
  | cons v vs ih =>
    rw [checkOffset,Bool.and_eq_true,decide_eq_true_eq] at hc
    obtain ⟨⟨hh,hv,hv',hd,hr⟩,hc⟩ := hc
    by_cases hz : z≤v
    · have hn : readTerm (4*u)≠0 := by intro h;rw [h,zero_mul] at hr;omega
      rw [table_eq (2*v) (by omega) (by omega),table_eq u (by omega) (by omega),
        readTerm_eq (by omega : 0<2*v+8000) (by omega) hd.ne',
        readTerm_eq (by omega : 0<4*u) (by omega) hn] at hr
      have h₀ := (Nat.mul_le_mul (increasing.monotone (show t≤2*v+8000 by omega))
        (increasing.monotone (show 2*z≤2*v by omega))).trans_lt (hr.trans_le
          (Nat.mul_le_mul (increasing.monotone (show 4*u≤2*t by omega))
            (increasing.monotone hl)))
      rw [mul_comm (a t),mult_eq 2 z,mult_eq 2 t,mul_right_comm (mult 2 t)] at h₀
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_right h₀)
    exact ih hc (by omega)

set_option maxHeartbeats 220000000 in
theorem offset_two (hl : 105000≤z) (hu : z<1250000)
    (ha : 2*z≤t) (hb : t≤2*z+8000) :
    mult 2 z< mult 2 t :=
  checkedOffset (xs:=[112000,120000,127500,142500,165000,181500,188000,
    217500,243500,271000,320000,362000,377500,408500,463500,510500,570500,
    582500,676000,740000,824500,939000,1107000,1189000,1250000]) (by decide +kernel) hl hu ha hb


theorem First.double_square_three (h : First 2 q (q^2)) (ho : q%4=3) :
    1250000<q^2 := by
  by_contra! hu
  have hz := h.power_top.binary_floor
  have hq : q≤1118 := by
    by_contra! hh
    exact (by decide : 1250000<1119^2).not_ge ((Nat.pow_le_pow_left hh 2).trans hu)
  have hq' : q^2<1250000 := by
    have := h.hq.eq_two_or_odd
    have ho' : ¬2∣q^2 := fun hh => (show ¬2∣q by omega) (Nat.prime_two.dvd_of_dvd_pow hh)
    omega
  have hm : ((q-1)/2)*(2*(q^2+q+1))=q*(q^2)-1 := by
    rw [←mul_assoc,show (q-1)/2*2=q-1 by omega,Nat.sub_mul,one_mul]
    rw [show q*(q^2+q+1)=q*(q^2)+q^2+q by ring]
    omega
  have h₀ := h.transfer_power (by omega) hm (.inr (by omega))
  exact h₀.1.not_ge (offset_two (by omega) hq' (by omega) (by omega)).le

end A211384Track20
#print axioms A211384Track20.checkedOffset
#print axioms A211384Track20.offset_two
#print axioms A211384Track20.First.double_square_three
