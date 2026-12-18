import A211384Track21TripleTransfer

/-!
# Earlier divisors of the larger prime predecessor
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


theorem First.transfer_divisor (h : First p q z) (hz : z.Prime) (hz' : 3≤z)
    (hd : p*z∣q-1) (ht : 1<t) (he : m*t=q*z-1) (ho : ¬2∣p ∨ ¬2∣m) :
    mult p t < mult p z := by
  have hq := h.hq.two_le
  have hl := (Nat.le_mul_of_pos_left z h.hp.pos).trans (Nat.le_of_dvd (by omega : 0<q-1) hd)
  have hc : (a q).Coprime (mult p z) := by
    apply Nat.Coprime.of_dvd_right ((show mult p z ∣ a (p*z) by rw [mult_eq];exact dvd_mul_right ..).trans
      (term_dvd hd))
    rw [OMA.A211384.prime_increment q (by omega) h.hq]
    simp
  exact lt_of_not_ge fun hh => h.transfer_prime hz hz' ht he ho hh
    (by rw [hc.gcd_eq_one];exact one_dvd _)

theorem First.transfer_obstruction (h : First p q z) (hz : z.Prime) (hz' : 3≤z)
    (ht : (k*z+1).Prime) (hk : p≤k) (he : m*(k*z+1)=q*z-1)
    (ho : ¬2∣p ∨ ¬2∣m) (ho' : ¬2∣p ∨ ¬2∣k) :
    ¬(a q).gcd (mult p z) ∣ upperG p q z ∧ ¬p*z∣q-1 := by
  have hn := Nat.mul_le_mul h.hq.two_le hz.two_le
  have hm := Nat.pos_of_mul_pos_right (by omega : 0< m*(k*z+1))
  have hl := Nat.le_mul_of_pos_left (k*z+1) hm
  have hk' := h.hp.pos.trans_le hk
  have hw : mult p z ≤ mult p (k*z+1) := by
    by_contra! hh
    obtain ⟨d,hc⟩ := h.cross_last hk'
      (Nat.lt_of_mul_lt_mul_right (by omega : k*z<q*z)) ho'
    have ha : d=k*z+1 := by
      have := hc.index
      exact le_antisymm (le_of_not_gt fun hh' => hh.not_ge (hc.bound _ (Nat.le_succ _) hh')) (by omega)
    subst d
    exact (hc.large_jump ((Nat.mul_le_mul_right _ hk).trans (Nat.le_succ _))).2.2 ht
  exact ⟨h.transfer_prime hz hz' ht.one_lt he ho hw,
    fun hd => hw.not_gt (h.transfer_divisor hz hz' hd ht.one_lt he ho)⟩

theorem First.transfer_family (h : First p q z) (hz : z.Prime) (hz' : 3≤z)
    (ho : ¬2∣p) (hk : p≤k) (ht : (k*z+1).Prime) (hq : q+k=r*(k*z+1)) :
    ¬p*z ∣ q-1 := by
  have hr : 0<r := Nat.pos_of_mul_pos_right (by rw [←hq];have := h.hq.pos;omega : 0<r*(k*z+1))
  have hl := Nat.le_mul_of_pos_left z hr
  have hm : (r*z-1)*(k*z+1)=q*z-1 := by
    rw [Nat.sub_mul,one_mul,mul_right_comm r z,←hq,add_mul]
    omega
  exact (h.transfer_obstruction hz hz' ht hk hm (.inl ho) (.inl ho)).2

theorem First.transfer_quadratic (h : First p q z) (hz : z.Prime) (hz' : 3≤z)
    (ho : ¬2∣p) (hk : p≤k) (ht : (k*z+1).Prime) (hq : q=k*(k+1)*z+1) :
    ¬p ∣ k*(k+1) := by
  intro hd
  apply h.transfer_family hz hz' ho hk ht (r:=k+1) (by rw [hq];ring)
  rw [hq,Nat.add_sub_cancel]
  exact Nat.mul_dvd_mul_right hd _

end A211384Track20
#print axioms A211384Track20.First.transfer_divisor
#print axioms A211384Track20.First.transfer_obstruction
#print axioms A211384Track20.First.transfer_family
#print axioms A211384Track20.First.transfer_quadratic
