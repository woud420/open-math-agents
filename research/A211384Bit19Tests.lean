import A211384Bit19Power

/-!
# Iterated growth under a global fourfold bound
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem repeated_strict (hy : 100≤y) (ho : 4^i*y≤x) (hi : 0< i) (he : Four) :
    28^i*a (2*y)<a (2*x) := by
  have hw (j : ℕ) (hj : 4^j*y≤x) : 28^j*a (2*y)≤a (2*(4^j*y)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc] at hj
      have ht := Nat.le_mul_of_pos_left y (by positivity : 0<4^j)
      have hh := he (2*(4^j*y)) (by omega)

      rw [pow_succ',pow_succ',mul_assoc,mul_assoc,mul_left_comm 2 4]
      exact (Nat.mul_le_mul_left 28 (ih (by omega))).trans hh.le
  cases i with
  | zero => omega
  | succ j =>
    rw [pow_succ',mul_assoc] at ho
    have ht := Nat.le_mul_of_pos_left y (by positivity : 0<4^j)
    have hh := he (2*(4^j*y)) (by omega)

    rw [pow_succ',mul_assoc]
    exact ((Nat.mul_le_mul_left 28 (hw j (by omega))).trans_lt hh).trans_le
      (increasing.monotone (by omega))

theorem all_strict (hy : 2≤y) (ho : 4^i*y≤x) (hi : 0< i)
    (hs : 300≤y ∨ 8000≤x) (he : Four) :
    28^i*a (2*y)<a (2*x) := by
  by_cases hh : 100≤y
  · exact repeated_strict hh ho hi he
  have hu := (Nat.mul_le_mul_left (28^5) (increasing.monotone
    (by omega : 2*y≤200))).trans_lt small_base
  by_cases ht : i≤5
  · exact ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<28) ht)).trans_lt hu).trans_le
      (increasing.monotone (by omega))
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 5≤ i by omega)
  have hj' : 0<j := by omega
  rw [hj,add_comm,pow_add,mul_assoc] at ho
  rw [hj,add_comm,pow_add,mul_assoc]
  have hr : 2000 ≤ 4^5*y := by omega
  have hv := repeated_strict (by decide : 100≤2000)
    ((Nat.mul_le_mul_left (4^j) hr).trans ho) hj' he
  rw [show 2*2000=4000 by decide] at hv
  exact (Nat.mul_le_mul_left (28^j) hu.le).trans_lt hv

theorem iterated (hd : 2500000<d) (hp : p∈d.primeFactors) (hq : q∈d.primeFactors)
    (hi : 0< i) (ho : 4^i*p≤q)
    (h : Four) :
    ¬(mult q (d/q)*mult 2 (d/p) ≤ 28^i*(mult p (d/p)*mult 2 (d/q))) := by
  intro hb
  have h₀ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have h₂ : 4^i*(d/q)≤d/p := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.prime_of_mem_primeFactors hp).pos
    rw [h₀,mul_left_comm,←mul_assoc]
    exact (Nat.mul_le_mul_right _ ho).trans_eq h₁
  have hh : mult p (d/p)*a (d/p)=mult q (d/q)*a (d/q) := by
    rw [←mult_eq,←mult_eq,h₀,h₁]
  have hx := (Nat.prime_of_mem_primeFactors hp).pos.trans_le (mult_lower (row_pos hp) p)
  have hp₀ := (Nat.prime_of_mem_primeFactors hp).two_le
  have h₄ := Nat.pow_le_pow_right (by decide : 0<4) (show 1≤ i from hi)
  have h₅ := (Nat.mul_le_mul_right p h₄).trans ho
  have h₆ := pair_size hd hp hq (by omega)
  obtain ⟨hp',hp₁,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq',hq₁,_⟩ := Nat.mem_primeFactors.mp hq
  have h₇ := ((Nat.coprime_primes hp' hq').mpr (by omega)).mul_dvd_of_dvd_of_dvd hp₁ hq₁
  rw [mul_comm] at h₇
  have h₈ := Nat.le_of_dvd (row_pos hq) ((Nat.dvd_div_iff_mul_dvd hq₁).mpr h₇)
  have h₃ := all_strict (hp₀.trans h₈) h₂ hi h₆ h
  rw [mult_eq 2 (d/q),mult_eq 2 (d/p)] at h₃
  apply hb.not_gt
  apply Nat.lt_of_mul_lt_mul_right (a:=a (d/q))
  calc
    _ = mult p (d/p)*(28^i*(mult 2 (d/q)*a (d/q))) := by ring
    _ < mult p (d/p)*(mult 2 (d/p)*a (d/p)) := Nat.mul_lt_mul_of_pos_left h₃ hx
    _ = mult 2 (d/p)*(mult p (d/p)*a (d/p)) := by rw [mul_left_comm]
    _ = _ := by rw [hh]; ring


def Fires (d p q : ℕ) : Prop :=
  let A := mult p (d/p)*mult 2 (d/q)
  let D := mult q (d/q)*mult 2 (d/p)
  (2*p)^12*D^5 < q^12*A^5 ∨ ∃ i, 0< i ∧ 4^i*p≤q ∧ D≤28^i*A

theorem no_pair_of_four (hw : Four) (hd : 2500000<d) (hp : p∈d.primeFactors)
    (hq : q∈d.primeFactors) (ho : p<q) : ¬Fires d p q := by
  intro hf
  have h₀ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have h₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hq)
  have hh : mult p (d/p)*a (d/p)=mult q (d/q)*a (d/q) := by
    rw [←mult_eq,←mult_eq,h₀,h₁]
  rcases hf with hh'|⟨i,hi,hu,hb⟩
  · exact hh'.not_ge (from_four_double hw (row_pos hp) (row_pos hq)
      (Nat.div_le_div_left ho.le (Nat.prime_of_mem_primeFactors hp).pos)
      (pair_size hd hp hq ho) (h₀.trans h₁.symm) hh)
  exact iterated hd hp hq hi hu hw hb

end A211384Bit19
#print axioms A211384Bit19.no_pair_of_four
