import A211384ScaleAny

/-!
# Strict inequality for arbitrary x, t and n when 26≤y≤30000

Suppose y divides n and xy≤n. If y is composite and 26≤y≤30000,
then for every positive t<x and every z<y we have
  a(x)a(y) < (a(x)−a(t))(a(y)−a(z))a(n).
The proof reuses the prime certificates and range check. At a bad
n this forces the upper branch of the common modulus inequality.
-/

open private A211384Global.check A211384Global.good A211384Global.pick from A211384ScaleScan

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 2000000

variable {x y n t i H b z : ℕ}

def PrimeWitness (y : ℕ) : Prop :=
  ∃ i, 0 < i ∧ i≤y ∧ (a i).Prime ∧ a y<a i*(a y-a (y-1))

theorem small_witness (hy : 26≤y) (hs : y≤30000) (hc : ¬y.Prime) : PrimeWitness y := by
  have h := A211384Global.check y hy hs
  unfold A211384Global.good at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    table_eq y (by omega) (by omega),table_eq (y-1) (by omega) (by omega)] at h
  obtain h|⟨⟨⟨hi,hi'⟩,hr⟩,ht⟩ := h
  · have h₀ := increasing (by omega : y-1<y)
    exact (bounded y (by omega) ⟨by omega,hc,by omega,by omega,by omega⟩).elim
  have h₀ := Lucas.row_prime hr
  rw [table_eq (A211384Global.pick y) (by omega) (by omega)] at h₀ ht
  exact ⟨A211384Global.pick y,by omega,hi',h₀,ht⟩

theorem witness_strict (hw : PrimeWitness y) (ht : 0<t) (hl : t<x) (hz : z<y)
    (hxy : x*y≤n) (hy : y∣n) :
    a x*a y < (a x-a t)*(a y-a z)*a n := by
  obtain ⟨i,hi,hi',hp,hg⟩ := hw
  apply preceding_strict ht hl hxy hy hi hi' hp (show a i^1 ∣ a i by simp)
  rw [pow_one]
  have h₀ := increasing.monotone (by omega : z≤y-1)
  exact hg.trans_le (Nat.mul_le_mul_left _ (by omega))

theorem witness_corner (hw : PrimeWitness y) (hu : Bad n)
    (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n) (hy : y∣n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a t) (he : b∣a z) :
    (a x).gcd (a y)+b ≤ (a x-a t)*(a y-a z)*H := by
  have h₀ := witness_strict hw ht hl hz hxy hy
  rw [ha,←Nat.gcd_mul_lcm (a x) (a y),mul_comm _ H,←mul_assoc] at h₀
  have h₁ := Nat.lt_of_mul_lt_mul_right h₀
  have h₂ := corner_residue hu hl hz ha hb hc he
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) ((Nat.modEq_iff_dvd' h₁.le).mp h₂.symm)
  omega

theorem small_strict (hy₀ : 26≤y) (hs : y≤30000) (hc : ¬y.Prime)
    (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n) (hy : y∣n) :
    a x*a y < (a x-a t)*(a y-a z)*a n :=
  witness_strict (small_witness hy₀ hs hc) ht hl hz hxy hy

theorem small_corner (hy₀ : 26≤y) (hs : y≤30000) (hcomp : ¬y.Prime)
    (hu : Bad n) (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n) (hy : y∣n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a t) (he : b∣a z) :
    (a x).gcd (a y)+b ≤ (a x-a t)*(a y-a z)*H :=
  witness_corner (small_witness hy₀ hs hcomp) hu ht hl hz hxy hy ha hb hc he

end A211384Global
#print axioms A211384Global.small_strict
#print axioms A211384Global.small_corner
