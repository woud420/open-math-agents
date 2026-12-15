import A211384ScaleEvery
import A211384ScaleLongScan

/-!
# Strict corner inequality through y = 150000

No size restriction on the other index x is needed. If the jump to y
exceeds one and y is prime, the composite predecessor supplies a witness.
-/

open private A211384Global.run120000 A211384Global.block_ok A211384Global.pass
  A211384Global.marker from A211384ScaleLongScan

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 2000000

variable {x y n t i H b z : ℕ}

theorem long_witness (hy : 26≤y) (hs : y≤150000) (hc : ¬y.Prime) : PrimeWitness y := by
  by_cases h : y≤30000
  · exact small_witness hy h hc
  have h := A211384Global.block_ok A211384Global.run120000 (d:=y) (by omega) (by omega)
  unfold A211384Global.pass at h
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    table_eq y (by omega) (by omega),table_eq (y-1) (by omega) (by omega)] at h
  obtain h|⟨⟨⟨hi,hi'⟩,hr⟩,ht⟩ := h
  · have h₀ := increasing (by omega : y-1<y)
    exact (bounded y (by omega) ⟨by omega,hc,by omega,by omega,by omega⟩).elim
  have h₀ := LongLucas.row_prime hr
  rw [table_eq (A211384Global.marker y) (by omega) (by omega)] at h₀ ht
  exact ⟨A211384Global.marker y,by omega,hi',h₀,ht⟩

theorem long_strict (hy₀ : 26≤y) (hs : y≤150000) (hc : ¬y.Prime)
    (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n) (hy : y∣n) :
    a x*a y < (a x-a t)*(a y-a z)*a n :=
  witness_strict (long_witness hy₀ hs hc) ht hl hz hxy hy

theorem long_corner (hy₀ : 26≤y) (hs : y≤150000) (hcomp : ¬y.Prime)
    (hu : Bad n) (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n) (hy : y∣n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a t) (he : b∣a z) :
    (a x).gcd (a y)+b ≤ (a x-a t)*(a y-a z)*H :=
  witness_corner (long_witness hy₀ hs hcomp) hu ht hl hz hxy hy ha hb hc he

theorem long_strict_gap (hy₀ : 26≤y) (hs : y≤150000) (hg : 1<a y-a z)
    (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n) (hy : y∣n) :
    a x*a y < (a x-a t)*(a y-a z)*a n := by
  by_cases hp : y.Prime
  · have ho := hp.eq_two_or_odd
    have hc : ¬(y-1).Prime := fun h => by have := h.eq_two_or_odd; omega
    have h₀ := OMA.A211384.prime_increment y (by omega) hp
    obtain ⟨i,hi,hi',hr,hg'⟩ := long_witness (y:=y-1) (by omega) (by omega) hc
    apply preceding_strict ht hl hxy hy hi (by omega) hr (show a i^1∣a i by simp)
    rw [pow_one]
    have h₁ : z≠y-1 := by rintro rfl; omega
    have h₂ := increasing.monotone (show z≤y-1-1 by omega)
    have h₃ := Nat.mul_le_mul_left (a i) (show a (y-1)-a (y-1-1)+1≤a y-a z by omega)
    rw [mul_add,mul_one] at h₃
    have h₄ := pos _ hi
    omega
  exact long_strict hy₀ hs hp ht hl hz hxy hy

theorem long_corner_gap (hy₀ : 26≤y) (hs : y≤150000) (hg : 1<a y-a z)
    (hu : Bad n) (ht : 0<t) (hl : t<x) (hz : z<y) (hxy : x*y≤n) (hy : y∣n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a t) (he : b∣a z) :
    (a x).gcd (a y)+b ≤ (a x-a t)*(a y-a z)*H := by
  have h₀ := long_strict_gap hy₀ hs hg ht hl hz hxy hy
  rw [ha,←Nat.gcd_mul_lcm (a x) (a y),mul_comm _ H,←mul_assoc] at h₀
  have h₁ := Nat.lt_of_mul_lt_mul_right h₀
  have h₂ := corner_residue hu hl hz ha hb hc he
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) ((Nat.modEq_iff_dvd' h₁.le).mp h₂.symm)
  omega

end A211384Global
#print axioms A211384Global.long_strict_gap
#print axioms A211384Global.long_corner_gap
