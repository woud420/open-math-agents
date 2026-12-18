import A211384Track21TriplePair

/-!
# Stronger residue conditions on a first decrease at a cube or a repeated prime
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


theorem First.triple_double_exclusion (h : First p q q) (hp : 8013≤p) (hq : p≤q)
    (hu : q≤1250000) :
    ¬4∣q+1 ∧ ¬4∣q-1 := by
  have hz := h.five_floor (by omega) hq
  have he : q*q-1=(q-1)*(q+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have h₀ := h.triple_excluded_pair h.hq hp hq (by omega)
  constructor
  · intro hd
    apply (h₀ (4*(q-1)) (by omega) (by omega)).1
    rw [he,mul_comm 4]
    exact Nat.mul_dvd_mul_left _ hd
  intro hd
  by_cases hh : q≤1249999
  · apply (h₀ (4*(q+1)) (by omega) (by omega)).1
    rw [he]
    exact Nat.mul_dvd_mul_right hd _
  have := h.hq.eq_two_or_odd
  omega

theorem First.triple_double (h : First p q q) (hp : 8013≤p) (hq : p≤q) :
    1250000<q := by
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := h.triple_double_exclusion hp hq hh
  have := h.hq.eq_two_or_odd
  omega

theorem First.triple_cube (h : First p p p) : 1250000<p :=
  h.triple_double (by have := h.cube_floor.1;omega) le_rfl

theorem First.triple_swap (h : First p q p) (hp : 5≤p) (hq : p≤q) :
    1250000<p := by
  have hz := h.five_floor hp hq
  have hz' := h.four_threshold hp hq (by omega)
  have hf := (by decide : 5007974400≤625001*625001).trans (Nat.mul_le_mul
    (hz'.trans_le hq) hz')
  have ho := h.hq.eq_two_or_odd
  have hw := fun {t : ℕ} => h.swap.triple_excluded (t:=t) h.hp (by omega) (by omega) (by omega) hf
  have he : p*p-1=(p-1)*(p+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one]
    omega
  have he' := h.hp.eq_two_or_odd
  by_contra! hu
  rcases (show 4∣p+1 ∨ 4∣p-1 by omega) with hd|hd
  · apply hw (t:=4*(p-1)) (by omega) (by omega)
    rw [he,mul_comm 4]
    exact Nat.mul_dvd_mul_left _ hd
  apply hw (t:=4*(p+1)) (by omega) (by omega)
  rw [he]
  exact Nat.mul_dvd_mul_right hd _

end A211384Track20
#print axioms A211384Track20.First.triple_double_exclusion
#print axioms A211384Track20.First.triple_double
#print axioms A211384Track20.First.triple_cube
#print axioms A211384Track20.First.triple_swap
