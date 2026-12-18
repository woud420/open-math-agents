import A211384Track21TripleOffset

/-!
# Seven possible small primes for a binary drop with square base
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


abbrev sevenCandidates (q : ℕ) : Prop := q=641 ∨ q=857 ∨ q=929 ∨ q=937 ∨ q=977 ∨ q=1049 ∨ q=1097

def offsetList (q : ℕ) : List ℕ → Bool
  | [] => decide (1118<q)
  | m::ms =>
    ((!A211384GreedyTable.prime q) || decide (sevenCandidates q) ||
      decide (¬2∣m ∧ m*((q*q^2-1)/m)=q*q^2-1 ∧
        3*q^2≤(q*q^2-1)/m ∧ (q*q^2-1)/m≤5000000)) && offsetList (q+4) ms

theorem offsetList_sound {xs : List ℕ} (hc : offsetList u xs=true)
    (h : First 2 q (q^2)) (hl : u≤q) (ho : u%4=q%4) (hu : q≤1118) :
    sevenCandidates q := by
  induction xs generalizing u with
  | nil =>
    have := of_decide_eq_true (show decide (1118<u)=true from hc)
    omega
  | cons m ms ih =>
    rw [offsetList,Bool.and_eq_true] at hc
    by_cases he : u=q
    · subst u
      have h₀ := (A211384GreedyTable.prime_iff (by omega)).mpr h.hq
      simp only [h₀,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] at hc
      rcases hc.1 with hh|⟨hm,he,ha,hb⟩
      · exact hh
      have hz := h.power_top.binary_floor
      have hj := h.transfer_power (by omega) he (.inr hm)
      exact (hj.1.not_ge (strict_two_large (by omega) ha hb).le).elim
    exact ih hc.2 (by omega) (by omega)

set_option maxHeartbeats 220000000 in
theorem First.double_square_list (h : First 2 q (q^2)) (hu : q^2≤1250000) :
    sevenCandidates q := by
  have hz := h.power_top.binary_floor
  have hq : q≤1118 := by
    by_contra! hh
    exact (by decide : 1250000<1119^2).not_ge ((Nat.pow_le_pow_left hh 2).trans hu)
  have hl : 325≤q := by
    by_contra! hh
    exact (by decide : 324^2<105105).not_ge
      (hz.trans (Nat.pow_le_pow_left (by omega : q≤324) 2))
  have ho : q%4≠3 := fun hh => (h.double_square_three hh).not_ge hu
  have := h.hq.eq_two_or_odd
  exact offsetList_sound (u:=325) (xs:=[9,41,83,9,13,43,9,11,89,15,13,23,13,31,19,0,97,13,27,25,101,17,61,37,
    15,19,19,27,109,55,21,97,113,21,23,29,27,59,91,45,77,61,41,31,31,27,43,139,
    43,31,131,33,133,67,35,0,137,69,49,103,37,49,67,57,65,73,49,163,149,45,151,0,
    51,77,155,63,157,79,53,0,161,81,91,61,99,73,167,63,169,85,117,199,173,87,175,143,
    177,89,109,135,181,91,171,91,185,93,187,0,91,95,191,93,193,97,105,0,197,189,157,0,
    171,133,203,153,205,0,207,0,133,195,211,0,129,0,185,189,217,151,219,209,221,0,217,0,
    183,0,227,171,229,161,231,0,233,0,235,0,237,181,239,245,241,0,243,0,245,0,247,0,
    249,0,251,259,253,217,255,0,257,301,259,0,261,0,263,0,265,0,267,0,269,0,271,0,
    273,0,275,0,277,0,279])
    (by decide +kernel) h hl (by omega) hq

end A211384Track20
#print axioms A211384Track20.offsetList_sound
#print axioms A211384Track20.First.double_square_list
