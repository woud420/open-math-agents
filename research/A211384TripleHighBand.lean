import A211384GrowthTripleHighUniform
import A211384TripleExactCoprime

/-!
# Certified bands in which a pair cannot supply the required factor
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

namespace Triple
open A211384GrowthTriple
variable {p q r i u : ℕ}

private def cover (p i u : ℕ) : List ℕ → Bool
  | [] => decide (u < i)
  | j::xs => decide (i≤j ∧ p*j≤2500000 ∧ table5 (p*j)≤2^41*table5 i) &&
      cover p (j+1) u xs

private theorem cover_sound {xs : List ℕ} (hp : 0<p) (hi : 0 < i)
    (h : cover p i u xs=true) (hl : i≤q) (hu : q≤u) :
    expense p q ≤ 2^41 := by
  induction xs generalizing i with
  | nil => have := of_decide_eq_true (show decide (u < i)=true from h);omega
  | cons j xs ih =>
    rw [cover,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hj,hb,ha⟩,hh⟩ := h
    by_cases hq : q≤j
    · have hx := Nat.mul_pos hp (show 0<j by omega)
      rw [table_eq _ hx hb,table_eq i hi (hj.trans ((Nat.le_mul_of_pos_left _ hp).trans hb))] at ha
      apply Nat.le_of_mul_le_mul_left _ (Nat.lcm_pos (pos _ hp) (pos _ (show 0<q by omega)))
      rw [expense_eq hp (show 0<q by omega),mul_comm _ (2^41)]
      exact (increasing.monotone (Nat.mul_le_mul_left p hq)).trans (ha.trans
        (Nat.mul_le_mul_left _ ((increasing.monotone hl).trans (Nat.le_of_dvd
          (Nat.lcm_pos (pos _ hp) (pos _ (show 0<q by omega))) (Nat.dvd_lcm_right ..)))))
    exact ih (by omega) hh (by omega)

def short_pair (p q : ℕ) : Prop :=
    (p=2 ∧ q≤8644) ∨
    (p=3 ∧ q≤4073) ∨
    (p=5 ∧ q≤1204) ∨
    (p=7 ∧ q≤779) ∨
    (p=11 ∧ q≤267) ∨
    (p=13 ∧ q≤226) ∨
    (p=17 ∧ q≤159) ∨
    (p=19 ∧ q≤128) ∨
    (p=23 ∧ q≤105) ∨
    (p=29 ∧ q≤80) ∨
    (p=31 ∧ q≤73) ∨
    (p=37 ∧ q≤53) ∨
    (p=41 ∧ q≤46)

set_option maxHeartbeats 80000000 in
theorem small_bands (hp : p<q) (hs : short_pair p q) : expense p q ≤ 2^41 := by
  rcases hs with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact cover_sound (p:=2) (u:=8644) (xs:=[623,2354,4424,6404,8644]) (by decide) (by decide : 0<3) (by decide +kernel) hp h
  · exact cover_sound (p:=3) (u:=4073) (xs:=[419,1289,2057,2846,3603,3805,3999,4073]) (by decide) (by decide : 0<4) (by decide +kernel) hp h
  · exact cover_sound (p:=5) (u:=1204) (xs:=[268,587,911,1091,1155,1203,1204]) (by decide) (by decide : 0<6) (by decide +kernel) hp h
  · exact cover_sound (p:=7) (u:=779) (xs:=[198,419,552,625,673,731,771,779]) (by decide) (by decide : 0<8) (by decide +kernel) hp h
  · exact cover_sound (p:=11) (u:=267) (xs:=[128,221,267]) (by decide) (by decide : 0<12) (by decide +kernel) hp h
  · exact cover_sound (p:=13) (u:=226) (xs:=[114,187,213,226]) (by decide) (by decide : 0<14) (by decide +kernel) hp h
  · exact cover_sound (p:=17) (u:=159) (xs:=[97,140,156,159]) (by decide) (by decide : 0<18) (by decide +kernel) hp h
  · exact cover_sound (p:=19) (u:=128) (xs:=[87,124,128]) (by decide) (by decide : 0<20) (by decide +kernel) hp h
  · exact cover_sound (p:=23) (u:=105) (xs:=[75,99,104,105]) (by decide) (by decide : 0<24) (by decide +kernel) hp h
  · exact cover_sound (p:=29) (u:=80) (xs:=[60,73,78,80]) (by decide) (by decide : 0<30) (by decide +kernel) hp h
  · exact cover_sound (p:=31) (u:=73) (xs:=[56,66,69,72,73]) (by decide) (by decide : 0<32) (by decide +kernel) hp h
  · exact cover_sound (p:=37) (u:=53) (xs:=[48,51,53]) (by decide) (by decide : 0<38) (by decide +kernel) hp h
  · exact cover_sound (p:=41) (u:=46) (xs:=[45,46]) (by decide) (by decide : 0<42) (by decide +kernel) hp h

theorem exclude_bands (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ho : p<q)
    (hv : mult 2 (p*q*r)=2) (he : ¬Decrease (2*(p*q*r))) : ¬short_pair p q := by
  intro hs
  have := uniform_cost hp hq hr ho hv he
  have := common_pos hp.pos q hr.pos
  have := (cost_le hp.pos hq.pos r).trans (small_bands ho hs)
  omega

end Triple

end A211384Short
#print axioms A211384Short.Triple.small_bands
#print axioms A211384Short.Triple.exclude_bands
