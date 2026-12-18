import A211384Track21TriplePrimePower

/-!
# Reducing all remaining odd cases with both primes at least seven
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


set_option exponentiation.threshold 5000
set_option maxHeartbeats 250000000

theorem First.power_big (h : First p q (q^i)) (hp : 7≤p) (hq : p≤q)
    (hi : 3≤ i) (hu : q^i≤1250000) :
    p=7 ∧ q=7 ∧ i=7 := by
  have hz := h.five_floor (by omega) hq
  have hl : q<87 := by
    by_contra! hh
    exact (h.eleven_floor hp hq hh).not_ge hu
  rcases power_choices h.hq (by omega) hi (by omega) hu (h.far hq) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by omega,rfl,rfl⟩
  · exfalso
    exact power_block (k:=4) (t:=766500) (i:=9) (B:=1100) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=1250000) (i:=17) (B:=1340) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · by_cases hh : p=19
    · exfalso
      exact power_block (k:=4) (t:=1250000) (i:=23) (B:=1340) (H:=1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) h hp hq (by omega)
    exfalso
    exact power_block (k:=3) (t:=1130500) (i:=27) (B:=800) (H:=0)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=619500) (i:=13) (B:=1100) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=677000) (i:=19) (B:=1100) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=913000) (i:=17) (B:=1340) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=1007000) (i:=21) (B:=1340) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=1038500) (i:=25) (B:=1340) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=1126000) (i:=27) (B:=1340) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=1148500) (i:=35) (B:=1340) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  · exfalso
    exact power_block (k:=4) (t:=1207500) (i:=41) (B:=1340) (H:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) h hp hq (by omega)
  all_goals omega

end A211384Track20
#print axioms A211384Track20.First.power_big
