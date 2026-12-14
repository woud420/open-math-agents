import A211384GreedyOddTables
import A211384GreedyTowerResidues

/-!
# One surviving family for odd 53-smooth indices
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem smooth53_shape {n : ℕ} (hu : Bad n) (ho : ¬2∣n) (hs : Smooth 53 n) :
    ∃ k : ℕ, n=11*53^(4*k+6) := by
  have hn : 5000000<n := lt_of_not_ge fun h => bounded n h hu
  have h₀ := (large_pair hu).1 ho
  have h₁ : n%4=3 := by
    have : ¬4∣n-1 := fun hd => large_iff.mp (h₀.2 hd) hs
    omega
  have h₂ : (a n).Coprime 3 := by
    have h : (a n).Coprime (a (n-1)) := by rw [hu.2.2.2.2];simp
    exact h.of_dvd_right (even_three (by omega))
  have h₃ := avoid_all h₂
  have hg := guards
  simp only [List.all_eq_true,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at hg
  have h₄ : ¬30413083∣n := by
    intro h
    obtain ⟨k,hk⟩ := forced_tail (p:=29) ho hs h h₃ (fun p hp => (hg p hp).1)
    exact no29 hu hk
  by_cases h₅ : 86795291∣n
  · obtain ⟨k,hk⟩ := forced_tail (p:=53) ho hs h₅ h₃ (fun p hp => (hg p hp).2)
    have h₆ := only53 hu hk
    refine ⟨k/4,?_⟩
    rw [hk,show 4*(k/4)+6=4+k by omega,pow_add,←mul_assoc]
    rfl
  have ht : ∀ d∈exits, ¬d∣n := by
    intro d hd hv
    simp only [exits,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with (rfl|rfl)|h
    · exact h₄ ((dvd_mul_right ..).trans hv)
    · exact h₅ ((dvd_mul_right ..).trans hv)
    exact h₃ d h hv
  obtain ⟨p,hp,hd,he⟩ := prime_three h₁
  have hv : p∈nodes := starts ⟨p,Nat.lt_succ_of_le (hs p hp hd)⟩ hp he
  obtain ⟨m,hm⟩ := hd
  have hm' : 0<m := Nat.pos_of_mul_pos_left (by omega : 0<p*m)
  have hc : n∈nodes := by
    rw [hm]
    refine closure enough hm' hv ?_ (by rwa [←hm])
    intro q hq hq'
    have hq'' : q∣n := hq'.trans (by rw [hm];exact dvd_mul_left ..)
    exact primes_ok53 ⟨q,Nat.lt_succ_of_le (hs q hq hq'')⟩ hq (fun h => ho (h.trans hq''))
  have hb := List.all_eq_true.mp terminal n hc
  simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hb
  have h₆ : n=51184739 := by omega
  rw [h₆] at hu
  exact False.elim (test_dvd hu (by decide : 799∣51184739)
    (by decide : 11∣51184739-1) (by decide +kernel))

theorem beyond47 {n : ℕ} (hu : Bad n) (ho : ¬2∣n) : Large 47 n := by
  apply large_iff.mpr
  intro hm
  obtain ⟨k,hk⟩ := smooth53_shape hu ho (fun p hp hd => (hm p hp hd).trans (by decide))
  have hv : 53∣n := by rw [hk];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact absurd (hm 53 (by decide) hv) (by decide)

#print axioms smooth53_shape
#print axioms beyond47
end A211384GreedyTable.Fifth
