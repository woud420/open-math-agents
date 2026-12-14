import A211384GreedyAllowed

/-!
# Prime bases through 2236 with exponents divisible by 60 or 72
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

theorem allowed1 : candidates 1=[2,59,83,107,179,193,197,229,233,263,283,359,383,419,431,
    479,503,569,587,599,677,683,719,733,739,743,751,839,857,863,
    883,887,907,967,977,983,1013,1019,1033,1061,1087,1103,1151,1187,1201,
    1231,1249,1259,1283,1291,1297,1307,1367,1381,1483,1489,1493,1531,1543,1613,
    1619,1627,1709,1733,1847,1907,1973,1987,1999,2027,2069,2113,2131,2161] := by decide +kernel

theorem allowed2 : candidates 2=[59,193,197,263,283,359,569,683,733,1013,1087,1151,1187,1291,1297,
    1543,1709,1847,1987,2161] := by decide +kernel

theorem allowed3 : candidates 3=[2,59,193,197,263,283,359,431,569,677,683,733,743,839,857,
    883,887,1013,1087,1103,1187,1201,1291,1297,1619,1709,1847,1973,1987,1999,
    2069,2113,2131,2161] := by decide +kernel

theorem allowed4 : candidates 4=[193,197,283,569,733,1151,1187,1291,1297,1709,1987] := by decide +kernel

theorem allowed5 : candidates 5=[2,83,193,197,263,283,359,479,503,569,683,733,739,743,857,
    883,967,1013,1033,1087,1103,1187,1201,1249,1291,1297,1493,1543,1709,1733,
    1847,1973,1987,1999,2069,2113,2131,2161] := by decide +kernel

theorem allowed6 : candidates 6=[193,283,683,733,1187,1291,1297,1709,1987] := by decide +kernel

theorem allowed8 : candidates 8=[283,733,1187,1291,1297,1709,1987] := by decide +kernel

theorem allowed9 : candidates 9=[193,197,263,283,359,431,569,677,683,733,883,887,1013,1087,1103,
    1187,1201,1291,1297,1709,1847,1973,1987,2131,2161] := by decide +kernel

theorem allowed10 : candidates 10=[193,197,683,733,1187,1291,1297,1543,1709,1987] := by decide +kernel

theorem allowed12 : candidates 12=[733,1187,1291,1297,1987] := by decide +kernel

theorem allowed15 : candidates 15=[193,197,359,569,683,733,743,1013,1103,1187,1291,1297,1709,1847,1973,
    1987,1999,2161] := by decide +kernel

theorem allowed18 : candidates 18=[733,1187,1709,1987] := by decide +kernel

theorem allowed24 : candidates 24=[733,1187,1297] := by decide +kernel

theorem allowed30 : candidates 30=[733,1187,1297,1709] := by decide +kernel

theorem allowed36 : candidates 36=[733,1187,1987] := by decide +kernel

theorem allowed60 : candidates 60=[733] := by decide +kernel

theorem allowed72 : candidates 72=[733] := by decide +kernel

theorem allowed90 : candidates 90=[733,1187] := by decide +kernel

theorem single {p k : ℕ} (hp : p.Prime) (hp' : p≤2236) (hn : Bad (p^k))
    (he : 60∣k ∨ 72∣k) : p=733 := by
  rcases he with h|h
  · simpa only [allowed60,List.mem_singleton] using candidate_mem hp hp' hn h
  simpa only [allowed72,List.mem_singleton] using candidate_mem hp hp' hn h

theorem restrict {p k : ℕ} (hp : p.Prime) (hp' : p≤2236) (hk : 3≤k)
    (hn : a (p^k)=a (p^k-1)+1) :
    (60∣k ∨ 72∣k → p=733) ∧ (24∣k → p∈[733,1187,1297]) ∧
    (36∣k → p∈[733,1187,1987]) ∧ (90∣k → p∈[733,1187]) := by
  have h₀ : p^k≠10 ∧ p^k≠25 := by
    have h₁ := Nat.pow_le_pow_right hp.pos hk
    rcases eq_or_lt_of_le hp.two_le with h|h
    · subst p
      have := pow_dvd_pow 2 hk
      omega
    have := Nat.pow_le_pow_left (show 3≤p by omega) 3
    omega
  have h₁ : Bad (p^k) := ⟨one_lt_pow₀ hp.one_lt (by omega),Nat.Prime.not_prime_pow (by omega),
    h₀.1,h₀.2,hn⟩
  refine ⟨single hp hp' h₁,?_,?_,?_⟩
  · intro h;rw [←allowed24];exact candidate_mem hp hp' h₁ h
  · intro h;rw [←allowed36];exact candidate_mem hp hp' h₁ h
  intro h;rw [←allowed90];exact candidate_mem hp hp' h₁ h

#print axioms single
#print axioms restrict
end A211384GreedyTable.Fifth
