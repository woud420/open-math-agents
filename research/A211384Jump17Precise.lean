import A211384Jump17Refine

/-!
# Restricted isolated tripling alternatives
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800
variable {N n p q r d u v z m x y k C H i B : ℕ}

def Exceptional (d : ℕ) : Prop :=
  (∃ i : ℕ, d=2^(i+1)) ∨
  (∃ p i q : ℕ, (p=2 ∨ p=3 ∨ p=5) ∧ q.Prime ∧ q≠p ∧ d=p^(i+1)*q ∧ p^(i+1)<1000) ∨
  (∃ q : ℕ, q.Prime ∧ d=343*q)

theorem Narrow.precise (h : Narrow N) (he : ¬Dual N) :
    ∃ d, 1664100<d ∧ 2*d<N ∧ Failure 3 1000 (2^23) d ∧
      (∀ z, 500≤z → z<2*d → 2^8*a z ≤ a (2*z)) ∧
      (Simultaneous 1000 d ∨ Exceptional d) := by
  rcases h with ⟨d,h₀,hl,hf,hs⟩|⟨d,h₀,hl,hf,hs⟩
  · exact (he ⟨d,h₀,hl,hf,hf.both le_rfl hs⟩).elim
  refine ⟨d,h₀,hl,hf,fun _ => hf.smaller hl he,?_⟩
  rcases hs with h|⟨p,hp,hs,hd⟩
  · exact .inl h
  right
  rcases hd with ⟨i,hi⟩|⟨i,q,hq,hqp,hd,hb⟩
  · by_cases h : p=2
    · exact .inl ⟨i,by rwa [←h]⟩
    exact (hf.odd_power h₀ (Nat.prime_of_mem_primeFactors hs.1) (by omega) hs i hi).elim
  right
  by_cases h : p=7
  · subst p
    exact .inr ⟨q,hq,hf.seven h₀ hl he hq hd hb⟩
  exact .inl ⟨p,i,q,by omega,hq,hqp,hd,hb⟩

theorem precise_drop (hn : 7≤n) (hv : mult 2 n=2) :
    (a n=M n ∧ 128*a (n-1)<a n) ∨ Dual n ∨
    ∃ d, 1664100<d ∧ 2*d<n ∧ Failure 3 1000 (2^23) d ∧
      (∀ z, 500≤z → z<2*d → 2^8*a z ≤ a (2*z)) ∧
      (Simultaneous 1000 d ∨ Exceptional d) := by
  rcases narrow_drop hn hv with h|h
  · by_cases he : Dual n
    · exact .inr (.inl he)
    exact .inr (.inr (h.precise he))
  exact .inl h

end A211384Jump17
#print axioms A211384Jump17.Narrow.precise
#print axioms A211384Jump17.precise_drop
