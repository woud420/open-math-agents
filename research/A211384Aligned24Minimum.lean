import A211384Aligned24Finish

/-!
# A uniform lower bound for a prime aligned quotient in the least failure
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

open A211384GreedyTable.Fifth

private def tailFactors : Array ℕ := #[2,3,2,19,2,53,2,3,2,7,2,109,2,3,2,11,2,5,2,
  3,2,17,2,7,2,3,2,5,2,31,2,3,2,127,2,179,2,3,2,13,2,19,2,3,2,73,2,5,2,3,2,7,2]

private theorem single (hk : k.Prime) (ha : (a k).Prime) (hl : 1118≤k) : 1171≤k := by
  by_contra! hh
  have cert : ∀ i : Fin 53, let u := i.val+1118
      let d := tailFactors[i.val]!
      1<d ∧ ((d<u ∧ d∣u) ∨ (d<table5 u ∧ d∣table5 u)) := by decide +kernel
  have ht := cert ⟨k-1118,by omega⟩
  dsimp only at ht
  rw [Nat.sub_add_cancel hl,table_eq k hk.pos (by omega)] at ht
  obtain ⟨hd,hb|hb⟩ := ht
  · exact Nat.not_prime_of_dvd_of_ne hb.2 hd.ne' hb.1.ne hk
  exact Nat.not_prime_of_dvd_of_ne hb.2 hd.ne' hb.1.ne ha

theorem prime_minimum_1171 (h : Aligned n p q l V)
    (hm : ¬Earlier n) (hv : (V+1).Prime) : 1171≤l+1 ∧ 6914163110401≤V+1 := by
  obtain ⟨hk,_,_,hu,_⟩ := h.prime_upper hv
  have hl := single hk (hu ▸ hv) (h.prime_range_1117 hm hv)
  have ha : a 1171=6914163110401 := by
    rw [←table_eq 1171 (by decide) (by decide)]
    decide +kernel
  exact ⟨hl,by rw [hu,←ha];exact increasing.monotone hl⟩

theorem prime_small_earlier (h : Aligned n p q l V) (hv : (V+1).Prime)
    (hc : l+1<1171 ∨ V+1<6914163110401) : Earlier n := by
  by_contra hm
  have := h.prime_minimum_1171 hm hv
  omega

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.prime_minimum_1171
#print axioms A211384Reflect19.Aligned.prime_small_earlier
