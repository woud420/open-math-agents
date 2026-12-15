import A211384GlobalTables

/-!
# When the only admissible exit is a fixed prime power
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem only_tower {S P D : List ℕ} {m : ℕ}
    (hclosed : closed P S (59^4::D)=true)
    (hinit : 1∈S)
    (hf : (P.all fun p => p==59 || D.any fun d => 59^4*p%d==0)=true)
    (hsmall : (S.all fun d => d<5000000)=true)
    (hl : 5000000≤m) (ha : ∀ d∈D, ¬d∣m)
    (hp : ∀ q : ℕ, q.Prime → q∣m → q∈P) :
    ∃ k : ℕ, 4≤k ∧ m=59^k := by
  have hd : 59^4∣m := by
    by_contra h
    have hw : m∈S := by
      have he := closure hclosed (show 0<m by omega) hinit hp (by
        rw [one_mul]
        intro d hh
        rcases List.mem_cons.mp hh with rfl|hv
        · exact h
        exact ha d hv)
      rwa [one_mul] at he
    exact hl.not_gt (of_decide_eq_true (List.all_eq_true.mp hsmall m hw))
  obtain ⟨t,ht⟩ := hd
  have ht' : 0<t := Nat.pos_of_mul_pos_left (ht ▸ (show 0<m by omega))
  obtain ⟨k,hk⟩ := forced_power (p:=59) ht' (by
    intro q hq hv
    have hp' := hp q hq (hv.trans (by rw [ht]; exact dvd_mul_left ..))
    have hw := List.all_eq_true.mp hf q hp'
    simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true] at hw
    refine hw.resolve_right ?_
    rintro ⟨d,hd',he⟩
    exact ha d hd' ((Nat.dvd_of_mod_eq_zero he).trans (by rw [ht]; exact Nat.mul_dvd_mul_left _ hv)))
  exact ⟨4+k,by omega,by rw [pow_add,ht,hk]⟩

theorem tower71 {m : ℕ} (hl : 5000000≤m) (ho : ¬2∣m) (hs : Smooth 71 m)
    (hg : (a m).Coprime 6) : ∃ k : ℕ, 4≤k ∧ m=59^k := by
  refine only_tower closes71 (by decide) forced71 small71 hl
    (avoid (m:=m) checks71 (by rwa [one_mul])) ?_
  intro q hq hd
  exact primes_ok71 ⟨q,Nat.lt_succ_of_le (hs q hq hd)⟩ hq (fun h => ho (h.trans hd))

#print axioms tower71
end A211384GreedyTable.Fifth
