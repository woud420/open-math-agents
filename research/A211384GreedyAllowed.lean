import A211384GreedyRows

/-!
# Restrict prime bases for every multiple of each exponent
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def eligible (p : ℕ) : Bool := 2≤p && (p==2 || 59≤p) && prime p

def allowed (p e : ℕ) : Bool :=
  eligible p && (rows p).all (fun w => e%w.1 != 0)

theorem selected {p k e : ℕ} (hp : p.Prime) (hp' : p≤2236) (hn : Bad (p^k))
    (he : e∣k) : allowed p e=true := by
  have h₀ := hp.two_le
  have h₁ : p=2 ∨ 59≤p := by
    by_contra! h
    have := remaining _ _ hp (by omega) (by omega) hn
    omega
  have h₂ := (prime_iff (by omega)).mpr hp
  have h₃ (i : ℕ) (h : rangeCheck 0 i=true) (hl : p < i) : goodRow p (rows p)=true := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [rangeCheck,Bool.and_eq_true] at h
      by_cases heq : i=p
      · subst i
        have h' := h.2
        simp only [zero_add,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
          Bool.not_eq_true',h₂] at h'
        rcases h' with ((h'|h')|h')|h' <;> first | exact h' | contradiction | omega
      exact ih h.1 (by omega)
  have h₄ := h₃ _ range2237 (by omega)
  simp only [allowed,eligible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,bne_iff_ne]
  refine ⟨⟨⟨h₀,h₁⟩,h₂⟩,?_⟩
  rintro ⟨r,d⟩ hw hd
  exact blocks hp hn h₄ hw ((Nat.dvd_of_mod_eq_zero hd).trans he)

def candidates (e : ℕ) := (List.range 2237).filter (fun p => allowed p e)

theorem candidate_mem {p k e : ℕ} (hp : p.Prime) (hp' : p≤2236) (hn : Bad (p^k))
    (he : e∣k) : p∈candidates e := by
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),selected hp hp' hn he⟩

#print axioms candidate_mem
end A211384GreedyTable.Fifth
