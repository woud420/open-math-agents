import A211384OddTripleSlots

/-!
# A finite list of powers and a common error estimate for all slots
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}

variable {P : ℕ}

open Finset


def starts : Finset Entry := {
    ⟨2,5,26⟩, ⟨2,5,52⟩, ⟨2,5,104⟩, ⟨2,7,29⟩, ⟨2,7,58⟩, ⟨3,3,22⟩}

theorem starts_valid (hq : wide q) : ∀ u∈starts, u.valid q := by
  have hq₀ : 43≤q := by unfold wide at hq;omega
  have h : ∀ u∈starts, u.valid 43 := by unfold Entry.valid;decide
  intro u hu
  obtain ⟨hs,ht,ho,ha,hb,hc⟩ := h u hu
  exact ⟨hs,ht,ho,by omega,hb,by omega⟩

theorem starts_bound (hd : 0<d) (hb : 0<B)
    (h : ∀ u∈starts, ¬u.dip B d)
    (hu : Entry.mk s t k ∈ starts) :
    W (s*k*d) + W (t*k*d) ≤ W (s*t*k*d) + W (k*d) + tax B := by
  have h₀ : ∀ u∈starts, 0<u.s ∧ 0<u.t ∧ 0<u.w := by decide
  obtain ⟨hs,ht,hk⟩ := h₀ _ hu
  unfold W
  rw [mul_assoc s k,mul_assoc t k,mul_assoc (s*t),mul_assoc s t]
  exact bound_log hs ht (Nat.mul_pos hk hd) hb (le_of_not_gt (h _ hu))

theorem Base.slots (h : Base 2 q r B) (hq : wide q) :
    ∃ S : Finset Entry, S.card≤5*Nat.log 3 (2*q)+6 ∧ (∀ u∈S, u.valid q) ∧
      ∀ d, span r d → (∀ u∈S, ¬u.dip B d) →
        (∀ u∈starts, ¬u.dip B d) ∧
        ∀ k, slot k → W (3*k*d) + W r ≤ W (2*r) + W (k*d) + upper q r B := by
  classical
  let C : Finset ℕ := {31,92,116,276,348}
  have hc : ∀ k, k∈C ↔ slot k := by simp [C,slot]
  have hf : ∀ k, ∃ S : Finset Entry, S.card≤Nat.log 3 (2*q) ∧ (∀ u∈S, u.valid q) ∧
      (slot k → ∀ d, span r d → (∀ u∈S, ¬u.dip B d) →
        W (3*k*d) + W r ≤ W (2*r) + W (k*d) + upper q r B) := by
    intro k
    by_cases hk : slot k
    · obtain ⟨S,hl,hu,hv⟩ := h.slot_bound hq hk
      exact ⟨S,hl,hu,fun _ => hv⟩
    exact ⟨∅,by simp,by simp,fun hh => False.elim (hk hh)⟩
  choose S hs hv hu using hf
  refine ⟨(C.biUnion S)∪starts,?_,?_,?_⟩
  · apply (card_union_le ..).trans
    apply Nat.add_le_add _ (by decide)
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun v _ => hs v)).trans
    rw [sum_const,nsmul_eq_mul,show C.card=5 by decide]
    simp
  · intro u hu'
    rcases mem_union.mp hu' with ht|ht
    · obtain ⟨k,hk,he⟩ := mem_biUnion.mp ht
      exact hv k u he
    exact starts_valid hq u ht
  intro d hd hn
  refine ⟨fun u he => hn u (mem_union_right _ he),?_⟩
  intro k hk
  exact hu k hk d hd (fun v he => hn v (mem_union_left _
    (mem_biUnion.mpr ⟨k,(hc k).mpr hk,he⟩)))

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.starts_bound
#print axioms A211384OddTriple.Weighted.Base.slots
