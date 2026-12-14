import A211384GreedyTable

/-!
# Extend a checked prefix, stream the last million and extract a(47⁴)
-/
namespace A211384GreedyTable
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

theorem longer {hint f : ℕ → ℕ} (hf : ∀ n, 0<n → n≤2000000 → f n=a n)
    (hb : block hint f 2000000 500000 = true) :
    ∀ n, 0<n → n≤2500000 → f n=a n := by
  have row (i : ℕ) (h : block hint f 2000000 i = true) (n : ℕ)
      (hn : 2000000<n) (hn' : n≤2000000+i) : valid hint f n = true := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [block,Bool.and_eq_true] at h
      by_cases he : n=2000000+i+1
      · rw [he];exact h.2
      exact ih h.1 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn'
    by_cases hl : n≤2000000
    · exact hf n hn hl
    have hv := row _ hb _ (by omega : 2000000<n) hn'
    simp only [valid,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hv
    obtain ⟨⟨ht,he⟩,_⟩ := hv
    have hm := modulus_eq hn (by omega) (fun d hd =>
      ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)
        ((Nat.mem_properDivisors.mp hd).2.le.trans hn')) ht
    rw [he,hm,ih (n-1) (by omega) (by omega) (by omega)]
    exact (recurrence n (by omega)).symm

theorem start_four {hint f seed : ℕ → ℕ}
    (h0 : ∀ i, 0 < i → i ≤ 25 → f i = a i)
    (hb : block hint f 25 1999975 = true)
    (hz : seed 0 = f 2000000)
    (hs : sequence hint f seed 0 4000 = true) :
    seed 4000=a 4000000 := by
  rw [sequence_eq] at hs
  have hf := prefix_sound h0 (by decide) hb
  exact (sequence_sound (limit:=2000000) (base:=2000000) (count:=4000)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi he => (hf i hi he).1) (hz.trans (hf _ (by decide) (by decide)).1)
    (by decide) hs).1

theorem five {hint f seed : ℕ → ℕ}
    (hf : ∀ n, 0<n → n≤2500000 → f n=a n)
    (hz : seed 0=a 4000000)
    (hs : sequenceAt 4000000 hint f seed 0 2000 = true)
    (hw : advance hint f 4879500 (seed 1759) 181 ≠ 0 ∧
      6 ∣ advance hint f 4879500 (seed 1759) 181) :
    (∀ n, 4000000<n → n≤5000000 → Good n) ∧ 6∣a (47^4) := by
  have h (i : ℕ) (hi : i≤2000) : sequenceAt 4000000 hint f seed 0 i = true := by
    have aux (j : ℕ) (hj : sequenceAt 4000000 hint f seed 0 j = true) (hij : i≤j) :
        sequenceAt 4000000 hint f seed 0 i = true := by
      induction j with
      | zero => rw [show i=0 by omega];rfl
      | succ j ih =>
        rcases hij.eq_or_lt with h'|h'
        · exact h'.symm ▸ hj
        rw [sequenceAt,Bool.and_eq_true] at hj
        exact ih hj.1 (by omega)
    exact aux _ hs hi
  have he (i : ℕ) (hi : i≤2000) :=
    sequence_sound (count:=2000) (by decide) (by decide) (by decide) (by decide) hf hz hi (h i hi)
  refine ⟨(he 2000 (by decide)).2,?_⟩
  have h₀ : seed 1759=a 4879500 := (he 1759 (by decide)).1
  have h₁ := (advance_sound hf (by decide) (by decide) (by decide) (by decide) h₀ hw.1).1
  exact h₁ ▸ hw.2

theorem exclude47 (hw : 6∣a (47^4)) {n : ℕ} (hn : 47^4∣n) (hp : 46∣n-1) :
    ¬ Bad n := by
  intro hu
  have h₀ := hw.trans (term_dvd hn)
  have h₁ := (show 6∣a 46 by decide +kernel).trans (term_dvd hp)
  have h₂ := hu.2.2.2.2
  omega

#print axioms five
#print axioms exclude47
end A211384GreedyTable
