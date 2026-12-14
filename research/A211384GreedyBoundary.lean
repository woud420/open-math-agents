import A211384GreedyFifth
import A211384GreedyGrowth

/-!
# A monotonicity certificate for the growth test

Check single indices through 500, then use the smallest left term
and the largest right term in each group of 500.
-/
namespace A211384GreedyTable
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

theorem mark_at {base limit count : ℕ} {hint f seed : ℕ → ℕ}
    (hl₀ : 2 ≤ limit) (hlim : limit ≤ 2500000) (h₀ : limit ≤ base) (h₁ : base+500*count≤2*limit)
    (hf : ∀ n, 0 < n → n ≤ limit → f n = a n)
    (hz : seed 0 = a base) (hc : sequenceAt base hint f seed 0 count = true)
    {i : ℕ} (hi : i≤count) : seed i=a (base+500*i) := by
  have aux (j : ℕ) (hj : sequenceAt base hint f seed 0 j = true) (hij : i≤j) :
      sequenceAt base hint f seed 0 i = true := by
    induction j with
    | zero => rw [show i=0 by omega];rfl
    | succ j ih =>
      rcases hij.eq_or_lt with h'|h'
      · exact h'.symm ▸ hj
      rw [sequenceAt,Bool.and_eq_true] at hj
      exact ih hj.1 (by omega)
  exact (sequence_sound hl₀ hlim h₀ h₁ hf hz hi (aux _ hc hi)).1

def endpoint (f s t : ℕ → ℕ) (i : ℕ) :=
  if i≤2000 then f (1000*i)
  else if i≤4000 then s (2*i-4000)
  else t (2*i-8000)

theorem endpoint_eq {f s t : ℕ → ℕ} (hf : ∀ n, 0<n → n≤2500000 → f n=a n)
    (hs : ∀ i≤4000, s i=a (2000000+500*i)) (ht : ∀ i≤2000, t i=a (4000000+500*i))
    (i : ℕ) (hi : 0< i) (hu : i≤5000) : endpoint f s t i=a (1000*i) := by
  unfold endpoint
  split
  · exact hf _ (by omega) (by omega)
  split
  · rw [hs _ (by omega), show 2000000+500*(2*i-4000)=1000*i by omega]
  rw [ht _ (by omega), show 4000000+500*(2*i-8000)=1000*i by omega]

def scan (f s t : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => scan f s t start i &&
    decide (8*endpoint f s t (start+i+1) ≤ (f (500*(start+i)))^2)

theorem scan_sound {f s t : ℕ → ℕ} (hf : ∀ n, 0<n → n≤2500000 → f n=a n)
    (hs : ∀ i≤4000, s i=a (2000000+500*i)) (ht : ∀ i≤2000, t i=a (4000000+500*i))
    (hc : scan f s t 1 4999 = true)
    (hsmall : ∀ i : Fin 501, 26≤ i.val → 8*f (2*i.val)≤(f (i.val-1))^2)
    {q : ℕ} (hq : 26≤q) (hu : q≤2500000) : 8*a (2*q)≤a (q-1)^2 := by
  by_cases h : q≤500
  · have h₀ : 8*f (2*q)≤f (q-1)^2 := hsmall ⟨q,by omega⟩ hq
    rwa [hf _ (by omega) (by omega),hf _ (by omega) (by omega)] at h₀
  let i := (q-1)/500
  have hi : 1≤ i ∧ i≤4999 := by unfold i;omega
  have aux (n : ℕ) (hn : scan f s t 1 n = true) (h' : i≤n) :
      8*endpoint f s t (i+1) ≤ (f (500*i))^2 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [scan,Bool.and_eq_true,decide_eq_true_eq] at hn
      by_cases he : i=n+1
      · rw [show i=1+n by omega]
        exact hn.2
      exact ih hn.1 (by omega)
  have h₁ := aux 4999 hc hi.2
  rw [endpoint_eq hf hs ht _ (by omega) (by omega),hf _ (by omega) (by omega)] at h₁
  exact (Nat.mul_le_mul_left _ (increasing.monotone (show 2*q≤1000*(i+1) by unfold i;omega))).trans
    (h₁.trans (Nat.pow_le_pow_left (increasing.monotone (show 500*i≤q-1 by unfold i;omega)) _))

theorem scan_add {f s t : ℕ → ℕ} {i n l : ℕ} (h : scan f s t i n=true)
    (h' : scan f s t (i+n) l=true) : scan f s t i (n+l)=true := by
  induction l with
  | zero => exact h
  | succ l ih =>
    rw [scan,Bool.and_eq_true] at h'
    rw [Nat.add_succ,scan,ih h'.1,← Nat.add_assoc i n l,h'.2];rfl

#print axioms scan_sound
end A211384GreedyTable
