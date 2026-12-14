import A211384GreedyStreamMod

/-!
# Executable recurrence with checked hints and gap witnesses
-/

namespace A211384StreamTest
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

def readAt (xs : Array ℕ) (i : ℕ) := xs[i]?.getD 0

def walk (hint : ℕ → ℕ) (n : ℕ) (xs : Array ℕ) : ℕ → Option (Array ℕ)
  | 0 => some xs
  | k+1 =>
    let t := modulus hint (readAt xs) n 24 n
    let v := readAt xs (n-1)
    let u := (v/t+1)*t
    if t != 0 && (t == 1 || (decide (n≤25) || decide (v+1<u))) then walk hint (n+1) (xs.push u) k
    else none

def run (hint : ℕ → ℕ) (n : ℕ) := walk hint 3 #[0,1,3] (n-2)

def Valid (n : ℕ) (xs : Array ℕ) : Prop :=
  xs.size=n ∧ (∀ i : ℕ, 0 < i → i < n → readAt xs i=a i) ∧
    ∀ i : ℕ, 25 < i → i < n → ¬Bad i

theorem initial : Valid 3 #[0,1,3] := by
  refine ⟨rfl,?_,by intros;omega⟩
  intro i hi hi'
  interval_cases i <;> decide

theorem accepted {n : ℕ} {xs : Array ℕ} {t u : ℕ} (hn : 3≤n) (hv : Valid n xs)
    (ht : t=n.properDivisors.lcm a)
    (hu : u=(readAt xs (n-1)/t+1)*t)
    (hx : t=1 ∨ n≤25 ∨ readAt xs (n-1)+1<u) :
    Valid (n+1) (xs.push u) := by
  obtain ⟨hl,hf,hb⟩ := hv
  have h₀ := hf (n-1) (by omega) (by omega)
  have h₁ : u=a n := by rw [hu,ht,h₀,recurrence n hn]
  refine ⟨by rw [Array.size_push,hl],?_,?_⟩
  · intro i hi hi'
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi') with h|h
    · rw [readAt,h,←hl,Array.getElem?_push_size,Option.getD_some,h₁,hl]
    have he := hf i hi h
    have hl' : i < xs.size := by omega
    rw [readAt,Array.getElem?_push_lt hl']
    rwa [readAt,Array.getElem?_eq_getElem hl'] at he
  intro i hi hi' h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi') with he|he
  · subst i
    have := h.2.2.2.2
    have h₂ : t=1 := by omega
    obtain ⟨d,hd,h₃,h₄⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2≤n)).mp h.2.1
    have h₅ : a d∣t := ht ▸ Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hd,h₄⟩)
    rw [h₂,Nat.dvd_one] at h₅
    have h₆ : d ≤ a d := increasing.id_le d
    omega
  exact hb i hi he h

theorem walk_sound {hint : ℕ → ℕ} {n k : ℕ} {xs ys : Array ℕ}
    (hn : 3≤n) (hlim : n+k≤8000001) (hv : Valid n xs)
    (h : walk hint n xs k=some ys) : Valid (n+k) ys := by
  induction k generalizing n xs with
  | zero =>
    simp only [walk,Option.some.injEq] at h
    exact h ▸ hv
  | succ k ih =>
    rw [walk] at h
    split at h
    next hc =>
      simp only [Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
      have ht := modulus_eq (by omega : 0<n) (by omega) (fun d hd =>
        hv.2.1 d (Nat.pos_of_mem_properDivisors hd) (Nat.mem_properDivisors.mp hd).2) hc.1
      rw [show n+k.succ=n+1+k by omega]
      exact ih (by omega) (by omega) (accepted hn hv ht rfl hc.2) h
    contradiction

theorem run_sound {hint : ℕ → ℕ} {n : ℕ} {ys : Array ℕ}
    (hl : 2≤n) (hu : n≤8000000) (h : run hint n=some ys) : Valid (n+1) ys := by
  rw [show n+1=3+(n-2) by omega]
  exact walk_sound (hint:=hint) (by decide) (by omega) initial h

#print axioms run_sound
end A211384StreamTest
