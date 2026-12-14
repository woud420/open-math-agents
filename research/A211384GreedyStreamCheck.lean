import A211384GreedyStreamRun

/-!
# A Boolean test for the fourth power of 53
-/

namespace A211384StreamTest
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

def sieve (n : ℕ) : Array ℕ := Id.run do
  let mut t := Array.replicate (n+1) 0
  for p in [2:2829] do
    if t[p]?.getD 1 == 0 then
      for q in [p:n/p+1] do
        let m := q*p
        if t[m]?.getD 1 == 0 then
          t := t.set! m p
  return t

def test (hint : ℕ → ℕ) : Bool :=
  match run hint 8000000 with
  | some xs => readAt xs (53^4)%6 == 0
  | none => false

def check := test (readAt (sieve 8000000))

theorem check_sound {hint : ℕ → ℕ} (h : test hint=true) :
    6∣a (53^4) ∧ ∀ n : ℕ, 25<n → n≤8000000 → ¬Bad n := by
  unfold test at h
  split at h
  next xs he =>
    have hv := run_sound (by decide) (by decide) he
    rw [hv.2.1 (53^4) (by decide) (by decide)] at h
    exact ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h),fun n hn hl => hv.2.2 n hn (by omega)⟩
  contradiction

#print axioms check_sound
end A211384StreamTest
