import A211384UniversalBudget
import A211384UniversalProth

/-!
# Counting primes with a forced doubling increase in a short interval

For each eligible prime t we have 32 ∣ t−1. One of 45, 99, 105 divides
2t−1. The two corresponding terms have a common divisor at least 560.
-/
namespace A211384Universal.Budget
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384Edge
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {i t m z c j k u : ℕ} {ts : List ℕ}

def pass (t : ℕ) : Bool :=
  decide (32∣t-1 ∧ (45∣2*t-1 ∨ 99∣2*t-1 ∨ 105∣2*t-1))

theorem large_common (h : pass t=true) : ∃ b, 560≤b ∧ Common 2 t b := by
  simp only [pass,decide_eq_true_eq] at h
  have h₁ : 64∣2*(t-1) := by omega
  rcases h.2 with h|h|h
  · exact ⟨560,le_rfl, common_of_divisors h₁ h (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨2520,by decide, common_of_divisors h₁ h (by decide +kernel) (by decide +kernel)⟩
  exact ⟨1680,by decide, common_of_divisors h₁ h (by decide +kernel) (by decide +kernel)⟩

def Primes : ℕ → ℕ → List ℕ → Prop
  | i, z, [] => 2*i≤z
  | i, z, t::ts => i<t ∧ t.Prime ∧ pass t=true ∧ Primes t z ts

theorem prime_range (h : Primes i z ts) : 2*i≤z := by
  induction ts generalizing i with
  | nil => rw [Primes] at h;exact h
  | cons s ts ih =>
    rw [Primes] at h
    have := ih h.2.2.2
    omega

theorem links (hm : 2 ≤ i) (hz : a z≤560*a i) (hs : Primes i z ts) : Links 2 i z ts := by
  induction ts generalizing i with
  | nil => rw [Primes] at hs;rw [Links];exact hs
  | cons t ts ih =>
    rw [Primes] at hs
    obtain ⟨hi,hp,hr,h⟩ := hs
    have ht : 3≤t := by omega
    have h₁ := increasing.monotone (prime_range h)
    have h₂ := increasing hi
    have h₃ : mult 2 t ≤ 560 := Nat.le_of_mul_le_mul_right
      (show mult 2 t*a t ≤ 560*a t by rw [←mult_eq];omega) (pos _ hp.pos)
    obtain ⟨b,hb,h₄,h₅⟩ := large_common hr
    rw [Links]
    exact ⟨hi,prime_multiple hp ht,(arb_jump (by decide) ht hp h₄ h₅ (h₃.trans hb)).1,
      ih (by omega) (by omega) h⟩

abbrev Item := ℕ × ℕ

def value (item : Item) := 2^item.1*item.2+1

def witness (item : Item) := if item.2<2^item.1 then Proth.check item.1 item.2
    else valid (sample item.1 3 item.2)

theorem witness_prime {w : Item} (h : witness w=true) : (value w).Prime := by
  unfold witness at h
  split at h
  · exact Proth.certified h
  exact valid_prime (w:=sample w.1 3 w.2) h

def verify : ℕ → ℕ → List Item → Bool
  | i,z,[] => decide (2*i≤z)
  | i,z,w::ws => decide (i<value w) && pass (value w) && witness w && verify (value w) z ws

theorem verified {ws : List Item} (h : verify i z ws=true) :
    Primes i z (ws.map value) := by
  induction ws generalizing i with
  | nil => simpa [verify,Primes] using h
  | cons w ws ih =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,Primes]
    exact ⟨h.1.1.1,witness_prime h.1.2,h.1.1.2,ih h.2⟩

theorem widen (hs : Primes i z ts) (hl : m ≤ i) (hu : z ≤ c) : Primes m c ts := by
  induction ts generalizing i m with
  | nil => simp only [Primes] at hs ⊢;omega
  | cons s ts ih =>
    rw [Primes] at hs ⊢
    exact ⟨by omega,hs.2.1,hs.2.2.1,ih hs.2.2.2 le_rfl⟩

def Room (n m z : ℕ) := ∃ ts, ts.length=n ∧ Primes m z ts

def rows (n : ℕ) : ℕ → ℕ → List (ℕ × List Item) → Bool
  | lo,hi,[] => decide (hi≤lo)
  | lo,hi,(k,ws)::rs =>
    decide (ws.length=n) && verify (k-1) (2*(5*lo/3-1)) ws && rows n k hi rs

theorem rows_sound {n lo hi : ℕ} {rs : List (ℕ × List Item)}
    (hc : rows n lo hi rs=true) (hl : lo ≤ m) (hu : m<hi) :
    Room n m (2*(5*m/3-1)) := by
  induction rs generalizing lo with
  | nil => simp only [rows,decide_eq_true_eq] at hc;omega
  | cons r rs ih =>
    obtain ⟨k,ws⟩ := r
    rw [rows,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases h : k ≤ m
    · exact ih hc.2 h
    exact ⟨ws.map value,by rw [List.length_map,hc.1.1],widen (verified hc.1.2) (by omega) (by omega)⟩

end A211384Universal.Budget
#print axioms A211384Universal.Budget.rows_sound
#print axioms A211384Universal.Budget.links
