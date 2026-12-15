import A211384GreedyTable
import Mathlib.NumberTheory.LucasPrimality

/-!
# A Lucas certificate for prime entries of A211384

A certificate lists the prime powers in p−1 and supplies one witness
with order p−1 modulo p. Factor primes may have been checked earlier.
Small factor primes use the existing factorial test.
-/
namespace A211384Global.Lucas

set_option maxRecDepth 48000
set_option maxHeartbeats 10000000

private def power (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    let u := power b m k (n/2)
    (u*u * (if n%2=0 then 1 else b)) % m

private theorem power_eq (b m k n : ℕ) (hn : n < 2^k) :
    (power b m k n : ZMod m) = (b:ZMod m)^n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    rw [this,power,pow_zero,Nat.cast_one]
  | succ k ih =>
    have h := ih (n/2) (by rw [pow_succ] at hn; omega)
    rw [power, ZMod.natCast_mod, Nat.cast_mul,Nat.cast_mul,h,←pow_add]
    split
    · rw [Nat.cast_one,mul_one,show n/2+n/2 = n by omega]
    · rw [←pow_succ,show n/2+n/2+1 = n by omega]

private theorem pow_iff (b m k n : ℕ) (hm : 1 < m) (hn : n < 2^k) :
    (b : ZMod m)^n = 1 ↔ power b m k n % m = 1 := by
  rw [←power_eq b m k n hn,←Nat.cast_one (R:=ZMod m),ZMod.natCast_eq_natCast_iff]
  exact show power b m k n % m = 1 % m ↔ _ by rw [Nat.mod_eq_of_lt hm]

abbrev Factors := List (ℕ × ℕ)

def value : Factors → ℕ
  | [] => 1
  | (q,e)::l => q^e*value l

def Certified (l : List ℕ) := ∀ q ∈ l, Nat.Prime q

def available (l : List ℕ) (q : ℕ) : Bool :=
  if q≤5000000 then A211384GreedyTable.prime q else decide (q∈l)

private theorem available_prime {l : List ℕ} {q : ℕ} (h : Certified l)
    (hq : available l q=true) : q.Prime := by
  unfold available at hq
  split at hq
  next hs => exact (A211384GreedyTable.prime_iff hs).mp hq
  next => exact h q (of_decide_eq_true hq)

private theorem member {l : List ℕ} {f : Factors} {q : ℕ} {P : ℕ → Bool}
    (h : Certified l) (hq : q.Prime) (hd : q∣value f)
    (hf : f.all (fun z => available l z.1 && P z.1)=true) : P q=true := by
  induction f with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons z f ih =>
    rcases z with ⟨r,e⟩
    simp only [List.all_cons,Bool.and_eq_true] at hf
    rw [value,hq.dvd_mul] at hd
    rcases hd with hd|hd
    · have hr := available_prime h hf.1.1
      rw [(Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hd)]
      exact hf.1.2
    exact ih hd hf.2

def step (l : List ℕ) (p b k : ℕ) (f : Factors) : Bool :=
  decide (1<p ∧ p-1<2^k ∧ p-1=value f ∧ power b p k (p-1)%p=1) &&
    f.all (fun z => available l z.1 && decide (power b p k ((p-1)/z.1)%p≠1))

theorem step_sound {l : List ℕ} {p b k : ℕ} {f : Factors}
    (h : Certified l) (hc : step l p b k f=true) : p.Prime := by
  simp only [step,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hp,he,hf,hw⟩,hr⟩ := hc
  refine lucas_primality p (b:ZMod p) ((pow_iff b p k _ hp he).mpr hw) ?_
  intro q hq hd
  rw [hf] at hd
  have ht := member (P:=fun q => decide (power b p k ((p-1)/q)%p≠1)) h hq hd hr
  rw [ne_eq,pow_iff _ _ k _ hp ((Nat.div_le_self ..).trans_lt he)]
  exact of_decide_eq_true ht

abbrev Witness := ℕ × ℕ × ℕ × Factors

def verify (l : List ℕ) : List Witness → Bool
  | [] => true
  | (p,b,k,f)::t => step l p b k f && verify (p::l) t

theorem verify_sound {l : List ℕ} {t : List Witness}
    (h : Certified l) (hc : verify l t=true) : Certified (t.map Prod.fst) := by
  induction t generalizing l with
  | nil => simp [Certified]
  | cons z t ih =>
    rcases z with ⟨p,b,k,f⟩
    rw [verify,Bool.and_eq_true] at hc
    have hp := step_sound h hc.1
    have ht := ih (l:=p::l) (by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hh
      · exact hp
      exact h _ hh) hc.2
    intro q hq
    rw [List.map_cons,List.mem_cons] at hq
    rcases hq with rfl|hq
    · exact hp
    exact ht _ hq

end A211384Global.Lucas
#print axioms A211384Global.Lucas.verify_sound
