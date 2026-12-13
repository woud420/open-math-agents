import A211384MillionPrefix

/-!
# Extending the verified table beyond 500000

The checker uses the same maximal proper divisors as A211384Million.
All hints and all proposed sequence values are verified in the kernel.
The endpoint can be any integer through 2000². Splitting blocks
changes only the size of the individual kernel reductions.
-/

namespace A211384Extended
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def prime (n : ℕ) : Bool :=
  if 2000 < n then Nat.gcd n (Nat.factorial 2000) == 1
  else 1 < n && Nat.gcd n (Nat.factorial (n-1)) == 1

/-- Zero denotes a rejected certificate. A zero hint claims that the
remaining cofactor is prime. -/
def modulus (hint f : ℕ → ℕ) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, m =>
    let q := hint m
    if q == 0 then
      if prime m then f (n/m) else 0
    else if prime q && m%q == 0 then
      Nat.lcm (f (n/q)) (modulus hint f n i (m/q))
    else 0

def valid (hint f : ℕ → ℕ) (n : ℕ) : Bool :=
  let t := modulus hint f n 24 n
  let v := f (n-1)
  let u := f n
  t != 0 && u == (v/t+1)*t && (u != v+1 || t == 1)

def block (hint f : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block hint f start i && valid hint f (start+i+1)

theorem prime_iff {n : ℕ} (hl : n ≤ 4000000) : prime n = true ↔ n.Prime := by
  have h : prime n = true ↔ 1 < n ∧ n.Coprime (min (n-1) 2000).factorial := by
    unfold prime
    split
    next h =>
      simp only [beq_iff_eq, Nat.coprime_iff_gcd_eq_one, min_eq_right (by omega : 2000 ≤ n-1),
        and_iff_right (by omega : 1 < n)]
    next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.coprime_iff_gcd_eq_one,
        min_eq_left (by omega : n-1 ≤ 2000)]
  rw [h]
  constructor
  · rintro ⟨hn,hc⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hn,?_⟩
    intro d hd hs hdvd
    have h1 := Nat.sqrt_lt.mpr (by nlinarith : n < n*n)
    have h2 := Nat.sqrt_lt.mpr (by omega : n < 2001*2001)
    have hdiv := Nat.dvd_factorial (by omega : 0 < d) (show d ≤ min (n-1) 2000 by omega)
    have := Nat.eq_one_of_dvd_coprimes hc hdvd hdiv
    omega
  · intro hp
    have := hp.two_le
    exact ⟨hp.one_lt,hp.coprime_iff_not_dvd.mpr fun h =>
      (show ¬ n ≤ min (n-1) 2000 by omega) (hp.dvd_factorial.mp h)⟩

private theorem cofactor {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n/p ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self hn hp.one_lt⟩

private theorem factors {hint f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ 4000000)
    (hf : ∀ d ∈ n.properDivisors, f d = a d) (i m : ℕ) (hm : m ∣ n)
    (ht : modulus hint f n i m ≠ 0) :
    modulus hint f n i m ∣ n.properDivisors.lcm a ∧
    ∀ p : ℕ, p.Prime → p ∣ m → a (n/p) ∣ modulus hint f n i m := by
  have hm0 := Nat.pos_of_dvd_of_pos hm hn
  have hml := Nat.le_of_dvd hn hm
  induction i generalizing m with
  | zero => simp [modulus] at ht
  | succ i ih =>
    rw [modulus] at ht ⊢
    by_cases hq0 : (hint m == 0) = true
    · rw [if_pos hq0] at ht ⊢
      split at ht
      · next hp =>
        rw [if_pos hp]
        have hp' := (prime_iff (by omega : m ≤ 4000000)).mp hp
        have hmem := cofactor hn hp' hm
        rw [hf _ hmem]
        refine ⟨Finset.dvd_lcm hmem,fun p hpr hpd => ?_⟩
        rw [(Nat.prime_dvd_prime_iff_eq hpr hp').mp hpd]
      · contradiction
    · rw [if_neg hq0] at ht ⊢
      split at ht
      · next h =>
        rw [if_pos h]
        obtain ⟨hq,hd⟩ := Bool.and_eq_true _ _ |>.mp h
        have hdm := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
        have hq' := (prime_iff ((Nat.le_of_dvd hm0 hdm).trans (by omega : m ≤ 4000000))).mp hq
        have hmem := cofactor hn hq' (hdm.trans hm)
        have hdiv := (Nat.div_dvd_of_dvd hdm).trans hm
        have hne : modulus hint f n i (m/hint m) ≠ 0 :=
          fun h => ht (Nat.lcm_eq_zero_iff.mpr (.inr h))
        obtain ⟨hu',hl'⟩ := ih _ hdiv hne (Nat.pos_of_dvd_of_pos hdiv hn) (Nat.le_of_dvd hn hdiv)
        rw [hf _ hmem]
        refine ⟨Nat.lcm_dvd (Finset.dvd_lcm hmem) hu',fun p hpr hpd => ?_⟩
        have h := hpd.trans (dvd_of_eq (Nat.mul_div_cancel' hdm).symm)
        rcases hpr.dvd_mul.mp h with h|h
        · rw [(Nat.prime_dvd_prime_iff_eq hpr hq').mp h]
          exact Nat.dvd_lcm_left ..
        · exact (hl' p hpr h).trans (Nat.dvd_lcm_right ..)
      · contradiction

theorem modulus_eq {hint f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ 4000000)
    (hf : ∀ d ∈ n.properDivisors, f d = a d) (ht : modulus hint f n 24 n ≠ 0) :
    modulus hint f n 24 n = n.properDivisors.lcm a := by
  obtain ⟨h,h'⟩ := factors hn hu hf 24 n dvd_rfl ht
  exact Nat.dvd_antisymm h (A211384Prefix.lcm_dvd_of_cofactors (fun p hp =>
    h' p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) hn)

def Good (n : ℕ) : Prop := a n = a (n-1)+1 → n.Prime

private theorem good_of_check {n t u : ℕ} (hn : 3 ≤ n)
    (ht : t = n.properDivisors.lcm a) (hu : u = a n)
    (hd : u ≠ a (n-1)+1 ∨ t = 1) : Good n := by
  subst t u
  intro h
  have he := hd.resolve_left (not_not.mpr h)
  by_contra hnp
  obtain ⟨d,hd,hl,hu⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n)).mp hnp
  have ht : a d ∣ n.properDivisors.lcm a :=
    Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hd,hu⟩)
  rw [he,Nat.dvd_one] at ht
  have hle : d ≤ a d := A211384Prefix.increasing.id_le d
  omega

theorem extend {hint f : ℕ → ℕ} {s i len : ℕ} (h : block hint f s i = true)
    (h' : block hint f (s+i) len = true) : block hint f s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [block,Bool.and_eq_true] at h'
    rw [Nat.add_succ,block,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

theorem prefix_sound {hint f : ℕ → ℕ} {len : ℕ}
    (h0 : ∀ n, 0 < n → n ≤ 500000 → f n = a n)
    (hu : 500000+len ≤ 4000000)
    (hb : block hint f 500000 len = true) :
    ∀ n, 0 < n → n ≤ 500000+len → f n = a n ∧ (500000 < n → Good n) := by
  have row (i : ℕ) (h : block hint f 500000 i = true) (n : ℕ)
      (hn : 500000 < n) (hn' : n ≤ 500000+i) : valid hint f n = true := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [block,Bool.and_eq_true] at h
      by_cases he : n = 500000+i+1
      · rw [he]; exact h.2
      · exact ih h.1 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn'
    by_cases hl : n ≤ 500000
    · exact ⟨h0 _ hn hl,by omega⟩
    have hv := row len hb n (by omega) hn'
    simp only [valid,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Bool.or_eq_true] at hv
    obtain ⟨⟨ht,he⟩,hd⟩ := hv
    have hm := modulus_eq hn (by omega) (fun d hd =>
      (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)
        ((Nat.mem_properDivisors.mp hd).2.le.trans hn')).1) ht
    have hprev := (ih (n-1) (by omega) (by omega) (by omega)).1
    rw [hprev] at he hd
    have hf : f n = a n := by rw [he,hm]; exact (recurrence n (by omega)).symm
    exact ⟨hf,fun _ => good_of_check (by omega) hm hf hd⟩

theorem bounded {hint f : ℕ → ℕ} {len n : ℕ}
    (h0 : ∀ i, 0 < i → i ≤ 500000 → f i = a i)
    (hu : 500000+len ≤ 4000000) (hb : block hint f 500000 len = true)
    (hn : 1 < n) (hc : ¬ n.Prime) (hl : n ≤ 500000+len) :
    a n = a (n-1)+1 ↔ n = 10 ∨ n = 25 := by
  by_cases h : n ≤ 500000
  · exact A211384Million.first_half hn hc h
  exact ⟨fun hs => (hc ((prefix_sound h0 hu hb n (by omega) hl).2 (by omega) hs)).elim,by omega⟩

end A211384Extended
