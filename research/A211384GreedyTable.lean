import A211384GreedyStep
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Finite descent using only the proper-divisor half of the table

The checker verifies every factor hint, including primality, and
reconstructs a(n) from the verified entries for d ≤ n/2.
-/

namespace A211384GreedyTable
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
open A211384Greedy

private theorem lcm_dvd_of_cofactors {n b : ℕ} (h : ∀ p ∈ n.primeFactors, a (n/p) ∣ b)
    (hn : 0 < n) : n.properDivisors.lcm a ∣ b := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨c,hc⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have hc1 : c ≠ 1 := by rintro rfl; simp_all
  obtain ⟨p, hpr, t, ht⟩ := Nat.exists_prime_and_dvd hc1
  have heq : n = (d*t)*p := by rw [hc, ht]; ac_rfl
  have hpm : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr,heq ▸ dvd_mul_left _ _,hn.ne'⟩
  refine dvd_trans (term_dvd ?_) (h p hpm)
  rw [heq, Nat.mul_div_cancel _ hpr.pos]
  exact dvd_mul_right _ _

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

def prime (n : ℕ) : Bool :=
  if 2236 < n then Nat.gcd n (Nat.factorial 2236) == 1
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

def floorGap (n : ℕ) := if n ≤ 169 then 1 else 6

def valid (hint f : ℕ → ℕ) (n : ℕ) : Bool :=
  let t := modulus hint f n 24 n
  let v := f (n-1)
  let u := f n
  t != 0 && u == (v/t+1)*t && (decide (v+floorGap n < u) || t == 1)

def block (hint f : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block hint f start i && valid hint f (start+i+1)

theorem prime_iff {n : ℕ} (hl : n ≤ 5000000) : prime n = true ↔ n.Prime := by
  have h : prime n = true ↔ 1 < n ∧ n.Coprime (min (n-1) 2236).factorial := by
    unfold prime
    split
    next h =>
      simp only [beq_iff_eq, Nat.coprime_iff_gcd_eq_one, min_eq_right (by omega : 2236 ≤ n-1),
        and_iff_right (by omega : 1 < n)]
    next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.coprime_iff_gcd_eq_one,
        min_eq_left (by omega : n-1 ≤ 2236)]
  rw [h]
  constructor
  · rintro ⟨hn,hc⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hn,?_⟩
    intro d hd hs hdvd
    have h1 := Nat.sqrt_lt.mpr (by nlinarith : n < n*n)
    have h2 := Nat.sqrt_lt.mpr (by omega : n < 2237*2237)
    have hdiv := Nat.dvd_factorial (by omega : 0 < d) (show d ≤ min (n-1) 2236 by omega)
    have := Nat.eq_one_of_dvd_coprimes hc hdvd hdiv
    omega
  · intro hp
    have := hp.two_le
    exact ⟨hp.one_lt,hp.coprime_iff_not_dvd.mpr fun h =>
      (show ¬ n ≤ min (n-1) 2236 by omega) (hp.dvd_factorial.mp h)⟩

private theorem cofactor {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n/p ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self hn hp.one_lt⟩

private theorem factors {hint f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ 5000000)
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
        have hp' := (prime_iff (by omega : m ≤ 5000000)).mp hp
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
        have hq' := (prime_iff ((Nat.le_of_dvd hm0 hdm).trans (by omega : m ≤ 5000000))).mp hq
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

theorem modulus_eq {hint f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ 5000000)
    (hf : ∀ d ∈ n.properDivisors, f d = a d) (ht : modulus hint f n 24 n ≠ 0) :
    modulus hint f n 24 n = n.properDivisors.lcm a := by
  obtain ⟨h,h'⟩ := factors hn hu hf 24 n dvd_rfl ht
  exact Nat.dvd_antisymm h (lcm_dvd_of_cofactors (fun p hp =>
    h' p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) hn)

def Good (n : ℕ) : Prop := a n ≤ a (n-1)+floorGap n → n.Prime

private theorem good_of_check {n t u : ℕ} (hn : 3 ≤ n)
    (ht : t = n.properDivisors.lcm a) (hu : u = a n)
    (hd : a (n-1)+floorGap n < u ∨ t = 1) : Good n := by
  subst t u
  intro h
  have he := hd.resolve_left (not_lt_of_ge h)
  by_contra hnp
  obtain ⟨d,hd,hl,hu⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n)).mp hnp
  have ht : a d ∣ n.properDivisors.lcm a :=
    Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hd,hu⟩)
  rw [he,Nat.dvd_one] at ht
  have hle : d ≤ a d := increasing.id_le d
  omega

theorem extend {hint f : ℕ → ℕ} {s i len : ℕ} (h : block hint f s i = true)
    (h' : block hint f (s+i) len = true) : block hint f s (i+len) = true := by
  induction len with
  | zero => exact h
  | succ j ih =>
    rw [block,Bool.and_eq_true] at h'
    rw [Nat.add_succ,block,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

theorem prefix_sound {hint f : ℕ → ℕ} {len : ℕ}
    (h0 : ∀ n, 0 < n → n ≤ 25 → f n = a n)
    (hu : 25+len ≤ 5000000)
    (hb : block hint f 25 len = true) :
    ∀ n, 0 < n → n ≤ 25+len → f n = a n ∧ (25 < n → Good n) := by
  have row (i : ℕ) (h : block hint f 25 i = true) (n : ℕ)
      (hn : 25 < n) (hn' : n ≤ 25+i) : valid hint f n = true := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [block,Bool.and_eq_true] at h
      by_cases he : n = 25+i+1
      · rw [he]; exact h.2
      · exact ih h.1 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hn'
    by_cases hl : n ≤ 25
    · exact ⟨h0 _ hn hl,by omega⟩
    have hv := row len hb n (by omega) hn'
    simp only [valid,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true] at hv
    obtain ⟨⟨ht,he⟩,hd⟩ := hv
    have hm := modulus_eq hn (by omega) (fun d hd =>
      (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)
        ((Nat.mem_properDivisors.mp hd).2.le.trans hn')).1) ht
    have hprev := (ih (n-1) (by omega) (by omega) (by omega)).1
    rw [hprev] at he hd
    have hf : f n = a n := by rw [he,hm]; exact (recurrence n (by omega)).symm
    exact ⟨hf,fun _ => good_of_check (by omega) hm hf hd⟩


theorem first {n : ℕ} (h : n≤25) : ¬Bad n := by
  have hs : ∀ i : Fin 26, 1 < i.val → ¬ i.val.Prime → i.val ≠ 10 → i.val ≠ 25 →
      a i.val ≠ a (i.val-1)+1 := by decide +kernel
  exact fun hh => hs ⟨n,by omega⟩ hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2

def advance (hint f : ℕ → ℕ) (start seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | i+1 =>
    let v := advance hint f start seed i
    let t := modulus hint f (start+i+1) 24 (start+i+1)
    let u := (v/t+1)*t
    if v != 0 && t != 0 && (decide (v+floorGap (start+i+1) < u) || t == 1) then u else 0

def verified (base : ℕ) (hint f seed : ℕ → ℕ) (i : ℕ) : Bool :=
  let t := advance hint f (base+500*i) (seed i) 500
  t != 0 && t == seed (i+1)

def sequenceAt (base : ℕ) (hint f seed : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => sequenceAt base hint f seed start i && verified base hint f seed (start+i)

def sequence (hint f seed : ℕ → ℕ) (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => sequence hint f seed s i && verified 2000000 hint f seed (s+i)

theorem sequence_eq (hint f seed : ℕ → ℕ) (s i : ℕ) :
    sequence hint f seed s i = sequenceAt 2000000 hint f seed s i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sequence,sequenceAt,ih]

theorem advance_sound {limit : ℕ} {hint f : ℕ → ℕ}
    (hf : ∀ n, 0 < n → n ≤ limit → f n = a n)
    (hl₀ : 2 ≤ limit) (hlim : limit ≤ 2500000)
    {s v i : ℕ} (hl : limit ≤ s) (hu : s+i ≤ 2*limit) (hs : v = a s)
    (h : advance hint f s v i ≠ 0) :
    advance hint f s v i = a (s+i) ∧ ∀ n, s < n → n ≤ s+i → Good n := by
  induction i with
  | zero => exact ⟨hs,by intros; omega⟩
  | succ i ih =>
    rw [advance] at h ⊢
    split at h
    · next hc =>
      rw [if_pos hc]
      simp only [Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at hc
      obtain ⟨⟨hv,ht⟩,hd⟩ := hc
      obtain ⟨he,hold⟩ := ih (by omega) hv
      have hm := modulus_eq (by omega) (by omega) (fun d hd => hf d
        (Nat.pos_of_mem_properDivisors hd) (by
          obtain ⟨⟨k,hk⟩,hdlt⟩ := Nat.mem_properDivisors.mp hd
          have hk2 : 2 ≤ k := by
            by_contra! h
            have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
            omega
          have := Nat.mul_le_mul_left d hk2
          omega)) ht
      have heq : (advance hint f s v i / modulus hint f (s+i+1) 24 (s+i+1)+1) *
          modulus hint f (s+i+1) 24 (s+i+1) = a (s+i+1) := by
        rw [hm,he,recurrence (s+i+1) (by omega),Nat.add_sub_cancel]
      refine ⟨heq,fun n hn hn' => ?_⟩
      by_cases he' : n = s+i+1
      · rw [he']
        apply good_of_check (by omega) hm heq _
        rw [Nat.add_sub_cancel,← he]
        exact hd
      · exact hold n hn (by omega)
    · contradiction

theorem sequence_sound {base limit count : ℕ} {hint f seed : ℕ → ℕ}
    (hl₀ : 2 ≤ limit) (hlim : limit ≤ 2500000) (h₀ : limit ≤ base) (h₁ : base+500*count≤2*limit)
    (hf : ∀ n, 0 < n → n ≤ limit → f n = a n)
    (hz : seed 0 = a base) {i : ℕ} (hi : i ≤ count)
    (hc : sequenceAt base hint f seed 0 i = true) :
    seed i = a (base+500*i) ∧ ∀ n, base < n → n ≤ base+500*i → Good n := by
  induction i with
  | zero => exact ⟨hz,by intros; omega⟩
  | succ i ih =>
    rw [sequenceAt,Bool.and_eq_true,zero_add] at hc
    obtain ⟨h1,h2⟩ := hc
    obtain ⟨hs,hold⟩ := ih (by omega) h1
    simp only [verified,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h2
    obtain ⟨he,hnew⟩ := advance_sound hf hl₀ hlim (by omega) (by omega) hs h2.1
    rw [show base+500*(i+1) = base+500*i+500 by omega]
    refine ⟨h2.2.symm.trans he,fun n hn hu => ?_⟩
    rcases le_or_gt n (base+500*i) with hl|hl
    · exact hold n hn hl
    · exact hnew n hl hu


theorem four {hint f seed : ℕ → ℕ}
    (h0 : ∀ i, 0 < i → i ≤ 25 → f i = a i)
    (hb : block hint f 25 1999975 = true)
    (hz : seed 0 = f 2000000)
    (hs : sequence hint f seed 0 4000 = true) :
    ∀ n≤4000000, ¬ Bad n ∧ (169<n → Good n) := by
  rw [sequence_eq] at hs
  have hf := prefix_sound h0 (by decide) hb
  have hh := sequence_sound (limit:=2000000) (base:=2000000) (count:=4000) (hint:=hint) (f:=f) (seed:=seed)
    (by decide) (by decide) (by decide) (by decide)
    (fun i hi he => (hf i hi he).1) (hz.trans (hf _ (by decide) (by decide)).1)
    (by decide) hs
  intro n hn
  by_cases h : n≤25
  · exact ⟨first h,by omega⟩
  have hg : Good n := by
    by_cases he : n≤2000000
    · exact (hf _ (by omega) he).2 (by omega)
    exact hh.2 _ (by omega) hn
  refine ⟨fun hu => hu.2.1 (hg ?_),fun _ => hg⟩
  rw [hu.2.2.2.2]
  unfold floorGap
  split <;> omega

end A211384GreedyTable
