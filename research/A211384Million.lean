import A211384HalfMillion

/-!
# Checking A211384 up to one million

Each factor hint is tested. The prime test is exact up to 1000².
Only terms through 500000 are needed as random-access data. Later
values are reconstructed in blocks of 500 from checked endpoints.
-/

namespace A211384Million
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

def prime (n : ℕ) : Bool :=
  if 1000 < n then Nat.gcd n (Nat.factorial 1000) == 1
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

def passes (n x : ℕ) : Bool :=
  n ≤ 250000 || n%6 != 5 || !prime (2*n+1) || x%2 == 0 || A211384Stride.run x 220 50

def valid (hint f : ℕ → ℕ) (n : ℕ) : Bool :=
  let t := modulus hint f n 20 n
  t != 0 && f n == (f (n-1)/t+1)*t && (f n != f (n-1)+1 || t == 1) &&
    passes n (f n)

def block (hint f : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => block hint f start i && valid hint f (start+i+1)

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- From 500001 onward every proper divisor lies in the verified prefix.
A zero accumulator is absorbing and signals a failed check. -/
def advance (hint f : ℕ → ℕ) (start seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | i+1 =>
    let v := advance hint f start seed i
    let t := modulus hint f (start+i+1) 20 (start+i+1)
    let u := (v/t+1)*t
    if v != 0 && t != 0 && (u != v+1 || t == 1) && passes (start+i+1) u then u else 0

def verified (hint f seed : ℕ → ℕ) (i : ℕ) : Bool :=
  let t := advance hint f (500000+500*i) (seed i) 500
  t != 0 && t == seed (i+1)

def sequence (hint f seed : ℕ → ℕ) (start : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => sequence hint f seed start i && verified hint f seed (start+i)

theorem prime_iff {n : ℕ} (hl : n ≤ 1000000) : prime n = true ↔ n.Prime := by
  have h : prime n = true ↔ 1 < n ∧ n.Coprime (min (n-1) 1000).factorial := by
    unfold prime
    split
    next h =>
      simp only [beq_iff_eq, Nat.coprime_iff_gcd_eq_one, min_eq_right (by omega : 1000 ≤ n-1),
        and_iff_right (by omega : 1 < n)]
    next h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.coprime_iff_gcd_eq_one,
        min_eq_left (by omega : n-1 ≤ 1000)]
  rw [h]
  constructor
  · rintro ⟨hn,hc⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hn,?_⟩
    intro d hd hs hdvd
    have h1 := Nat.sqrt_lt.mpr (by nlinarith : n < n*n)
    have h2 := Nat.sqrt_lt.mpr (by omega : n < 1001*1001)
    have hdiv := Nat.dvd_factorial (by omega : 0 < d) (show d ≤ min (n-1) 1000 by omega)
    have := Nat.eq_one_of_dvd_coprimes hc hdvd hdiv
    omega
  · intro hp
    have := hp.two_le
    exact ⟨hp.one_lt,hp.coprime_iff_not_dvd.mpr fun h =>
      (show ¬ n ≤ min (n-1) 1000 by omega) (hp.dvd_factorial.mp h)⟩

theorem prime_passes {n : ℕ} (hp : n.Prime) (hn : 1000 < n) : prime n = true := by
  rw [prime,if_pos hn,beq_iff_eq]
  exact (hp.coprime_iff_not_dvd.mpr (fun h => hn.not_ge (hp.dvd_factorial.mp h))).gcd_eq_one

private theorem cofactor {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n/p ∈ n.properDivisors :=
  Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hd,Nat.div_lt_self hn hp.one_lt⟩

private theorem factors {hint f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ 1000000)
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
        have hp' := (prime_iff (by omega : m ≤ 1000000)).mp hp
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
        have hq' := (prime_iff ((Nat.le_of_dvd hm0 hdm).trans (by omega : m ≤ 1000000))).mp hq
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

theorem modulus_eq {hint f : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hu : n ≤ 1000000)
    (hf : ∀ d ∈ n.properDivisors, f d = a d) (ht : modulus hint f n 20 n ≠ 0) :
    modulus hint f n 20 n = n.properDivisors.lcm a := by
  obtain ⟨h,h'⟩ := factors hn hu hf 20 n dvd_rfl ht
  exact Nat.dvd_antisymm h (A211384Prefix.lcm_dvd_of_cofactors (fun p hp =>
    h' p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)) hn)

def Good (n : ℕ) : Prop :=
  passes n (a n) = true ∧ (a n = a (n-1)+1 → n.Prime)

private theorem good_of_check {n t u : ℕ} (hn : 3 ≤ n)
    (ht : t = n.properDivisors.lcm a) (hu : u = a n)
    (hd : u ≠ a (n-1)+1 ∨ t = 1) (hp : passes n u = true) : Good n := by
  subst t u
  refine ⟨hp,fun h => ?_⟩
  have he := hd.resolve_left (not_not.mpr h)
  by_contra hnp
  obtain ⟨d,hd,hl,hu⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n)).mp hnp
  have ht : a d ∣ n.properDivisors.lcm a :=
    Finset.dvd_lcm (Nat.mem_properDivisors.mpr ⟨hd,hu⟩)
  rw [he,Nat.dvd_one] at ht
  have hle : d ≤ a d := A211384Prefix.increasing.id_le d
  omega

theorem prefix_sound {hint f : ℕ → ℕ}
    (h0 : ∀ n, 0 < n → n ≤ 125000 → f n = a n)
    (hb : block hint f 125000 375000 = true) :
    ∀ n, 0 < n → n ≤ 500000 → f n = a n ∧ (125000 < n → Good n) := by
  have row (i : ℕ) (h : block hint f 125000 i = true) (n : ℕ)
      (hn : 125000 < n) (hu : n ≤ 125000+i) : valid hint f n = true := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [block,Bool.and_eq_true] at h
      by_cases he : n = 125000+i+1
      · rw [he]; exact h.2
      · exact ih h.1 (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hu
    by_cases hl : n ≤ 125000
    · exact ⟨h0 _ hn hl,by omega⟩
    have hv := row 375000 hb n (by omega) (by omega)
    simp only [valid,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,Bool.or_eq_true] at hv
    obtain ⟨⟨⟨ht,he⟩,hd⟩,hp⟩ := hv
    have hm := modulus_eq hn (by omega) (fun d hd =>
      (ih d (Nat.mem_properDivisors.mp hd).2 (Nat.pos_of_mem_properDivisors hd)
        ((Nat.mem_properDivisors.mp hd).2.le.trans hu)).1) ht
    have hprev := (ih (n-1) (by omega) (by omega) (by omega)).1
    rw [hprev] at he hd
    have hf : f n = a n := by rw [he,hm]; exact (recurrence n (by omega)).symm
    exact ⟨hf,fun _ => good_of_check (by omega) hm hf hd hp⟩

theorem advance_sound {hint f : ℕ → ℕ}
    (hf : ∀ n, 0 < n → n ≤ 500000 → f n = a n)
    {s v i : ℕ} (hl : 500000 ≤ s) (hu : s+i ≤ 1000000) (hs : v = a s)
    (h : advance hint f s v i ≠ 0) :
    advance hint f s v i = a (s+i) ∧ ∀ n, s < n → n ≤ s+i → Good n := by
  induction i with
  | zero => exact ⟨hs,by intros; omega⟩
  | succ i ih =>
    rw [advance] at h ⊢
    split at h
    · next hc =>
      rw [if_pos hc]
      simp only [Bool.and_eq_true,bne_iff_ne,Bool.or_eq_true,beq_iff_eq] at hc
      obtain ⟨⟨⟨hv,ht⟩,hd⟩,hp⟩ := hc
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
      have heq : (advance hint f s v i / modulus hint f (s+i+1) 20 (s+i+1)+1) *
          modulus hint f (s+i+1) 20 (s+i+1) = a (s+i+1) := by
        rw [hm,he,recurrence (s+i+1) (by omega),Nat.add_sub_cancel]
      refine ⟨heq,fun n hn hn' => ?_⟩
      by_cases he' : n = s+i+1
      · rw [he']
        apply good_of_check (by omega) hm heq _ hp
        rw [Nat.add_sub_cancel,← he]
        exact hd
      · exact hold n hn (by omega)
    · contradiction

theorem sequence_sound {hint f seed : ℕ → ℕ}
    (hf : ∀ n, 0 < n → n ≤ 500000 → f n = a n)
    (hz : seed 0 = a 500000) {i : ℕ} (hi : i ≤ 1000)
    (hc : sequence hint f seed 0 i = true) :
    seed i = a (500000+500*i) ∧ ∀ n, 500000 < n → n ≤ 500000+500*i → Good n := by
  induction i with
  | zero => exact ⟨hz,by intros; omega⟩
  | succ i ih =>
    rw [sequence,Bool.and_eq_true,zero_add] at hc
    obtain ⟨h1,h2⟩ := hc
    obtain ⟨hs,hold⟩ := ih (by omega) h1
    simp only [verified,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h2
    obtain ⟨he,hnew⟩ := advance_sound hf (by omega) (by omega) hs h2.1
    rw [show 500000+500*(i+1) = 500000+500*i+500 by omega]
    refine ⟨h2.2.symm.trans he,fun n hn hu => ?_⟩
    rcases le_or_gt n (500000+500*i) with hl|hl
    · exact hold n hn hl
    · exact hnew n hl hu

end A211384Million
