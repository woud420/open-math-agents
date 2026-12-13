import A211384ExactCover

/-!
# Arithmetic certificates for exact-square exclusions

A row gives four primes. Each defines two multiples in [p(p−1),p²].
The cover lemma compares their differences in value. One gcd against
a factorial suffices to check all four primes.
-/

namespace A211384FourCheck
open OMA.S_oeis_a211384
set_option maxHeartbeats 1800000

def row (p t u v w : ℕ) : Bool :=
  let P := p^2
  5000 < t && p<t && 2*t≤u && 2*t≤v && 2*t≤w &&
  u≤25000000 && v≤25000000 && w≤25000000 &&
  0<P/u && 0<P/v && 0<P/w && 0<P/t &&
  P%u + P/u ≤ p && P%v + P/v ≤ p && P%w + P/w ≤ p &&
  P%t + P/t ≤ P%u + P/u && P%u < P%v + P/v &&
  P%v ≤ P%w + P/w && P%w ≤ P%t &&
  Nat.gcd (t*u*v*w) (Nat.factorial 5000) == 1

theorem certify {n : ℕ} (hl : 5000 < n) (hu : n ≤ 25000000)
    (hc : n.Coprime (Nat.factorial 5000)) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
  intro d hd hs hdvd
  have := Nat.sqrt_lt.mpr (by omega : n < 5001*5001)
  have := Nat.eq_one_of_dvd_coprimes hc hdvd
    (Nat.dvd_factorial (by omega : 0<d) (by omega : d≤5000))
  omega

theorem sound {p t u v w : ℕ} (hp : p.Prime) (hp₀ : 5000<p)
    (h : row p t u v w = true) : (a p)^2 < a (p^2) := by
  simp only [row,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_left] at h
  have ht := certify (n:=t) (by omega) (by omega) h.2.1.1.1
  have hu := certify (n:=u) (by omega) (by omega) h.2.1.1.2
  have hv := certify (n:=v) (by omega) (by omega) h.2.1.2
  have hw := certify (n:=w) (by omega) (by omega) h.2.2
  apply A211384ExactCover.offsets hp (by omega) ht hu hv hw <;> omega

def valid (p code : ℕ) : Bool :=
  if code=0 then Nat.gcd p (Nat.factorial 2750) != 1
  else row p (code % 33554432) ((code >>> 25)%33554432)
    ((code >>> 50)%33554432) (code >>> 75)

def scan (code : ℕ → ℕ) (s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => scan code s i && valid (s+i+1) (code (s+i+1))

def Covered (s t : ℕ) : Prop :=
  ∀ p, s<p → p≤t → p.Prime → (a p)^2 < a (p^2)

theorem join {s t u : ℕ} (h : Covered s t) (h' : Covered t u) : Covered s u := by
  intro p hl hu hp
  rcases le_or_gt p t with ht|ht
  · exact h p hl ht hp
  · exact h' p ht hu hp

theorem covered {code : ℕ → ℕ} {s i : ℕ} (h : scan code s i = true)
    (hs : 5000 ≤ s) : Covered s (s+i) := by
  intro p hl hu hp
  have h₀ : valid p (code p) = true := by
    induction i with
    | zero => omega
    | succ j ih =>
      rw [scan,Bool.and_eq_true] at h
      by_cases he : p=s+j+1
      · rw [he];exact h.2
      exact ih h.1 (by omega)
  unfold valid at h₀
  split at h₀
  · have hc := hp.coprime_iff_not_dvd.mpr
      (fun h => (by omega : ¬p≤2750) ((hp.dvd_factorial).mp h))
    simp [hc.gcd_eq_one] at h₀
  exact sound hp (by omega) h₀

end A211384FourCheck
