import A211384ScaleSinglePrime

/-!
# Descent with a partial common factor

Let K=a(d), Y=a(d−1), X=a(p), U=a(dp)/X, G=K−Y.
Suppose X is a power of a prime q and dp is a least bad index with
K not a divisor of U and C U G<K(C+h) as in the offset test.
Then U G=K, q G divides both X and Y, and Q_d(p−1)<U.
For h dividing Y, X−1 and a(dp−1), one has qh∣U−1. In particular
q h G≤Y and 2 q h≤Y whenever the step at d is at least two.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p q j h C : ℕ}

theorem partial_bound (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d<p) (hmin : ¬Earlier (d*p))
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hc' : 0<C) (hv : a d∣C*mult d p)
    (hs : C*mult d p*(a d-a (d-1))<a d*(C+h))
    (hq : q.Prime) (hx : a p=q^j) :
    let G := a d-a (d-1)
    q*h∣mult d p-1 ∧ q*h*G∣a (d-1) ∧ 2*q*h≤a (d-1) := by
  intro G
  have h₀ := (offset_split hu (by omega) hp hp' hy hz hn hc' hv).resolve_right hs.not_ge
  obtain ⟨_,h₁,_,h₂,h₃⟩ := single_prime hu hd hc hp hp' hl hmin h₀ hq hx
  have h₄ : q∣a p := (dvd_mul_right ..).trans h₂
  have h₅ : q.Coprime h := by
    have h : (a p).Coprime (a (p-1)) := by rw [OMA.A211384.prime_increment p hp hp'];simp
    exact (h.of_dvd_left h₄).of_dvd_right hz
  have h₆ := mult_lower hp'.pos d
  have h₇ := (Nat.modEq_iff_dvd' (by omega : 1≤mult d p)).mp (common_offset hu hp hp' hz hn).symm
  have h₈ := h₅.mul_dvd_of_dvd_of_dvd h₃ h₇
  have h₉ := increasing (by omega : d-1<d)
  have h₁₀ : q*h*G∣a (d-1) := by
    have h₁₁ := Nat.mul_dvd_mul_right h₈ G
    rw [Nat.sub_mul,one_mul,show mult d p*G=a d from h₁] at h₁₁
    rwa [show a d-G=a (d-1) by unfold G;omega] at h₁₁
  have h₁₁ : 2≤G := by
    by_contra! h
    have h₂ : d<d*p := by
      simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
    exact hmin ⟨d,h₂,by omega,hc,by omega,by omega,by unfold G at h;omega⟩
  refine ⟨h₈,h₁₀,?_⟩
  rw [mul_assoc,mul_comm 2]
  exact (Nat.mul_le_mul_left _ h₁₁).trans (Nat.le_of_dvd (pos _ (by omega)) h₁₀)

theorem partial_descent (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d<p)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hc' : 0<C) (hv : a d∣C*mult d p)
    (hs : C*mult d p*M d<a d*(C+h))
    (hq : q.Prime) (hx : a p=q^j) (hw : a (d-1)<2*q*h) : Earlier (d*p) := by
  by_contra hmin
  have h₀ := (Nat.mul_le_mul_left (C*mult d p) (greedy d (by omega))).trans_lt hs
  exact hw.not_ge (partial_bound hu hd hc hp hp' hl hmin hy hz hn hc' hv h₀ hq hx).2.2

end A211384Global
#print axioms A211384Global.partial_descent
