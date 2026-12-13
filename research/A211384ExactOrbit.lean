import A211384ExactVieta

/-!
# Complete Vieta descent for the multiplier difference one

Suppose E=a(q) and a(2q)=L E, a(2q−2)=(L−1)(E−1). When the prime
pair p=2q−1, q satisfies exact square equality with E > L, the pair
(E,L) occurs consecutively in one of two sequences, for an integer P:

    b₀=0, b₁∈{1,3}, bₙ₊₂=P bₙ₊₁+4−bₙ.

No term-primality conditions enter.
-/

namespace A211384ExactOrbit
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2400000

def orbit (P s : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => s
  | n+2 => P * orbit P s (n+1) + 4 - orbit P s n

private theorem descent (P E L : ℤ) (hL : 0 < L) (hE : L < E)
    (he : E^2+L^2-P*E*L-4*(E+L)+3=0) :
    ∃ s n, (s = 1 ∨ s = 3) ∧ orbit P s n = L ∧ orbit P s (n+1) = E := by
  let R := P*L+4-E
  have hR : E*R=(L-1)*(L-3) := by
    unfold R
    linear_combination -he
  by_cases hz : R = 0
  · rw [hz,mul_zero] at hR
    have hs := mul_eq_zero.mp hR.symm
    exact ⟨L,1,by omega,rfl,by simp [orbit]; unfold R at hz; omega⟩
  have hr : 0 < R := by
    by_contra! hn
    have h₁ : E*R ≤ -2 := by
      have hh := mul_le_mul_of_nonneg_left (show R ≤ -1 by omega) (show 0 ≤ E by omega)
      omega
    nlinarith only [hR,h₁,sq_nonneg (L-2)]
  have hrl : R < L := by
    by_contra! hn
    nlinarith only [hR,mul_le_mul_of_nonneg_left hn (show 0 ≤ E by omega),
      mul_le_mul_of_nonneg_right hE.le hL.le,hL]
  have hnew : L^2+R^2-P*L*R-4*(L+R)+3=0 := by
    unfold R
    linear_combination he
  obtain ⟨s,n,hs,h₁,h₂⟩ := descent P L R hr hrl hnew
  refine ⟨s,n+1,hs,h₂,?_⟩
  rw [orbit,h₁,h₂]
  unfold R
  ring
termination_by L.toNat
decreasing_by omega

theorem parametrization {X E K L R : ℕ} (hE : L < E) (hL : 0 < L)
    (hX : X+K = K*E+1) (hR : E*R + 2*K = K^2) (hd : L=K+1)
    (hdiv : L*E ∣ X^2-1) (hx : 0 < X) :
    ∃ (P s : ℤ) (n : ℕ), (s = 1 ∨ s = 3) ∧ orbit P s n = L ∧ orbit P s (n+1) = E := by
  obtain ⟨P,T,hP,_,_,_⟩ := A211384ExactVieta.vieta (by omega) hX hR hd hdiv hx
  have h₁ : (E : ℤ)*R + 2*K = K^2 := by exact_mod_cast hR
  have h₂ : (L : ℤ)=K+1 := by exact_mod_cast hd
  norm_num at hP
  refine ⟨P,descent P E L (by exact_mod_cast hL) (by exact_mod_cast hE) ?_⟩
  linear_combination -E*hP - h₁ + ((L : ℤ)+K-3)*h₂

theorem pair {p q K : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hK : a (p-1) = K*a (q-1)) (hL : a (p+1) = (K+1)*a q)
    (hk : 2 ≤ K) (hE : K+1 < a q) :
    ∃ (P s : ℤ) (n : ℕ), (s = 1 ∨ s = 3) ∧
      orbit P s n = K+1 ∧ orbit P s (n+1) = a q := by
  have hp₀ : 3 ≤ p := by omega
  have hu := A211384GapDescent.equality hp hp₀ he
  have hb := (A211384SquareInterval.equality hp hp₀ hu he).2.1
  have hq' := OMA.A211384.prime_increment q hq₀ hq
  have hp' := OMA.A211384.prime_increment p hp₀ hp
  obtain ⟨_,hd,_⟩ := A211384HalfMultiplier.residue hp hq.two_le h
    (by decide : 0 < 1) hK (by simpa using hb)
  rw [show a q-a (q-1)=1 by omega,mul_one,one_mul,show K-1-1=K-2 by omega] at hd
  obtain ⟨R,hR⟩ := hd
  have hR' : a q*R + 2*K = K^2 := by
    rw [← hR,Nat.mul_sub,sq,mul_comm K 2]
    have := Nat.mul_le_mul_right K hk
    omega
  have hX : a p + K = K*a q+1 := by rw [hp',hK,hq']; ring
  have hdiv : (K+1) * a q ∣ (a p)^2-1 := by
    rw [← he,hu,Nat.add_sub_cancel,← hL]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  simpa using parametrization hE (by omega) hX hR' rfl hdiv (positive _ hp.pos)

end A211384ExactOrbit
