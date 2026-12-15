import A211384ProngCross

/-!
# A parity obstruction in the half interval of an exact square

If the endpoint doubling quotients agree, no prime t>p can have
p(p−1)≤kt<(k+1)(t−1)<p² with k odd, a(k) even and a(t−1) even.
In particular every prime t=p+s with 2≤ s and s²<p then satisfies
t≡p mod 3 or t≡11 mod 12.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem cross_parity {p j t k : ℕ} (hp : p.Prime) (hj₀ : 2≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j) (ha : a (p^2)=a p^2)
    (h : mult 2 (p*j)=mult 2 (p*j+j))
    (ht : t.Prime) (hpt : p<t) (hl : p*(p-1)≤k*t)
    (hm : k*t<(k+1)*(t-1)) (hr : (k+1)*(t-1)<p^2)
    (ho : Odd k) (hk : 2∣a k) : 2∣a t := by
  have hp₀ : 3≤p := by omega
  have hw : a (p*(p-1))+a p=a (p^2) := by
    rw [ha,exact_start hp hp₀ ha,OMA.A211384.prime_increment p hp₀ hp];ring
  have hs : a (p^2)≤a t^2 := by rw [ha];exact Nat.pow_le_pow_left (increasing hpt).le _
  obtain ⟨m,hk'⟩ := show 2∣k+1 by have := Nat.odd_iff.mp ho;omega
  have hd := even_end hp₀ ht hw hs hpt hl hm hr hk'
  obtain ⟨b,hb,_⟩ := half_indices hp₀ hj
  obtain ⟨n,_,hn,_,_,_,_,_,_,h'⟩ := exact_drop hp hj₀ hu hj ha h
  rw [hk',mul_assoc] at hm hr
  have h₂ := (h' (m*(t-1)) (by omega) (by omega)).1
  exact (Nat.dvd_gcd (by rw [h₂]) hk).trans hd

theorem near_parity {p j s : ℕ} (hp : p.Prime) (hj₀ : 2≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j) (ha : a (p^2)=a p^2)
    (h : mult 2 (p*j)=mult 2 (p*j+j))
    (hs : 2≤ s) (hs' : s^2<p) (ht : (p+s).Prime) :
    (p+s)%3=p%3 ∨ (p+s)%12=11 := by
  have h₀ : s<p := by nlinarith
  have h₁ := Nat.odd_iff.mp (ht.odd_of_ne_two (by omega))
  have h₂ := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h₃ : ¬3∣p := fun hd => ((Nat.dvd_prime hp).mp hd).elim (by omega) (by omega)
  have h₄ : ¬3∣p+s := fun hd => ((Nat.dvd_prime ht).mp hd).elim (by omega) (by omega)
  by_contra! hn
  have h₅' : 2*p%3=(p+s)%3 := by
    rw [Nat.mul_mod]
    rcases (show p%3=1 ∨ p%3=2 by omega) with hm|hm <;> rw [hm] <;> omega
  have h₅'' : p-s=2*p-(p+s) := by omega
  have h₅ := (by decide : 2∣a 3).trans (term_dvd (show 3∣p-s by
    rw [h₅''];exact (Nat.modEq_iff_dvd' (show p+s≤2*p by omega)).mp h₅'.symm))
  have hp₂ : p≤p^2 := by nlinarith
  have h₆ : (p-s)*(p+s)=p^2-s^2 := by rw [mul_comm,Nat.pow_two_sub_pow_two]
  have h₇ : (p-s+1)*(p+s-1)=p^2-(s-1)^2 := by
    rw [show p-s+1=p-(s-1) by omega,show p+s-1=p+(s-1) by omega,
      mul_comm,Nat.pow_two_sub_pow_two]
  have h₈ := Nat.pow_lt_pow_left (by omega : s-1< s) (by decide : 2≠0)
  have h₉ : 0<(s-1)^2 := by exact pow_pos (by omega) _
  have h₁₀ := cross_parity (k:=p-s) hp hj₀ hu hj ha h ht (by omega)
    (by rw [h₆,Nat.mul_sub,mul_one,←sq];omega) (by omega) (by omega)
    (Nat.odd_iff.mpr (by omega)) h₅
  have h₁₁ : 2∣a (p+s-1) := by
    have hh : 3∣p+s-1 ∨ 4∣p+s-1 := by
      have hh₁ := Nat.div_add_mod (p+s) 12
      have hh₂ := Nat.mod_lt (p+s) (by decide : 0<12)
      generalize hx : (p+s)%12=x at *
      interval_cases x <;> omega
    rcases hh with he|he
    · exact (by decide : 2∣a 3).trans (term_dvd he)
    exact (by decide : 2∣a 4).trans (term_dvd he)
  have := OMA.A211384.prime_increment (p+s) (by omega) ht
  omega

#print axioms cross_parity
#print axioms near_parity
end A211384Prong
