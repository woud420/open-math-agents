import A211384GlobalReverse
import A211384AdjacentAny

/-!
# A sharp comparison at primes with a large common predecessor factor

At two odd primes on opposite sides, U−V is congruent to ±1 modulo
gcd(a(p−1),a(q−1)). In conjunction with the threshold fifty this
gives a strict comparison as soon as the gcd is at least 51, except
for the forward case where both differences are one.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 2500000

private theorem residue {p q n U V G : ℕ} (hp : 3≤p) (hq : 3≤q)
    (hp' : p.Prime) (hq' : q.Prime) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hd : G∣a (p-1)) (he : G∣a (q-1)) :
    U ≡ V+1 [MOD G] := by
  have h₀ := hu.2.2.2.2
  rw [OMA.A211384.prime_increment _ hp hp',add_mul,one_mul] at ha
  rw [OMA.A211384.prime_increment _ hq hq',add_mul,one_mul] at hb
  have h₁ := (dvd_mul_of_dvd_left hd U).modEq_zero_nat.add_right U
  have h₂ := (dvd_mul_of_dvd_left he V).modEq_zero_nat.add_right (V+1)
  rw [←ha,zero_add] at h₁
  rw [←add_assoc,←hb,←h₀,zero_add] at h₂
  exact h₁.symm.trans h₂

theorem forward_primes {p q k l n U V G : ℕ} (hp : 3≤p) (hpq : p<q)
    (hp' : p.Prime) (hq' : q.Prime) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : G∣a (p-1)) (he : G∣a (q-1)) (hg : 49≤G) :
    V+(k-l)<U ∨ (U=V+1 ∧ k=l+1) := by
  by_cases h : 50≤k-l
  · exact .inl (fifty (by omega) hpq hu ha hb hn hn' h)
  have h₀ : V<U := quotient_gap (d:=0) (by omega) hpq hu ha hb (by simp)
  by_cases h₁ : U=V+1
  · exact .inr ⟨h₁,any_alignment (by omega) hpq hu hn hn' ha hb h₁⟩
  have h₂ := residue hp (by omega) hp' hq' hu ha hb hd he
  have h₃ := (Nat.modEq_iff_dvd' (show V+1≤U by omega)).mp h₂.symm
  have := Nat.le_of_dvd (by omega : 0<U-(V+1)) h₃
  exact .inl (by omega)

theorem reverse_primes {p q k l n U V G : ℕ} (hp : 3≤p) (hpq : p<q)
    (hp' : p.Prime) (hq' : q.Prime) (hu : Bad n)
    (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (hd : G∣a (p-1)) (he : G∣a (q-1)) (hg : 51≤G) :
    V+(k-l)<U := by
  by_cases h : 50≤k-l
  · exact reverse_fifty (by omega) hpq hu ha hb hn hn' h
  have h₀ := residue (by omega) hp hq' hp' hu hb ha he hd
  have h₁ : V≤U := by
    have h₂ := Nat.pos_of_mul_pos_left (show 0<a q*V by
      rw [←hb];exact pos _ (by have := hu.1;omega))
    have := Nat.mul_lt_mul_of_pos_right (increasing hpq) h₂
    have := hu.2.2.2.2
    exact Nat.le_of_mul_le_mul_left (by omega : a p*V≤a p*U) (pos _ (by omega))
  have h₂ := (Nat.modEq_iff_dvd' (show V≤U+1 by omega)).mp h₀
  have := Nat.le_of_dvd (by omega : 0<U+1-V) h₂
  omega

theorem large_factor {p q G : ℕ} (hp : G∣p-1) (hq : G∣q-1) (hg : 15≤G) :
    a G∣a (p-1) ∧ a G∣a (q-1) ∧ 51≤a G :=
  ⟨term_dvd hp,term_dvd hq,(by decide +kernel : 51≤a 15).trans (increasing.monotone hg)⟩

#print axioms forward_primes
#print axioms reverse_primes
#print axioms large_factor
end A211384Global
