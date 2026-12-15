import A211384EdgeSeven

/-!
# Two quotients at primes near a half index of quotient seven
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m r s t N : ℕ}

theorem six_at_prime (hm : 13≤ m) (ha : a (2*m)=2*a (2*m-1)+1)
    (hw : mult 2 (2*m-1)=3) (ht : mult 2 m=7)
    (hn : 4*m-2<N) (he : ¬Earlier N)
    (hp : t.Prime) (hl : m<t) (hb : 3*t≤4*m-2) :
    mult 2 t=6 ∧ 7*a m<6*a t ∧ 6*a t<8*a m ∧
      7 ≤ mult 3 t ∧ mult 3 t≤8 := by
  have h₀ := increasing (show 2*m<2*t by omega)
  have h₁ := increasing (show 2*t<3*m by omega)
  have h₂ := increasing (show 3*m<3*t by omega)
  have h₃ := increasing.monotone hb
  have h₄ := (seven_floor hm ha hw hn he).2.2 ht
  rw [mult_eq 2 m,ht] at h₀ ha
  rw [mult_eq 3 m,h₄] at h₁ h₂
  rw [show 4*m-2=2*(2*m-1) by omega,mult_eq 2 (2*m-1),hw] at h₃
  have h₅ := prime_triple (by omega) hp (by omega) he
  have h₆ := prime_multiple hp (by omega)
  have h₇ := mult_lower hp.pos 2
  have h₈ := increasing hl
  have h₉ : mult 2 t=6 := by
    by_contra! h
    rcases (show mult 2 t=3 ∨ 9 ≤ mult 2 t by omega) with h'|h'
    · rw [mult_eq 2 t,h'] at h₀
      omega
    have h₁₀ := Nat.mul_le_mul_right (a t) h'
    rw [←mult_eq] at h₁₀
    omega
  rw [mult_eq 2 t,h₉] at h₀ h₁
  refine ⟨h₉,h₀,h₁,?_,?_⟩
  · by_contra! h
    have h' := Nat.mul_le_mul_right (a t) (show mult 3 t≤6 by omega)
    rw [←mult_eq] at h'
    omega
  by_contra! h
  have h' := Nat.mul_le_mul_right (a t) (show 9 ≤ mult 3 t by omega)
  rw [←mult_eq] at h'
  omega

end A211384Edge
#print axioms A211384Edge.six_at_prime
