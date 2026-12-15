import A211384EdgeUniversalReset

/-!
# A whole range of unaligned jumps with a restricted predecessor
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {k d n : ℕ}

/-- The two kinds of preceding index excluded by the large-jump test. -/
def SimplePrev (n : ℕ) : Prop :=
  (∃ p e : ℕ, p.Prime ∧ n-1=p^e) ∨
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n-1=p*q ∧ p ≤ q ∧ (p < 6269 ∨ n ≤ 39306630))

theorem previous_limit (hn : 4 ≤ n) (hu : Bad n) (h₆ : 6∣a n)
    (he : 2∣n) (hp : SimplePrev n) :
    4*a n ≤ 5*a (n-2)+4 := by
  by_contra! h
  have ha := hu.2.2.2.2
  have hj : 5*a (n-2)<4*a (n-1) := by omega
  rcases hp with ⟨p,e,hp,ht⟩|⟨p,q,hp,hq,ht,hl,hf⟩
  · exact no_previous_power hn ha h₆ hj (by omega) hp e ht
  obtain ⟨_,_,_⟩ := large_previous hn ha h₆ hj (by omega) hp hq ht hl
  omega

theorem unaligned_block (hd : 3 ≤ d) (hk : 2 ≤ k) (hu : Bad (k*d))
    (h₆ : 6∣a (k*d)) (he : 2∣k*d) (hp : SimplePrev (k*d)) :
    4*(mult k d*a d) ≤ 5*(mult k (d-1)*a (d-1)+cost (k*(d-1)) (k-2))+4 := by
  have h₀ := Nat.mul_le_mul hk hd
  have h₁ : 2 ≤ k*(d-1) := hk.trans (Nat.le_mul_of_pos_right _ (by omega))
  have h₂ := cost_bound h₁ (k-2)
  rw [show k*(d-1)+(k-2)=k*d-2 by
    have := Nat.le_mul_of_pos_right k (show 0 < d by omega)
    rw [Nat.mul_sub,mul_one];omega] at h₂
  have h₃ := previous_limit (by omega) hu h₆ he hp
  rw [←mult_eq,←mult_eq]
  omega

theorem double_limit (hd : 3 ≤ d) (hu : Bad (2*d))
    (hv : mult 2 d=2) (hp : SimplePrev (2*d)) :
    8*a d ≤ 5*(mult 2 (d-1)*a (d-1))+4 := by
  have h₁ := unaligned_block hd (by decide) hu
    (by
      have h := even_three (dvd_mul_right 2 d)
      rw [mult_eq 2 d,hv] at h ⊢
      omega) (dvd_mul_right ..) hp
  rw [hv,show 2-2=0 by decide,cost] at h₁
  omega

theorem large_double (hd : 3 ≤ d) (hu : Bad (2*d))
    (hv : mult 2 d=2) (hp : SimplePrev (2*d)) :
    8*a d ≤ 15*a (d-1)+4 ∨
    (2*a (d-1) < a d ∧ (3∣a (d-1) ∨ 3*a (d-1) < a d)) := by
  have h₀ := double_limit hd hu hv hp
  have h₁ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 d,hv,mult_eq 2 (d-1)] at h₁
  by_cases h : mult 2 (d-1) ≤ 3
  · have := Nat.mul_le_mul_right (a (d-1)) h
    exact .inl (by omega)
  have h₂ := Nat.mul_le_mul_right (a (d-1)) (show 4 ≤ mult 2 (d-1) by omega)
  refine .inr ⟨by omega,?_⟩
  have h₃ := even_three (dvd_mul_right 2 (d-1))
  rw [mult_eq 2 (d-1)] at h₃
  rcases Nat.prime_three.dvd_mul.mp h₃ with hh|hh
  · have := Nat.mul_le_mul_right (a (d-1)) (show 6 ≤ mult 2 (d-1) by omega)
    exact .inr (by omega)
  exact .inl hh

end A211384Edge
#print axioms A211384Edge.previous_limit
#print axioms A211384Edge.unaligned_block
#print axioms A211384Edge.double_limit
#print axioms A211384Edge.large_double
