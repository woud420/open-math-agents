import A211384GreedyQuadratic

/-!
# Iteration of the reflection at a prime pair when the quotient difference is two
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


def family (L E : ℕ) : Prop :=
  ∃ (P s : ℤ) (n : ℕ), (s=1 ∨ s=2) ∧ 2*orbit P s n=L ∧ orbit P s (n+1)=E

theorem classify_two {K E X : ℕ} (hx : X+K=K*E+1) (hx₀ : 0<X)
    (hd : (K+2)*E∣X^2-1) (he : K+2<2*E) :
    family (K+2) E ∨
      ∃ P : ℤ, P%2=1 ∧
        (K+2:ℤ)^2+4*(E:ℤ)^2-P*((K:ℤ)+2)*E-6*((K:ℤ)+2)-12*E+8=0 := by
  obtain ⟨P,hP⟩ := scaled_equation hx hx₀ hd
  by_cases h : P%2=1
  · exact .inr ⟨P,h,hP⟩
  have h₀ : P=2*(P/2) := by omega
  have h₁ : 2∣((K:ℤ)+2)^2 := by
    refine ⟨(P/2)*(K+2:ℤ)*E+3*(K+2:ℤ)+6*E-4-2*(E:ℤ)^2,?_⟩
    linear_combination hP + ((K:ℤ)+2)*E*h₀
  have h₂ : 2∣(K:ℤ)+2 := (by norm_num : Prime (2:ℤ)).dvd_of_dvd_pow h₁
  obtain ⟨x,hx'⟩ := h₂
  have h₃ : conic (P/2) x E := by
    unfold conic
    rw [hx',h₀] at hP
    linarith
  obtain ⟨s,n,hs,h₄,h₅⟩ := conic_descent _ _ _ (by omega : 0≤x)
    (by omega : x<(E:ℤ)) h₃
  exact .inl ⟨P/2,s,n,hs,by rw [h₄];omega,h₅⟩

theorem scaled_pair {p q K : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 5≤q)
    (he : p+1=2*q) (hu : Bad (p^2)) (ha : a (p^2)=a p^2)
    (hk : a (p-1)=K*a (q-1)) (hl : a (p+1)=(K+2)*a q)
    (hle : K+2<2*a q) :
    family (K+2) (a q) ∨
      ∃ P : ℤ, P%2=1 ∧
        (K+2:ℤ)^2+4*(a q:ℤ)^2-P*((K:ℤ)+2)*a q-6*((K:ℤ)+2)-12*a q+8=0 := by
  have h₀ : a p+K=K*a q+1 := by
    rw [OMA.A211384.prime_increment p (by omega) hp,hk,
      OMA.A211384.prime_increment q (by omega) hq]
    ring
  apply classify_two h₀ (pos p hp.pos) _ hle
  rw [←hl,←ha,hu.2.2.2.2,Nat.add_sub_cancel]
  exact term_dvd (by rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
                     exact dvd_mul_right ..)

#print axioms classify_two
#print axioms scaled_pair
end A211384Greedy
