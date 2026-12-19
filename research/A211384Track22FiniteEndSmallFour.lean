import A211384Track22FiniteEndSmallLast
import A211384Track22FourOddDistinct

/-!
# Any obstruction has four distinct prime factors
-/
namespace A211384Rounding

variable {p q r s x y n d f m u v w : Nat}

theorem Prior.small_exact_three (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (hi : p<q) (hj : q<r) (hc : ThreePrimesOnly p q r x)
    (hd : p*(q*(r*x))≤2*u) (he : 5*(p*(q*(r*x)))≤6*v) (hn : v<n)
    (ht : 2869≤p*(q*(r*x))) :
    p*(q*(r*x))*modulus (p*(q*(r*x)))≤a u*a v := by
  by_cases ha : 11≤p
  · exact h.small_last hp hq hr hx hi hj hc hd he hn ht ha
  by_cases hb : p=5 ∨ p=7
  · exact h.small_middle hp hq hr hx hi hj hc hd he hn ht hb
  have hl : p=2 ∨ p=3 := by
    by_cases h₂ : p=2
    · exact .inl h₂
    have h₉ : p≠9 := by intro h9;subst p;have := hp.factors 3 ⟨3,rfl⟩;omega
    have := hp.large
    have := odd_prime_not_even hp (by omega)
    omega
  by_cases hf : q≤7
  · exact h.small_early hp hq hr hx hi hj hc hd he hn ht hl hf
  have h₉ : q≠9 := by intro h9;subst q;have := hq.factors 3 ⟨3,rfl⟩;omega
  have := odd_prime_not_even hq (by omega)
  exact h.small_wide hp hq hr hx hi hj hc hd he hn ht hl (by omega)

def SmallFour (d : Nat) :=
  ∃ p q r s, Factor d p ∧ Factor d q ∧ Factor d r ∧ Factor d s ∧ p<q ∧ q<r ∧ r<s

theorem Prior.small_four (h : Prior n) (hi : 30≤d) (hd : d≤2*u) (he : 5*d≤6*v)
    (hn : v<n) (hu : a u*a v<d*modulus d) :
    2869≤d ∧ SmallFour d := by
  have ht := small_large hi hd he hu
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂⟩ :=
    (h.small_three (by omega) hd he (by omega) hn hu).fo_factors
  have hs : ∃ s, Factor d s ∧ s≠p ∧ s≠q ∧ s≠r := by
    apply Classical.byContradiction
    intro hh
    obtain ⟨x,hx⟩ := hp.triple hq hr h₁ h₂
    rw [Nat.mul_assoc,Nat.mul_assoc] at hx
    have hx' : 0<x := by
      by_cases ho : x=0
      · rw [ho,Nat.mul_zero,Nat.mul_zero,Nat.mul_zero] at hx
        omega
      omega
    have hc : ThreePrimesOnly p q r x := by
      intro s hs' hf
      rw [←hx] at hf
      by_cases hsp : s=p
      · exact .inl hsp
      by_cases hsq : s=q
      · exact .inr (.inl hsq)
      exact .inr (.inr (Classical.byContradiction fun hsr => hh ⟨s,⟨hs',hf⟩,hsp,hsq,hsr⟩))
    rw [hx] at hd he ht hu
    exact Nat.not_lt_of_ge (h.small_exact_three hp.prime hq.prime hr.prime hx' h₁ h₂ hc
      hd he hn ht) hu
  obtain ⟨s,h₃,h₄,h₅,h₆⟩ := hs
  refine ⟨ht,?_⟩
  by_cases h₇ : s<p
  · exact ⟨s,p,q,r,h₃,hp,hq,hr,h₇,h₁,h₂⟩
  by_cases h₈ : s<q
  · exact ⟨p,s,q,r,hp,h₃,hq,hr,by omega,h₈,h₂⟩
  by_cases h₉ : s<r
  · exact ⟨p,q,s,r,hp,hq,h₃,hr,h₁,by omega,h₉⟩
  exact ⟨p,q,r,s,hp,hq,hr,h₃,h₁,h₂,by omega⟩

theorem Prior.small_thirty_four (h : Prior n) (hx : 3≤x) (hn : 30*x<n)
    (hc : ThreePrimesOnly 2 3 5 x) (hm : a (2*(30*x))=modulus (2*(30*x)))
    (hu : a (30*x-1)<2*Q 2 (30*x)) :
    ∃ d, 10*x<d ∧ d≤12*x ∧ a (6*x)*a (10*x)<d*modulus d ∧ 2869≤d ∧ SmallFour d := by
  obtain ⟨d,hd,hv,hh⟩ := small_thirty_modulus (by omega) hc hm hu
  exact ⟨d,hd,hv,hh,h.small_four (by omega) (by omega) (by omega) (by omega) hh⟩

theorem Prior.small_105_four (h : Prior n) (hx : 3≤x) (hn : 105*x<n)
    (hc : ThreePrimesOnly 3 5 7 x) (hh : 2*a (105*x-1)<a (105*x))
    (hm : a (2*(105*x))=modulus (2*(105*x)))
    (hu : a (105*x-1)<2*Q 2 (105*x)) :
    ∃ d, 14*x<d ∧ d≤15*x ∧ a (10*x)*a (14*x)<d*modulus d ∧ 2869≤d ∧ SmallFour d := by
  obtain ⟨d,hd,hv,hr⟩ := h.small_105_modulus (by omega) hn hc hh hm hu
  exact ⟨d,hd,hv,hr,h.small_four (by omega) (by omega) (by omega) (by omega) hr⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.small_exact_three
#print axioms A211384Rounding.Prior.small_four
#print axioms A211384Rounding.Prior.small_thirty_four
#print axioms A211384Rounding.Prior.small_105_four
