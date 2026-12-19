import A211384Track22FiniteThirdOdd

/-!
# Two exceptional supports with a first endpoint of one third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ThirdOutcome (d : Nat) :=
  SmallFour d ∨ (∃ x, d=30*x ∧ 0<x ∧ ThreePrimesOnly 2 3 5 x) ∨
    ∃ x, d=70*x ∧ 0<x ∧ ThreePrimesOnly 2 5 7 x

theorem Prior.third_outcome (h : Prior n) (hi : 1<d)
    (hd : d≤3*u) (he : 5*d≤6*v) (hn : v<n) (hn' : u<n) (hb : ThirdPay n d b)
    (hu : a u*a v<b*modulus d) : ThirdOutcome d := by
  have ht := third_support hi hd (by omega) hn' hb hu
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂⟩ := ht.fo_factors
  by_cases hh : ∃ s, Factor d s ∧ s≠p ∧ s≠q ∧ s≠r
  case neg =>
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
    rw [hx] at hd he hb hu
    have hp' := hp.prime.large
    by_cases hl : p=2
    · subst p
      by_cases h₃ : q=3 ∧ r=5
      · obtain ⟨rfl,rfl⟩ := h₃
        exact .inr (Or.inl ⟨x,by omega,hx',hc⟩)
      by_cases h₄ : q=5 ∧ r=7
      · obtain ⟨rfl,rfl⟩ := h₄
        exact .inr (Or.inr ⟨x,by omega,hx',hc⟩)
      exact False.elim (Nat.not_lt_of_ge (h.third_even hq.prime hr.prime hx' h₁ h₂ hc
        hd (by omega) hn' hb (by omega)) hu)
    exact False.elim (Nat.not_lt_of_ge (h.third_all_odd hp.prime hq.prime hr.prime hx' h₁ h₂ hc
      hd he hn hb (by omega)) hu)
  left
  obtain ⟨s,h₃,h₄,h₅,h₆⟩ := hh
  by_cases h₇ : s<p
  · exact ⟨s,p,q,r,h₃,hp,hq,hr,h₇,h₁,h₂⟩
  by_cases h₈ : s<q
  · exact ⟨p,s,q,r,hp,h₃,hq,hr,by omega,h₈,h₂⟩
  by_cases h₉ : s<r
  · exact ⟨p,q,s,r,hp,hq,h₃,hr,h₁,by omega,h₉⟩
  exact ⟨p,q,r,s,hp,hq,hr,h₃,h₁,h₂,by omega⟩

theorem third_outcome_uniform (b k : Nat) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤3*u → 5*d≤6*v → v<n → u<n →
      a u*a v<b*d^k*modulus d → ThirdOutcome d := by
  obtain ⟨w,hw⟩ := third_pay_uniform b k
  exact ⟨w+2,fun n d u v h hi hd he hn hn' hu=>
    h.third_outcome (by omega) hd he hn hn' (hw n d h (by omega)) hu⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.third_outcome
#print axioms A211384Rounding.third_outcome_uniform
