import A211384Track22FiniteTenthsOdd

/-!
# The sole exceptional support for seven tenths
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def TenthsOutcome (d : Nat) :=
  SmallFour d ∨ (∃ x, d=30*x ∧ 0<x ∧ ThreePrimesOnly 2 3 5 x)

theorem Prior.tenths_outcome (h : Prior n) (hi : 1<d)
    (hd : d≤2*u) (he : 7*d≤10*v) (hn : v<n) (hn' : u<n) (hb : ThirdPay n d b)
    (hu : a u*a v<b*modulus d) : TenthsOutcome d := by
  have ht := third_support hi (by omega) (by omega) hn' hb hu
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
        exact .inr ⟨x,by omega,hx',hc⟩
      exact False.elim (Nat.not_lt_of_ge (h.tenths_even hq.prime hr.prime hx' h₁ h₂ hc
        hd he hn hb (by omega)) hu)
    exact False.elim (Nat.not_lt_of_ge (h.tenths_odd hp.prime hq.prime hr.prime hx' h₁ h₂ hc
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

theorem tenths_outcome_uniform (b k : Nat) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 7*d≤10*v → v<n → u<n →
      a u*a v<b*d^k*modulus d → TenthsOutcome d := by
  obtain ⟨w,hw⟩ := third_pay_uniform b k
  exact ⟨w+2,fun n d u v h hi hd he hn hn' hu=>
    h.tenths_outcome (by omega) hd he hn hn' (hw n d h (by omega)) hu⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tenths_outcome
#print axioms A211384Rounding.tenths_outcome_uniform
