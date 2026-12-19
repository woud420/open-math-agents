import A211384Track22FiniteRatioThree

/-!
# A polynomial obstruction requires four distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.ratio_four (h : Prior n) (hi : 1<d) (hd : d≤2*u) (he : 5*d≤6*v)
    (hn : v<n) (hb : RatioPay n d b) (hu : a u*a v<b*modulus d) : SmallFour d := by
  have ht : ThreeDistinct d := by
    apply Classical.byContradiction
    intro hc
    rcases one_or_two hi with ⟨p,y,hp,hy,rfl,hy'⟩|⟨p,q,y,hp,hq,hl,hy,rfl⟩
    · have hh := Nat.mul_le_mul_right y hp.large
      rw [←pitch hp.large hy,modulus_repeated hp hy hy',Nat.one_mul] at hu
      have ha := hb.1 v (Nat.le_trans (by omega : p*y≤2*v)
        (Nat.le_self_pow (by decide : (3:Nat)≠0) _)) hn
      rw [Nat.mul_comm b] at hu
      exact Nat.not_lt_of_ge (Nat.mul_le_mul (term_mono (by omega)) ha) hu
    exact Nat.not_lt_of_ge (ratio_pay_two hp hq hl hy hc hd (by omega) hn hb) hu
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂⟩ := ht.fo_factors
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
    rw [hx] at hd he hb hu
    exact Nat.not_lt_of_ge (h.ratio_exact_three hp.prime hq.prime hr.prime hx' h₁ h₂ hc
      hd he hn hb) hu
  obtain ⟨s,h₃,h₄,h₅,h₆⟩ := hs
  by_cases h₇ : s<p
  · exact ⟨s,p,q,r,h₃,hp,hq,hr,h₇,h₁,h₂⟩
  by_cases h₈ : s<q
  · exact ⟨p,s,q,r,hp,h₃,hq,hr,by omega,h₈,h₂⟩
  by_cases h₉ : s<r
  · exact ⟨p,q,s,r,hp,hq,h₃,hr,h₁,by omega,h₉⟩
  exact ⟨p,q,r,s,hp,hq,hr,h₃,h₁,h₂,by omega⟩

theorem ratio_four_uniform (b k : Nat) :
    ∃ w, ∀ n d u v, Prior n → w≤d → d≤2*u → 5*d≤6*v → v<n →
      a u*a v<b*d^k*modulus d → SmallFour d := by
  obtain ⟨w,hw⟩ := ratio_pay_uniform b k
  exact ⟨w+2,fun n d u v h hi hd he hn hu=>
    h.ratio_four (by omega) hd he hn (hw _ _ h (by omega)) hu⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.ratio_four
#print axioms A211384Rounding.ratio_four_uniform
