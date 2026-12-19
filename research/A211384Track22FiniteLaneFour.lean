import A211384Track22FiniteLaneExact

/-!
# Earlier moduli with four distinct primes in the overlapping interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.lane_four (h : Prior n) (hi : 30≤d) (hd : d≤2*u) (he : 5*d≤6*v)
    (hn : v<n) (hb : 12*b≤Q 2 (v/2)) (ht : (648*(b+1))^3≤d)
    (hu : a u*a v<b*d*modulus d) : SmallFour d := by
  obtain ⟨p,q,r,hp,hq,hr,h₁,h₂⟩ :=
    (lane_three (by omega) hd he (by omega) hb hu).fo_factors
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
    exact Nat.not_lt_of_ge (h.lane_exact_three hp.prime hq.prime hr.prime hx' h₁ h₂ hc
      hd he hn ht) hu
  obtain ⟨s,h₃,h₄,h₅,h₆⟩ := hs
  by_cases h₇ : s<p
  · exact ⟨s,p,q,r,h₃,hp,hq,hr,h₇,h₁,h₂⟩
  by_cases h₈ : s<q
  · exact ⟨p,s,q,r,hp,h₃,hq,hr,by omega,h₈,h₂⟩
  by_cases h₉ : s<r
  · exact ⟨p,q,s,r,hp,hq,h₃,hr,h₁,by omega,h₉⟩
  exact ⟨p,q,r,s,hp,hq,hr,h₃,h₁,h₂,by omega⟩

theorem lane_modulus (hi : 2≤ i) (hj : i≤j) (hb : 6*b≤k) (hh : 3*(j-i)≤ i)
    (hr : k*a i<2*b*a j) :
    ∃ d, i<d ∧ d≤j ∧ k*a i<b*d*modulus d := by
  apply Classical.byContradiction
  intro he
  have hu := small_linear hi hj (b:=b*i) (c:=k*a i) fun d hd hl =>
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hd)))
      (Nat.le_of_not_lt fun hv => he ⟨d,hd,hl,hv⟩)
  have hv := Nat.mul_le_mul_right (k*a i) hh
  rw [Nat.mul_assoc] at hv
  have hw := Nat.mul_le_mul_left i (Nat.mul_le_mul_right (a i) hb)
  rw [←Nat.mul_assoc i (6*b),Nat.mul_left_comm i 6,Nat.mul_comm i b,Nat.mul_assoc 6 (b*i)] at hw
  have ha := Nat.mul_lt_mul_of_pos_left hr (by omega : 0 < i)
  rw [←Nat.mul_assoc i (2*b),Nat.mul_left_comm i 2,Nat.mul_comm i b,Nat.mul_assoc 2 (b*i)] at ha
  omega

theorem Prior.lane_fifteen_four (h : Prior n) (ht : 5<t) (hx : 0<x)
    (hc : OddSupport 3 5 t x) (hn : 15*(t*x)<n)
    (hm : a (2*(15*(t*x)))=modulus (2*(15*(t*x))))
    (hu : a (15*(t*x)-1)<2*Q 2 (15*(t*x)))
    (hw : (648*(Q 2 (15*x)+1))^3≤5*(t*x))
    (hb : 12*Q 2 (15*x)≤Q 2 (5*(t*x)/2)) :
    ∃ d, 5*(t*x)<d ∧ d≤6*(t*x) ∧ SmallFour d ∧
      a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d := by
  have h₁ := Nat.pow_le_pow_left (by omega : 648≤648*(Q 2 (15*x)+1)) 3
  rw [show (648:Nat)^3=272097792 by decide] at h₁
  have h₆ := Nat.le_self_pow (by decide : (3:Nat)≠0) (648*(Q 2 (15*x)+1))
  have h₇ := above (by omega : 1<3*(t*x))
  obtain ⟨d,hd,hj,he⟩ := lane_modulus (by omega) (by omega) (by omega) (by omega)
    (lane_fifteen ht hx hc hm hu)
  exact ⟨d,hd,hj,h.lane_four (by omega) (by omega) (by omega) (by omega) hb (by omega) he,he⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.lane_four
#print axioms A211384Rounding.lane_modulus
#print axioms A211384Rounding.Prior.lane_fifteen_four
