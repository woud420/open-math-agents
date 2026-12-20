import A211384Track22FiniteTieFour

/-!
# A smaller quotient violation or a constrained earlier modulus for four-prime bases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_four_alternative (h : Prior n) (ht : SmallFour z) (hf : ¬SpanOdd z)
    (hz : 0<z) (hn : z<n) (hm : a (2*z)=modulus (2*z)) (hu : a (z-1)<2*Q 2 z) :
    (∃ r s t x, z=r*(s*(t*x)) ∧ 2∣x ∧ OddSupport r s t x ∧ TieLane r s t ∧ s≠5 ∧
      11≤t ∧ t≤19 ∧ 11*s≤10*t ∧ a (r*(t*x))<2*Q 2 (r*(s*x))) ∨
    (∃ t x, IsPrime t ∧ 5<t ∧ 0<x ∧ 2∣x ∧ OddSupport 3 5 t x ∧ z=15*(t*x) ∧
      a (3*(t*x))*a (5*(t*x))<2*Q 2 (15*x)*a (6*(t*x)) ∧
      (600≤t → ∃ d, 5*(t*x)<d ∧ d≤6*(t*x) ∧ ThreeDistinct d ∧
        a (3*(t*x))*a (5*(t*x))<Q 2 (15*x)*d*modulus d) ∧
      (200000000≤t → LaneWitness t x)) := by
  obtain ⟨r,s,t,x,hr,hs,ht',hl,hi,hj,hx,hx',hc,rfl⟩ := tie_four_support hz ht hf
  have he := h.tie_lane hr hs ht' hl hi hj hx hc hn hm hu
  by_cases hv : s=5
  · have h₁ : r=3 := by unfold TieLane at he;omega
    subst r s
    rw [show 3*(5*(t*x))=15*(t*x) by omega] at hn hm hu
    exact .inr ⟨t,x,ht',hj,hx,hx',hc,by omega,lane_fifteen hj hx hc hm hu,
      fun hv=>h.tie_fifteen_interval hv hx hc hn hm hu,
      fun hv=>h.tie_fifteen_uniform hv hx hc hn hm hu⟩
  have hh := h.tie_lane_low hr hs ht' hl hi hj hx hc hn hm hu hv
  refine .inl ⟨r,s,t,x,rfl,hx',hc,he,hv,?_,?_,?_,hh⟩ <;> unfold TieLane at he <;> omega

theorem Prior.tie_four_drop (h : Prior n) (ht : SmallFour z) (hf : ¬SpanOdd z)
    (hz : 0<z) (hn : z<n) (hm : a (2*z)=modulus (2*z)) (hu : a (z-1)<2*Q 2 z)
    (he : ¬15∣z) : ∃ i, 2∣i ∧ 11*i≤z ∧ z≤19*i ∧ a (11*i/10)<2*Q 2 i := by
  rcases h.tie_four_alternative ht hf hz hn hm hu with
    ⟨r,s,t,x,rfl,hx,_,_,_,hl,hk,hh,hw⟩|⟨t,x,_,_,_,_,_,rfl,_⟩
  · have ha := Nat.mul_le_mul_right (r*(s*x)) hl
    have hb := Nat.mul_le_mul_right (r*(s*x)) hk
    have hv := Nat.mul_le_mul_right (r*x) hh
    rw [Nat.mul_left_comm t r,Nat.mul_left_comm t s] at ha hb
    rw [Nat.mul_assoc,Nat.mul_assoc 10,Nat.mul_left_comm s r,Nat.mul_left_comm t r] at hv
    exact ⟨r*(s*x),Nat.dvd_trans hx (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)),
      ha,hb,Nat.lt_of_le_of_lt (term_mono (by omega)) hw⟩
  exact False.elim (he (Nat.dvd_mul_right ..))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_four_alternative
#print axioms A211384Rounding.Prior.tie_four_drop
