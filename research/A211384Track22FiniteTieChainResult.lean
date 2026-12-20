import A211384Track22FiniteTieChain

/-!
# A strictly interior obstruction and a large neighboring multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_triple_trace (h : Prior n) (ht : ThreeDistinct z) (hf : ¬SmallFour z)
    (hz : 96≤z) (hn : z<n) (ha : 2*a (z-1)<a z) (hm : a (2*z)=modulus (2*z))
    (hu : a (z-1)<2*Q 2 z) :
    (∃ x, 240≤x ∧ z=30*x ∧ a (6*x/5)<2*multiplier (12*x) ∧
      a (10*x)<2*Q 2 (6*x) ∧ a (6*x)<2*Q 2 (10*x) ∧
      ∃ d, 10*x<d ∧ d<12*x ∧ 2869≤d ∧ SmallFour d ∧ a (6*x)*a (10*x)<d*modulus d) ∨
    (∃ x, 192≤x ∧ z=105*x ∧ a (14*x)<Q 2 (10*x) ∧
      ∃ d, 14*x<d ∧ d≤15*x ∧ 2869≤d ∧ SmallFour d ∧ a (10*x)*a (14*x)<d*modulus d) := by
  rcases h.tie_triple ht hf (by omega) hn ha hm hu with
    ⟨x,hx,rfl,hc,hh⟩|⟨x,hx,rfl,hc,hh⟩
  · obtain ⟨h₁,h₂,_⟩ := tie_thirty_multipliers (by omega) hc hm hu
    obtain ⟨d,hi,hj,he⟩ := tie_interior_modulus (by omega) hc hm hu
    obtain ⟨hv,hw⟩ := h.small_four (by omega) (by omega) (by omega) (by omega) he
    exact .inl ⟨x,by omega,rfl,h₁,hh,h₂,d,hi,hj,hv,hw,he⟩
  have h₀ : 3≤x := by
    apply Nat.le_of_not_lt
    intro hn'
    have := end_binary_data (by omega : 15≤10*x) (by omega)
    have := term_mono (by omega : 10*x≤14*x)
    omega
  obtain ⟨d,hi,hj,he,hv,hw⟩ := h.small_105_four h₀ hn hc ha hm hu
  exact .inr ⟨x,by omega,rfl,hh,d,hi,hj,hv,hw,he⟩

theorem Prior.tie_triple_bound (h : Prior n) (ht : ThreeDistinct z) (hf : ¬SmallFour z)
    (hz : 96≤z) (hn : z<n) (ha : 2*a (z-1)<a z) (hm : a (2*z)=modulus (2*z))
    (hu : z<7200 ∨ (¬2∣z ∧ z<20160)) : 2*Q 2 z≤a (z-1) := by
  apply Nat.le_of_not_lt
  intro hh
  rcases h.tie_triple_trace ht hf hz hn ha hm hh with
    ⟨x,hx,rfl,_⟩|⟨x,hx,rfl,_⟩ <;> omega

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_triple_trace
#print axioms A211384Rounding.Prior.tie_triple_bound
