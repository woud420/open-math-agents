import A211384Track22InterpFarLast

/-!
# The pointwise endpoint bound at every odd two-prime base
-/
namespace A211384Rounding

variable {r s x q : Nat}

theorem Prior.interp_last (h : Prior (2*(3*(s*(q*x))))) (hx : 3≤x) (hq : IsPrime q)
    (hg : 3≤q) (hc : s=7 ∨ (s=13 ∧ q=7)) (ha : Q 3 (s*x)=Q 3 x)
    (hb : Q 3 (s*(q*x))=Q 3 (q*x)) :
    a (3*(s*x)) ≤ Q 2 (3*(s*(q*x)))*a (3*(s*x)-1) := by
  have ho := odd_prime_not_even hq hg
  have hv := Nat.mul_lt_mul_of_pos_left (lt_index (by omega : 1<q) (by omega : 0<x)) (by omega : 0<s)
  have hn : 3*(s*x)<2*(3*(s*(q*x))) := by omega
  rcases hc with rfl|⟨rfl,rfl⟩
  · by_cases h₁ : q=3
    · subst q
      exact h.interp_last_three (by omega) ha hb
    by_cases h₂ : q=5
    · subst q
      exact h.interp_last_five (by omega) ha hb
    have h₃ : q≠9 := fun hh=>by subst q;have := hq.factors 3 ⟨3,rfl⟩;omega
    let j := 2*((q-2)/4)+1
    have hj : 0<j ∧ ¬2∣j ∧ 7*q≤5*(j*4) ∧ 2*(j*4)≤4*q := by
      unfold j
      omega
    exact h.interp_far_pay (by omega) (by decide) (by decide) hg hx hb
      (by decide : 0<4) (by decide) hj.1 (by decide : 0<2) (.inr hj.2.1)
      (by decide : 0<4) hj.2.2.1 hj.2.2.2 (h.interp_far_seven (by omega) hn ha)
  exact h.interp_far_pay (by omega) (by decide) (by decide) hg hx hb
    (by decide : 0<8) (by decide) (by decide : 0<3) (by decide : 0<2) (.inr (by decide))
    (by decide : 0<7) (by decide) (by decide) (h.interp_far_thirteen (by omega) hn ha)

theorem Peak.interp_odd_strong (h : Peak 2 q (r*(s*x))) (hr : IsPrime r)
    (hs : IsPrime s) (hg : 3≤r) (hl : r<s) (hx : r≤x)
    (ht : ¬ThreeDistinct (r*(s*x))) (ha : a (r*(s*x))=modulus (r*(s*x)))
    (hc : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) :
    a (r*(s*x))≤Q 2 (q*(r*(s*x)))*a (r*(s*x)-1) := by
  have hq := h.pair.right.large
  have ho := h.pair.odd
  have hr' := odd_prime_not_even hr hg
  have hs' := odd_prime_not_even hs (by omega)
  by_cases he : 5≤r ∧ s<2*r
  · exact h.interp_near hr hs he.1 hl he.2 hx ht ha hc
  have hn := lt_index hq (Nat.mul_pos (by omega : 0<r) (Nat.mul_pos
    (by omega : 0<s) (by omega : 0<x)))
  have hn' := lt_index (by decide : 1<2) (Nat.zero_lt_of_lt hn)
  rw [←Nat.mul_assoc 2 q] at hn'
  have hf : Face r s x := by
    have hh := pair_mod hr.large hs.large (by omega : 0<x)
    rw [Nat.mul_assoc] at hh
    rw [Face,ha]
    exact Nat.dvd_antisymm (offset_cover_pair hr hs (all_or_extra hr hs (by omega) ht)) hh
  have h₁ := (hf.tie h.before hr hs (by omega) (by omega) (by omega)).2.2.1
  have h₂ := (hf.lift_eq h.before h.pair.right hr hs (by omega) ht (by omega) hn' hc).2.2.1
  have hp := h.before
  rw [Nat.mul_assoc 2 q,Nat.mul_left_comm q r,Nat.mul_left_comm q s] at hp
  rw [Nat.mul_left_comm q r,Nat.mul_left_comm q s]
  by_cases hh : r=3 ∧ (s=7 ∨ (s=13 ∧ q=7))
  · obtain ⟨rfl,hh⟩ := hh
    exact hp.interp_last hx h.pair.right (by omega) hh h₁ h₂
  obtain ⟨i,j,k,hi,hu,hj,hk,ho',hb,hv,hd⟩ := h.before.interp_far_choose
    (by omega) hr hs h.pair.right hg (by omega) (by omega) (by omega) h₁ hh
  exact hp.interp_far_pay (by omega) hr' (by omega) (by omega) hx h₂ hi hu hj hk ho'
    (by decide : 0<1) (by rwa [Nat.mul_one]) (by rwa [Nat.mul_one]) (by rwa [Nat.one_mul])

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_last
#print axioms A211384Rounding.Peak.interp_odd_strong
