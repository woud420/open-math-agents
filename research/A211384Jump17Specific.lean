import A211384Jump17Local

/-!
# Precise locations for the remaining quotient losses
-/
namespace A211384Jump17
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y k C H : ℕ}

theorem PairLoss.earlier (h : PairLoss p r) (hp : p.Prime) (hr : r.Prime)
    (hr' : 3≤r) :
    p≠2 ∧ ∃ s t : ℕ, s.Prime ∧ s*(2*t)∣r-1 ∧ 0<t ∧ mult p (s*(2*t)) < mult p (2*t) := by
  unfold PairLoss at h
  have h₂ : p≠2 := by
    intro hh
    subst p
    have := mult_lower (show 0<r-1 by omega) 2
    rw [show mult 2 2=2 by decide] at h
    omega
  obtain ⟨u,hu⟩ : 2∣r-1 := by have := hr.eq_two_or_odd;omega
  rw [hu] at h
  have hu' : 0<u := by omega
  obtain ⟨s,t,hs,hd,hl⟩ := A211384Global.local_drop hu' (show mult p (2*u) < mult p 2 by omega)
  have ht := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd hu')
  refine ⟨h₂,s,t,hs,?_,ht,by rwa [mul_comm s]⟩
  rw [hu,mul_left_comm]
  exact Nat.mul_dvd_mul_left _ hd

theorem Cross.earlier (hc : Cross N) : A211384Tri.SmallDrop (2*N) := by
  rcases hc with ⟨d,_,hl,_,q,z,hq,hz,h₀,h₁,h₂,h₃⟩|⟨d,_,hl,_,q,z,hq,hz,h₀,h₁,h₂,h₃⟩
  · exact ⟨2,q,z,.inl rfl,hq,hz,by omega,by rw [mul_assoc,←h₁];omega,by rw [←h₁];omega⟩
  exact ⟨3,q,z,.inr rfl,hq,hz,by omega,by rw [mul_assoc,←h₁];omega,by rw [←h₁];omega⟩

theorem prescribed (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (ho : p<q) (ho' : q<r) (hv : mult 2 (p*q*r)=2) :
    Cross (p*q*r) ∨
    (∃ x s t : ℕ, (x=p ∨ x=q) ∧ x≠2 ∧ s.Prime ∧ s*(2*t)∣r-1 ∧
      0<t ∧ mult x (s*(2*t)) < mult x (2*t)) ∨
    Burst p r ∨ Burst q r ∨ Smaller p q r p q (r-1) 510 := by
  have hs : 3≤r := by have := hp.two_le;omega
  rcases restricted hp hq hr ho ho' hv with h|h|h|h
  · exact .inl h
  · obtain ⟨he,s,t,h₁,h₂,h₃,h₄⟩ := h.earlier hp hr hs
    exact .inr (.inl ⟨p,s,t,.inl rfl,he,h₁,h₂,h₃,h₄⟩)
  · obtain ⟨he,s,t,h₁,h₂,h₃,h₄⟩ := h.earlier hq hr hs
    exact .inr (.inl ⟨q,s,t,.inr rfl,he,h₁,h₂,h₃,h₄⟩)
  exact .inr (.inr h)

end A211384Jump17
#print axioms A211384Jump17.PairLoss.earlier
#print axioms A211384Jump17.Cross.earlier
#print axioms A211384Jump17.prescribed
