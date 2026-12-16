import A211384SuperTriplePairWindow

/-!
# Choosing the two prime scales uniformly in the smaller prime
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace PairWindow

def Pick (p x H : ℕ) := 3*p≤2*x ∧ 5*x≤9*p ∧ (x.Prime ∨ x≤H)

theorem pick : ∃ H, 0<H ∧ ∀ p : ℕ, p.Prime → ∃ x, Pick p x H := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hundredth_prime (by decide : 0<155))
  refine ⟨2*T+1,by omega,fun p hp => ?_⟩
  by_cases h : T≤p
  · obtain ⟨x,hx,h₁,h₂⟩ := hT p h
    exact ⟨x,by omega,by omega,.inl hx⟩
  have := hp.two_le
  exact ⟨(3*p+1)/2,by omega,by omega,.inr (by omega)⟩

variable {H u v : ℕ}

theorem picked (hb : 0<B) (hH : 0<H) (hp : p.Prime) (hr : 1<r)
    (hl : l.Prime) (hl₀ : 2<l) (hy : y.Prime) (hy₀ : 2<y)
    (hx : Pick p x H) (h₀ : q≤y*l) (h₁ : 9*(y*l)<10*q)
    (h : a (2*(p*q*r))*a r ≤ C*(a (p*r)*a (q*r))) (he : ¬Failure (2*(p*q*r)) B) :
    a (x*l*r) ≤ B^H*C*B*a (p*l*r) := by
  have hv := Seven.mesh_bound hp.pos hx.2.1 (by rwa [mul_comm l y] : 9*(l*y)<10*q)
  have hu : p*l < 2*p*q := by
    have := Nat.le_mul_of_pos_left l hy.pos
    rw [mul_comm 2 p,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  have ht : x*y*l*r < 2*(p*q*r) := by
    rw [←mul_assoc 2,←mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right hv (by omega)
  refine comparison hp hy.pos hr hl hl₀ (by
    rw [←mul_assoc 2,←mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right hu (by omega)) ht h₀ h he ?_
  have hn : y*x*(l*r)<2*(p*q*r) := by rwa [mul_comm y x,←mul_assoc]
  have hd : 1<l*r := hr.trans_le (Nat.le_mul_of_pos_left _ hl.pos)
  rcases hx.2.2 with h'|h'
  · have hh : Q y (l*r) ≤ B*Q y (x*(l*r)) := le_of_not_gt
      fun hh => he ⟨y,x,l*r,hy,h',.inl (by omega),hd,hn,hh⟩
    exact hh.trans (Nat.mul_le_mul_right _ (by
      simpa using Nat.pow_le_pow_right hb (show 1≤H from hH)))
  have hx' := hx.1
  have := hp.pos
  exact (chain hb hy hy₀ hd (by omega : 0<x) hn he).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb h'))

def Scales (q u v : ℕ) : Prop := u.Prime ∧ v.Prime ∧ 2<u ∧ 2<v ∧
  q≤7*u ∧ 9*(7*u)<10*q ∧ q≤5*v ∧ 9*(5*v)<10*q ∧
  2*v ≤ 3*u ∧ 7*u ≤ 5*v ∧ q≤10*u

theorem scales : ∀ᶠ q : ℕ in atTop, ∃ u v, Scales q u v := by
  filter_upwards [Uniform.block (by decide : 0<290) (by decide : 0<1),
    Uniform.block (by decide : 0<420) (by decide : 0<1)] with q h₁ h₂
  obtain ⟨f,hf⟩ := h₁
  obtain ⟨g,hg⟩ := h₂
  obtain ⟨hp,hu,h₁,h₂⟩ := hf 0
  obtain ⟨hq,hv,h₃,h₄⟩ := hg 0
  refine ⟨f 0,g 0,hp,hq,by omega,by omega,?_⟩
  omega

end PairWindow

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.PairWindow.pick
#print axioms SuperGrowth.Triple.PairWindow.picked
#print axioms SuperGrowth.Triple.PairWindow.scales
