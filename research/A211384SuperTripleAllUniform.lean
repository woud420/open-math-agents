import A211384SuperTripleEvenUniform
import A211384SuperTripleUniform

/-!
# A uniform obstruction independent of the small primes
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform

def Dip (N r B : ℕ) : Prop :=
  ∃ x y z, 1<x ∧ 1<y ∧ 1<z ∧ ¬2∣x ∧ ¬2∣y ∧
    r≤2*y ∧ x*y*z<N ∧ ¬Balanced x y z B

theorem odd_dip (hc : 0<C) (hp : p.Prime) (hr : r.Prime) (hp₀ : 3≤p) (ho : p<q) (ho' : q<r)
    (h : Defect p q r (C*B)) :
    Dip (2*(p*q*r)) r B ∨ (C < cost p q r ∧
      (¬Strong 2 p q r (C*B) ∨ ¬Strong 3 p q r (C*B))) := by
  rcases h with ⟨k,x,y,z,hk,hw,_,hb⟩|h
  · have hy' : r≤y := Nat.le_of_mul_le_mul_left (hw.xy.trans
      (Nat.mul_le_mul_right y hw.ux)) (Nat.mul_pos (by omega) hp.pos)
    exact .inl ⟨x,y,z,hw.hx,hw.hy,hw.hz,hw.ox,hw.oy,by omega,hw.limit,fun he => hb (he.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hc)))⟩
  by_cases hh : C < cost p q r
  · exact .inr ⟨hh,h⟩
  left
  have hp' := hp.eq_two_or_odd
  have hr' := hr.eq_two_or_odd
  have aux (k : ℕ) (hk : k=2 ∨ k=3) (he : ¬Strong k p q r (C*B)) : Dip (2*(p*q*r)) r B := by
    refine ⟨p,r,k,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [show p*r*k=k*(p*r) by ring,show 2*(p*q*r)=2*q*(p*r) by ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hp.pos hr.pos)
    intro hb
    apply he
    have hg' := Nat.mul_le_mul_left (cost p q r) hb
    unfold Strong
    rw [show pairs k p r=pairs p r k by unfold pairs;rw [mul_comm k p,mul_comm k r];ring,
        show singles k p r=singles p r k by unfold singles;ring,
        show k*p*r=p*r*k by ring]
    rw [←mul_assoc] at hg'
    exact hg'.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B (le_of_not_gt hh))).trans_eq (by ring))
  exact h.elim (aux 2 (.inl rfl)) (aux 3 (.inr rfl))

theorem bound (hc : 0<C) (hb : 0<B) (G : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ p q : ℕ, p.Prime → q.Prime → r.Prime →
      p<q → q<r → a (2*(p*q*r)) ≤ G*M (p*q*r) →
      Seven.Earlier (2*(p*q*r)) r B ∨ Dip (2*(p*q*r)) r B ∨
        (3≤p ∧ C<cost p q r ∧ (¬Strong 2 p q r (C*B) ∨ ¬Strong 3 p q r (C*B))) := by
  filter_upwards [cases_even hb G,defect (C*B) G, Seven.seven Nat.prime_three
    (by decide : Nat.Prime 7) (by decide) hb G] with r he hu h₀ p q hp hq hr hpq hqr h
  rcases hp.eq_two_or_odd with hh|hh
  · subst p
    rcases he q hpq hqr hq hr h with ⟨x,y,hx,hy,ox,oy,hl,hu',hf⟩|hs
    · right;left
      refine ⟨x,y,2,hx,hy,by decide,ox,oy,hl,by rwa [show x*y*2=2*x*y by ring],?_⟩
      unfold Balanced singles pairs at hf ⊢
      rw [show x*y*2=2*x*y by ring,mul_comm x 2,mul_comm y 2]
      convert hf using 2 <;> ring
    exact .inl hs
  by_cases h₁ : p≠3 ∨ q≠7
  · have hp' := hp.two_le
    rcases odd_dip hc hp hr (by omega) hpq hqr (hu p q hp hq hr (by omega) hpq h₁ h) with hd|⟨h₂,hh'⟩
    · exact .inr (.inl hd)
    exact .inr (.inr ⟨by omega,h₂,hh'⟩)
  push Not at h₁
  obtain ⟨rfl,rfl⟩ := h₁
  exact .inl (h₀ hr h)

theorem all_drop (hc : 0<C) (hb : 0<B) :
    ∀ᶠ r : ℕ in atTop, ∀ p q : ℕ, p.Prime → q.Prime → r.Prime →
      p<q → q<r → Q 2 (p*q*r)=2 → 2 < Q 2 (p*q*r-1) →
      Seven.Earlier (2*(p*q*r)) r B ∨ Dip (2*(p*q*r)) r B ∨
        (3≤p ∧ C<cost p q r ∧ cost p q r≤overlap p q r ∧
          (¬Strong 2 p q r (C*B) ∨ ¬Strong 3 p q r (C*B))) := by
  filter_upwards [bound hc hb 4] with r h p q hp hq hr ho ho' hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  rcases h p q hp hq hr ho ho' (two_m (by omega) hv hw) with h|h|⟨h₁,h₂,h₃⟩
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr ⟨h₁,h₂,cost_le hp hq hr,h₃⟩)

end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.bound
#print axioms SuperGrowth.Triple.Uniform.all_drop
