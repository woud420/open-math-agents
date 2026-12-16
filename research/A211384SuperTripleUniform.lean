import A211384SuperTripleProportion

/-!
# A uniform alternative at all odd products of three primes
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform

/-- The two primes below r are universally quantified after the threshold. -/
def Defect (p q r B : ℕ) : Prop :=
  (∃ k x y z, (k=2 ∨ k=3) ∧ Window p q r k x y z ∧ y≤2*r ∧ ¬Balanced x y z B) ∨
    ¬Strong 2 p q r B ∨ ¬Strong 3 p q r B

theorem band (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hp₀ : 3≤p) (ho : p<q)
    (hr₀ : 300≤r) (he : p≠3 ∨ q≠7)
    (ha : a (2*(p*q*r)) ≤ G*M (p*q*r)) (hb : ¬Defect p q r B) :
    a (3*r) ≤ 12*B^4*G^2*a (36*r/25) := by
  obtain ⟨x,y,z,hw,hy⟩ := two_shift hp hq hp₀ ho hr₀
  obtain ⟨u,v,w,hw',hv⟩ := three_shift hp hq hp₀ ho hr₀ he
  have h₀ := paid hp hq hr ha
  have h₁ := hw.limit_row hp.pos hq.pos hr.pos
    (Classical.byContradiction fun hh => hb (.inl ⟨2,x,y,z,.inl rfl,hw,by omega,hh⟩))
    (Classical.byContradiction fun hh => hb (.inr (.inl hh))) h₀
  have h₂ := hw'.limit_row hp.pos hq.pos hr.pos
    (Classical.byContradiction fun hh => hb (.inl ⟨3,u,v,w,.inr rfl,hw',hv,hh⟩))
    (Classical.byContradiction fun hh => hb (.inr (.inr hh))) h₀
  rw [show a 2=3 by decide] at h₁
  rw [show a 3=4 by decide] at h₂
  have h₃ := h₁.trans (Nat.mul_le_mul_left _ (increasing.monotone (show y≤36*r/25 by omega)))
  exact h₂.trans ((Nat.mul_le_mul_left _ ((increasing.monotone hv).trans h₃)).trans_eq
    (by ring))

theorem defect (B G : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ p q : ℕ, p.Prime → q.Prime → r.Prime →
      3≤p → p<q → (p≠3 ∨ q≠7) → a (2*(p*q*r)) ≤ G*M (p*q*r) → Defect p q r B := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (above_two (12*B^4*G^2) 25 12 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 300] with r hl hu p q hp hq hr hp₀ ho he ha
  exact Classical.byContradiction fun hh =>
    (hm (36*r/25) (by omega) (3*r) (by omega)).not_ge (band hp hq hr hp₀ ho hu he ha hh)

theorem drop (hb : 0<B) :
    ∀ᶠ r : ℕ in atTop, ∀ p q : ℕ, p.Prime → q.Prime → r.Prime →
      3≤p → p<q → Q 2 (p*q*r)=2 → 2 < Q 2 (p*q*r-1) →
      Defect p q r B ∨ Seven.Small (2*(p*q*r)) r B := by
  filter_upwards [defect B 4, Seven.multiple Nat.prime_three (by decide : Nat.Prime 7)
    (by decide) (by decide) hb 4] with r h h' p q hp hq hr hp₀ ho hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
  have ha := two_m (by omega) hv hw
  by_cases he : p≠3 ∨ q≠7
  · exact .inl (h p q hp hq hr hp₀ ho he ha)
  push Not at he
  obtain ⟨rfl,rfl⟩ := he
  exact .inr (h' hr ha)

end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.band
#print axioms SuperGrowth.Triple.Uniform.defect
#print axioms SuperGrowth.Triple.Uniform.drop
