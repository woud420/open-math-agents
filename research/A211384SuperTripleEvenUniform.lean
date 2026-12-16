import A211384SuperTripleSampling

/-!
# Uniformity in the middle prime of an even triple
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Uniform

def BinaryDefect (N r B : ℕ) :=
  ∃ x y, 1<x ∧ 1<y ∧ ¬2∣x ∧ ¬2∣y ∧ r≤2*y ∧ 2*x*y<N ∧ ¬Balanced 2 x y B

theorem binary_defect (B G : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ r, q<r → q.Prime → r.Prime →
      a (4*(q*r)) ≤ G*M (2*q*r) →
      BinaryDefect (4*(q*r)) r B ∨
        (∃ t, ¬2∣t ∧ q≤3*t ∧ 8*t≤3*q ∧ Loss 3 3 B (t*r)) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp sample_prime
  filter_upwards [eventually_ge_atTop (n+20),two_odd (54*B^4*G^2)] with q hq₀ h r hqr hq hr ha
  obtain ⟨s,hs,hy,hl,hu⟩ := hn r (by omega)
  obtain ⟨x,y,hx,hy',h₁,h₂,h₃,h₄,h₅⟩ := h
  obtain ⟨t,ht,ht₀,ht₁,ht₂⟩ : ∃ t, ¬2∣t ∧ q≤3*t ∧ 8*t≤3*q ∧ 54*B^4*G^2<Q 2 t := by
    rcases h₅ with h|h
    · exact ⟨x,hx,h₁,h₂,h⟩
    exact ⟨y,hy',h₃,h₄,h⟩
  by_cases he : Loss 3 3 B (t*r)
  · exact Or.inr ⟨t,ht,ht₀,ht₁,he⟩
  left
  have hq' := hq.eq_two_or_odd
  have hr' := hr.eq_two_or_odd
  by_contra hb
  have hh (i : ℕ) (hi : 1 < i) (ho : ¬2∣ i) (h₀ : r≤2*i) (h₁ : i<2*r) :
      Balanced 2 q i B := by
    by_contra hj
    exact hb ⟨q,i,by omega,hi,by omega,ho,h₀,by
      rw [show 4*(q*r)=2*q*(2*r) by ring]
      exact Nat.mul_lt_mul_of_pos_left h₁ (by omega),hj⟩
  apply ht₂.not_ge
  refine short_bound hq hr (by omega) (by omega) hy hl hu.le ht₀ ht₁ ha he ?_
    (hh s (by omega) hs (by omega) (by omega))
    (hh (2*s+1) (by omega) (by omega) (by omega) hu)
  by_contra hh'
  exact hb ⟨t,r,by omega,by omega,ht,by omega,by omega,by
    rw [←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hr.pos,hh'⟩

theorem cases_even (hb : 0<B) (G : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ q, 2<q → q<r → q.Prime → r.Prime →
      a (2*(2*q*r)) ≤ G*M (2*q*r) →
      BinaryDefect (2*(2*q*r)) r B ∨ Seven.Earlier (2*(2*q*r)) r B := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (binary_defect B G)
  have h : ∀ᶠ r : ℕ in atTop, ∀ i : Fin n, 2 < i.val → i.val.Prime → r.Prime →
      a (2*(2*i.val*r)) ≤ G*M (2*i.val*r) → Seven.Earlier (2*(2*i.val*r)) r B :=
    eventually_all.mpr fun i => by
      by_cases hi : 2 < i.val ∧ i.val.Prime
      · filter_upwards [Seven.seven Nat.prime_two hi.2 hi.1 hb G] with r h _ _
        exact h
      exact Eventually.of_forall fun _ h₁ h₂ => False.elim (hi ⟨h₁,h₂⟩)
  filter_upwards [h] with r hh q hq₀ ho hq hr ha
  by_cases hp : n≤q
  · rw [show 2*(2*q*r)=4*(q*r) by ring] at ha ⊢
    rcases hn q hp r ho hq hr ha with h|⟨t,_,h₁,h₂,h₃⟩
    · exact .inl h
    exact .inr ⟨3,3,t*r,Nat.prime_three,Nat.prime_three,by decide,by decide,by decide,
      by have := Nat.le_mul_of_pos_left r (show 0<t by omega);omega,
      by rw [←mul_assoc,←mul_assoc 4];exact Nat.mul_lt_mul_of_pos_right (by omega) hr.pos,h₃⟩
  exact .inr (hh ⟨q,by omega⟩ hq₀ hq hr ha)

end Uniform

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.binary_defect
#print axioms SuperGrowth.Triple.Uniform.cases_even
