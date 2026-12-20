import A211384Track22FiniteGreedyOriginPanelCharge

/-!
# At most two selected deletions can use the same private prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat → Nat}

theorem origin_panel_coprime (hd : 0<l.lcm D) (hi : i∈l) (hj : j∈l)
    (hne : i≠j) : Nat.Coprime (originDelta D l i) (originDelta D l j) := by
  have hv := origin_tag_pair hd hi hj hne (fun _=>1)
  simpa [originTag,originDelta,residual] using hv

theorem origin_panel_single (hd : 0<l.lcm D) (ht : IsPrime t)
    (hi : i∈l) (hj : j∈l) (hu : t∣originDelta D l i) (hv : t∣originDelta D l j) :
    i=j := by
  by_contra h
  have hh := Nat.dvd_gcd hu hv
  rw [(origin_panel_coprime hd hi hj h).gcd_eq_one] at hh
  exact Nat.not_le_of_gt ht.large (Nat.le_of_dvd (by decide) hh)

theorem origin_panel_two (hp : 0<p) (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z)
    (ht : IsPrime t) (hi : i∈l) (hj : j∈l) (hu : u∈l)
    (h₁ : t∣originBundle p q z b l i) (h₂ : t∣originBundle p q z b l j)
    (h₃ : t∣originBundle p q z b l u) : i=j ∨ i=u ∨ j=u := by
  have hd : 0<l.lcm (originLowD p z b) := (origin_damped_all hp hz hl (Nat.lcmUpto b)).1
  have hy := origin_leaf_positive hq hz hl b
  rcases (prime_iff.mp ht).dvd_mul.mp h₁ with a|a <;>
    rcases (prime_iff.mp ht).dvd_mul.mp h₂ with c|c <;>
    rcases (prime_iff.mp ht).dvd_mul.mp h₃ with e|e
  all_goals first
    | exact .inl (origin_panel_single hd ht hi hj a c)
    | exact .inl (origin_panel_single hy ht hi hj a c)
    | exact .inr (.inl (origin_panel_single hd ht hi hu a e))
    | exact .inr (.inl (origin_panel_single hy ht hi hu a e))
    | exact .inr (.inr (origin_panel_single hd ht hj hu c e))
    | exact .inr (.inr (origin_panel_single hy ht hj hu c e))

end A211384Rounding
#print axioms A211384Rounding.origin_panel_two
#print axioms A211384Rounding.origin_panel_coprime
