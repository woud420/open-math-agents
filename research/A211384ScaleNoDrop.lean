import A211384ScaleDilationDescent

/-!
# A sufficient condition for descent using only strictly smaller products

Fix x,y with y composite. One can certify the corner test by
considering u<x and v<y with large jumps only. It suffices to
give one dilation which does not drop, in either direction,
for each pair of composites whose increments exceed J(x)J(y).
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 900000

variable {x y i m d P n t z b H : ℕ}

def StableFactor (u v : ℕ) : Prop :=
  ∃ m d, u=m*d ∧ 2≤m ∧
    (mult m d≤mult m (d*v) ∨ (mult m d).Coprime (mult v d))

theorem DropAt.no_stable (h : DropAt x y P) : ¬StableFactor x y := by
  rintro ⟨m,d,hd,hm,h'⟩
  obtain ⟨h₀,h₁⟩ := h.decrease m d hd hm
  rcases h' with h'|h'
  · exact h₀.not_ge h'
  exact h₁.ne' h'.gcd_eq_one

theorem stable_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hstable : ∀ u v, 3≤u → u<x → ¬u.Prime → 3≤v → v<y → ¬v.Prime →
      incrementAt x*incrementAt y< incrementAt u → incrementAt x*incrementAt y< incrementAt v →
      StableFactor u v ∨ StableFactor v u) :
    Bad y ∧ Earlier n := by
  rcases corner_drop hu hx hy hc ht hz hxy ha hb h₁ h₂ hs with h|⟨_,u,v,hu,hv,_,ha,hb⟩
  · exact h
  rcases ha.composite with ⟨hu',hu''⟩
  rcases hb.composite with ⟨hv',hv''⟩
  exact ((hstable u v hu' hu hu'' hv' hv hv'' ha.large hb.large).elim
    ha.no_stable hb.no_stable).elim

theorem greedy_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : ∀ u v, 3≤u → u<x → ¬u.Prime → 3≤v → v<y → ¬v.Prime →
      incrementAt x*incrementAt y< incrementAt u → incrementAt x*incrementAt y< incrementAt v →
      (a u).gcd (a v)≤max (a (u-1)/M u+1) (a (v-1)/M v+1)) :
    Bad y ∧ Earlier n := by
  rcases corner_drop hu hx hy hc ht hz hxy ha hb h₁ h₂ hs with h|⟨_,u,v,hu,hv,_,ha,hb⟩
  · exact h
  rcases ha.composite with ⟨hu',hu''⟩
  rcases hb.composite with ⟨hv',hv''⟩
  have h₃ := hcheck u v hu' hu hu'' hv' hv hv'' ha.large hb.large
  have h₄ := ha.greedy.1
  have h₅ := hb.greedy.1
  rw [Nat.gcd_comm] at h₅
  omega

end A211384Global
#print axioms A211384Global.stable_descent
#print axioms A211384Global.greedy_descent
