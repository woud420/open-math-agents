import A211384Track22TriChoice

/-!
# Choosing the fourth low index from among the three predecessors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def TriEarly (x t : Nat) := min (x/10000) (t/100000)

theorem Prior.tri_fourth (h : Prior n)
    (hx : 100000≤x) (ht : 2*x≤t) (hy : 2*t≤y) (hn : 4*y<n)
    (hw : 40*y≤(y-2*t)*x) (hc : Q 2 x≤b) (hf : Q 2 t≤b) (ha : Q 2 y≤b)
    (hb : Q 2 w≤b) (hp : x=3*w+1 ∨ t=3*w+1 ∨ (y=3*w+1 ∧ 2*t≤w))
    (hd : HighAt (TriEarly x t) d) (hi : HighAt (t/100000) i) :
    TriGain y b (Q 2 d) (Q 2 i) := by
  have h₁ := hd.large
  have h₂ := hd.bound
  unfold TriEarly at h₂
  have h₃ := hi.large
  have h₄ := hi.bound
  have he := hi.best d h₁ (by omega)
  have hs (hj : 21*t≤10*y) (hg : ∃ z, 1<z ∧ z≤y ∧ Q 2 d^4≤b^5*Q 3 z) :
      TriGain y b (Q 2 d) (Q 2 i) := by
    obtain ⟨z,hz,hl,hm⟩ := hg
    obtain ⟨u,hu,hv,hr⟩ := (h.tri_band h₃ (by omega : 1000*i≤t)
      (by omega) hj hn hf ha).2
    exact .two z u hz hl hu hv hm hr
  rcases hp with hp|hp|⟨hp,hp'⟩
  · have hg := h.tri_gain h₁ (by omega : 1000*d≤w) (by omega)
      (by omega : 21*w≤10*x) (by omega) hn hb hc ha
    by_cases hh : t≤10*x
    · have hi' := hd.best i h₃ (by unfold TriEarly;omega)
      rw [Nat.le_antisymm he hi']
      rw [Nat.le_antisymm he hi'] at hg
      exact tri_one (Nat.le_refl _) hg
    by_cases hv : 21*t≤10*y
    · exact hs hv hg
    exact h.tri_narrow h₁ (by omega) (by omega) (by omega) (by omega) hy hw hn
      hb hc hf ha h₃ (by omega) (by omega)
  · exact tri_one he (h.tri_gain h₃ (by omega : 1000*i≤w)
      (by omega) (by omega) hy hn hb hf ha)
  exact hs (by omega) (h.tri_gain h₁ (by omega : 1000*d≤x)
    (by omega) (by omega : 21*x≤10*w) (by omega) hn hc hb ha)

end A211384Rounding
#print axioms A211384Rounding.Prior.tri_fourth
