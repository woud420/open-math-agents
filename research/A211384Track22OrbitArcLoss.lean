import A211384Track22OrbitArcAll

/-!
# The change at each complementary factor has an explicit lower bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_loss (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hl : 16≤d) (hk : ∀ i, p*x≤i → p*(p-1)≤4*i → 2*i<p*(p-1) → Q 4 x ≤ Q 2 i) :
    Q d ((p+1)*x)<Q d (p*x) ∧
    a (p*x)+a (p-1) ≤ Q d ((p+1)*x)*(a ((p+1)*x)-a (p*x)) := by
  obtain ⟨_,hh,hg⟩ := orbit_arc_factor hp hd hx he hs hw
  have ha : Q d ((p+1)*x)<Q d (p*x) := by
    apply Nat.lt_of_not_ge
    intro he'
    obtain ⟨i,hi,h₁,h₂,h₃⟩ := h.orbit_arc_all hp hd hx he hs hw (Nat.le_antisymm he' hh) hl
    exact Nat.not_lt_of_ge (hk i hi h₁ h₂) h₃
  rw [hg,quot d x,he]
  exact ⟨ha,Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.sub_pos_of_lt ha)) _⟩

theorem orbit_arc_nine (hx : 1<x) (hy : x≤9) : Q 4 x≤24 := by
  have h : x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem Prior.orbit_arc_nine (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hl : 145≤p) (hy : x≤9) :
    Q d ((p+1)*x)<Q d (p*x) ∧
      a (p*x)+a (p-1) ≤ Q d ((p+1)*x)*(a ((p+1)*x)-a (p*x)) := by
  have hv := Nat.mul_le_mul_left d hy
  rw [Nat.mul_comm d 9] at hv
  apply h.orbit_arc_loss hp hd hx he hs hw (by omega)
  intro i hi _ hh
  have := Nat.le_mul_of_pos_right p (by omega : 0<x)
  have := Nat.mul_le_mul_left p (Nat.sub_le p 1)
  have := h.pack_thirtySeven (by omega : 96≤i) (by omega)
  have := A211384Rounding.orbit_arc_nine hx hy
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_loss
#print axioms A211384Rounding.orbit_arc_nine
#print axioms A211384Rounding.Prior.orbit_arc_nine
