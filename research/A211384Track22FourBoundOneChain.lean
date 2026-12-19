import A211384Track22FourBoundOneReciprocal

/-!
# The targets of distinct narrow comparisons must form a chain
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleLink.lt (h : SingleLink p A s q r) (f : SingleSpecial n b p A w s) : q<r := by
  have := h.lower
  have := Nat.le_mul_of_pos_left q (by have := f.hi;omega : 0<p)
  omega

theorem SingleLink.mixed (h : SingleLink p A s q r) (k : SingleLink p A s u v)
    : r*u≤6*(q*v) := by
  have h₁ := Nat.mul_le_mul_right u h.upper
  have h₂ := Nat.mul_le_mul_left q (Nat.le_of_lt k.lower)
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₁
  rw [Nat.mul_left_comm q 2,Nat.mul_left_comm q p] at h₂
  omega

theorem SingleLink.together (h : SingleLink p A s q r) (k : SingleLink p A s u v)
    (f : SingleSpecial n b p A w s) (ho : r<v) : r=u := by
  by_cases he : r=u
  · exact he
  have ht := h.lt f
  obtain ⟨d,hd⟩ := h.target
  obtain ⟨x,hx⟩ := k.target
  have h₁ := SingleFactor.product f (.inr h.target) k.source he
  have h₂ := SingleFactor.product f (.inr k.target) h.source (by omega)
  have hr := Nat.lt_of_lt_of_le hd.1.large
    (Nat.le_mul_of_pos_right r (k.source.props f).1)
  have hv := Nat.lt_of_lt_of_le hx.1.large
    (Nat.le_mul_of_pos_right v (h.source.props f).1)
  have hm := f.ratio_eq h₁ h₂ hr hv
    (by rw [Nat.mul_comm r u];exact k.mixed h)
    (by rw [Nat.mul_comm v q];exact h.mixed k)
  have hh := hd.1.coprime_of_not_dvd (show ¬r∣v from fun e=>
    Nat.ne_of_lt ho ((hx.1.factors r e).resolve_left (by have := hd.1.large;omega)))
  have hh' := hh.dvd_of_dvd_mul_left (by rw [←hm];exact Nat.dvd_mul_right .. : r∣v*q)
  have := Nat.le_of_dvd (h.source.props f).1 hh'
  omega

theorem SingleSpecial.cover (f : SingleSpecial n b p A w s) :
    ∃ r q, ∀ u v, SingleLink p A s u v → v=r ∨ v=q := by
  by_cases he : ∃ v, ∃ u, SingleLink p A s u v
  · obtain ⟨r,⟨q,hq⟩,hr⟩ := largest_bounded he (n:=A)
      (fun v hv=>by
        obtain ⟨u,hu⟩ := hv
        obtain ⟨d,hd⟩ := hu.target
        exact Nat.le_of_dvd f.pos hd.factor.dvd)
    refine ⟨r,q,?_⟩
    intro u v h
    have := hr v ⟨u,h⟩
    by_cases hh : v=r
    · exact .inl hh
    exact .inr (h.together hq f (by omega))
  exact ⟨1,1,fun u v h=>False.elim (he ⟨v,u,h⟩)⟩

end A211384Rounding
#print axioms A211384Rounding.SingleLink.lt
#print axioms A211384Rounding.SingleLink.mixed
#print axioms A211384Rounding.SingleLink.together
#print axioms A211384Rounding.SingleSpecial.cover
