import A211384Track22WeakCut

/-!
# An odd prime scale gains one on sufficiently large composite bases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem prime_step (hz : IsPrime z) (hl : 3≤z) : a z=a (z-1)+1 := by
  have hm : modulus z=1 := by
    apply Nat.eq_one_of_dvd_one
    apply (part_spec ..).mpr
    intro d _ hd hh
    have he := (hz.factors d hh).resolve_right (by omega)
    rw [he,show a 1=1 by decide]
    exact Nat.dvd_refl _
  rw [recurrence hl,hm,Nat.div_one,Nat.mul_one]

theorem unit_carry (hp : 0<p) (hz : 1<z) (hu : a z=a (z-1)+1)
    (hm : b≤a z) (hb : b≤Q p (z-1)) : b≤Q p z := by
  have hh := gap (Nat.mul_le_mul_left p (show z-1≤z by omega))
  have hl := Nat.mul_lt_mul_of_pos_left (show z-1<z by omega) hp
  have he := Nat.mul_le_mul_right (a (z-1)) hb
  rw [quot] at he
  apply Nat.le_of_not_lt
  intro ht
  have hv := Nat.mul_le_mul_right (a z) (show Q p z+1≤b by omega)
  rw [Nat.add_mul,Nat.one_mul,quot] at hv
  have hx : b*a z=b*a (z-1)+b := by rw [hu,Nat.mul_add,Nat.mul_one]
  omega

theorem big_factor (hz : 1<z) (hc : ¬IsPrime z) :
    ∃ r x, IsPrime r ∧ z=r*x ∧ 1<x ∧ z≤x*x := by
  obtain ⟨r,hr,hmin⟩ := least_of_exists (P:=fun r => 1<r ∧ r∣z)
    ⟨z,hz,Nat.dvd_refl _⟩
  obtain ⟨hl,⟨x,he⟩⟩ := hr
  have hp : IsPrime r := by
    refine ⟨hl,?_⟩
    intro d hd
    have h := Nat.le_of_dvd (by omega : 0<r) hd
    have := Nat.pos_of_dvd_of_pos hd (by omega : 0<r)
    by_cases hu : d=1
    · exact Or.inl hu
    exact Or.inr (Nat.le_antisymm h (Nat.le_of_not_lt fun hv =>
      hmin d hv ⟨by omega,Nat.dvd_trans hd ⟨x,he⟩⟩))
  subst z
  have hx := prime_complement hp hc hz
  have hb : r≤x := Nat.le_of_not_lt fun hv => hmin x hv ⟨hx,Nat.dvd_mul_left ..⟩
  exact ⟨r,x,hp,rfl,hx,Nat.mul_le_mul_right _ hb⟩

def Lower (n p t b : Nat) := ∀ x, t≤x → p*x<n → b≤Q p x

theorem StrictBefore.composite (h : StrictBefore n) (hp : IsPrime p) (ho : p≠2)
    (ht : 4≤t) (hl : Lower n p t b) (hz : t*t≤z) (hc : ¬IsPrime z) (hm : p*z<n) :
    b+1≤Q p z := by
  have h₁ := hp.large
  have h₂ := Nat.mul_le_mul ht ht
  have h₃ := Nat.le_mul_of_pos_left z (by omega : 0<p)
  obtain ⟨r,x,hr,he,hx,hw⟩ := big_factor (by omega : 1<z) hc
  have hx' : t≤x := Nat.le_of_not_lt fun hv =>
    Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left hv (by omega : 0<t))
      (Nat.le_trans (by omega) (Nat.mul_le_mul_right _ (by omega : x≤t)))
  have ha := lt_index hr.large (by omega : 0<x)
  have hk := Nat.mul_le_mul_left p (by omega : x≤z)
  have hv := hl x hx' (by omega)
  have hs := h p r x ⟨hp,hr,.inl ho⟩ hx (by rw [Nat.mul_assoc,←he];omega)
    (by rw [Nat.mul_assoc,←he];omega)
  rw [←he] at hs
  omega

theorem StrictBefore.raise (h : StrictBefore n) (hp : IsPrime p) (ho : p≠2)
    (ht : 4≤t) (hb : b≤t*t) (hl : Lower n p t b) :
    Lower n p (t*t+1) (b+1) := by
  intro z hz hm
  have h₁ := hp.large
  have h₂ := Nat.mul_le_mul ht ht
  have h₃ := Nat.le_mul_of_pos_left z (by omega : 0<p)
  by_cases hc : IsPrime z
  · have hd : ¬IsPrime (z-1) := by
      have he : 2∣z-1 := by
        by_cases hy : 2∣z
        · rcases hc.factors _ hy with hy|hy <;> omega
        omega
      intro hv
      rcases hv.factors _ he with he|he <;> omega
    have hi := Nat.mul_le_mul_left p (show z-1≤z by omega)
    have hs := h.composite hp ho ht hl (by omega) hd (by omega)
    have := above (by omega : 1<z)
    exact unit_carry (by omega) (by omega) (prime_step hc (by omega)) (by omega) hs
  exact h.composite hp ho ht hl (by omega) hc hm

end A211384Rounding
#print axioms A211384Rounding.prime_step
#print axioms A211384Rounding.unit_carry
#print axioms A211384Rounding.big_factor
#print axioms A211384Rounding.StrictBefore.composite
#print axioms A211384Rounding.StrictBefore.raise
