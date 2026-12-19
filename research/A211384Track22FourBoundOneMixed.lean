import A211384Track22FourBoundOneTest

/-!
# Crossing between rows and the largest exceptional bounded prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

variable {F : Nat}

theorem SingleRow.mixed (f : SingleRow n b p A w s)
    (hr : SingleColumn p A s r (q*F)) (hq : SingleColumn p A s q (r*F))
    (hc : RowClose (p*(q*F)) (r*F)) : SingleHit p A s (p*(q*F)) (r*F) := by
  have hs := factor_of_other (show Factor (q*F) s from ⟨f.key,hr.2.2.2⟩)
    rfl hq.1 (Ne.symm (hq.ne f))
  have he : p*A=(p*q)*(r*F) := by rw [hr.2.2.1];ac_rfl
  have hp := f.hi
  have hq' := hq.1.large
  have hm := Nat.mul_le_mul_right q hp
  rw [←Nat.mul_assoc p] at hc
  obtain ⟨hu,hv,h₁,h₂⟩ := f.shared he hs (by omega) hr.1.large hc
  have ht (v) (h : SingleBad p A s v) : v=r ∨ v=q := by
    by_cases ha : v=r
    · exact .inl ha
    by_cases hb : v=q
    · exact .inr hb
    have hd := factor_of_other (show Factor (q*F) v from
      ⟨h.1.prime,factor_of_other h.1 hr.2.2.1 hr.1 ha⟩) rfl hq.1 hb
    have := hv v ⟨h.1.prime,hd⟩ h.2.2.1
    have := h.2.2.2
    omega
  rcases f.unit (Nat.dvd_mul_right p A) with hp'|hp'
  · rw [Nat.mul_mod,hp',Nat.one_mul,Nat.mod_mod] at hu
    exact .inl ⟨hp',r,q,_,_,hr,hq,.inr rfl,.inl rfl,hu.symm,ht⟩
  have hf := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (by rw [←hr.2.2.1];exact f.pos : 0<r*(q*F)))
  have hl := Nat.le_of_mul_le_mul_right (show p*q*F≤6*r*F by
    rw [Nat.mul_assoc 6];exact hc.left) hf
  have hq₂ (hq₂ : q%3=2) : r%3=2 := by
    rw [Nat.mul_mod,hp',hq₂] at hu
    omega
  refine .inr ⟨hp',r,_,hr,.inl rfl,?_,?_⟩
  · intro v h
    have := ht v h
    omega
  rintro ⟨v,h⟩
  have := ht v h
  have := h.2.2.2
  omega

theorem SingleRow.top (f : SingleRow n b p A w s)
    (hr : SingleColumn p A s r d)
    (hc : RowClose A (p*d)) : SingleHit p A s A (p*d) := by
  have h := hr.2.2.1
  have hh := f.first r ⟨hr.1,Nat.dvd_mul_left_of_dvd hr.factor.dvd p⟩
  have he : p*A=r*(p*d) := by rw [h,Nat.mul_left_comm]
  rw [h] at hc
  obtain ⟨_,hv,_,hu⟩ := f.shared he hr.2.2.2 hr.1.large f.prime.large hc
  have hm (v) (h' : SingleBad p A s v) : v=r := by
    by_cases hn : v=r
    · exact hn
    have := hv v ⟨h'.1.prime,factor_of_other h'.1 h hr.1 hn⟩ h'.2.2.1
    have := h'.2.2.2
    omega
  refine .inr ⟨hu (by have := hr.2.1;omega),r,d,hr,.inr rfl,fun _ hv=>Nat.le_of_eq (hm _ hv),?_⟩
  rintro ⟨v,h'⟩
  rw [←hm v h']
  exact h'.2.2.2

end A211384Rounding
#print axioms A211384Rounding.SingleRow.mixed
#print axioms A211384Rounding.SingleRow.top
