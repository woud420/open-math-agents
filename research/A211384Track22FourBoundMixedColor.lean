import A211384Track22FourBoundMixedOne

/-!
# Restrictions on the prime residues in a pair of close comparisons
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem ThirteenTrial.color (f : ThirteenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠13) (hj : q≠13)
    (ha : ThirteenClose p q) (ht : ThirteenTwo x w) :
    p%3=2 ∧ ∀ r, Factor x r → r≠p → r≠q → r%3=1 := by
  obtain ⟨u,v,hu,hv,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := f.cofactors hp hq hi hj ha ht
  have eu := f.scaled hp hq hi hj ha hu h₁ h₃ h₄ h₇
  have ev := f.scaled hp hq hi hj ha hv h₂ h₅ h₆ h₈
  have one (r) (hr : Factor x r) (hr₁ : r≠p) (hr₂ : r≠q) (hd : u*r∣x) :
      r%3=1 := by
    have er := f.scaled_two hp hq hi hj ha hu h₁ h₃ h₄ h₇ hr hr₁ hr₂ hd
    rw [Nat.mul_mod,eu] at er
    omega
  have hv' := one v hv h₅ h₆ h₉
  rw [Nat.mul_mod,hv',Nat.one_mul,Nat.mod_mod] at ev
  refine ⟨ev,?_⟩
  intro r hr h₁ h₂
  by_cases he : u=r
  · subst r
    rw [Nat.mul_mod,ev] at eu
    omega
  exact one r hr h₁ h₂ ((hu.coprime hr he).mul_dvd_of_dvd_of_dvd hu.dvd hr.dvd)


theorem ThirteenTrial.one_apart (f : ThirteenTrial n b x w)
    (hu : ThirteenOne x w u d)
    (hp : Factor x p) (hq : Factor x q) (hr : Factor x r) (hs : Factor x s)
    (hi : p≠13) (hj : q≠13) (hk : r≠13) (hl : s≠13)
    (ha : ThirteenClose p q) (hb : ThirteenClose r s)
    (hc : p≠r) (hd : p≠s ∨ r≠q) (he : q≠s) : False := by
  obtain ⟨h₁,h₂⟩ := f.one_color hu hp hq hi hj ha
  obtain ⟨h₃,h₄⟩ := f.one_color hu hr hs hk hl hb
  have h₅ := hu.remains hp (hu.outside hp hq ha).1.symm
  have h₆ := hu.remains hr (hu.outside hr hs hb).1.symm
  have hu' : u%3=2 := by
    rcases hd with hd|hd
    · have hh := h₄ p h₅ hc hd
      rw [Nat.mul_mod,hh,Nat.mul_one,Nat.mod_mod] at h₁
      exact h₁
    have hh := h₂ r h₆ hc.symm hd
    rw [Nat.mul_mod,hh,Nat.mul_one,Nat.mod_mod] at h₃
    exact h₃
  rw [Nat.mul_mod,hu'] at h₁ h₃
  have hx := hu.2.2.2.2
  rw [hu.2.2.2.1] at hx
  have hh := fb_thirteen_prod (by
    apply Nat.pos_of_mul_pos_left (a:=u)
    omega : 0<d) (by
      intro i hf
      by_cases ht : i=p ∨ i=r
      · omega
      by_cases hi : i=q
      · exact h₄ _ hf (by omega) (by omega)
      exact h₂ _ hf (by omega) hi)
  rw [Nat.mul_mod,hu',hh] at hx
  contradiction

theorem ThirteenTrial.apart (f : ThirteenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hr : Factor x r) (hs : Factor x s)
    (hi : p≠13) (hj : q≠13) (hk : r≠13) (hl : s≠13)
    (ha : ThirteenClose p q) (hb : ThirteenClose r s)
    (hc : p≠r) (hd : p≠s ∨ r≠q) (he : q≠s) : False := by
  rcases f.mode with ht|⟨u,d,hu⟩
  case inr => exact f.one_apart hu hp hq hr hs hi hj hk hl ha hb hc hd he
  obtain ⟨h₁,h₂⟩ := f.color hp hq hi hj ha ht
  obtain ⟨h₃,h₄⟩ := f.color hr hs hk hl hb ht
  rcases hd with hd|hd
  · have := h₄ p hp hc hd
    omega
  have := h₂ r hr (by omega) hd
  omega

end A211384Rounding
#print axioms A211384Rounding.ThirteenTrial.color
#print axioms A211384Rounding.ThirteenTrial.one_apart
#print axioms A211384Rounding.ThirteenTrial.apart
