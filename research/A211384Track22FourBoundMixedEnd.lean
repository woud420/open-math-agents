import A211384Track22FourBoundMixedAdjacent

/-!
# A close pair cannot terminate at a small final ratio
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem ThirteenTrial.small_scale (f : ThirteenTrial n b x w)
    (hq : Factor x q) (hi : 26<q) (hj : q≤78) (hu : 100*w≤u)
    (hd : u*q∣x) (hs : ∃ i j k, FoSupported i j k (u*q)) : u*q%3=2 := by
  have hw := f.lower
  have := Nat.le_mul_of_pos_right u (by omega : 0<q)
  have := Nat.le_mul_of_pos_right u (by decide : 0<13)
  have hn : q≠3*13 := by
    intro he
    have := hq.prime.factors 3 (by rw [he];decide)
    omega
  exact f.rule (by omega : 20≤u) (by omega : 2*w≤u*13) (by omega : 13<q)
    (by omega) hn (by rw [Nat.mul_comm];exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (Nat.dvd_mul_right ..) hd))
    (Nat.dvd_trans hd (Nat.dvd_mul_left ..)) (f.third hd) (f.previous _ hd (by omega) hs).1

theorem ThirteenTrial.small_color (f : ThirteenTrial n b x w)
    (hq : Factor x q) (hi : 26<q) (hj : q≤78)
    (hr : Factor x r) (hl : q<r) (hh : r≤6*q) (hu : Factor x u) (h₁ : 100*w≤u) :
    u*q%3=2 ∧ r%3=1 := by
  have hw := f.lower
  have h₃ : u*q∣x := (hu.coprime hq (by omega)).mul_dvd_of_dvd_of_dvd hu.dvd hq.dvd
  have h₄ : (r*u)*q∣x := by
    rw [Nat.mul_comm (r*u)]
    exact hq.triple hr hu hl (by omega)
  have h₅ := f.small_scale hq hi hj h₁ h₃
    ⟨u,q,q,fun _ hd he => (prime_two_factors hd hu.prime hq.prime he).imp_right Or.inl⟩
  have := Nat.le_mul_of_pos_left u (by omega : 0<r)
  have h₆ := f.small_scale hq hi hj (by omega : 100*w≤r*u) h₄
    (by rw [Nat.mul_assoc];exact ⟨r,u,q,fun _ hh => fix_three_dvd hr.prime hu.prime hq.prime hh⟩)
  refine ⟨h₅,?_⟩
  rw [Nat.mul_assoc,Nat.mul_mod,h₅] at h₆
  omega

theorem ThirteenTrial.final (f : ThirteenTrial n b x w)
    (hy : Removed 13 x y) (hz : Removed 13 x z) (hi : y<z) : 6*y≤z ∨ 78*z≤x := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨r,hr,hr',h₁⟩ := hy
  obtain ⟨q,hq,hq',h₂⟩ := hz
  have h₃ := f.cmp h₁ h₂ hi
  have := f.ratio h₁ h₂ (by omega : 1*z≤6*y)
  have hq₀ : Factor x q := ⟨hq,_,h₂⟩
  have hr₀ : Factor x r := ⟨hr,_,h₁⟩
  have hh := f.big q hq₀ hq'
  have ht : q<78 := Nat.lt_of_mul_lt_mul_right (by omega : q*z<78*z)
  have ha : ThirteenClose r q := .inl ⟨by omega,by omega⟩
  rcases f.mode with ht'|⟨u,d,hu⟩
  · have := (f.color hr₀ hq₀ hr' hq' ha ht').1
    obtain ⟨u,_,hu,_,h₅,_,_⟩ := ht'
    have := (f.small_color hq₀ hh (by omega) hr₀ h₃ (by omega) hu h₅).2
    omega
  obtain ⟨he,hf⟩ := f.one_color hu hr₀ hq₀ hr' hq' ha
  obtain ⟨he',hf'⟩ := f.small_color hq₀ hh (by omega) hr₀ h₃ (by omega) hu.factor hu.2.1
  rw [Nat.mul_mod,hf',Nat.mul_one,Nat.mod_mod] at he
  rw [Nat.mul_mod,he] at he'
  have hx := hu.2.2.2.2
  rw [hu.2.2.2.1] at hx
  have hh' := fb_thirteen_prod (by
    apply Nat.pos_of_mul_pos_left (a:=u)
    omega : 0<d) (by
      intro i hi
      by_cases ht : i=q ∨ i=r
      · omega
      exact hf _ hi (by omega) (by omega))
  rw [Nat.mul_mod,he,hh'] at hx
  contradiction

end A211384Rounding
#print axioms A211384Rounding.ThirteenTrial.small_scale
#print axioms A211384Rounding.ThirteenTrial.small_color
#print axioms A211384Rounding.ThirteenTrial.final
