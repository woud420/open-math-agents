import A211384Track22OffsetLSevGap

/-!
# A close pair controls the residues of all exterior primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem SeventeenTrial.scaled (f : SeventeenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠17) (_hj : q≠17)
    (ha : SeventeenClose p q) (hu : Factor x u) (h₁ : u≠17) (h₂ : u≠p) (h₃ : u≠q)
    (hw : 12*w≤u*p) : u*p%3=1 := by
  have := f.big u hu h₁
  apply f.forced hp hq hi ha (by omega) hw
    ((hu.coprime hp h₂).mul_dvd_of_dvd_of_dvd hu.dvd hp.dvd)
    ((hu.coprime hq h₃).mul_dvd_of_dvd_of_dvd hu.dvd hq.dvd)
  exact ⟨u,p,p,fun _ hd he => (prime_two_factors hd hu.prime hp.prime he).imp_right Or.inl⟩

theorem SeventeenTrial.scaled_two (f : SeventeenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠17) (_hj : q≠17)
    (ha : SeventeenClose p q) (hu : Factor x u) (h₁ : u≠17) (h₂ : u≠p) (h₃ : u≠q)
    (hw : 12*w≤u*p) (hv : Factor x v) (h₄ : v≠p) (h₅ : v≠q)
    (hd : u*v∣x) : (v*(u*p))%3=1 := by
  have := f.big u hu h₁
  have := hv.prime.large
  have := Nat.le_mul_of_pos_left u (by omega : 0<v)
  have hh := Nat.le_mul_of_pos_left (u*p) (by omega : 0<v)
  rw [Nat.mul_comm] at hd
  rw [←Nat.mul_assoc] at hh ⊢
  apply f.forced hp hq hi ha (by omega) (by omega)
    (((hv.coprime hp h₄).mul_left (hu.coprime hp h₂)).mul_dvd_of_dvd_of_dvd hd hp.dvd)
    (((hv.coprime hq h₅).mul_left (hu.coprime hq h₃)).mul_dvd_of_dvd_of_dvd hd hq.dvd)
  rw [Nat.mul_assoc]
  exact ⟨v,u,p,fun _ hh => fix_three_dvd hv.prime hu.prime hp.prime hh⟩

theorem SeventeenTrial.color (f : SeventeenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠17) (hj : q≠17)
    (ha : SeventeenClose p q) :
    ∃ u, Factor x u ∧ u≠p ∧ u≠q ∧ u*p%3=1 ∧
      (∀ r, Factor x r → r≠p → r≠q → r≠u → r%3=1) := by
  obtain ⟨h₁,h₂⟩ := id ha
  obtain ⟨u,hu,h₃,h₄,h₅,hw⟩ := f.outside hp hq hi hj (by have := f.big p hp hi;omega) (by omega)
  have eu := f.scaled hp hq hi hj ha hu h₃ h₄ h₅ hw
  refine ⟨u,hu,h₄,h₅,eu,?_⟩
  intro r hr hr₁ hr₂ hr'
  have er := f.scaled_two hp hq hi hj ha hu h₃ h₄ h₅ hw hr hr₁ hr₂
    ((hu.coprime hr (by omega)).mul_dvd_of_dvd_of_dvd hu.dvd hr.dvd)
  rw [Nat.mul_mod,eu,Nat.mul_one,Nat.mod_mod] at er
  exact er

end A211384Rounding
#print axioms A211384Rounding.SeventeenTrial.scaled
#print axioms A211384Rounding.SeventeenTrial.scaled_two
#print axioms A211384Rounding.SeventeenTrial.color
