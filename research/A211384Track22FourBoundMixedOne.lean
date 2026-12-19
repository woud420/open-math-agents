import A211384Track22FourBoundMixedSpare

/-!
# A single large prime and its bounded complementary factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fb_thirteen_prod (hd : 0<d) (hh : ∀ i, Factor d i → i%3=1) : d%3=1 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases he : d=1
    · rw [he]
    obtain ⟨i,hi,v,rfl⟩ := prime_factor (by omega : 1<d)
    have hv := Nat.pos_of_mul_pos_left hd
    have h₁ := hh i ⟨hi,Nat.dvd_mul_right ..⟩
    have h₂ := ih v (lt_index hi.large hv) hv (fun _ hh' =>
      hh _ ⟨hh'.prime,Nat.dvd_trans hh'.dvd (Nat.dvd_mul_left ..)⟩)
    rw [Nat.mul_mod,h₁,h₂]

theorem ThirteenOne.factor (hu : ThirteenOne x w u d) : Factor x u :=
  ⟨hu.1,_,hu.2.2.2.1⟩

theorem ThirteenOne.remains (hu : ThirteenOne x w u d) (hi : Factor x i) (hn : i≠u) :
    Factor d i := ⟨hi.prime,factor_of_other hi hu.2.2.2.1 hu.1 hn⟩

theorem ThirteenOne.large (hu : ThirteenOne x w u d) (hi : Factor x i) (hn : i≠u) :
    100*i<u := by
  have hh := hu.2.2.1
  have hd := hu.2.2.2.2
  have hd' : 0<d := Nat.pos_of_mul_pos_left (by rw [←hu.2.2.2.1];omega : 0<u*d)
  have := Nat.le_of_dvd hd' (hu.remains hi hn).dvd
  omega

theorem ThirteenOne.outside (hu : ThirteenOne x w u d)
    (hp : Factor x p) (hq : Factor x q) (ha : ThirteenClose p q) :
    u≠p ∧ u≠q := by
  have hh : q≤13*p ∧ p≤78*q ∧ p≠q := by unfold ThirteenClose at ha;omega
  constructor
  · intro he
    have := hu.large hq (by omega)
    omega
  intro he
  have := hu.large hp (by omega)
  omega

theorem ThirteenTrial.one_color (f : ThirteenTrial n b x w)
    (hu : ThirteenOne x w u d)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠13) (hj : q≠13)
    (ha : ThirteenClose p q) : u*p%3=2 ∧ ∀ r, Factor d r → r≠p → r≠q → r%3=1 := by
  obtain ⟨h₁,h₂⟩ := hu.outside hp hq ha
  have h₃ := hu.2.1
  have h₄ := f.lower
  have h₅ := Nat.le_mul_of_pos_right u (by have := hp.prime.large;omega : 0<p)
  have he := f.scaled hp hq hi hj ha hu.factor (by omega) h₁ h₂ (by omega)
  refine ⟨he,?_⟩
  intro r hr h₆ h₇
  have hd : u*r∣x := by rw [hu.2.2.2.1];exact Nat.mul_dvd_mul_left _ hr.dvd
  have hh := f.scaled_two hp hq hi hj ha hu.factor (by omega) h₁ h₂ (by omega)
    ⟨hr.prime,Nat.dvd_trans (Nat.dvd_mul_left ..) hd⟩ h₆ h₇ hd
  rw [Nat.mul_mod,he] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.fb_thirteen_prod
#print axioms A211384Rounding.ThirteenOne.factor
#print axioms A211384Rounding.ThirteenOne.remains
#print axioms A211384Rounding.ThirteenOne.large
#print axioms A211384Rounding.ThirteenOne.outside
#print axioms A211384Rounding.ThirteenTrial.one_color
