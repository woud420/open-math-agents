import A211384Track22FourBoundMixedForced

/-!
# Two suitable prime factors outside a close pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem ThirteenTrial.cofactors (f : ThirteenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠13) (hj : q≠13)
    (ha : ThirteenClose p q) (ht : ThirteenTwo x w) :
    ∃ u v, Factor x u ∧ Factor x v ∧ u≠13 ∧ v≠13 ∧
      u≠p ∧ u≠q ∧ v≠p ∧ v≠q ∧ 12*w≤u*p ∧ 12*w≤v*p ∧ u*v∣x := by
  have h₁ := f.big p hp hi
  have h₂ := f.big q hq hj
  by_cases hh : w≤p
  · obtain ⟨u,hu,h₃,h₄,h₅,_⟩ := f.spare p q q
    obtain ⟨v,hv,h₆,h₇,h₈,h₉⟩ := f.spare p q u
    have := Nat.mul_le_mul_right p (f.big u hu h₃)
    have := Nat.mul_le_mul_right p (f.big v hv h₆)
    exact ⟨u,v,hu,hv,h₃,h₆,h₄,h₅,h₇,h₈,by omega,by omega,
      (hu.coprime hv (by omega)).mul_dvd_of_dvd_of_dvd hu.dvd hv.dvd⟩
  obtain ⟨u,v,hu,hv,h₃,h₄,h₅⟩ := ht
  have h₆ := Nat.le_mul_of_pos_right u (by omega : 0<p)
  have h₇ := Nat.le_mul_of_pos_right v (by omega : 0<p)
  have h₈ : q≤13*p := by unfold ThirteenClose at ha;omega
  exact ⟨u,v,hu,hv,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,h₅⟩

theorem ThirteenTrial.scaled (f : ThirteenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠13) (hj : q≠13)
    (ha : ThirteenClose p q) (hu : Factor x u) (h₁ : u≠13) (h₂ : u≠p) (h₃ : u≠q)
    (hw : 12*w≤u*p) : u*p%3=2 := by
  have := f.big u hu h₁
  apply f.forced hp hq hi hj ha (by omega) hw
    ((hu.coprime hp h₂).mul_dvd_of_dvd_of_dvd hu.dvd hp.dvd)
    ((hu.coprime hq h₃).mul_dvd_of_dvd_of_dvd hu.dvd hq.dvd)
  exact ⟨u,p,p,fun _ hd he => (prime_two_factors hd hu.prime hp.prime he).imp_right Or.inl⟩

theorem ThirteenTrial.scaled_two (f : ThirteenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠13) (hj : q≠13)
    (ha : ThirteenClose p q) (hu : Factor x u) (h₁ : u≠13) (h₂ : u≠p) (h₃ : u≠q)
    (hw : 12*w≤u*p) (hv : Factor x v) (h₄ : v≠p) (h₅ : v≠q)
    (hd : u*v∣x) : (v*(u*p))%3=2 := by
  have := f.big u hu h₁
  have := hv.prime.large
  have := Nat.le_mul_of_pos_left u (by omega : 0<v)
  have hh := Nat.le_mul_of_pos_left (u*p) (by omega : 0<v)
  rw [Nat.mul_comm] at hd
  rw [←Nat.mul_assoc] at hh ⊢
  apply f.forced hp hq hi hj ha (by omega) (by omega)
    (((hv.coprime hp h₄).mul_left (hu.coprime hp h₂)).mul_dvd_of_dvd_of_dvd hd hp.dvd)
    (((hv.coprime hq h₅).mul_left (hu.coprime hq h₃)).mul_dvd_of_dvd_of_dvd hd hq.dvd)
  rw [Nat.mul_assoc]
  exact ⟨v,u,p,fun _ hh => fix_three_dvd hv.prime hu.prime hp.prime hh⟩

end A211384Rounding
#print axioms A211384Rounding.ThirteenTrial.cofactors
#print axioms A211384Rounding.ThirteenTrial.scaled
#print axioms A211384Rounding.ThirteenTrial.scaled_two
