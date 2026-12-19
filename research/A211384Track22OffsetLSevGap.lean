import A211384Track22OffsetLSevTrial

/-!
# All other primes have ratio above six and a close pair fixes a residue
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem SeventeenTrial.outside (f : SeventeenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠17) (hj : q≠17)
    (hl : p<q) (hh : q≤17*p) :
    ∃ u, Factor x u ∧ u≠17 ∧ u≠p ∧ u≠q ∧ 12*w≤u*p := by
  have h₁ := f.big p hp hi
  have h₂ := f.big q hq hj
  by_cases hm : w≤p
  · obtain ⟨u,hu,h₃,h₄,h₅,_⟩ := f.spare p q q
    have := Nat.mul_le_mul_right p (f.big u hu h₃)
    exact ⟨u,hu,h₃,h₄,h₅,by omega⟩
  obtain ⟨u,hu,h₃⟩ := f.large
  have := Nat.le_mul_of_pos_right u (by omega : 0<p)
  exact ⟨u,hu,by omega,by omega,by omega,by omega⟩

theorem SeventeenTrial.six (f : SeventeenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠17) (hj : q≠17)
    (hl : p<q) : 6*p<q := by
  apply Nat.lt_of_not_ge
  intro hh
  obtain ⟨u,hu,h₃,h₄,h₅,hw⟩ := f.outside hp hq hi hj hl (by omega)
  have ht := f.lower
  have h₁ := f.big p hp hi
  have h₂ := f.big u hu h₃
  have hd := (hu.coprime hp h₄).mul_dvd_of_dvd_of_dvd hu.dvd hp.dvd
  have he := (hu.coprime hq h₅).mul_dvd_of_dvd_of_dvd hu.dvd hq.dvd
  have := Nat.mul_le_mul_left u (Nat.le_of_lt hl)
  obtain ⟨ha,hb⟩ := f.previous _ he (by omega)
    ⟨u,q,q,fun _ hd he => (prime_two_factors hd hu.prime hq.prime he).imp_right Or.inl⟩
  have hv : q≠3*p := by
    intro he'
    have := hq.prime.factors 3 (by rw [he'];exact Nat.dvd_mul_right ..)
    omega
  have hs := f.rule (by omega) (by omega : 2*w≤u*p) hl hh hv
    (Nat.dvd_trans hd (Nat.dvd_mul_left ..)) (Nat.dvd_trans he (Nat.dvd_mul_left ..)) (f.third he) ha
  have hh' := f.rule (by omega) (by rw [Nat.mul_assoc];omega : 2*w≤17*u*p) hl hh hv
    (by rw [Nat.mul_assoc];exact Nat.mul_dvd_mul_left _ hd)
    (by rw [Nat.mul_assoc];exact Nat.mul_dvd_mul_left _ he)
    (by rw [Nat.mul_assoc];omega) (by rw [Nat.mul_assoc];exact hb)
  rw [Nat.mul_assoc,Nat.mul_mod,hs] at hh'
  contradiction

def SeventeenClose (p q : Nat) := 6*p<q ∧ 2*q<17*p

theorem SeventeenTrial.forced (f : SeventeenTrial n b x w)
    (hp : Factor x p) (_hq : Factor x q) (hi : p≠17)
    (ha : SeventeenClose p q) (hu : 20≤u) (hw : 12*w≤u*p) (hd : u*p∣x) (he : u*q∣x)
    (hs : ∃ i j k, FoSupported i j k (u*p)) : u*p%3=1 := by
  have h₁ := f.big p hp hi
  obtain ⟨hl,hh⟩ := ha
  have h₂ := f.third hd
  have h₃ := Nat.mul_le_mul_left u (by omega : p≤q)
  have h₄ := f.lower
  have h₅ := (f.previous _ hd (by omega) hs).2
  have hn : 17*p≠3*q := by
    intro he
    have ha : 3∣17*p := by rw [he];exact Nat.dvd_mul_right ..
    have := hp.prime.factors 3 (by omega)
    omega
  have h₆ := f.rule hu (by omega : 2*w≤u*q) (by omega : q<17*p) (by omega) hn
    (Nat.dvd_trans he (Nat.dvd_mul_left ..))
    (by rw [Nat.mul_left_comm];exact Nat.mul_dvd_mul_left _ hd)
    (by rw [Nat.mul_left_comm];omega)
    (by rw [Nat.mul_left_comm];exact h₅)
  rw [Nat.mul_left_comm, Nat.mul_mod] at h₆
  rcases (by omega : u*p%3=1 ∨ u*p%3=2) with hs|hs
  · exact hs
  rw [hs] at h₆
  contradiction

end A211384Rounding
#print axioms A211384Rounding.SeventeenTrial.outside
#print axioms A211384Rounding.SeventeenTrial.six
#print axioms A211384Rounding.SeventeenTrial.forced
