import A211384Track22FourBoundMixedRule

/-!
# Forced residues for three arrangements of a close pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

def ThirteenClose (p q : Nat) : Prop :=
  (q<p ∧ p≤6*q) ∨ (q<13*p ∧ 13*p≤6*q) ∨ (13*q<p ∧ p≤78*q)

theorem ThirteenTrial.forced (f : ThirteenTrial n b x w)
    (hp : Factor x p) (hq : Factor x q) (hi : p≠13) (hj : q≠13)
    (ha : ThirteenClose p q) (hu : 20≤u) (hw : 12*w≤u*p) (hd : u*p∣x) (he : u*q∣x)
    (hs : ∃ i j k, FoSupported i j k (u*p)) : u*p%3=2 := by
  have h₁ := f.big p hp hi
  have h₂ := f.big q hq hj
  have h₃ := f.third hd
  have h₄ := Nat.dvd_trans hd (Nat.dvd_mul_left x 13)
  have h₅ := Nat.dvd_trans he (Nat.dvd_mul_left x 13)
  have h₆ := Nat.mul_dvd_mul_left 13 hd
  have h₇ := Nat.mul_dvd_mul_left 13 he
  obtain ⟨hb,hc⟩ := f.previous _ hd (by omega) hs
  rw [Nat.mul_left_comm] at h₆ h₇ hc
  rcases ha with ⟨hl,hh⟩|⟨hl,hh⟩|⟨hl,hh⟩
  · have := Nat.mul_le_mul_left u hh
    rw [Nat.mul_left_comm u 6] at this
    have hn : p≠3*q := by
      intro hh
      have := hp.prime.factors 3 (by rw [hh];exact Nat.dvd_mul_right ..)
      omega
    exact f.rule hu (by omega) hl hh hn h₅ h₄ h₃ hb
  · have := Nat.mul_le_mul_left u hh
    rw [Nat.mul_left_comm u 6,Nat.mul_left_comm u 13] at this
    have hn : 13*p≠3*q := by
      intro hh
      have hd' : 3∣13*p := by rw [hh];exact Nat.dvd_mul_right ..
      have := hp.prime.factors 3 (by omega)
      omega
    have hh' := f.rule hu (by omega) hl hh hn h₅ h₆ (by rw [Nat.mul_left_comm];omega) hc
    rw [Nat.mul_left_comm u 13] at hh'
    omega
  have hh₀ : p≤6*(13*q) := by omega
  have := Nat.mul_le_mul_left u hh₀
  rw [Nat.mul_left_comm u 6] at this
  have hn : p≠3*(13*q) := by
    intro hh
    have := hp.prime.factors 3 (by rw [hh];exact Nat.dvd_mul_right ..)
    omega
  exact f.rule hu (by omega) hl hh₀ hn h₇ h₄ h₃ hb

end A211384Rounding
#print axioms A211384Rounding.ThirteenTrial.forced
