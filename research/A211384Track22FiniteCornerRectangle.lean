import A211384Track22FiniteCornerTransfer

/-!
# Simultaneous exchanges along every divisor on both sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def CornerRectangle (p q z i j t : Nat) :=
  ∀ r s, 1<r → 1<s → r∣z/i → s∣z/j →
    ∃ w, z=r*(s*w) ∧ t∣requirement p r (q*(s*w)) ∧ t∣requirement q s (p*(r*w)) ∧
      t∣requirement r s (p*(q*w))

theorem corner_rectangle (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hi : CornerIndex z i) (hj : CornerIndex z j) (hb : CornerLower p q z b)
    (hh : Nat.lcm i j=z) (ht : t∣cornerExcess p q z b i j) :
    CornerRectangle p q z i j t := by
  intro r s hr hs h₁ h₂
  have hu := (hi.sep hj hh).2.2
  have h₃ := Nat.dvd_trans (Nat.mul_dvd_mul_right h₁ i)
    (show z/i*i∣z by rw [hi.complement.2.2])
  have h₄ := Nat.dvd_trans (Nat.mul_dvd_mul_right h₂ j)
    (show z/j*j∣z by rw [hj.complement.2.2])
  have hc := Nat.Coprime.of_dvd_left h₁ (Nat.Coprime.of_dvd_right h₂ hu)
  obtain ⟨w,hw⟩ := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_trans h₁ hi.complement.2.1) (Nat.dvd_trans h₂ hj.complement.2.1)
  rw [Nat.mul_assoc] at hw
  have hd : i∣s*w := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<r) (by rwa [←hw])
  have he : j∣r*w := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<s)
    (by rw [Nat.mul_left_comm,←hw];exact h₄)
  obtain ⟨hv,hg,hy⟩ := corner_lift_pair hp hq hz hi hj hb hr hs hw hd he
  exact ⟨w,hw,Nat.dvd_trans ht hv,Nat.dvd_trans ht hg,Nat.dvd_trans ht hy⟩

end A211384Rounding
#print axioms A211384Rounding.corner_rectangle
