import A211384Direct20Drop

/-!
# A bound for three ordered pairs in a short interval

Suppose each product of a pair is divisible by R. The determinant
of the three rows (1, x+y, xy) is a positive multiple of R. It is
strictly smaller than the cube of the span, independently of the
distance to the closest multiple of R.
-/

namespace A211384Direct20

set_option maxHeartbeats 3000000

variable {x y u v w z R : ℕ}

theorem three (hxy : x<y) (hyu : y≤u) (huv : u<v) (hvw : v≤w) (hwz : w<z)
    (h₁ : R∣x*y) (h₂ : R∣u*v) (h₃ : R∣w*z) :
    R<(z-x)^3 := by
  let A := (u+v)*(w*z)+(w+z)*(x*y)+(x+y)*(u*v)
  let B := (u+v)*(x*y)+(w+z)*(u*v)+(x+y)*(w*z)
  have h₄ : R∣A := dvd_add (dvd_add (dvd_mul_of_dvd_right h₃ _) (dvd_mul_of_dvd_right h₁ _))
    (dvd_mul_of_dvd_right h₂ _)
  have h₅ : R∣B := dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_of_dvd_right h₃ _)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hxy.le
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hyu
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le huv.le
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hvw
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hwz.le
  let U := a+b
  let V := U+c
  let W := V+d
  let Z := W+e
  have ha : 0<a := by omega
  have hc : 0<c := by omega
  have he : 0<e := by omega
  have h₆ : B+(U+(b+c))*d*(d+e)+((c+d)+(d+e))*V*(b+c)=A := by
    dsimp [A,B,U,V]
    ring
  have h₇ : 0<((c+d)+(d+e))*V*(b+c) := by dsimp [V,U];positivity
  have h₈ := Nat.le_of_dvd (show 0<A-B by omega) (Nat.dvd_sub h₄ h₅)
  have h₉ :
      A+Z*((c+d+e)*(d+e)+U*V)+e*(Z*U+(c+d+e)*V)+a*((c+d)*Z+U*(d+e))=B+Z^3 := by
    dsimp [A,B,Z,W,V,U]
    ring
  have h₁₀ : 0<Z*((c+d+e)*(d+e)+U*V) := by dsimp [Z,W,V,U];positivity
  rw [show x+a+b+c+d+e-x=Z by dsimp [Z,W,V,U];omega]
  omega

end A211384Direct20
#print axioms A211384Direct20.three
