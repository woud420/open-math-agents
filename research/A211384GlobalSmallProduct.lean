import A211384GlobalObstruction

/-!
# Descent from a short product or restrictions on its two jumps

For x≤y dividing n with xy≤n let D,E denote their increments. Set
H=a(n)/lcm(a(x),a(y)), C=gcd(a(x),a(y)) and let b be any common
factor of the three predecessor terms. At a least bad n, a composite
y≥26 with HDE<C+b must satisfy all four restrictions below.
The modulus b needs no divisibility of the input indices.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3500000

variable {x y n H b : ℕ}

private theorem thin {t z : ℕ} (hu : Bad n) (ht : t<x) (hz : z<y)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a t) (he : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H < (a x).gcd (a y)+b) :
    (a x-a t)*(a y-a z)*a n≤a x*a y := by
  have hm := corner_residue hu ht hz ha hb hc he
  have h₀ : (a x-a t)*(a y-a z)*H ≤ (a x).gcd (a y) := by
    by_contra! hh
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp hm.symm)
    omega
  rw [ha,mul_comm _ H,←mul_assoc,←Nat.gcd_mul_lcm (a x) (a y)]
  exact Nat.mul_le_mul_right _ h₀

theorem short_restrictions (hu : Bad n) (hx₀ : 2≤x) (h : x≤y) (hy : 26≤y)
    (hY : ¬y.Prime) (hx : x∣n) (hd : y∣n) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a (x-1)) (he : b∣a (y-1))
    (hs : (a x-a (x-1))*(a y-a (y-1))*H < (a x).gcd (a y)+b) :
    let D := a x-a (x-1)
    let E := a y-a (y-1)
    (Bad y ∧ Earlier n) ∨
      E*a x≤a y ∧ (a x).gcd (a y)*E<a y ∧ D*E^2<a y ∧ b*(D*E)<a x := by
  intro D E
  have ht : x-1<x := by omega
  have hz : y-1<y := by omega
  have h₀ := increasing hz
  by_cases h₁ : E<2
  · have h₂ : Bad y := ⟨by omega,hY,by omega,by omega,by unfold E at h₁;omega⟩
    have h₃ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
    rw [one_mul] at h₃
    exact .inl ⟨h₂,y,h₃.trans_le hxy,h₂⟩
  have h₂ := thin hu ht hz ha hb hc he hs
  have h₃ := small_product_square (by omega) ht hz hxy hx hd (by unfold E at h₁;omega) h₂
  have h₄ := small_product_gcd (by omega) ht hz hxy hd (by unfold E at h₁;omega) h₂
  have h₅ : E*a x ≤ a y := by
    by_contra! hh
    exact h₂.not_gt (strict_of_near (by omega) ht hx ((Nat.mul_le_mul_left _ h).trans hxy) hh)
  refine .inr ⟨h₅,h₃.1,h₃.2,?_⟩
  have h₆ : (a (n-1)).Coprime (a n) := by rw [hu.2.2.2.2];simp
  have h₇ : b.Coprime ((a (x-1)).gcd (a y)) :=
    (h₆.of_dvd_left hb).of_dvd_right ((Nat.gcd_dvd_right ..).trans (term_dvd hd))
  have h₈ := Nat.le_of_dvd (pos (x-1) (by omega))
    (h₇.mul_dvd_of_dvd_of_dvd hc (Nat.gcd_dvd_left ..))
  exact ((Nat.mul_le_mul_left _ h₄.le).trans h₈).trans_lt (increasing ht)

theorem near_descent (hu : Bad n) (hx₀ : 3≤x) (h : x≤y) (hy : 26≤y)
    (hY : ¬y.Prime) (hx : x∣n) (hd : y∣n) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a (x-1)) (he : b∣a (y-1))
    (hs : M x*M y*H < (a x).gcd (a y)+b)
    (hnear : a y<2*a x) :
    Bad y ∧ Earlier n := by
  have h₀ := (Nat.mul_le_mul_right H
    (Nat.mul_le_mul (greedy x hx₀) (greedy y (by omega)))).trans_lt hs
  rcases short_restrictions hu (by omega) h hy hY hx hd hxy ha hb hc he h₀ with hh|⟨hh,_⟩
  · exact hh
  have h₁ := Nat.lt_of_mul_lt_mul_right (hh.trans_lt hnear)
  have := increasing (show y-1<y by omega)
  have h₂ : Bad y := ⟨by omega,hY,by omega,by omega,by omega⟩
  have h₃ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₃
  exact ⟨h₂,y,h₃.trans_le hxy,h₂⟩

#print axioms short_restrictions
#print axioms near_descent
end A211384Global
