import A211384GreedyBlock

/-!
# Two arbitrary divisors and two independent earlier indices

Suppose x,y divide a bad n and xy≤n. For t<x and z<y put
D=a(x)−a(t), E=a(y)−a(z), C=gcd(a(x),a(y)) and
H=a(n)/lcm(a(x),a(y)). Every common factor b of a(t), a(z),
a(n−1) gives HDE ≡ C mod b.

If gcd(a(t),a(y))≤DE and E≥2, the earlier multiple ty
forces HDE>C, hence HDE≥C+b. Neither t nor z need divide n−1.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n x y t z b H : ℕ}

private theorem sub_mod {x y b : ℕ} (h : y≤x) (hd : b∣y) :
    x-y ≡ x [MOD b] := by
  apply (Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr
  rwa [Nat.sub_sub_self h]

theorem corner_residue (hu : Bad n) (ht : t<x) (hz : z<y)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a t) (hd : b∣a z) :
    (a x-a t)*(a y-a z)*H ≡ (a x).gcd (a y) [MOD b] := by
  have h₀ := ((sub_mod (increasing ht).le hc).mul (sub_mod (increasing hz).le hd)).mul_right H
  have h₁ := (hb.modEq_zero_nat.add_right 1).mul_left ((a x).gcd (a y))
  rw [←hu.2.2.2.2,ha,←mul_assoc,Nat.gcd_mul_lcm,zero_add,mul_one] at h₁
  exact h₀.trans h₁

theorem corner_floor (ht₀ : 0<t) (ht : t<x) (hy : 0<y)
    (hxy : x*y≤n) (hd : y∣n) :
    let g := (a t).gcd (a y)
    a t*a y + g*a y ≤ g*a n := by
  intro g
  have h₀ := increasing ((Nat.mul_lt_mul_of_pos_right ht hy).trans_le hxy)
  have h₁ : a y∣a n-a (t*y) := Nat.dvd_sub (term_dvd hd) (term_dvd (dvd_mul_left ..))
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) h₁
  have h₃ := Nat.mul_le_mul_left g (by omega : a (t*y)+a y≤a n)
  rw [mul_add] at h₃
  have h₄ := Nat.le_of_dvd (pos (t*y) (Nat.mul_pos ht₀ hy))
    (Nat.lcm_dvd (term_dvd (dvd_mul_right t y)) (term_dvd (dvd_mul_left y t)))
  have h₅ := Nat.mul_le_mul_left ((a t).gcd (a y)) h₄
  rw [Nat.gcd_mul_lcm] at h₅
  exact (Nat.add_le_add_right h₅ _).trans h₃

private theorem strict {A X Y T g D E : ℕ} (hy : 0<Y)
    (h : T*Y+g*Y≤g*A) (h₀ : Y≤A) (hd : T+D=X)
    (hD : 0<D) (hE : 2≤E) (hg : g≤D*E) :
    X*Y<D*E*A := by
  have h₁ := Nat.mul_le_mul_right (A-Y) hg
  rw [Nat.mul_sub,Nat.mul_sub] at h₁
  have h₂ := Nat.mul_le_mul_left D hE
  have h₃ := Nat.mul_lt_mul_of_pos_right (show D<D*E by omega) hy
  have h₄ := Nat.mul_le_mul_left (D*E) h₀
  rw [←hd,add_mul]
  omega

theorem corner_bound (hu : Bad n) (ht₀ : 0<t) (ht : t<x) (hz : z<y)
    (hxy : x*y≤n) (hd : y∣n) (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a t) (he : b∣a z)
    (hg : (a t).gcd (a y)≤(a x-a t)*(a y-a z)) (hE : 2≤a y-a z) :
    (a x).gcd (a y)+b≤(a x-a t)*(a y-a z)*H := by
  have h₀ := hu.1
  have h₁ := corner_floor ht₀ ht (by omega) hxy hd
  have h₂ := strict (pos y (by omega)) h₁
    (increasing.monotone (Nat.le_of_dvd (by omega) hd))
    (Nat.add_sub_of_le (increasing ht).le) (Nat.sub_pos_of_lt (increasing ht)) hE hg
  rw [ha,← Nat.gcd_mul_lcm (a x) (a y),mul_comm _ H,←mul_assoc] at h₂
  have h₃ := Nat.lt_of_mul_lt_mul_right h₂
  have h₄ := corner_residue hu ht hz ha hb hc he
  have h₅ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₃) ((Nat.modEq_iff_dvd' h₃.le).mp h₄.symm)
  omega

theorem corner_descent (hu : Bad n) (ht₀ : 2≤t) (ht : t<x) (hz₀ : 2≤z) (hz : z<y)
    (hy : 26≤y) (hY : ¬y.Prime) (hxy : x*y≤n) (hd : y∣n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a t) (he : b∣a z)
    (hg : (a t).gcd (a y)≤2*(a x-a t))
    (hs : cost t (x-t)*cost z (y-z)*H < (a x).gcd (a y)+b) :
    y=z+1 ∧ Bad y ∧ Earlier n := by
  have h₀ := increasing hz
  have h₁ : a y=a z+1 := by
    by_contra! h
    have h₂ := Nat.mul_le_mul_left (a x-a t) (show 2≤a y-a z by omega)
    rw [mul_comm _ 2] at h₂
    have h₃ := corner_bound hu (by omega) ht hz hxy hd ha hb hc he (hg.trans h₂) (by omega)
    have h₄ := cost_bound ht₀ (x-t)
    have h₅ := cost_bound hz₀ (y-z)
    rw [Nat.add_sub_of_le ht.le] at h₄
    rw [Nat.add_sub_of_le hz.le] at h₅
    exact hs.not_ge (h₃.trans (Nat.mul_le_mul_right H (Nat.mul_le_mul (by omega) (by omega))))
  have h₂ : y=z+1 := by
    by_contra! hh
    have := increasing (show z<z+1 by omega)
    have := increasing (show z+1<y by omega)
    omega
  have h₃ : Bad y := ⟨by omega,hY,by omega,by omega,by rwa [show y-1=z by omega]⟩
  have h₄ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₄
  exact ⟨h₂,h₃,y,h₄.trans_le hxy,h₃⟩

#print axioms corner_residue
#print axioms corner_bound
#print axioms corner_descent
end A211384Global
