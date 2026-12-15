import A211384GlobalSmallProduct

/-!
# Two large coprime factors in the exceptional product case

Write D=a(x)−a(x−1) and E=a(y)−a(y−1).
Assume a(n)DE≤a(x)a(y) and E>1. The two gcds of a(y) against
a(x−1) and a(x) exceed DE or reach it respectively, whereas their
common factor is at most D. Dividing both gcds by their common
factor leaves coprime divisors of a(y), one at least E and one
strictly larger than E. In particular a(y) cannot be a prime power.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000

variable {x y n H b : ℕ}

def splitTerm (Y E : ℕ) : Prop :=
  ∃ u v : ℕ, E≤u ∧ E<v ∧ u.Coprime v ∧ u*v∣Y

private theorem split {X Y T E : ℕ} (ht : T<X) (hy : 0<Y)
    (h₀ : (X-T)*E≤X.gcd Y) (h₁ : (X-T)*E<T.gcd Y) :
    splitTerm Y E := by
  let c := X.gcd Y
  let g := T.gcd Y
  let d := c.gcd g
  have hd : 0<d := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ hy)
  have h₂ : d∣X-T :=
    Nat.dvd_sub ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))
      ((Nat.gcd_dvd_right ..).trans (Nat.gcd_dvd_left ..))
  have h₃ := Nat.mul_le_mul_right E (Nat.le_of_dvd (Nat.sub_pos_of_lt ht) h₂)
  have h₄ : d∣c := Nat.gcd_dvd_left ..
  have h₅ : d∣g := Nat.gcd_dvd_right ..
  have h₆ := Nat.coprime_div_gcd_div_gcd hd
  refine ⟨c/d,g/d,?_,?_,h₆,h₆.mul_dvd_of_dvd_of_dvd
    ((Nat.div_dvd_of_dvd h₄).trans (Nat.gcd_dvd_right ..))
    ((Nat.div_dvd_of_dvd h₅).trans (Nat.gcd_dvd_right ..))⟩
  · apply Nat.le_of_mul_le_mul_left _ hd
    rw [Nat.mul_div_cancel' h₄]
    exact h₃.trans h₀
  apply Nat.lt_of_mul_lt_mul_left (a:=d)
  rw [Nat.mul_div_cancel' h₅]
  exact h₃.trans_lt h₁

theorem small_product_split {t z : ℕ}
    (ht₀ : 0<t) (ht : t<x) (hz : z<y)
    (hxy : x*y≤n) (hx : x∣n) (hd : y∣n) (hE : 2≤a y-a z)
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y) :
    splitTerm (a y) (a y-a z) := by
  have h₀ := small_product_gcd ht₀ ht hz hxy hd hE hs
  have h₁ := Nat.le_of_dvd (pos n (by nlinarith))
    (Nat.lcm_dvd (term_dvd hx) (term_dvd hd))
  have h₂ := (Nat.mul_le_mul_left _ h₁).trans hs
  rw [←Nat.gcd_mul_lcm (a x) (a y)] at h₂
  exact split (increasing ht) (pos _ (by omega))
    (Nat.le_of_mul_le_mul_right h₂ (Nat.lcm_pos (pos _ (by omega)) (pos _ (by omega)))) h₀

theorem no_split_power {p m Y E : ℕ} (hp : p.Prime) (h : Y=p^m) (he : 2≤E) :
    ¬splitTerm Y E := by
  rintro ⟨u,v,hu,hv,hc,hd⟩
  rw [h] at hd
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp ((dvd_mul_right u v).trans hd)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp ((dvd_mul_left v u).trans hd)
  have hi' : 1≤ i := by
    by_contra! hh
    rw [show i=0 by omega,pow_zero] at hi
    omega
  have hj' : 1≤j := by
    by_contra! hh
    rw [show j=0 by omega,pow_zero] at hj
    omega
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc
    (by rw [hi];simpa using pow_dvd_pow p hi')
    (by rw [hj];simpa using pow_dvd_pow p hj'))

theorem power_corner_descent {p m : ℕ} (hu : Bad n) (hx₀ : 3≤x) (hy : 26≤y)
    (hY : ¬y.Prime) (hx : x∣n) (hd : y∣n) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a (x-1)) (he : b∣a (y-1))
    (hs : M x*M y*H < (a x).gcd (a y)+b)
    (hp : p.Prime) (hp' : a y=p^m) :
    Bad y ∧ Earlier n := by
  have ht : x-1<x := by omega
  have hz : y-1<y := by omega
  have h₀ := (Nat.mul_le_mul_right H
    (Nat.mul_le_mul (greedy x hx₀) (greedy y (by omega)))).trans_lt hs
  have h₁ := corner_residue hu ht hz ha hb hc he
  have h₂ : (a x-a (x-1))*(a y-a (y-1))*H ≤ (a x).gcd (a y) := by
    by_contra! hh
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp h₁.symm)
    omega
  have h₃ : (a x-a (x-1))*(a y-a (y-1))*a n ≤ a x*a y := by
    rw [ha,mul_comm _ H,←mul_assoc,←Nat.gcd_mul_lcm (a x) (a y)]
    exact Nat.mul_le_mul_right _ h₂
  have h₄ : a y=a (y-1)+1 := by
    by_contra! hh
    have := increasing hz
    exact no_split_power hp hp' (by omega)
      (small_product_split (by omega) ht hz hxy hx hd (by omega) h₃)
  have h₅ : Bad y := ⟨by omega,hY,by omega,by omega,h₄⟩
  have h₆ := Nat.mul_lt_mul_of_pos_right (show 1<x by omega) (show 0<y by omega)
  rw [one_mul] at h₆
  exact ⟨h₅,y,h₆.trans_le hxy,h₅⟩

#print axioms small_product_split
#print axioms no_split_power
#print axioms power_corner_descent
end A211384Global
