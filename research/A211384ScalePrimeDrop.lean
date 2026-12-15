import A211384ScaleHalf

/-!
# Reduction to prime dilations

Given an exceptional pair below n, a minimal threshold pair forces a
strict drop Q_p(qd)<Q_p(d) below n, for primes p and q. Either the
primes are not both 2, or d is a power of 2. In particular the test
does not depend on drops of Q₂ at general doubled indices.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 900000

variable {x y u v P m k d e n t z b H : ℕ}

theorem local_drop (hv : 0<v) (hh : mult m (d*v)<mult m d) :
    ∃ p r, p.Prime ∧ p*r∣v ∧ mult m (d*r*p)<mult m (d*r) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    have hv' : v≠1 := by rintro rfl;rw [mul_one] at hh;omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hv'
    obtain ⟨r,hr⟩ := hd
    have hr₀ : 0<r := Nat.pos_of_mul_pos_left (hr ▸ hv)
    have hr' : r<v := by rw [hr];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hr₀
    rcases lt_or_ge (mult m (d*r)) (mult m d) with h|h
    · obtain ⟨p',r',hp',hd',hh'⟩ := ih r hr' hr₀ h
      exact ⟨p',r',hp',hd'.trans (by rw [hr];exact dvd_mul_left ..),hh'⟩
    refine ⟨p,r,hp,dvd_of_eq hr.symm,?_⟩
    rw [hr,mul_comm p r,←mul_assoc] at hh
    exact hh.trans_le h

theorem Threshold.prime_drop (h : Threshold x y P)
    (hp : m.Prime) (hd : m∣x) :
    ∃ p r, p.Prime ∧ p*r∣y ∧
      mult m (x/m*r*p)<mult m (x/m*r) := by
  exact local_drop h.right (h.drop (Nat.mul_div_cancel' hd).symm hp.two_le)

theorem Threshold.prime_pair (h : Threshold x y P)
    (hp : m.Prime) (hd : m∣x) :
    ∃ p z, p.Prime ∧ p∣y ∧ z∣x*y ∧ 0<z ∧ m*p*z∣x*y ∧
      a (m*p*z)*a z<a (m*z)*a (p*z) := by
  obtain ⟨p,r,hp',hr,h₀⟩ := h.prime_drop hp hd
  have hx := Nat.mul_div_cancel' hd
  have hz : 0<x/m*r := Nat.mul_pos
    (Nat.pos_of_mul_pos_left (show 0<m*(x/m) by rw [hx];exact h.left))
    (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hr h.right))
  let z := x/m*r
  have h₁ : m*p*z∣x*y := by
    rw [show m*p*z=m*(x/m)*(p*r) by unfold z;ring,hx]
    exact Nat.mul_dvd_mul dvd_rfl hr
  refine ⟨p,z,hp',(dvd_mul_right p r).trans hr,(dvd_mul_left ..).trans h₁,hz,h₁,?_⟩
  change mult m (z*p)<mult m z at h₀
  rw [mul_comm z p] at h₀
  rw [mul_assoc m p z,mult_eq m (p*z),mult_eq m z,mul_right_comm (mult m z)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h₀
    (pos _ (Nat.mul_pos hp'.pos hz))) (pos _ hz)

def PrimeDrop (n : ℕ) : Prop :=
  ∃ p q z, p.Prime ∧ q.Prime ∧ 0<z ∧ p*q*z<n ∧
    (p≠2 ∨ q≠2 ∨ ∃ r : ℕ, z=2^r) ∧ a (p*q*z)*a z<a (p*z)*a (q*z)

theorem Threshold.obstruction (h : Threshold x y P) (hp : 1<P) (hl : x*y<n) :
    PrimeDrop n := by
  have h₀ := Nat.mul_pos h.left h.right
  by_cases hx : ∃ p : ℕ, p.Prime ∧ p∣x ∧ p≠2
  · obtain ⟨p,hp',hd,he⟩ := hx
    obtain ⟨q,z,hq,_,_,hz,hd',hh⟩ := h.prime_pair hp' hd
    exact ⟨p,q,z,hp',hq,hz,(Nat.le_of_dvd h₀ hd').trans_lt hl,.inl he,hh⟩
  by_cases hy : ∃ p : ℕ, p.Prime ∧ p∣y ∧ p≠2
  · obtain ⟨p,hp',hd,he⟩ := hy
    obtain ⟨q,z,hq,_,_,hz,hd',hh⟩ := h.symm.prime_pair hp' hd
    rw [mul_comm y x] at hd'
    exact ⟨p,q,z,hp',hq,hz,(Nat.le_of_dvd h₀ hd').trans_lt hl,.inl he,hh⟩
  have h₁ := h.toBelow.two hp.le
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show x≠1 by omega)
  obtain ⟨q,z,hq,_,hz',hz,hd',hh⟩ := h.prime_pair hp' hd
  have h₂ : z=2^z.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hz.ne'
    intro r hr hdr
    by_contra he
    rcases hr.dvd_mul.mp (hdr.trans hz') with h'|h'
    · exact hx ⟨r,hr,h',he⟩
    exact hy ⟨r,hr,h',he⟩
  exact ⟨p,q,z,hp',hq,hz,(Nat.le_of_dvd h₀ hd').trans_lt hl,
    .inr (.inr ⟨_,h₂⟩),hh⟩

theorem prime_drop_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : ¬PrimeDrop n) :
    Bad y ∧ Earlier n := by
  rcases corner_drop hu hx hy hc ht hz hxy ha hb h₁ h₂ hs with h|⟨hp,u,v,hu,hv,hth,_⟩
  · exact h
  have h₀ := (Nat.mul_lt_mul_of_pos_right hu hth.right).trans_le (Nat.mul_le_mul_left x hv.le)
  exact (hcheck (hth.obstruction hp (h₀.trans_le hxy))).elim

end A211384Global
#print axioms A211384Global.Threshold.prime_pair
#print axioms A211384Global.prime_drop_descent
