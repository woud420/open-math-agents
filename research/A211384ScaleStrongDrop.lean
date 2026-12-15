import A211384ScalePrimeDrop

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

theorem Threshold.composite_prime_pair (h : Threshold x y P) (hP : 1<P)
    (hp : m.Prime) (hd : m∣x) :
    ∃ p z, p.Prime ∧ p∣y ∧ z∣x*y ∧ 1<z ∧ m*p*z∣x*y ∧
      a (m*p*z)*a z<a (m*z)*a (p*z) := by
  obtain ⟨p,r,hp',hr,h₀⟩ := h.prime_drop hp hd
  have hx := Nat.mul_div_cancel' hd
  have hz : 0<x/m*r := Nat.mul_pos
    (Nat.pos_of_mul_pos_left (show 0<m*(x/m) by rw [hx];exact h.left))
    (Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hr h.right))
  have h₀' := (h.dropAt hP).composite.2
  have h₁' : 1<x/m := by
    have hh : 0<x/m := Nat.pos_of_mul_pos_right hz
    by_contra! he
    rw [show x/m=1 by omega,mul_one] at hx
    exact h₀' (hx ▸ hp)
  have h₂' : 1<x/m*r := h₁'.trans_le
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hz))
  let z := x/m*r
  have h₁ : m*p*z∣x*y := by
    rw [show m*p*z=m*(x/m)*(p*r) by unfold z;ring,hx]
    exact Nat.mul_dvd_mul dvd_rfl hr
  refine ⟨p,z,hp',(dvd_mul_right p r).trans hr,(dvd_mul_left ..).trans h₁,h₂',h₁,?_⟩
  change mult m (z*p)<mult m z at h₀
  rw [mul_comm z p] at h₀
  rw [mul_assoc m p z,mult_eq m (p*z),mult_eq m z,mul_right_comm (mult m z)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h₀
    (pos _ (Nat.mul_pos hp'.pos hz))) (pos _ hz)

def StrongPrimeDrop (n : ℕ) : Prop :=
  ∃ p q z, p.Prime ∧ q.Prime ∧ 1<z ∧ p*q*z<n ∧
    (p≠2 ∨ q≠2 ∨ ∃ r : ℕ, z=2^r) ∧ a (p*q*z)*a z<a (p*z)*a (q*z)

theorem Threshold.strong_obstruction (h : Threshold x y P) (hp : 1<P) (hl : x*y<n) :
    StrongPrimeDrop n := by
  have h₀ := Nat.mul_pos h.left h.right
  by_cases hx : ∃ p : ℕ, p.Prime ∧ p∣x ∧ p≠2
  · obtain ⟨p,hp',hd,he⟩ := hx
    obtain ⟨q,z,hq,_,_,hz,hd',hh⟩ := h.composite_prime_pair hp hp' hd
    exact ⟨p,q,z,hp',hq,hz,(Nat.le_of_dvd h₀ hd').trans_lt hl,.inl he,hh⟩
  by_cases hy : ∃ p : ℕ, p.Prime ∧ p∣y ∧ p≠2
  · obtain ⟨p,hp',hd,he⟩ := hy
    obtain ⟨q,z,hq,_,_,hz,hd',hh⟩ := h.symm.composite_prime_pair hp hp' hd
    rw [mul_comm y x] at hd'
    exact ⟨p,q,z,hp',hq,hz,(Nat.le_of_dvd h₀ hd').trans_lt hl,.inl he,hh⟩
  have h₁ := h.toBelow.two hp.le
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show x≠1 by omega)
  obtain ⟨q,z,hq,_,hz',hz,hd',hh⟩ := h.composite_prime_pair hp hp' hd
  have h₂ : z=2^z.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (show z≠0 by omega)
    intro r hr hdr
    by_contra he
    rcases hr.dvd_mul.mp (hdr.trans hz') with h'|h'
    · exact hx ⟨r,hr,h',he⟩
    exact hy ⟨r,hr,h',he⟩
  exact ⟨p,q,z,hp',hq,hz,(Nat.le_of_dvd h₀ hd').trans_lt hl,
    .inr (.inr ⟨_,h₂⟩),hh⟩

theorem strong_drop_descent (hu : Bad n) (hx : 2≤x) (hy : 26≤y) (hc : ¬y.Prime)
    (ht : t<x) (hz : z<y) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (h₁ : b∣a t) (h₂ : b∣a z)
    (hs : (a x-a t)*(a y-a z)*H<(a x).gcd (a y)+b)
    (hcheck : ¬StrongPrimeDrop n) :
    Bad y ∧ Earlier n := by
  rcases corner_drop hu hx hy hc ht hz hxy ha hb h₁ h₂ hs with h|⟨hp,u,v,hu,hv,hth,_⟩
  · exact h
  have h₀ := (Nat.mul_lt_mul_of_pos_right hu hth.right).trans_le (Nat.mul_le_mul_left x hv.le)
  exact (hcheck (hth.strong_obstruction hp (h₀.trans_le hxy))).elim

end A211384Global
#print axioms A211384Global.Threshold.composite_prime_pair
#print axioms A211384Global.strong_drop_descent
