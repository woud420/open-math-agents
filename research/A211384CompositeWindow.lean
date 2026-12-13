import A211384CompositeProduct
import A211384ShiftInterval

/-!
# Mixed products in a neighborhood of the diagonal

For sufficiently large q and positive Q with Q^1601 ≤ q, let p and r
be at most q with q² ≤ Qpr. If r is an odd prime and g is the gcd of
a(p) and a(r−1), then a(pr) beats a(p)a(r)/g by more than q^D a(q).
At a unit step, a strict excess over a(p)a(r) is itself divisible by
a(d) lcm(a(p),a(r)) for every d dividing p−1 and r−1.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {p q r n d : ℕ}

private theorem endpoint (hp : 2≤p) (hr : 3≤r) :
    a p*a (r-1) ≤ (a p).gcd (a (r-1))*a (p*(r-1)) := by
  have h := Nat.lcm_dvd (term_dvd (dvd_mul_right p (r-1)))
    (term_dvd (dvd_mul_left (r-1) p))
  rw [← Nat.gcd_mul_lcm (a p) (a (r-1))]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (pos _ (Nat.mul_pos (by omega) (by omega))) h)

private theorem indexed (h : 2≤p) (_h' : 3≤r) :
    p*r-1-(p-1)=p*(r-1) := by
  rw [Nat.mul_sub,mul_one]
  omega

private theorem scaled {A X Y Z g T q : ℕ} (hq : 3≤q) (ht : 0<T)
    (hx : X≤Y) (hz : Z≤Y) (hy : 0<Y) (hg : 0<g)
    (h₁ : (T*q*Y)^2 < A) : X*Z+g*(T*Y) < g*A := by
  have hY : Y≤T*Y := Nat.le_mul_of_pos_left _ ht
  have h₃ : 2*(T*Y) < T*q*Y := by
    rw [mul_right_comm T q Y,mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left hq (by positivity)
  have h₄ : X*Z+T*Y < A := by
    have h₅ := Nat.pow_le_pow_left h₃.le 2
    nlinarith only [h₁,h₅,Nat.mul_le_mul (hx.trans hY) (hz.trans hY),
      Nat.le_self_pow (by decide : 2≠0) (T*Y)]
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left h₄ hg)
  rw [mul_add]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hg) _

theorem mixed_window (D : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ Q p r : ℕ, 0<Q → Q^1601 ≤ q →
      2≤p → p≤q → r.Prime → 3≤r → r≤q → q^2≤Q*(p*r) →
        let g := (a p).gcd (a (r-1))
        a p*a r+g*(q^D*a q)<g*a (p*r) := by
  filter_upwards [A211384Shift.polynomial_interval (D+1),eventually_ge_atTop 3]
    with q hw hq Q p r hQ hQ' hp hpq hr hr₃ hrq hpr
  let M := p*r-1
  have hm : M+1=p*r := Nat.sub_add_cancel (by have : 0<p := by omega
                                              exact Nat.mul_pos this hr.pos)
  have hm' : M<q^2 := by
    have := Nat.mul_le_mul hpq hrq
    rw [← sq] at this
    omega
  have hqp : q≤Q*p := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<q by omega)
    rw [← sq,mul_assoc]
    exact hpr.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrq))
  have hw' := hw Q M (p-1) hQ hQ' (by rwa [hm]) hm'
    (hqp.trans (by rw [mul_assoc, mul_left_comm 2]
                   exact Nat.mul_le_mul_left Q (by omega)))
  have h₀ := increasing (show M<p*r by omega)
  rw [show M-(p-1)=p*(r-1) from indexed hp hr₃,pow_succ q D] at hw'
  let g := (a p).gcd (a (r-1))
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (pos _ (by omega))
  have hx := increasing.monotone hpq
  have hy := increasing.monotone hrq
  have hY := pos _ (show 0<q by omega)
  have ht := pow_pos (show 0<q by omega) D
  have h₁ := endpoint hp hr₃
  have h₂ := OMA.A211384.prime_increment r hr₃ hr
  have h₃ : 2*(q^D*a q) < q^D*q*a q := by
    rw [mul_right_comm (q^D) q (a q),mul_comm 2]
    exact Nat.mul_lt_mul_of_pos_left hq (by positivity)
  rcases hw' with hw' | hw'
  · exact (scaled hq ht hx hy hY hg hw').trans (Nat.mul_lt_mul_of_pos_left h₀ hg)
  have h₄ := Nat.mul_lt_mul_of_pos_left
    (show a (p*(r-1))+a p+q^D*a q < a (p*r) by
      have := Nat.le_mul_of_pos_left (a q) ht
      omega) hg
  rw [mul_add,mul_add] at h₄
  rw [h₂,mul_add,mul_one]
  have := Nat.le_mul_of_pos_left (a p) hg
  change a p*a (r-1)≤g*_ at h₁
  change _+g*_ < g*_
  omega


private theorem residue {p d : ℕ} (hp : p.Prime) (hp₃ : 3≤p) (hd : d∣p-1) :
    1 ≡ p [MOD d] ∧ 1 ≡ a p [MOD a d] := by
  refine ⟨(Nat.modEq_iff_dvd' hp.one_lt.le).mpr hd,?_⟩
  have h := OMA.A211384.prime_increment p hp₃ hp
  apply (Nat.modEq_iff_dvd' (by omega : 1≤a p)).mpr
  rw [h,Nat.add_sub_cancel]
  exact term_dvd hd

theorem excess (hp : p.Prime) (hp₃ : 3≤p) (hq : q.Prime) (hq₃ : 3≤q)
    (hd : d∣p-1) (hd' : d∣q-1) (hu : a (p*q) = a (p*q-1)+1) :
    (a p).lcm (a q)*a d ∣ a (p*q)-a p*a q := by
  obtain ⟨hp₀,hp₁⟩ := residue hp hp₃ hd
  obtain ⟨hq₀,hq₁⟩ := residue hq hq₃ hd'
  have hd'' := (Nat.modEq_iff_dvd' (show 1≤p*q from Nat.mul_pos hp.pos hq.pos)).mp
    (by simpa using hp₀.mul hq₀ : 1 ≡ p*q [MOD d])
  have h₁ : 1 ≡ a (p*q) [MOD a d] := by
    apply (Nat.modEq_iff_dvd' (by omega : 1≤a (p*q))).mpr
    rw [hu,Nat.add_sub_cancel]
    exact term_dvd hd''
  have h₂ : a p*a q ≡ a (p*q) [MOD a d] :=
    (by simpa using hp₁.mul hq₁ : 1 ≡ a p*a q [MOD a d]).symm.trans h₁
  have hl := Nat.lcm_dvd (term_dvd (dvd_mul_right p q)) (term_dvd (dvd_mul_left q p))
  have h₃ := (disjoint_terms hu (dvd_refl _) hd'').of_dvd_left hl
  apply h₃.mul_dvd_of_dvd_of_dvd
  · exact Nat.dvd_sub hl (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  by_cases h : a p*a q ≤ a (p*q)
  · exact (Nat.modEq_iff_dvd' h).mp h₂
  rw [Nat.sub_eq_zero_of_le (by omega)]
  exact dvd_zero _

theorem mixed_excess :
    ∀ᶠ q : ℕ in atTop, ∀ Q p d : ℕ, 0<Q → Q^1601 ≤ q →
      p.Prime → 3≤p → p≤q → q.Prime → q≤Q*p → d∣p-1 → d∣q-1 →
      a (p*q) = a (p*q-1)+1 →
      ((a p).Coprime (a (q-1)) ∨ (a q).Coprime (a (p-1))) →
        a p*a q+(a p).lcm (a q)*a d ≤ a (p*q) := by
  filter_upwards [mixed_window 0] with q hw Q p d hQ hQ' hp hp₃ hpq hq hqp hd hd' hu hc
  have hq₃ := hp₃.trans hpq
  have h : q^2≤Q*(p*q) := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ hqp
  have hlt : a p*a q<a (p*q) := by
    rcases hc with hc|hc
    · have h₀ := hw Q p q hQ hQ' hp.two_le hpq hq hq₃ le_rfl h
      simp only [hc.gcd_eq_one,one_mul] at h₀
      omega
    have h₀ := hw Q q p hQ hQ' hq.two_le le_rfl hp hp₃ hpq (by rwa [mul_comm q p])
    simp only [hc.gcd_eq_one,one_mul,mul_comm q p,mul_comm (a q) (a p)] at h₀
    omega
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (excess hp hp₃ hq hq₃ hd hd' hu)
  omega

theorem mixed_shifted :
    ∀ᶠ q : ℕ in atTop, ∀ Q p : ℕ, 0<Q → Q^1601 ≤ q →
      p.Prime → 3≤p → p≤q → q.Prime → q≤Q*p → p-1∣q-1 →
      a (p*q) = a (p*q-1)+1 →
        (2*a p-1)*a q ≤ a (p*q) := by
  filter_upwards [mixed_excess] with q hw Q p hQ hQ' hp hp₃ hpq hq hqp hd hu
  have hq₃ := hp₃.trans hpq
  have hc : (a q).Coprime (a (p-1)) := disjoint_terms
    (OMA.A211384.prime_increment q hq₃ hq) (dvd_refl _) hd
  have h := hw Q p (p-1) hQ hQ' hp hp₃ hpq hq hqp (dvd_refl _) hd hu (Or.inr hc)
  have hl : a q ≤ (a p).lcm (a q) :=
    Nat.le_of_dvd (Nat.lcm_pos (pos _ hp.pos) (pos _ hq.pos)) (Nat.dvd_lcm_right ..)
  have hp' := OMA.A211384.prime_increment p hp₃ hp
  rw [show 2*a p-1=a p+a (p-1) by omega,add_mul,mul_comm (a (p-1))]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _).trans h

end A211384Composite

#print axioms A211384Composite.mixed_window
#print axioms A211384Composite.mixed_excess
#print axioms A211384Composite.mixed_shifted
