import A211384GlobalSplit

/-!
# An upper bound for every prime power in an exceptional term

If Y=a(y) has a prime power factor with cofactor c, then Y cannot have
two coprime divisors both exceeding c. Hence any exceptional short product
with E>1 requires E≤c for every such cofactor. The conclusion E=1
still gives descent directly for c=1.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {x y n H b c p m : ℕ}

theorem splitTerm.cofactor {Y E : ℕ} (h : splitTerm Y E) (hp : p.Prime)
    (hy : Y=p^m*c) (hc : 0<c) : E≤c := by
  obtain ⟨u,v,hu,hv,hcop,hd⟩ := h
  rw [hy] at hd
  have h₀ : ¬p∣u ∨ ¬p∣v :=
    or_iff_not_imp_left.mpr fun hu hv => hp.ne_one
      (Nat.eq_one_of_dvd_coprimes hcop (not_not.mp hu) hv)
  rcases h₀ with h₀|h₀
  · have h₁ := (hp.coprime_iff_not_dvd.mpr h₀).symm.pow_right m
    exact hu.trans (Nat.le_of_dvd hc (h₁.dvd_of_dvd_mul_left ((dvd_mul_right u v).trans hd)))
  have h₁ := (hp.coprime_iff_not_dvd.mpr h₀).symm.pow_right m
  exact hv.le.trans (Nat.le_of_dvd hc (h₁.dvd_of_dvd_mul_left ((dvd_mul_left v u).trans hd)))

theorem cofactor_bound {t z : ℕ} (ht₀ : 0<t) (ht : t<x) (hz : z<y)
    (hxy : x*y≤n) (hx : x∣n) (hd : y∣n)
    (hs : (a x-a t)*(a y-a z)*a n≤a x*a y)
    (hp : p.Prime) (hy : a y=p^m*c) : a y-a z≤c := by
  have hc : 0<c := Nat.pos_of_mul_pos_left (by rw [←hy];exact pos _ (by omega) : 0<p^m*c)
  by_cases hE : 2≤a y-a z
  · exact (small_product_split ht₀ ht hz hxy hx hd hE hs).cofactor hp hy hc
  omega

theorem short_cofactor (hu : Bad n) (hx₀ : 2≤x) (hy₀ : 2≤y)
    (hx : x∣n) (hd : y∣n) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a (x-1)) (he : b∣a (y-1))
    (hs : (a x-a (x-1))*(a y-a (y-1))*H < (a x).gcd (a y)+b)
    (hp : p.Prime) (hy : a y=p^m*c) : a y-a (y-1)≤c := by
  apply cofactor_bound (by omega : 0<x-1) (by omega) (by omega) hxy hx hd _ hp hy
  have h₁ := corner_residue hu (by omega : x-1<x) (by omega : y-1<y) ha hb hc he
  have h₂ : (a x-a (x-1))*(a y-a (y-1))*H ≤ (a x).gcd (a y) := by
    by_contra! hh
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp h₁.symm)
    omega
  rw [ha,mul_comm _ H,←mul_assoc,←Nat.gcd_mul_lcm (a x) (a y)]
  exact Nat.mul_le_mul_right _ h₂

theorem power_jump_bound (hu : Bad n) (hx₀ : 2≤x) (hy₀ : 2≤y)
    (hx : x∣n) (hd : y∣n) (hxy : x*y≤n)
    (ha : a n=(a x).lcm (a y)*H)
    (hb : b∣a (n-1)) (hc : b∣a (x-1)) (he : b∣a (y-1))
    (hs : (a x-a (x-1))*(a y-a (y-1))*H < (a x).gcd (a y)+b)
    (hp : p.Prime) (hy : p^m∣a y) :
    p^m*(a y-a (y-1))≤a y := by
  obtain ⟨c,hc'⟩ := hy
  have h₀ := short_cofactor hu hx₀ hy₀ hx hd hxy ha hb hc he hs hp hc'
  exact (Nat.mul_le_mul_left _ h₀).trans_eq hc'.symm

#print axioms cofactor_bound
#print axioms short_cofactor
#print axioms power_jump_bound
end A211384Global
