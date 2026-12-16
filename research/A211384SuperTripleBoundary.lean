import A211384SuperTripleAllUniform

/-!
# A decrease starting at a prime base forces an interior reset
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Boundary
variable {k i : ℕ}

theorem semi_bound (hp : p.Prime) (hq : q.Prime) : M (p*q) ∣ a p*a q := by
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨⟨m,hm⟩,hl⟩ := Nat.mem_properDivisors.mp hd
  have hm₀ : m≠1 := by rintro rfl;omega
  obtain ⟨t,ht,u,hu⟩ := Nat.exists_prime_and_dvd hm₀
  have h : p*q=t*(d*u) := by rw [hm,hu];ring
  rcases ht.dvd_mul.mp (show t∣p*q from ⟨_,h⟩) with h₀|h₀
  · rw [(Nat.prime_dvd_prime_iff_eq ht hp).mp h₀] at h
    exact dvd_mul_of_dvd_right (term_dvd ⟨u,Nat.eq_of_mul_eq_mul_left hp.pos h⟩) _
  rw [(Nat.prime_dvd_prime_iff_eq ht hq).mp h₀,mul_comm p q] at h
  exact dvd_mul_of_dvd_left (term_dvd ⟨u,Nat.eq_of_mul_eq_mul_left hq.pos h⟩) _

theorem smooth_end (hp : p.Prime) (hq : q.Prime) (hq' : 3≤q) :
    a (p*q) ≤ (1+a p)*a (p*q-1) := by
  have ht := Nat.mul_le_mul_right q hp.two_le
  have h := semi_bound hp hq
  have h₀ := Nat.le_of_dvd (Nat.mul_pos (apos hp.pos) (apos hq.pos)) h
  have h₁ := increasing.monotone (show q≤p*q-1 by omega)
  have h₂ : a (p*q)=(a (p*q-1)/M (p*q)+1)*M (p*q) := recurrence _ (by omega)
  rw [add_mul,one_mul] at h₂ ⊢
  have h₃ := Nat.div_mul_le_self (a (p*q-1)) (M (p*q))
  have h₄ := Nat.mul_le_mul_left (a p) h₁
  omega

theorem previous (hc : 2≤C) (hx : x.Prime) (hd : d.Prime) (hd' : 3≤d)
    (hx' : 1+a x≤C) (ht : 0<t) (hu : t<d)
    (he : ∀ i, x*t < i → i<x*d → ¬Reset C i) :
    a (x*d) ≤ C^(x*(d-t))*a (x*t) := by
  apply no_reset hc hx.one_lt ht hu.le
  intro i hi hl
  rcases hl.eq_or_lt with h|h
  · subst i
    rintro ⟨_,h₁,h₂⟩
    have h₃ := (smooth_end hx hd hd').trans (Nat.mul_le_mul_right _ hx')
    omega
  exact he i hi h

def Interior (x y C d t : ℕ) : Prop :=
  ∃ i, Reset C i ∧ (x*t < i ∧ i<x*d ∨ y*t < i ∧ i<y*d)

theorem inside (hc : 2≤C) (hx : x.Prime) (hy : y.Prime) (hd : d.Prime) (hd' : 3≤d)
    (hx' : 1+a x≤C) (hy' : 1+a y≤C) (ht : 0<t) (hu : t<d) (hk : d≤t+k)
    (hl : Loss x y (B*(C^(max x y*k))^2) d) (hb : ¬Loss x y B t) :
    Interior x y C d t := by
  by_contra he
  rcases spike hd.pos hy.pos ht hu.le hb hl with h|h
  · exact h.not_ge ((previous hc hx hd hd' hx' ht hu
      (fun i hh hh' h₁ => he ⟨i,h₁,.inl ⟨hh,hh'⟩⟩)).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
          (Nat.mul_le_mul (le_max_left ..) (by omega)))))
  exact h.not_ge ((previous hc hy hd hd' hy' ht hu
    (fun i hh hh' h₁ => he ⟨i,h₁,.inr ⟨hh,hh'⟩⟩)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul (le_max_right ..) (by omega)))))

end Boundary

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Boundary.smooth_end
#print axioms SuperGrowth.Triple.Boundary.inside
