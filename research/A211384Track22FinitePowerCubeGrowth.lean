import A211384Track22FinitePowerCubePrime

/-!
# Restrictions on D in the equality case

At t=S=X^k any divisor h of Z and X−1 divides mD.
In particular this works for the whole gcd of X−1 with
a(p+1). It is always a multiple of three at an odd prime.
-/

namespace A211384Rounding.PowerLoss

variable {p X m k b D h Z : ℕ}

theorem sum_residue (hh : h ∣ X-1) (hx : 1 < X) (m : ℕ) :
    (∑ i ∈ Finset.range m, X^i) ≡ m [MOD h] := by
  have h₁ : X ≡ 1 [MOD h] := (Nat.modEq_sub hx.le).of_dvd hh
  induction m with
  | zero => simp;exact Nat.ModEq.refl _
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h₂ := h₁.pow m
    rw [one_pow] at h₂
    exact ih.add h₂

theorem matched_gcd (hx : 1 < X) (h₁ : h ∣ X-1) (h₂ : h ∣ Z)
    (he : b*Z+X^k = X^m*X^k) (ht : b*D+1 = X*X^k) :
    h ∣ m*D := by
  have hc := ((cop_prev hx).symm.of_dvd_left h₁).pow_right k
  have ha : (X^m-1)*X^k = b*Z := by rw [Nat.sub_mul,Nat.one_mul,←he];omega
  have hb : b*h ∣ X^m-1 := by
    have hh : b.Coprime (X^k) := by
      have h' : (b*D).Coprime (X*X^k) := by rw [←ht,Nat.coprime_self_add_right];simp
      exact h'.of_dvd (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)
    exact (hh.mul_left hc).dvd_of_dvd_mul_right (by
      rw [ha];exact Nat.mul_dvd_mul (dvd_refl _) h₂)
  have hd : X-1 ∣ b*D := by
    rw [show b*D = X^(k+1)-1 by rw [pow_succ',←ht];omega]
    simpa using Nat.pow_sub_one_dvd_pow_sub_one X (Nat.one_dvd (k+1))
  have hh := Nat.dvd_trans (Nat.mul_dvd_mul hd (Nat.dvd_refl h))
    (show b*D*h ∣ (X^m-1)*D by rw [Nat.mul_right_comm b];exact Nat.mul_dvd_mul hb (dvd_refl _))
  have hs := geom_sum_mul_add (X-1) m
  rw [Nat.sub_add_cancel hx.le] at hs
  rw [←hs,Nat.add_sub_cancel,Nat.mul_comm _ (X-1),Nat.mul_assoc] at hh
  exact (((sum_residue h₁ hx m).mul_right D).dvd_iff (Nat.dvd_refl h)).mp
    ((Nat.mul_dvd_mul_iff_left (by omega : 0 < X-1)).mp hh)

theorem neighbor_gcd (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hz : a (p*(p+1)) = a p*Z) (he : b*Z+a p^k = a p^m*a p^k)
    (ht : b*D+1 = a p*a p^k) :
    3 ∣ Nat.gcd (a (p+1)) (a p-1) ∧ Nat.gcd (a (p+1)) (a p-1) ∣ m*D := by
  have hx := hp.one_lt.trans (above hp.one_lt)
  have hl := orbit_even_pred (prime_iff.mpr hp) hp₃
  have h₁ := Nat.gcd_dvd_right (a (p+1)) (a p-1)
  have h₂ := Nat.dvd_trans (Nat.gcd_dvd_left (a (p+1)) (a p-1))
    (divides (Nat.dvd_mul_left (p+1) p))
  rw [hz] at h₂
  refine ⟨?_,matched_gcd hx h₁
    ((cop_prev hx).symm.of_dvd_left h₁ |>.dvd_of_dvd_mul_left h₂) he ht⟩
  rw [prime_step (prime_iff.mpr hp) hp₃,Nat.add_sub_cancel,show 3 = a 2 by decide]
  exact Nat.dvd_gcd (divides (by omega)) (divides hl)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.neighbor_gcd
