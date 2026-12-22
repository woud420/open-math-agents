import A211384Track22FinitePowerTest

/-!
# A square with an arbitrary common factor

If a(d) = gR and a(d-1) = g(R-1), equality a(d²) = gR²
forces the same increment g at d². The proof only uses divisibility,
the exact common factor and strict monotonicity.
-/

namespace A211384Rounding.PowerLoss

variable {x d r s i j t u w k n g R : ℕ}

/-- Cancel the shared factor before combining the two divisibilities. -/
theorem join (hg : 0 < g) (hc : Nat.Coprime R t)
    (h₁ : g * R ∣ w) (h₂ : g * t ∣ w) : g * (R * t) ∣ w := by
  obtain ⟨z,hz⟩ := Nat.dvd_trans (Nat.dvd_mul_right _ _) h₁
  rw [hz] at h₁ h₂ ⊢
  exact Nat.mul_dvd_mul_left _ (hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mul_dvd_mul_left hg h₁) (Nat.dvd_of_mul_dvd_mul_left hg h₂))

theorem lower (hd : 1 < d) (hx : 0 < x) (hg : 0 < g)
    (hb : a (d-1) = g * (R-1)) (he : a x = g * t)
    (hc : Nat.Coprime t (R-1)) :
    a x * R ≤ a (x*d) ∧
      (a (x*d) = a x * R → a (x*(d-1)) = a x * (R-1)) := by
  have h₁ := divides (Nat.dvd_mul_right x (d-1))
  have h₂ := divides (Nat.dvd_mul_left (d-1) x)
  rw [he] at h₁
  rw [hb] at h₂
  have hw := join hg hc h₁ h₂
  rw [← Nat.mul_assoc,← he] at hw
  have hp := positive hx
  have hlt := strict_index (Nat.mul_lt_mul_of_pos_left (by omega : d-1 < d) hx)
  have hw' := Nat.le_of_dvd (positive (Nat.mul_pos hx (by omega : 0 < d-1))) hw
  obtain ⟨c,hc'⟩ := divides (Nat.dvd_mul_right x d)
  have hc₀ : R-1 < c := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hw' (hlt.trans_eq hc'))
  refine ⟨by rw [hc']; exact Nat.mul_le_mul_left _ (by omega), ?_⟩
  intro ht
  obtain ⟨f,hf⟩ := divides (Nat.dvd_mul_right x (d-1))
  rw [hf,ht] at hlt
  have := Nat.lt_of_mul_lt_mul_left hlt
  apply Nat.le_antisymm _ hw'
  rw [hf]
  exact Nat.mul_le_mul_left _ (by omega)

theorem sq_step (hd : 1 < d) (hg : 0 < g) (hr : 1 < R)
    (ha : a d = g * R) (hb : a (d-1) = g * (R-1))
    (he : a (d^2) = g * R^2) :
    a (d^2-1) = g * (R^2-1) := by
  have hc : R.Coprime (R-1) := ((Nat.coprime_self_sub_left hr.le).mpr
    (Nat.coprime_one_left _)).symm
  have hmul := (lower hd (by omega : 0 < d) hg hb ha hc).2
    (by rw [← sq,he,ha,sq R,Nat.mul_assoc])
  have hdv : d-1 ∣ d^2-1 := by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one d (show 1 ∣ 2 by decide)
  have hh := divides hdv
  rw [hb] at hh
  obtain ⟨v,hv⟩ := hh
  have hd₀ : d < d*d := by
    simpa using Nat.mul_lt_mul_of_pos_left hd (show 0 < d by omega)
  have hi := strict_index (show d*(d-1) < d^2-1 by
    rw [sq,Nat.mul_sub,Nat.mul_one]
    omega)
  have hj := strict_index (show d^2-1 < d^2 by rw [sq]; omega)
  rw [hmul,ha,hv,Nat.mul_assoc,Nat.mul_comm R (R-1),← Nat.mul_assoc] at hi
  have hR := Nat.lt_of_mul_lt_mul_left hi
  rw [hv,he,Nat.mul_assoc] at hj
  have hupper := Nat.lt_of_mul_lt_mul_left hj
  have hu : v < R+2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (R-1) h
    rw [Nat.mul_add,Nat.sub_mul,Nat.one_mul,Nat.mul_two] at hm
    rw [sq] at hupper
    omega
  rw [hv,show v=R+1 by omega,Nat.mul_assoc]
  congr 1
  rw [Nat.mul_add,Nat.sub_mul,Nat.one_mul,Nat.mul_one,sq]
  have := Nat.le_mul_of_pos_right R (by omega : 0 < R)
  omega

theorem sq_jump (hd : 1 < d) (hg : 0 < g) (hr : 1 < R)
    (ha : a d = g * R) (hb : a (d-1) = g * (R-1))
    (he : a (d^2) = g * R^2) :
    a (d^2) = a (d^2-1) + g := by
  rw [sq_step hd hg hr ha hb he,he,Nat.mul_sub,Nat.mul_one]
  have := Nat.le_mul_of_pos_right g (Nat.pow_pos (n:=2) (by omega : 0 < R))
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.lower
#print axioms A211384Rounding.PowerLoss.sq_jump
