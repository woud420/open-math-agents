import A211384Track22OriginCornerPower

/-!
# Incomparability of the supplying indices for distinct side primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_link_left (hp : 1<p) (hq : 1<q) (hi : 0< i) (hj : 0<j)
    (hz : 0<z) (h₂ : j∣z) (ht : 1<t) (hd : t∣cornerRaw p q z i j) :
    ¬a (p*i)∣a z := by
  intro hb
  have hv := in_modulus hp (Nat.mul_pos (by omega : 0<q) hz)
  rw [←Nat.mul_assoc p] at hv
  have hg : cornerRaw p q z i j∣1 := by
    apply (residual_spec (Nat.mul_pos (positive (Nat.mul_pos (by omega : 0<p) hi))
      (positive (Nat.mul_pos (by omega : 0<q) hj)))).mpr
    rw [Nat.one_mul]
    exact Nat.mul_dvd_mul hb (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ h₂)) hv)
  have := Nat.eq_one_of_dvd_one (Nat.dvd_trans hd hg)
  omega

theorem corner_link_swap (p q z i j : Nat) :
    cornerRaw p q z i j=cornerRaw q p z j i := by
  rw [cornerRaw,cornerRaw,Nat.mul_comm p q,Nat.mul_comm (a (p*i))]

theorem corner_link_dvd (hp : IsPrime p) (hq : IsPrime q) (hne : p≠q)
    (hi : 0< i) (h₁ : i∣z) (h₂ : j∣z) (hl : p*i∣q*j) : p*i∣z := by
  have hp' := hp.large
  have hh := hp.coprime_of_not_dvd (fun hv=>hne ((hq.factors p hv).resolve_left (by omega)))
  have hv := Nat.dvd_trans hl (Nat.mul_dvd_mul_left q h₂)
  obtain ⟨d,he⟩ := h₁
  rw [he,Nat.mul_comm i d,←Nat.mul_assoc] at hv
  rw [he,Nat.mul_comm i d]
  exact Nat.mul_dvd_mul_right (hh.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hi hv)) _

theorem corner_link_sep (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hne : p≠q)
    (hi : 0< i) (hj : 0<j) (h₁ : i∣z) (h₂ : j∣z) (ht : 1<t)
    (hd : t∣cornerRaw p q z i j) : ¬p*i∣q*j ∧ ¬q*j∣p*i := by
  refine ⟨fun hl=>corner_link_left hp.large hq.large hi hj hz h₂ ht hd
    (divides (corner_link_dvd hp hq hne hi h₁ h₂ hl)),?_⟩
  rw [corner_link_swap] at hd
  exact fun hl=>corner_link_left hq.large hp.large hj hi hz h₁ ht hd
    (divides (corner_link_dvd hq hp (Ne.symm hne) hj h₂ h₁ hl))

end A211384Rounding
#print axioms A211384Rounding.corner_link_left
#print axioms A211384Rounding.corner_link_swap
#print axioms A211384Rounding.corner_link_dvd
#print axioms A211384Rounding.corner_link_sep
