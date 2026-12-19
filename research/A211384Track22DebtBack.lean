import A211384Track22PrimeMany

/-!
# An entire denominator at a repeated pair is bounded by earlier denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem loss_pos (hp : 0<p) (hz : 0<z) : 0<lossDiv p q z := by
  have hh := residual_mul (Q p z) (Q p (q*z))
  exact Nat.pos_of_mul_pos_right (by rw [hh];exact q_pos hp hz :
    0<residual (Q p z) (Q p (q*z))*Nat.gcd (Q p z) (Q p (q*z)))

theorem missing_prime (hu : 0<u) (hn : ¬u∣b) :
    ∃ t, IsPrime t ∧ t∣u ∧ ∀ c, Nat.Coprime t c → ¬u∣c*b := by
  have hh := residual_mul u b
  have hv : 1<residual u b := by
    have h₁ := Nat.pos_of_mul_pos_right (by omega : 0<residual u b*Nat.gcd u b)
    have h₂ : residual u b≠1 := by
      intro he
      rw [he,Nat.one_mul] at hh
      exact hn (hh ▸ Nat.gcd_dvd_right u b)
    omega
  obtain ⟨t,ht,hd⟩ := prime_factor hv
  refine ⟨t,ht,Nat.dvd_trans hd (residual_dvd ..),?_⟩
  intro c hc hi
  have h₁ := Nat.dvd_trans hd ((residual_spec hu).mpr hi)
  have h₂ := hc.dvd_of_dvd_mul_left (by rw [Nat.mul_one];exact h₁ : t∣c*1)
  have := Nat.eq_one_of_dvd_one h₂
  have := ht.large
  omega

theorem escape_clean (hp : IsPrime p) (hz : 1<z) (hc : ¬IsPrime z)
    (he : a (p*z)=modulus (p*z)) (ht : IsPrime t) (hd : t∣Q p z) :
    ∃ r x, IsPrime r ∧ r≠p ∧ z=r*x ∧ 1<x ∧ Nat.Coprime t (Q r (p*x)) := by
  obtain ⟨r,x,hr,hn,h₁,hx,hh⟩ := reset_escape hp hz hc he ht.large hd
  subst z
  rw [←delete_quot hp.large hr.large hx] at hd
  exact ⟨r,x,hr,hn,rfl,hx,reverse_coprime hp.large hr.large hx ht
    ((ht.coprime_of_not_dvd hh).dvd_of_dvd_mul_right hd) hh⟩

theorem square_denominator (hp : IsPrime p) (hz : 1<z) (hc : ¬IsPrime z)
    (he : a (p*z)=modulus (p*z))
    (hb : ∀ r x, IsPrime r → r≠p → z=r*x → lossDiv p p x∣b) :
    lossDiv p p z∣b := by
  have hv := hp.large
  apply Classical.byContradiction
  intro hn
  obtain ⟨t,ht,hd,hu⟩ := missing_prime
    (loss_pos (by omega : 0<p) (by omega : 0<z)) hn
  obtain ⟨r,x,hr,h₁,hh,hx,hs⟩ :=
    escape_clean hp hz hc he ht (Nat.dvd_trans hd (residual_dvd ..))
  subst z
  exact hu _ (hs.mul_right hs) (Nat.dvd_trans (loss_delete (by omega) (by omega)
    (by have := hr.large;omega) (by omega)) (Nat.mul_dvd_mul_left _ (hb r x hr h₁ rfl)))

end A211384Rounding
#print axioms A211384Rounding.loss_pos
#print axioms A211384Rounding.missing_prime
#print axioms A211384Rounding.escape_clean
#print axioms A211384Rounding.square_denominator
