import A211384Track22ActualShiftChain
import A211384Track22WideChoice

/-!
# A low quotient at every multiple of the larger prime indexed by a divisor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem wide_delete (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ z) (hr : r.Prime) (hl : r < q) (hx : 0 < x)
    (he : r*x = z) : Q p (q*x) < Q p z := by
  subst z
  have hv : p ≠ 2 ∨ r ≠ 2 := ho.imp_right fun hh ht =>
    hh (by rw [ht];exact Nat.dvd_mul_right ..)
  exact hw.strict h (prime_iff.mpr hr) hx hv hl

theorem wide_divisor (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ z) (hq : z < q)
    (hd : x ∣ z) : Q p (q*x) < Q p z := by
  by_cases he : x=z
  · rw [he];exact h.loss
  have hz := h.base
  have hl := Nat.pos_of_dvd_of_pos hd (by omega)
  obtain ⟨d,he'⟩ := hd
  have hh : d ≠ 1 := fun e => he (by rw [he',e,Nat.mul_one])
  have ht := Nat.exists_prime_and_dvd hh
  obtain ⟨r,hr,u,hu⟩ := ht
  have h₁ : r*(u*x)=z := by rw [he',hu];ac_rfl
  have h₂ := Nat.pos_of_mul_pos_left (by omega : 0 < r*(u*x))
  have h₃ := Nat.pos_of_mul_pos_right h₂
  have h₄ := Nat.le_mul_of_pos_right r h₂
  have hf := wide_delete h hw ho hr (by omega) h₂ h₁
  have hx := (lt_index h.pair.right.large hl)
  have := h.pair.right.large
  have hp := h.pair.left.large
  have hg : u*(q*x) < q*z := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left ((lt_index hr.two_le h₂).trans_eq h₁) (by omega)
  have hi := h.before.scale h.pair.left (by omega : 1 < q*x) h₃
    (ho.imp_right fun h' hk => h' (by
      rw [he',hu]
      exact Nat.dvd_trans hk (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..))))
    (by rw [Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_left hg (by omega))
  rw [Nat.mul_left_comm] at hi
  exact hi.trans_lt hf

theorem wide_prime (h : Peak p q z) (hw : Widest p q z)
    (ho : p ≠ 2 ∨ ¬2 ∣ z) (hq : p*z ≤ q) :
    Q p (q-1) ≤ Q p q ∧ Q p q < Q p z := by
  have hp := h.pair.left.large
  have hz := h.base
  have hi := lt_index hp (by omega : 0 < z)
  have hl := wide_divisor h hw ho (by omega) (Nat.one_dvd z)
  rw [Nat.mul_one] at hl
  refine ⟨?_,hl⟩
  by_contra! h'
  have hu := crossing_step (by omega : 0 < p) (by omega : 3 ≤ q)
    (by omega : Q p q + 1 ≤ Q p (q-1)) (by omega)
  have he := prime_step h.pair.right (by omega)
  rw [show a q-a (q-1)=1 by omega,Nat.mul_one] at hu
  have ht := Nat.le_mul_of_pos_right (Q p z) (positive (by omega : 0 < z))
  rw [quot] at ht
  have := ht.trans (term_mono hq)
  have := above hp
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.wide_delete
#print axioms A211384Rounding.LastFall.wide_divisor
#print axioms A211384Rounding.LastFall.wide_prime
