import A211384Track22FiniteGreedyOriginWideBundleProduct

/-!
# A depth bound for multiplier sources above the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_tall_parent (hy : 0<y)
    (ht : Nat.Prime t) (ha : y<2^k*z)
    (he : ∀ d,0<d → d∣y → (a d).factorization t>b → z≤d)
    (hh : b+k*i<(a y).factorization t) :
    ∃ d,d∣y ∧ z≤d ∧ b<(a d).factorization t ∧ t^(i+1)∣multiplier d := by
  induction k generalizing y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at ha
    rw [Nat.zero_mul,Nat.add_zero] at hh
    exact False.elim (Nat.not_lt_of_ge (he y hy (Nat.dvd_refl _) hh) ha)
  | succ k ih =>
    have h₁ : b<(a y).factorization t := by omega
    by_cases hv : t^(i+1)∣multiplier y
    · exact ⟨y,Nat.dvd_refl _,he y hy (Nat.dvd_refl _) h₁,h₁,hv⟩
    rw [ht.pow_dvd_iff_le_factorization (mul_pos_of_step hy).ne'] at hv
    rw [Nat.succ_mul,←multiplier_eq hy,origin_value_mul (mul_pos_of_step hy) (modulus_pos _)] at hh
    obtain ⟨u,hu,hl,hd,h₃⟩ := origin_line_parent hy t (by omega)
    have h₄ : u<2^k*z := by
      obtain ⟨v,hv⟩ := hd
      have h₅ : 2≤v := by
        by_contra! h
        have := Nat.mul_le_mul_left u (show v≤1 by omega)
        rw [Nat.mul_one] at this
        omega
      have h₆ := Nat.mul_le_mul_left u h₅
      rw [Nat.pow_succ',Nat.mul_assoc] at ha
      rw [Nat.mul_comm u 2] at h₆
      omega
    obtain ⟨d,hd',h₅⟩ := ih hu h₄ (fun _ hx hv=>he _ hx (Nat.dvd_trans hv hd)) (by omega)
    exact ⟨d,Nat.dvd_trans hd' hd,h₅⟩

theorem origin_tall_depth (hp : 0<p) (hz : 0<z) :
    p*p*z<2^((p*p).log2+1)*z :=
  Nat.mul_lt_mul_of_pos_right ((Nat.log2_lt (Nat.mul_pos hp hp).ne').mp
    (Nat.lt_succ_self _)) hz

end A211384Rounding
#print axioms A211384Rounding.origin_tall_parent
#print axioms A211384Rounding.origin_tall_depth
