import A211384WideArcCurve

/-!
# A simultaneous obstruction from symmetric offsets

Write X−D=a(p−k), X+F=a(p+k) for odd k with k²≤p.
Both divide a((p²−k²)/2), hence also 2(X^e−E) along an exact arc.
If both offsets are small, their e-th powers already determine
the possible integer lifts of 2E from these two residue classes.
-/

namespace A211384Wide
set_option maxHeartbeats 2200000

private theorem small_lift {A B C : ℕ}
    (h : A ≡ B [MOD C]) (ha : A<C) (hb : B<A+2*C) :
    B=A ∨ B=A+C := by
  rcases lt_or_ge B A with h₀|h₀
  · exact .inl (h.eq_of_lt_of_lt ha (h₀.trans ha)).symm
  obtain ⟨d,hd⟩ := (Nat.modEq_iff_dvd' h₀).mp h
  have h₁ : d<2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=C)
    rw [mul_comm C 2]
    omega
  interval_cases d <;> norm_num at hd <;> omega

private theorem even_residue {X F e : ℕ} (he : Even e) :
    F^e ≡ X^e [MOD X+F] := by
  obtain ⟨r,hr⟩ := he
  have h₀ : F^2 ≡ X^2 [MOD X+F] := by
    apply Nat.ModEq.add_left_cancel' (X*F)
    rw [sq,sq,←add_mul,mul_comm X F,←add_mul,add_comm F X]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).symm
  rw [hr,←two_mul, pow_mul, pow_mul]
  exact h₀.pow _

private theorem odd_residue {X F e : ℕ} (he : Odd e) :
    X^e+F^e ≡ 0 [MOD X+F] := by
  apply Nat.modEq_zero_iff_dvd.mpr
  exact_mod_cast he.add_dvd_pow_add_pow (X:ℤ) (F:ℤ)

private theorem offset_powers {F D e : ℕ} (h : F<D) (he : 2≤e) :
    F^e+(D+F)≤D^e := by
  have hd : 1≤D^(e-2) := Nat.one_le_pow _ _ (by omega)
  have h₀ := Nat.pow_le_pow_left h.le (e-2)
  have h₁ := Nat.mul_le_mul_left (F^2) h₀
  have h₂ := Nat.mul_le_mul_right (D+F) hd
  have h₃ := Nat.mul_le_mul_right (D^(e-2)) (show F^2+(D+F)≤D^2 by nlinarith)
  rw [add_mul] at h₃
  rw [one_mul,mul_comm _ (D+F)] at h₂
  rw [←pow_add, Nat.add_sub_of_le he] at h₃
  rw [←pow_add, Nat.add_sub_of_le he] at h₁
  omega

theorem pair_gap {X D F E e : ℕ} (he : 2≤e) (hd : 0<D) (hf : 0<F)
    (hne : F≠D) (h₀ : 0<E) (h₁ : E<X)
    (h₂ : 2*X^e ≡ 2*E [MOD X-D]) (h₃ : 2*X^e ≡ 2*E [MOD X+F]) :
    X < 2*(D^e+F^e)+D := by
  by_contra! h
  have hd' := offset_powers (F:=0) hd he
  have hf' := offset_powers (F:=0) hf he
  rw [zero_pow (by omega),zero_add,add_zero] at hd' hf'
  have h₄ : D ≡ X [MOD X-D] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
  have h₅ := ((h₄.pow e).mul_left 2).trans h₂
  have h₆ := small_lift h₅ (by omega) (by omega)
  rcases Nat.even_or_odd e with he'|he'
  · have h₇ := small_lift (((even_residue he').mul_left 2).trans h₃)
      (by omega) (by omega)
    rcases lt_or_gt_of_ne hne with h'|h' <;> have := offset_powers h' he <;> omega
  · have h₇ : 0 ≡ 2*E+2*F^e [MOD X+F] := by
      have h₈ := (odd_residue (X:=X) (F:=F) he').mul_left 2
      rw [mul_add,mul_zero] at h₈
      exact h₈.symm.trans (h₃.add_right _)
    rcases h₆ with h₆|h₆
    · have := h₇.eq_of_lt_of_lt (by omega) (by omega)
      omega
    have := (Nat.modEq_iff_dvd' (by omega : X+F≤2*E+2*F^e)).mp
      (show X+F ≡ 2*E+2*F^e [MOD X+F] from
        (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).trans h₇)
    have := Nat.le_of_dvd (by omega) this
    omega

#print axioms pair_gap
end A211384Wide
