import A211384SixthNorm

/-!
# A resultant for mixed quadratic forms

If aC²+bCF+cF² vanishes modulo H, then H divides

  D² ((Ac³−Ba³)² + AB(b³−3abc)²).

This is positive for every nonzero form since A²B is not a cube.
-/

namespace A211384Sixth
set_option maxHeartbeats 1800000

private theorem resultant_mod {A B D H C F : ℕ} {a b c : ℤ}
    (he : H ∣ A*C^6+D) (hw : B*F^6 ≡ D [MOD H])
    (hr : (H:ℤ) ∣ a*C^2+b*C*F+c*F^2) :
    (H:ℤ) ∣ (D:ℤ)^2*(((A:ℤ)*c^3-B*a^3)^2+A*B*(b^3-3*a*b*c)^2) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he₀ := (ZMod.natCast_eq_natCast_iff ..).mpr he.modEq_zero_nat
  have hw₀ := (ZMod.natCast_eq_natCast_iff ..).mpr hw
  have hr₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hr
  push_cast at he₀ hw₀ hr₀ ⊢
  let x := (a:ZMod H)*C^2
  let y := (c:ZMod H)*F^2
  let z := (b:ZMod H)*C*F
  let P := (b:ZMod H)^3-3*a*b*c
  have h₀ : x+z+y=0 := hr₀
  have h₁ : x^3+y^3+z^3=3*x*y*z := by
    linear_combination (x^2+y^2+z^2-x*y-y*z-z*x)*h₀
  have h₂ : (A:ZMod H)*B*((C:ZMod H)*F)^6+D^2=0 := by
    linear_combination ((B:ZMod H)*F^6)*he₀-(D:ZMod H)*hw₀
  have h₃ : (D:ZMod H)*(A*c^3-B*a^3) = -(A:ZMod H)*B*P*(C*F)^3 := by
    unfold x y z at h₁
    unfold P
    linear_combination (A:ZMod H)*B*h₁ - (B:ZMod H)*a^3*he₀ - (A:ZMod H)*c^3*hw₀
  have h₄ := congrArg (·^2) h₃
  unfold P at h₄
  linear_combination h₄+(A:ZMod H)*B*((b:ZMod H)^3-3*a*b*c)^2*h₂

private theorem no_ratio {A B : ℕ} {a c : ℤ}
    (ha : a≠0) (h : (A:ℤ)*c^3=(B:ℤ)*a^3) :
    ∃ t : ℕ, A^2*B=t^3 := by
  have he : ((A:ℤ)*c)^3=a^3*((A:ℤ)^2*B) := by linear_combination (A:ℤ)^2*h
  have he₀ := congrArg Int.natAbs he
  rw [Int.natAbs_pow,Int.natAbs_mul (a^3),Int.natAbs_pow,Int.natAbs_mul ((A:ℤ)^2),
    Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast] at he₀
  have hd : a.natAbs ∣ ((A:ℤ)*c).natAbs :=
    (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp (by rw [he₀];exact dvd_mul_right ..)
  obtain ⟨t,ht⟩ := hd
  refine ⟨t,Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr ha) 3) ?_⟩
  rw [← he₀,ht,mul_pow]

private theorem resultant_positive {A B : ℕ} {a b c : ℤ}
    (ha : 0<A) (hb : 0<B) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hn : ∀ t : ℕ, A^2*B ≠ t^3) :
    0 < ((A:ℤ)*c^3-B*a^3)^2+A*B*(b^3-3*a*b*c)^2 := by
  by_cases hp : (A:ℤ)*c^3-B*a^3 ≠ 0
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
  have ha₀ : a=0 := by
    by_contra hx
    obtain ⟨t,ht⟩ := no_ratio hx (sub_eq_zero.mp (not_not.mp hp))
    exact hn t ht
  have hc₀ : c=0 := by
    subst a
    have hx := not_not.mp hp
    simp only [zero_pow (by decide : 3≠0),mul_zero,sub_zero] at hx
    exact (pow_eq_zero_iff (by decide : 3≠0)).mp
      ((mul_eq_zero.mp hx).resolve_left (by positivity))
  have hb₀ : b≠0 := by tauto
  subst a c
  simp only [zero_pow (by decide : 3≠0),mul_zero,sub_zero,zero_mul]
  positivity


private theorem resultant_upper {A B M a b c : ℤ}
    (ha : 0≤A) (hb : 0≤B) (hm : 0≤M)
    (ha' : |a|≤M) (hb' : |b|≤M) (hc' : |c|≤M) :
    (A*c^3-B*a^3)^2+A*B*(b^3-3*a*b*c)^2 ≤ 5*(A+B)^2*M^6 := by
  have h₁ : |A*c^3-B*a^3| ≤ (A+B)*M^3 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,abs_pow,abs_pow,add_mul]
    gcongr
  have h₂ : |b^3-3*a*b*c| ≤ 4*M^3 := by
    apply (abs_sub _ _).trans
    rw [abs_pow,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤3)]
    calc
      _ ≤ M^3+3*M*M*M := by gcongr
      _ = _ := by ring
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₃ h₄
  have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg ha hb)
  have h₆ := mul_nonneg (sq_nonneg (A-B)) (show 0≤M^6 by positivity)
  nlinarith only [h₃,h₅,h₆]

theorem resultant {A B D H C F M : ℕ} {a b c : ℤ}
    (ha : 0<A) (hb : 0<B) (hd : 0<D)
    (he : H ∣ A*C^6+D) (hw : B*F^6 ≡ D [MOD H])
    (hn : ∀ t : ℕ, A^2*B ≠ t^3)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (ha' : |a| ≤ M) (hb' : |b| ≤ M) (hc : |c| ≤ M)
    (hr : (H:ℤ) ∣ a*C^2+b*C*F+c*F^2) :
    H ≤ 5*D^2*(A+B)^2*M^6 := by
  have h₀ := resultant_positive ha hb h hn
  have h₁ := resultant_mod he hw hr
  have h₂ := Int.le_of_dvd (mul_pos (pow_pos (by positivity : (0:ℤ)<D) 2) h₀) h₁
  have h₃ := resultant_upper (Int.natCast_nonneg A) (Int.natCast_nonneg B)
    (Int.natCast_nonneg M) ha' hb' hc
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg (D:ℤ)))
  exact_mod_cast (show (H:ℤ) ≤ 5*(D:ℤ)^2*((A:ℤ)+B)^2*M^6 by nlinarith only [h₄])

end A211384Sixth
