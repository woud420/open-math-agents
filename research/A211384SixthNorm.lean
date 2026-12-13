import A211384SixthError

/-!
# A cubic obstruction to short linear relations modulo H

Eliminate C², F² from aC²+bF²+c ≡ 0 mod H and the two sixth-power
congruences. The resulting norm factors over the integers only if
the coefficients A,B share a rational cube class.
-/

namespace A211384Sixth
set_option maxHeartbeats 2000000

private theorem cube_ratio {A B : ℕ} {x y : ℤ} (hy : y ≠ 0)
    (h : x^3 = y^3 * ((A:ℤ)^2*B)) :
    ∃ t : ℕ, A^2*B = t^3 := by
  have he := congrArg Int.natAbs h
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_mul,
    Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast] at he
  have hd : y.natAbs ∣ x.natAbs :=
    (Nat.pow_dvd_pow_iff (by decide : 3≠0)).mp (by rw [he];exact dvd_mul_right ..)
  obtain ⟨t,ht⟩ := hd
  refine ⟨t,Nat.eq_of_mul_eq_mul_left (pow_pos (Int.natAbs_pos.mpr hy) 3) ?_⟩
  rw [← he,ht,mul_pow]

private theorem vanishing {A B D : ℕ} {a b X Y Z : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hA : 0<A) (hD : 0<D)
    (hX : X=-(B:ℤ)*D*a^3) (hY : Y=(A:ℤ)*D*b^3)
    (h : (X+Y+Z)^3=27*X*Y*Z) :
    ∃ t : ℕ, A^2*B = t^3 := by
  let s := X+Y+Z
  have h₁ : (3*X-s)^3*Y = (3*Y-s)^3*X := by
    unfold s
    linear_combination (X-Y)*h
  have h₂ : ∃ u v : ℤ, v≠0 ∧ u^3*Y=v^3*X := by
    by_cases hv : 3*Y-s=0
    · rw [hv,zero_pow (by decide),zero_mul] at h₁
      have hy : Y ≠ 0 := by rw [hY]; positivity
      have hx := (pow_eq_zero_iff (by decide : 3≠0)).mp ((mul_eq_zero.mp h₁).resolve_right hy)
      exact ⟨1,1,by decide,by linarith only [hx,hv]⟩
    exact ⟨3*X-s,3*Y-s,hv,h₁⟩
  obtain ⟨u,v,hv,hu⟩ := h₂
  apply cube_ratio (x:=(A:ℤ)*b*u) (y:= -a*v) (mul_ne_zero (neg_ne_zero.mpr ha) hv)
  apply mul_left_cancel₀ (show (D:ℤ)≠0 by positivity)
  rw [hX,hY] at hu
  linear_combination (A:ℤ)^2*hu

private theorem norm_mod {A B D H C F : ℕ} {a b c : ℤ}
    (he : H ∣ A*C^6+D) (hw : B*F^6 ≡ D [MOD H])
    (hr : (H:ℤ) ∣ a*C^2+b*F^2+c) :
    let X := -(B:ℤ)*D*a^3
    let Y := (A:ℤ)*D*b^3
    let Z := (A:ℤ)*B*c^3
    (H:ℤ) ∣ (X+Y+Z)^3-27*X*Y*Z := by
  intro X Y Z
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he₀ := (ZMod.natCast_eq_natCast_iff ..).mpr he.modEq_zero_nat
  have hw₀ := (ZMod.natCast_eq_natCast_iff ..).mpr hw
  have hr₀ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hr
  push_cast at he₀ hw₀ hr₀
  let x := (a:ZMod H)*C^2
  let y := (b:ZMod H)*F^2
  let z := (c:ZMod H)
  let K := (A:ZMod H)*B
  have h₁ : (X:ZMod H)=K*x^3 := by
    unfold X K x
    push_cast
    linear_combination -(B:ZMod H)*a^3*he₀
  have h₂ : (Y:ZMod H)=K*y^3 := by
    unfold Y K y
    push_cast
    linear_combination -(A:ZMod H)*b^3*hw₀
  have h₃ : (Z:ZMod H)=K*z^3 := by unfold Z K z;push_cast;rfl
  have h₄ : x+y+z=0 := hr₀
  have h₅ : x^3+y^3+z^3=3*x*y*z := by
    linear_combination (x^2+y^2+z^2-x*y-y*z-z*x)*h₄
  push_cast
  rw [h₁,h₂,h₃,←mul_add,←mul_add,h₅]
  ring


private theorem norm_bound {X Y Z K : ℤ}
    (hX : |X| ≤ K) (hY : |Y| ≤ K) (hZ : |Z| ≤ K) :
    |(X+Y+Z)^3-27*X*Y*Z| ≤ 54*K^3 := by
  have h₀ : 0 ≤ K := (abs_nonneg _).trans hX
  have h₁ : |X+Y+Z| ≤ 3*K := by
    apply (abs_add_le _ _).trans
    linarith only [abs_add_le X Y,hX,hY,hZ]
  apply (abs_sub _ _).trans
  rw [abs_pow,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤27)]
  calc
    _ ≤ (3*K)^3+27*K*K*K := by gcongr
    _ = _ := by ring

theorem norm {A B D H C F M : ℕ} {a b c : ℤ}
    (hA : 0<A) (hB : 0<B) (hD : 0<D) (hD' : D≤A*B)
    (he : H ∣ A*C^6+D) (hw : B*F^6 ≡ D [MOD H])
    (hn : ∀ t : ℕ, A^2*B ≠ t^3)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : |a| ≤ M) (hb' : |b| ≤ M) (hc : |c| ≤ M)
    (hr : (H:ℤ) ∣ a*C^2+b*F^2+c) :
    H ≤ 54*(A*B)^6*M^9 := by
  let X := -(B:ℤ)*D*a^3
  let Y := (A:ℤ)*D*b^3
  let Z := (A:ℤ)*B*c^3
  let K := ((A:ℤ)*B)^2*M^3
  have h₀ : (D:ℤ) ≤ (A:ℤ)*B := by exact_mod_cast hD'
  have h₁ : (A:ℤ) ≤ (A:ℤ)*B := by exact_mod_cast Nat.le_mul_of_pos_right _ hB
  have h₂ : (B:ℤ) ≤ (A:ℤ)*B := by exact_mod_cast Nat.le_mul_of_pos_left _ hA
  have h₃ : |X| ≤ K := by
    unfold X K
    rw [abs_mul,abs_mul,abs_neg,abs_pow,abs_of_nonneg (Int.natCast_nonneg B),
      abs_of_nonneg (Int.natCast_nonneg D),sq]
    gcongr
  have h₄ : |Y| ≤ K := by
    unfold Y K
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (Int.natCast_nonneg A),
      abs_of_nonneg (Int.natCast_nonneg D),sq]
    gcongr
  have h₅ : |Z| ≤ K := by
    unfold Z K
    rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : (0:ℤ)≤A*B)]
    have h₆ : (A:ℤ)*B ≤ ((A:ℤ)*B)^2 := by
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (A*B)
    gcongr
  have h₆ : (X+Y+Z)^3-27*X*Y*Z ≠ 0 := by
    intro hz
    obtain ⟨t,ht⟩ := vanishing (X:=X) (Y:=Y) (Z:=Z) ha hb hA hD rfl rfl (sub_eq_zero.mp hz)
    exact hn t ht
  have h₇ := norm_mod he hw hr
  have h₈ := Int.le_of_dvd (abs_pos.mpr h₆) ((dvd_abs _ _).mpr h₇)
  have h₉ := h₈.trans (norm_bound h₃ h₄ h₅)
  unfold K at h₉
  exact_mod_cast (show (H:ℤ) ≤ 54*((A:ℤ)*B)^6*M^9 by nlinarith only [h₉])

end A211384Sixth
