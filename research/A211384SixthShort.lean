import A211384SixthError

/-!
# A lower bound for short relations with C², F² and CF

For a relation vC² = uH+w, the congruence modulo H alone permits
A w³ = −D v³. The congruence at H+1 eliminates that equality.
There is an analogous argument for F² at H−1. For CF a single
congruence suffices, since both terms of the obstruction are positive.
-/

namespace A211384Sixth
set_option maxHeartbeats 1600000

private theorem bound {x d : ℤ} (h : d ∣ x) (h₀ : x≠0) :
    d ≤ |x| := Int.le_of_dvd (abs_pos.mpr h₀) ((dvd_abs _ _).mpr h)

private theorem weight {A D n v w M : ℤ}
    (ha : 0<A) (hd : 0<D) (_hm : 0≤M) (hv : |v| ≤ M) (hw : |w|≤2*M)
    (h : n ∣ 2*A*w^3+D*v^3) (hn : 2*A*w^3+D*v^3 ≠0) :
    |n| ≤ (16*A+D)*M^3 := by
  apply (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr h))).trans
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_of_nonneg (by positivity : (0:ℤ)≤2*A),abs_mul,
    abs_of_nonneg hd.le,abs_pow]
  calc
    _ ≤ 2*A*(2*M)^3 + D*M^3 := by gcongr
    _ = _ := by ring

private theorem control {A D n v w M : ℤ}
    (ha : 0<A) (hd : 0<D) (hm : 0≤M) (hv : |v| ≤ M) (hw : |w|≤M)
    (h : n ∣ A*w^3+D*v^3) (hn : A*w^3+D*v^3 ≠0) :
    |n| ≤ (16*A+D)*M^3 := by
  apply (Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr h))).trans
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_pow,abs_of_nonneg ha.le,abs_mul,
    abs_of_nonneg hd.le,abs_pow]
  calc
    _ ≤ A*M^3 + D*M^3 := by gcongr
    _ = (A+D)*M^3 := by ring
    _ ≤ _ := by gcongr;omega

private theorem individual {A D v u w t M n : ℤ}
    (ha : 0<A) (hd : 0<D) (hu : 0<u) (hv : 0<v)
    (hu₀ : u≤M) (hv₀ : v≤M) (hw : |w|≤M)
    (h : n ∣ A*t^3+D) (h' : n+1 ∣ 2*A*t^3+D)
    (he : v*t=u*n+w) :
    |n| ≤ (16*A+D)*M^3+1 := by
  have h₀ := abs_of_pos hv
  have h₁ : 0≤M := by omega
  have hw₁ : n ∣ A*w^3+D*v^3 := by
    have h₂ : n ∣ (v*t)^3-w^3 := by
      rw [he]
      exact ⟨u*(u^2*n^2+3*u*n*w+3*w^2),by ring⟩
    have h₃ := dvd_sub (dvd_mul_of_dvd_left h (v^3)) (dvd_mul_of_dvd_right h₂ A)
    rw [show A*w^3+D*v^3=(A*t^3+D)*v^3-A*((v*t)^3-w^3) by ring]
    exact h₃
  by_cases hp : A*w^3+D*v^3 ≠0
  · exact (control ha hd h₁ (h₀.trans_le hv₀) hw hw₁ hp).trans (by omega)
  have h₂ : w<0 := by
    by_contra! hn
    exact hp (by positivity)
  have hw₂ : n+1 ∣ 2*A*(w-u)^3+D*v^3 := by
    have h₃ : n+1 ∣ (v*t)^3-(w-u)^3 := by
      rw [he]
      exact ⟨u*(u^2*(n+1)^2+3*u*(n+1)*(w-u)+3*(w-u)^2),by ring⟩
    have h₄ := dvd_sub (dvd_mul_of_dvd_left h' (v^3)) (dvd_mul_of_dvd_right h₃ (2*A))
    rw [show 2*A*(w-u)^3+D*v^3=(2*A*t^3+D)*v^3-2*A*((v*t)^3-(w-u)^3) by ring]
    exact h₄
  have h₃ : 2*A*(w-u)^3+D*v^3 ≠0 := by
    have h₄ := pow_lt_pow_left₀ (show -w < -(w-u) by omega) (by omega) (by decide : 3≠0)
    have h₅ := mul_lt_mul_of_pos_left h₄ ha
    have h₆ : 0 < A*(-w)^3 := by
      have : 0 < -w := by omega
      positivity
    nlinarith only [h₅,h₆,not_not.mp hp]
  have h₄ : |w-u| ≤ 2*M :=
    (abs_sub _ _).trans (by rw [abs_of_pos hu];omega)
  have h₅ := weight ha hd h₁ (h₀.trans_le hv₀) h₄ hw₂ h₃
  have h₇ := abs_sub (n+1) 1
  rw [add_sub_cancel_right,abs_one] at h₇
  exact h₇.trans (by omega)

private theorem mixed {A B D v u w t M n : ℤ}
    (ha : 0<A) (hb : 0<B) (hd : 0<D) (hv : 0<v)
    (hv₀ : v≤M) (hw : |w|≤M)
    (h : n ∣ A*B*t^6+D^2) (he : v*t=u*n+w) :
    n ≤ (A*B+D^2)*M^6 := by
  have h₁ : n ∣ (v*t)^6-w^6 := by
    rw [he]
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ 6)
    rw [add_sub_cancel_right]
    exact dvd_mul_left ..
  have h₂ : n ∣ A*B*w^6+D^2*v^6 := by
    have h₃ := dvd_sub (dvd_mul_of_dvd_left h (v^6)) (dvd_mul_of_dvd_right h₁ (A*B))
    rw [show A*B*w^6+D^2*v^6=(A*B*t^6+D^2)*v^6-A*B*((v*t)^6-w^6) by ring]
    exact h₃
  have h₃ : A*B*w^6+D^2*v^6 ≠0 := by positivity
  apply (bound h₂ h₃).trans
  rw [abs_of_pos (by positivity : 0<A*B*w^6+D^2*v^6)]
  have h₄ : w^6 ≤ M^6 := by
    have h₅ := pow_le_pow_left₀ (abs_nonneg w) hw 6
    rw [←abs_pow,abs_of_nonneg (by positivity : 0≤w^6)] at h₅
    exact h₅
  rw [add_mul]
  gcongr

theorem short {E W H D C F A B : ℕ} {u v M w : ℤ}
    (ha : 0<A) (hb : 0<B) (hd : 0<D)
    (he : E=A*C^6) (hw : W=B*F^6)
    (he₀ : H ∣ E+D) (hw₀ : W ≡ D [MOD H])
    (he' : H*E+H*D=H*W+E+W)
    (hu : 0<u) (hv : 0<v) (hu₀ : u≤M) (hv₀ : v≤M) (hw' : |w|≤M) :
    (v*(C:ℤ)^2=u*H+w → (H:ℤ)≤(16*A+D)*M^3+1) ∧
    (v*(F:ℤ)^2=u*H+w → (H:ℤ)≤(16*B+D)*M^3+1) ∧
    (v*((C:ℤ)*F)=u*H+w → (H:ℤ)≤(A*B+D^2)*M^6) := by
  have hc₁ : (H:ℤ) ∣ (A:ℤ)*((C:ℤ)^2)^3+D := by
    rw [←pow_mul]
    rw [he] at he₀
    exact_mod_cast he₀
  have hc₂ : (H:ℤ) ∣ (B:ℤ)*((F:ℤ)^2)^3-D := by
    rw [←pow_mul]
    rw [hw] at hw₀
    exact Nat.modEq_iff_dvd.mp hw₀.symm
  have ha₀ : 0<(A:ℤ) := by positivity
  have hb₀ : 0<(B:ℤ) := by positivity
  have hd₀ : 0<(D:ℤ) := by positivity
  rw [he,hw] at he'
  have he₁ : (H:ℤ)*(A*C^6)+H*D=H*(B*F^6)+A*C^6+B*F^6 := by exact_mod_cast he'
  refine ⟨?_,?_,?_⟩
  · intro h
    conv_lhs => rw [←abs_of_nonneg (Int.natCast_nonneg H)]
    apply individual ha₀ hd₀ hu hv hu₀ hv₀ hw' hc₁ _ h
    exact ⟨(A:ℤ)*C^6+D-B*F^6, by linear_combination -he₁⟩
  · intro h
    have h₁ : -(H:ℤ) ∣ (B:ℤ)*(-((F:ℤ)^2))^3+D := by
      rw [neg_dvd]
      convert dvd_neg.mpr hc₂ using 2
      ring
    have h₂ : -(H:ℤ)+1 ∣ 2*(B:ℤ)*(-((F:ℤ)^2))^3+D :=
      ⟨(A:ℤ)*C^6+D-B*F^6,by linear_combination he₁⟩
    have h₃ : v*(-((F:ℤ)^2))=u*(-(H:ℤ))+ -w := by linarith only [h]
    rw [←abs_of_nonneg (Int.natCast_nonneg H),←abs_neg]
    exact individual hb₀ hd₀ hu hv hu₀ hv₀ (by rwa [abs_neg]) h₁ h₂ h₃
  intro h
  apply mixed ha₀ hb₀ hd₀ hv hv₀ hw' _ h
  have h₁ := dvd_sub (dvd_mul_of_dvd_left hc₁ ((B:ℤ)*F^6)) (dvd_mul_of_dvd_left hc₂ (D:ℤ))
  rw [show (A:ℤ)*B*(C*F)^6+D^2=(A*((C:ℤ)^2)^3+D)*(B*F^6)-(B*((F:ℤ)^2)^3-D)*D by ring]
  exact h₁

end A211384Sixth
