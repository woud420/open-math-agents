import A211384ABCPellCurve

/-!
# Height of the second resultant

Write K≤HR with R positive. Then t≤2HR², |w|≤32DR³, and the
coefficients of the quadratic have size at most 2²⁶D²R⁶.
The norm estimate forces H≤2⁹²D⁷R¹⁸.
-/

namespace A211384ABC.Critical

set_option maxHeartbeats 2200000
variable {R K E F H d D C U X Y t w x A B e a b : ℤ}

private theorem prod {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x*y|≤X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem sum {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x+y|≤X+Y := (abs_add_le ..).trans (add_le_add hx hy)

private theorem diff {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x-y|≤X+Y := (abs_sub ..).trans (add_le_add hx hy)

private theorem tw_bound (hh : 1<H) (hK : 4≤K) (hR : 1≤R) (hk : K≤H*R)
    (hd : 0<d) (hd' : d≤2) (hD : 0<D)
    (hc : C=d+1) (hu : U=C*H+1)
    (ht : U*t=K*(K+d))
    (hw : w*(H^2-1)=D*(2*t*(K-C-H)+d*(H+1))) :
    |w| ≤ 32*D*R^3 := by
  have hu₀ : H≤U := by nlinarith
  have h₀ : |t|≤2*H*R^2 := by
    have h₁ : |U*t|≤H*R*(2*(H*R)) := by
      rw [ht,abs_of_nonneg (by positivity)]
      exact mul_le_mul hk (by omega) (by omega) (by omega)
    rw [abs_mul,abs_of_nonneg (by omega : 0≤U)] at h₁
    apply le_of_mul_le_mul_left _ (by omega : 0<H)
    exact ((mul_le_mul_of_nonneg_right hu₀ (abs_nonneg _)).trans h₁).trans (by apply le_of_eq; ring)
  have h₁ : |K-C-H| ≤ 3*(H*R) := by
    have := le_mul_of_one_le_right (by omega : 0≤H) hR
    rw [abs_le]
    omega
  have h₂ : |d*(H+1)| ≤ 4*H := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have h₃ := prod (prod (show |(2:ℤ)|≤2 by decide) h₀) h₁
  have h₄ := prod (show |D|≤D by rw [abs_of_pos hD]) (sum h₃ h₂)
  rw [←hw,abs_mul,abs_of_nonneg (by nlinarith : 0≤H^2-1)] at h₄
  have h₅ : H≤H^2*R^3 := by
    exact (le_self_pow₀ (by omega : 1≤H) (by decide : 2≠0)).trans
      (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hR))
  apply le_of_mul_le_mul_right _ (show 0<H^2 by positivity)
  have h₆ := mul_le_mul_of_nonneg_left (show H^2 ≤ 2*(H^2-1) by nlinarith) (abs_nonneg w)
  linarith only [h₆,h₄,mul_le_mul_of_nonneg_left h₅ hD.le]

private theorem coeff_bound {N : ℤ}
    (hd : 0<d) (hd' : d≤2) (hx : |x|≤512*N) (ha : |a|≤256*N) (hb : |b|≤256*N)
    (he : |e|≤2^20*N^2) :
    |-a*b|≤2^26*N^2 ∧ |x*(d+2)*(b-a)-a*b*d|≤2^26*N^2 ∧
    |x*(d+2)*(x*(d+2)+b*d)-e*(d+2)^2|≤2^26*N^2 := by
  have hd₀ : |d|≤2 := by rw [abs_le]; omega
  have h₁ : |d+2|≤4 := by rw [abs_le]; omega
  have h₂ : |(d+2)^2|≤16 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have h₃ := prod hx h₁
  have h₄ := prod ha hb
  rw [neg_mul,abs_neg]
  refine ⟨h₄.trans ?_,(diff (prod h₃ (diff hb ha)) (prod h₄ hd₀)).trans ?_,
    (diff (prod h₃ (sum h₃ (prod hb hd₀))) (prod he h₂)).trans ?_⟩ <;>
    nlinarith only [sq_nonneg N]

private theorem norm_height (hh : 1<H) (hK : 4≤K) (hR : 1≤R) (hk : K≤H*R)
    (hd : 0<d) (hd' : d≤2) (hD : 0<D)
    (hc : C=d+1) (hu : U=C*H+1)
    (ht : U*t=K*(K+d))
    (hw : w*(H^2-1)=D*(2*t*(K-C-H)+d*(H+1)))
    (hf : H-1 ∣ 2*D*cc (d*(d+2)) K) :
    H ≤ 2^92*D^7*R^18 := by
  let x := d*(d+2)*w+D*d^2*C
  let A := 2*D*C*d*(d+2)
  let B := 2*D*C^2
  let a := A*d
  let b := d*(A+B*d)
  let N := D*R^3
  have hn : 0<N := by unfold N; positivity
  have h₀ := tw_bound hh hK hR hk hd hd' hD hc hu ht hw
  have h₁ : |w| ≤ 32*N := by unfold N; rwa [←mul_assoc]
  have h₂ : D ≤ N := le_mul_of_one_le_right hD.le (one_le_pow₀ hR)
  have hc₀ : 0<C := by omega
  have ha₀ : 0<a := by unfold a A; positivity
  have hb₀ : 0<b := by unfold b A B; positivity
  have hx : |x| ≤ 512*N := by
    unfold x
    rw [abs_le]
    have h₃ := abs_le.mp h₁
    rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> rw [hc] <;> constructor <;> linarith
  have ha : |a| ≤ 256*N := by
    rw [abs_of_pos ha₀]
    unfold a A
    rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> rw [hc] <;> linarith
  have hb : |b| ≤ 256*N := by
    rw [abs_of_pos hb₀]
    unfold b A B
    rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> rw [hc] <;> linarith
  obtain ⟨e,he,hg⟩ := critical_mod_quad hc hu ht hw (rfl : x=_) (rfl : A=_) (rfl : B=_)
    (rfl : a=_) (rfl : b=_)
  have hu₀ : H≤U := by nlinarith
  have hu₁ : 0<U := by omega
  have h₃ : |K| ≤ R*U := by
    rw [abs_of_pos (by omega : 0<K),mul_comm]
    exact hk.trans (mul_le_mul_of_nonneg_right hu₀ (by omega))
  have h₄ : |K+d|≤2*(R*U) := by rw [abs_le] at h₃ ⊢; omega
  have h₅ : |a| * R≤256*N ∧ |b| * R≤256*N := by
    have h₆ : D*R ≤ N := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hR (by decide : 3≠0)) hD.le
    rw [abs_of_pos ha₀,abs_of_pos hb₀]
    unfold a b A B
    rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> rw [hc] <;> constructor <;> linarith
  have h₆ := prod hx (show |U|≤U by rw [abs_of_pos hu₁])
  have h₇ : |a*K|≤256*N*U := by
    apply (prod (le_refl |a|) h₃).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₅.1 hu₁.le
  have h₈ : |b*(K+d)|≤512*N*U := by
    apply (prod (le_refl |b|) h₄).trans
    nlinarith only [mul_le_mul_of_nonneg_right h₅.2 hu₁.le]
  have h₉ := prod (diff h₆ h₇) (sum h₆ h₈)
  rw [←he,abs_mul,abs_of_nonneg (sq_nonneg U)] at h₉
  have hes : |e|≤2^20*N^2 := by
    apply le_of_mul_le_mul_right _ (show 0<U^2 by positivity)
    exact h₉.trans (by nlinarith only [mul_nonneg (sq_nonneg N) (sq_nonneg U)])
  obtain ⟨hm,hm',hm''⟩ := coeff_bound hd hd' hx ha hb hes
  have h₁₀ : d*(d+2)=3 ∨ d*(d+2)=8 := by
    rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> decide
  have h₁₁ := obstruction h₁₀ (mul_ne_zero (neg_ne_zero.mpr ha₀.ne') hb₀.ne') (by positivity) hf hg hm hm' hm''
  have h₁₂ : H≤2*(H-1) := by omega
  apply h₁₂.trans
  apply (mul_le_mul_of_nonneg_left h₁₁ (by decide : (0:ℤ)≤2)).trans
  unfold N
  exact le_of_eq (by ring)

theorem second_bound {H K R d D E F X Y : ℕ}
    (hh : 1<H) (hK : 4≤K) (hR : 1≤R) (hk : K≤H*R)
    (hd : 0<d) (hd' : d≤2) (hD : 0<D)
    (he : E=F+1) (hx : X=Y+1) (hy : Y=K*F)
    (hr : E*(H*d^2+d*(H+1))+K*(H+1)=H*K^2)
    (hm : H^2-1 ∣ D*(H*(X+Y)+1)) (hm' : H-1 ∣ 2*D*X) :
    H ≤ 2^92*D^7*R^18 := by
  let C := (d:ℤ)+1
  let U := C*H+1
  have hr' : (E:ℤ)*(d*U)+K*(H+1)=H*(K:ℤ)^2 := by
    rw [show (d:ℤ)*U=H*(d:ℤ)^2+d*(H+1) by unfold U C; ring]
    exact_mod_cast hr
  have hm₀ : (H:ℤ)^2-1 ∣ D*(H*((X:ℤ)+Y)+1) := by
    have h₀ : 1≤H^2 := one_le_pow₀ (by omega)
    have h₁ : ((H^2-1:ℕ):ℤ) ∣ D*(H*((X:ℤ)+Y)+1) := by exact_mod_cast hm
    rw [Nat.cast_sub h₀] at h₁
    push_cast at h₁
    exact h₁
  have hm₁ : (H:ℤ)-1 ∣ 2*D*(X:ℤ) := by
    rw [← show ((H-1:ℕ):ℤ)=H-1 by omega]
    exact_mod_cast hm'
  obtain ⟨t,w,ht,_,hw⟩ := critical_variables (F:=(F:ℤ)) (rfl : C=_) (rfl : U=_)
    (by exact_mod_cast he) (by exact_mod_cast hx) (by exact_mod_cast hy) hr' hm₀
  have hf := critical_mod_cubic (F:=(F:ℤ)) (Y:=(Y:ℤ)) (rfl : C=_) (rfl : U=_)
    (by exact_mod_cast he) (by exact_mod_cast hx) (by exact_mod_cast hy) hr' hm₁
  exact_mod_cast norm_height (R:=(R:ℤ)) (by omega) (by omega) (by exact_mod_cast hR)
    (by exact_mod_cast hk) (by omega) (by omega) (by omega) rfl rfl ht hw hf

end A211384ABC.Critical

#print axioms A211384ABC.Critical.second_bound
