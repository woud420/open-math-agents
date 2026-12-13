import A211384ABCPellSlopeMod

/-!
# Estimates for rational approximations to the normalized quotient

If vK=uH+w and all parameters are small, then K is close to a rational
multiple of H. The congruence at H−1 puts R in the same position.
Together these force X to lie within O(H²) of a rational cubic.
-/

namespace A211384ABC.Slope
set_option maxHeartbeats 2200000

variable {K X H D R u v w W N A B j : ℤ}

private theorem prod {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x*y|≤X*Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem sum {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x+y|≤X+Y := (abs_add_le ..).trans (add_le_add hx hy)

private theorem diff {x y X Y : ℤ} (hx : |x|≤X) (hy : |y|≤Y) :
    |x-y|≤X+Y := (abs_sub ..).trans (add_le_add hx hy)

private theorem pw {x X : ℤ} (hx : |x|≤X) (n : ℕ) : |x^n|≤X^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx _

private theorem size_R (hn : 64≤N) (hh : N^12≤H)
    (hx : X≤N*H^3) (hx' : H^3≤N*X) (hX : 1≤X)
    (hk : 2≤K) (hr : 1≤R)
    (he : X*R=K^3*H-K^2*(H+1)+(1-K)*R)
    (hu : 1≤u) (hu' : u≤N) (hv : 1≤v) (hv' : v≤N)
    (hw : |w|≤N) (ht : v*K=u*H+w) :
    N^5<R ∧ R≤N^5*H ∧ K≤2*N*H ∧ v*K≤2*N*H := by
  have hn₀ : 1≤N := by omega
  have h₀ : 2*N≤H := by
    have h₁ : N^2≤H := (pow_le_pow_right₀ hn₀ (by decide : 2≤12)).trans hh
    nlinarith
  have hH : 2≤H := by omega
  have h₁ : H≤u*H := le_mul_of_one_le_left (by omega) hu
  have h₂ := mul_le_mul_of_nonneg_right hu' (by omega : 0≤H)
  have h₃ := mul_le_mul_of_nonneg_right hv' (by omega : 0≤K)
  have h₄ := le_mul_of_one_le_left (by omega : 0≤K) hv
  have h₅ := le_mul_of_one_le_right (by omega : 0≤N) (show 1≤H by omega)
  rw [abs_le] at hw
  have hK : K≤2*N*H := by linarith only [ht,h₂,h₄,h₅,hw.2]
  have hK' : H≤2*N*K := by linarith only [ht,h₀,h₁,h₃,hw.1]
  have h₆ : X*R≤K^3*H := by
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg (by omega : 1-K≤0) (by omega : 0≤R),
      show 0≤K^2*(H+1) by positivity]
  have h₇ : K^3*H≤4*R*(X+K) := by
    have h₈ := mul_le_mul_of_nonneg_left (show 4*(H+1)≤3*K*H by nlinarith) (sq_nonneg K)
    linarith only [he,h₈,hr]
  have h₈ : X+K≤2*N*H^3 := by
    have h₉ : 2*N*H ≤ N*H^3 := by
      have h₁₀ : 2*H≤H^3 := by nlinarith [pow_le_pow_right₀ (by omega : 1≤H) (by decide : 2≤3)]
      linarith only [mul_le_mul_of_nonneg_left h₁₀ (by omega : 0≤N)]
    linarith only [h₉,hK,hx]
  refine ⟨?_,?_,hK,by linarith only [ht,h₂,h₅,hw.2]⟩
  · have h₉ : H≤64*N^4*R := by
      apply le_of_mul_le_mul_right _ (show 0<H^3 by positivity)
      calc
        _ = H^3*H := by ring
        _ ≤ (2*N*K)^3*H := by gcongr
        _ = 8*N^3*(K^3*H) := by ring
        _ ≤ 8*N^3*(4*R*(X+K)) := mul_le_mul_of_nonneg_left h₇ (by positivity)
        _ ≤ 8*N^3*(4*R*(2*N*H^3)) := by gcongr
        _ = _ := by ring
    by_contra! h
    have h₁₀ : 64*N^4*R≤N^10 := calc
      _ ≤ N*N^4*N^5 := by gcongr
      _ = N^10 := by ring
    exact (pow_lt_pow_right₀ (by omega : 1<N) (by decide : 10<12)).not_ge
      (hh.trans (h₉.trans h₁₀))
  apply le_of_mul_le_mul_left _ (by omega : 0<X)
  calc
    _ ≤ _ := h₆
    _ ≤ (2*N*H)^3*H := by gcongr
    _ = 8*N^3*H^3*H := by ring
    _ ≤ N*N^3*(N*X)*H := by gcongr; omega
    _ = _ := by ring

private theorem size_ab (hn : 64≤N) (hd : 1≤D) (hd' : D≤N)
    (hv : 1≤v) (hv' : v≤N) (hw : |W|≤2*N) :
    |a D W v|≤N^5 ∧ |b D W v|≤N^5 := by
  have h₁ : |2*D|≤2*N := by rw [abs_le]; omega
  have h₂ : |v|≤N := by rw [abs_le]; omega
  have h₃ : |v-W|≤3*N := by rw [abs_le] at *; omega
  have h₄ : |W-2*v|≤4*N := by rw [abs_le] at *; omega
  have h₅ : 64*N^4≤N^5 := by
    rw [show N^5=N*N^4 by ring]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  unfold a b
  exact ⟨(prod (prod h₁ (pw h₂ 2)) h₃).trans (by linarith only [h₅,show 0≤N^4 by positivity]),
    (prod (prod h₁ (pw hw 2)) h₄).trans (by linarith only [h₅,show 0≤N^4 by positivity])⟩

private theorem size_j (hn : 64≤N) (hh : N^12≤H)
    (hr : N^5<R) (hr' : R≤N^5*H)
    (ha : |A|≤N^5) (hb : |B|≤N^5) (hne : A=0 → B≠0)
    (hj : A*R+B=(H-1)*j) :
    0<j*A ∧ |j|≤N^11 := by
  have h₀ : N^5≤H := (pow_le_pow_right₀ (by omega : 1≤N) (by decide : 5≤12)).trans hh
  have h₁ : N≤N^5 := le_self_pow₀ (by omega) (by decide)
  have h₂ : 1≤R := by omega
  have h₃ : 2≤H := by omega
  have h₄ : N^5<H-1 := by
    have h₅ := pow_le_pow_right₀ (by omega : 1≤N) (by decide : 6≤12)
    rw [show N^6=N*N^5 by ring] at h₅
    nlinarith
  have ha' : A≠0 := by
    intro h
    have hb' := hne h
    rw [h,zero_mul,zero_add] at hj
    have h₅ := Int.le_of_dvd (abs_pos.mpr hb') (show H-1∣|B| by rw [dvd_abs]; exact ⟨j,hj⟩)
    omega
  have hj' := congrArg abs hj
  rw [abs_mul,abs_of_pos (by omega : 0<H-1)] at hj'
  have h₅ := sum (prod ha (show |R|≤N^5*H by rw [abs_of_pos (by omega : 0<R)]; exact hr')) hb
  rw [hj'] at h₅
  constructor
  · rw [abs_le] at hb
    rcases lt_or_gt_of_ne ha' with h|h
    · have h₆ : j<0 := by
        by_contra! h'
        nlinarith [mul_nonneg (by omega : 0≤H-1) h',show A≤ -1 by omega]
      exact mul_pos_of_neg_of_neg h₆ h
    have h₆ : 0<j := by
      by_contra! h'
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤H-1) h',show 1≤A by omega]
    exact mul_pos h₆ h
  apply le_of_mul_le_mul_left _ (show 0<H-1 by omega)
  have h₆ : N^5≤N^10*H :=
    (pow_le_pow_right₀ (by omega : 1≤N) (by decide : 5≤10)).trans
      (le_mul_of_one_le_right (by positivity) (by omega))
  have h₇ : 2*H≤(H-1)*N := by nlinarith
  linarith only [h₅,h₆,mul_le_mul_of_nonneg_right h₇ (show 0≤N^10 by positivity)]


private theorem cubic_error (hn : 64≤N) (hh : 2≤H)
    (hx : X≤N*H^3) (hX : 1≤X)
    (hk : 2≤K) (hr : 1≤R) (hr' : R≤N^5*H)
    (he : X*R=K^3*H-K^2*(H+1)+(1-K)*R)
    (hu : 1≤u) (hu' : u≤N) (hv : 1≤v) (hv' : v≤N)
    (hw : |w|≤N) (ht : v*K=u*H+w) (ht' : v*K≤2*N*H)
    (ha : |A|≤N^5) (hb : |B|≤N^5) (hj : |j|≤N^11)
    (hj' : A*R+B=(H-1)*j) :
    |v^3*j*X-A*u^3*H^3|≤N^16*H^2 := by
  have hn₀ : 1≤N := by omega
  have h₀ : |v|≤N := by rw [abs_le]; omega
  have h₁ : |v*K|≤2*N*H := by rw [abs_of_pos (by positivity)]; exact ht'
  have h₂ : |u*H|≤N*H := by rw [abs_of_pos (by positivity)]; gcongr
  have h₃ : |(v*K)^3-(u*H)^3|≤7*N^3*H^2 := by
    rw [show (v*K)^3-(u*H)^3=w*((v*K)^2+(v*K)*(u*H)+(u*H)^2) by rw [ht];ring]
    exact (prod hw (sum (sum (pw h₁ 2) (prod h₁ h₂)) (pw h₂ 2))).trans (by apply le_of_eq;ring)
  have h₄ : |v^3*(1-K)*R|≤2*N^8*H^2 := by
    have h₄ : |v*(1-K)|≤2*N*H := by
      rw [mul_sub,mul_one,abs_le]
      have := le_mul_of_one_le_right (by omega : 0≤v) (show 1≤K by omega)
      omega
    rw [show v^3*(1-K)*R=v^2*(v*(1-K))*R by ring]
    exact (prod (prod (pw h₀ 2) h₄) (show |R|≤N^5*H by rw [abs_of_pos (by omega : 0<R)]; exact hr')).trans
      (by apply le_of_eq; ring)
  have h₅ : |v*(v*K)^2*(H+1)|≤8*N^3*H^3 :=
    (prod (prod h₀ (pw h₁ 2)) (show |H+1|≤2*H by rw [abs_le]; omega)).trans (by apply le_of_eq; ring)
  have h₆ := prod ha (sum (diff (prod h₃ (show |H|≤H by rw [abs_of_pos (by omega : 0<H)])) h₅) h₄)
  have h₇ := prod (prod (pw h₀ 3) (show |X|≤N*H^3 by rw [abs_of_pos (by omega : 0<X)];exact hx))
    (sum hb hj)
  have h₈ : (v^3*j*X-A*u^3*H^3)*H =
      A*(((v*K)^3-(u*H)^3)*H-v*(v*K)^2*(H+1)+v^3*(1-K)*R)+v^3*X*(B+j) := by
    linear_combination A*v^3*he-v^3*X*hj'
  apply le_of_mul_le_mul_right _ (by omega : 0<H)
  rw [←abs_of_pos (by omega : 0<H),←abs_mul,abs_of_pos (by omega : 0<H),h₈]
  apply (sum h₆ h₇).trans
  have h₉ : 64*N^15≤N^16 := by
    rw [show N^16=N*N^15 by ring]; exact mul_le_mul_of_nonneg_right hn (by positivity)
  have h₁₀ : H^2≤H^3 := pow_le_pow_right₀ (by omega) (by decide)
  linarith only [mul_le_mul_of_nonneg_right h₉ (show 0≤H^3 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn₀ (by decide : 8≤15)) (show 0≤H^3 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn₀ (by decide : 9≤15)) (show 0≤H^3 by positivity),
    mul_le_mul (pow_le_pow_right₀ hn₀ (by decide : 13≤15)) h₁₀ (by positivity) (by positivity),
    show 0≤N^15*H^3 by positivity]

theorem near (hn : 64≤N) (hh : N^12≤H)
    (hx : X≤N*H^3) (hx' : H^3≤N*X) (hX : 1≤X)
    (hk : 2≤K) (hr : 1≤R)
    (he : X*R=K^3*H-K^2*(H+1)+(1-K)*R)
    (hd : 1≤D) (hd' : D≤N) (hmod : H-1∣2*D*X)
    (hu : 1≤u) (hu' : u≤N) (hv : 1≤v) (hv' : v≤N)
    (hw : |w|≤N) (ht : v*K=u*H+w) :
    ∃ x y : ℤ, 0<x ∧ 0<y ∧ x≤N^17 ∧ y≤N^17 ∧
      |2*y*X-x*H^3|≤N^17*H^2 := by
  have hn₀ : 1≤N := by omega
  have hH : 2≤H := by have := le_self_pow₀ hn₀ (by decide : 12≠0); omega
  obtain ⟨h₀,h₁,_,h₃⟩ := size_R hn hh hx hx' hX hk hr he hu hu' hv hv' hw ht
  obtain ⟨ha,hb⟩ := size_ab hn hd hd' hv hv' (show |u+w|≤2*N by rw [abs_le] at *; omega)
  obtain ⟨j,hj⟩ := congruence he hmod ht rfl
  obtain ⟨hj',h₄⟩ := size_j hn hh h₀ h₁ ha hb (both hd hv) hj
  have h₅ := cubic_error hn hH hx hX hk hr h₁ he hu hu' hv hv' hw ht h₃ ha hb h₄ hj
  let A := a D (u+w) v
  have h₆ : |2*A*u^3|≤N^17 := by
    apply (prod (prod (show |(2:ℤ)|≤2 by decide) ha)
      (pw (show |u|≤N by rw [abs_le]; omega) 3)).trans
    calc
      _ ≤ N*N^5*N^3 := by gcongr; omega
      _ = N^9 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn₀ (by decide)
  have h₇ : |v^3*j|≤N^17 := by
    apply (prod (pw (show |v|≤N by rw [abs_le];omega) 3) h₄).trans
    rw [←pow_add]
    exact pow_le_pow_right₀ hn₀ (by decide)
  have h₈ : |2*(v^3*j*X-A*u^3*H^3)|≤N^17*H^2 :=
    (prod (show |(2:ℤ)|≤2 by decide) h₅).trans (calc
      _ ≤ N*(N^16*H^2) := by gcongr; omega
      _ = _ := by ring)
  change 0<j*A at hj'
  rcases lt_or_ge j 0 with h|h
  · have h' : A<0 := by
      by_contra! he'
      exact (mul_nonpos_of_nonpos_of_nonneg h.le he').not_gt hj'
    have hA : 0< -A := by omega
    have hj₀ : 0< -j := by omega
    refine ⟨-(2*A*u^3),-(v^3*j),?_,?_,(neg_le_abs _).trans h₆,(neg_le_abs _).trans h₇,?_⟩
    · rw [show -(2*A*u^3)=2*(-A)*u^3 by ring]; positivity
    · rw [show -(v^3*j)=v^3*(-j) by ring]; positivity
    rw [show 2* -(v^3*j)*X- -(2*A*u^3)*H^3= -(2*(v^3*j*X-A*u^3*H^3)) by ring,abs_neg]
    exact h₈
  have hj₀ : 0<j := by
    rcases h.eq_or_lt with h|h
    · rw [←h,zero_mul] at hj'
      omega
    exact h
  have ha' : 0<A := pos_of_mul_pos_right hj' h
  refine ⟨2*A*u^3,v^3*j,by positivity,by positivity,(le_abs_self _).trans h₆,
    (le_abs_self _).trans h₇,?_⟩
  rw [show 2*(v^3*j)*X-2*A*u^3*H^3=2*(v^3*j*X-A*u^3*H^3) by ring]
  exact h₈

end A211384ABC.Slope

#print axioms A211384ABC.Slope.near
