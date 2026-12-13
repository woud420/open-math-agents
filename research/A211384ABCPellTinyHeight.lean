import A211384ABCPellTinyMod
import A211384ABCPellTinyReflect

/-!
# Heights after the two congruences

Use N to absorb the small quantities D, R and X/H³. Then w>N^500
while the quotient j and all auxiliary coefficients are at most N^16.
-/

namespace A211384ABC.Tiny

set_option maxHeartbeats 3000000

variable {K R d D H N w j : ℤ}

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


private theorem height_w (hn : 2^32≤N) (hR : 1≤R) (hr : R≤N)
    (hD : 1≤D) (hd : D≤N) (hK : N≤K)
    (hk : 16*K≤H) (hk' : N^500*H<K^2) (hk'' : K^3≤N^3*H^2)
    (hw : w*(H^2-1)=D*(H*S K R-T K R)) :
    N^500<w ∧ w^2≤N^6*K ∧ K^2≤2*w*H-D*S K R := by
  have hn' : 1≤N := by omega
  have hK' : 1≤K := by omega
  have hH : 2≤H := by omega
  have ht : 0≤T K R := by
    unfold T
    nlinarith only [hR,pow_le_pow_right₀ hK' (by decide : 2≤3)]
  have ht' : 4*T K R≤H*K^2 := by
    unfold T
    have h₀ : R≤K^2 := (show R≤K by omega).trans (le_self_pow₀ hK' (by decide))
    nlinarith only [h₀,mul_le_mul_of_nonneg_right hk (sq_nonneg K),show 0≤K^3 by positivity]
  have hs : 2*K^2≤S K R := by unfold S; nlinarith
  have hs' : S K R≤4*K^2 := by unfold S; nlinarith
  have h₁ : H*K^2 ≤ H*S K R-T K R := by
    linarith only [ht,ht',mul_le_mul_of_nonneg_left hs (by omega : 0≤H)]
  have hw₀ : 0<w := by
    apply pos_of_mul_pos_left (b:=H^2-1) _ (by nlinarith)
    rw [hw]
    have : 0<H*S K R-T K R := lt_of_lt_of_le (by positivity) h₁
    positivity
  have hu : K^2≤2*w*H-D*S K R := by
    apply le_of_mul_le_mul_left _ (show 0<H by omega)
    have h₂ := mul_le_mul_of_nonneg_left ht' (by omega : 0≤D)
    have h₃ := mul_le_mul_of_nonneg_left hs (show 0≤D*H by positivity)
    have h₄ := le_mul_of_one_le_left (show 0≤H*K^2 by positivity) hD
    nlinarith only [h₂,h₃,h₄,hw,hw₀]
  have h₅ : K^2≤D*S K R := by
    have h₆ : K^2≤S K R := by linarith only [hs,sq_nonneg K]
    exact h₆.trans (le_mul_of_one_le_left ((sq_nonneg _).trans h₆) hD)
  have hw₁ : N^500<w := lt_of_mul_lt_mul_right (show N^500*H<w*H by linarith only [hu,h₅,hk']) (by omega)
  have hw₂ : w*H≤8*D*K^2 := by
    apply le_of_mul_le_mul_right _ (show 0<H by omega)
    have h₂ := mul_le_mul_of_nonneg_left hs' (show 0≤D*H by positivity)
    linarith only [h₂,hw,mul_nonneg (by omega : 0≤D) ht,
      mul_le_mul_of_nonneg_left (show H^2≤2*(H^2-1) by nlinarith) hw₀.le]
  refine ⟨hw₁,?_,hu⟩
  apply le_of_mul_le_mul_right _ (show 0<H^2 by positivity)
  calc
    w^2*H^2 = (w*H)^2 := by ring
    _ ≤ (8*D*K^2)^2 := pow_le_pow_left₀ (by positivity) hw₂ _
    _ = 64*D^2*K*K^3 := by ring
    _ ≤ N*N^2*K*(N^3*H^2) := by gcongr; omega
    _ = N^6*K*H^2 := by ring

private theorem coeffs (hn : 2^32≤N) (hR : 1≤R) (hr : R≤N)
    (hd : 1≤d) (hd' : d^8≤N) :
    |α R d|≤N^3 ∧ |β R d|≤N^3 ∧ |γ R d|≤N^3 ∧
      |d^2*f R d|≤N^2 ∧ |d*(d+1)*g R d|≤N^2 ∧ (R+d^2)^2≤N^3 := by
  have hd₂ := (pow_le_pow_right₀ hd (by decide : 2≤8)).trans hd'
  have h₀ : |R-d^2|≤N := by rw [abs_le]; constructor <;> nlinarith
  have h₁ : |R-d*(d+2)|≤3*N := by rw [abs_le]; constructor <;> nlinarith
  have h₂ : |f R d|≤5*d*N := by
    unfold f; rw [abs_le]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hr (show 0≤2*d+1 by positivity),
      mul_le_mul_of_nonneg_left hd₂ (show 0≤2*(d+1) by positivity),hn,hd,
      show 0≤(2*d+1)*R by positivity,show 0≤2*d^2*(d+1) by positivity,
      le_mul_of_one_le_left (by omega : 0≤N) hd]
  have h₃ : |g R d|≤6*d*N := by
    unfold g; rw [abs_le]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hr (show 0≤2*d+1 by positivity),
      mul_le_mul_of_nonneg_left hd₂ (show 0≤2*(d+2) by positivity),hn,hd,
      show 0≤(2*d+1)*R by positivity,show 0≤2*d^2*(d+2) by positivity,
      le_mul_of_one_le_left (by omega : 0≤N) hd]
  have h₄ : |d+1|≤2*d := by rw [abs_le]; omega
  have h₅ : R+d^2≤2*N := by omega
  have h₆ := prod (show |d^2|≤d^2 by rw [abs_of_nonneg (sq_nonneg _)]) h₂
  have hd₀ := show |d|≤d by rw [abs_of_pos (by omega : 0<d)]
  have h₇ := prod (prod hd₀ h₄) h₃
  have h₈ : 2^32*N≤N^2 := by nlinarith
  have h₉ : 2^32*N^2≤N^3 := by nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg N)]
  have h₁₀ : 60*d^6*N^2≤N^3 := by
    have h₁ : (60*d^6)^4≤N^4 := calc
      _ = 60^4*(d^8)^3 := by ring
      _ ≤ N*N^3 := by gcongr;omega
      _ = _ := by ring
    exact (mul_le_mul_of_nonneg_right
      (le_of_pow_le_pow_left₀ (by decide : 4≠0) (by omega) h₁) (sq_nonneg _)).trans
      (by apply le_of_eq;ring)
  have h₁₁ := (mul_le_mul_of_nonneg_right
    (show 60*d^3≤N by
      rw [show N^3=N*N^2 by ring] at h₁₀
      have h := le_of_mul_le_mul_right h₁₀ (show 0<N^2 by positivity)
      linarith only [h,pow_le_pow_right₀ hd (by decide : 3≤6)])
      (by omega : 0≤N))
  unfold α β γ
  refine ⟨(prod h₀ h₁).trans ?_, (sum (prod h₆ h₁) (prod h₇ h₀)).trans ?_,
    (prod (prod (prod (pw hd₀ 3) h₄) h₂) h₃).trans ?_, h₆.trans ?_, h₇.trans ?_,
    (pow_le_pow_left₀ (by positivity) h₅ 2).trans ?_⟩ <;>
    linarith only [h₈,h₉,hn,sq_nonneg N,h₁₀,h₁₁,
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide : 3≤6)) (sq_nonneg N),
      show 0≤d^3*N by positivity,show 0≤d^3*N^2 by positivity]

private theorem not_zero {a b : ℤ} (hn : 2^32≤N) (hw : N^500<w)
    (hd : 1≤D) (hd' : D≤N) (hb : |b|≤N^2)
    (he : a=0 → b≠0) : a*w+b*D≠0 := by
  have hn₀ : 1≤N := by omega
  have hw₀ : 1≤w := (one_le_pow₀ hn₀).trans hw.le
  intro h
  have h₀ : a≠0 := by
    intro ha
    rw [ha,zero_mul,zero_add] at h
    exact mul_ne_zero (he ha) (by omega) h
  have h₁ := prod hb (show |D|≤N by rw [abs_le]; omega)
  rw [show b*D= -(a*w) by omega,abs_neg,abs_mul,abs_of_pos (by omega : 0<w)] at h₁
  have h₂ := (le_mul_of_one_le_left (by omega : 0≤w)
    (show 1≤|a| by have := abs_pos.mpr h₀; omega)).trans h₁
  have h₃ : N^2*N≤N^500 := by rw [←pow_succ]; exact pow_le_pow_right₀ hn₀ (by decide)
  omega

private theorem height_j (hn : 2^32≤N) (hR : 1≤R) (hr : R≤N)
    (hD : 1≤D) (hd : D≤N) (hK : N≤K) (hd₁ : 1≤d) (hd' : d^8≤N)
    (hw : N^500<w) (hw' : w^2≤N^6*K)
    (hj : j*(K+d)=(R+d^2)^2*(α R d*w^2+β R d*D*w+γ R d*D^2)) :
    j≠0 ∧ α R d≠0 ∧ |j|≤N^13 := by
  have hn₀ : 1≤N := by omega
  have hn₁ : N^2≤N^500 := pow_le_pow_right₀ hn₀ (by decide)
  have hn₂ : N≤N^2 := le_self_pow₀ hn₀ (by decide)
  have hd₀ : |D|≤N := by rw [abs_le]; omega
  have hw₀ : 0<w := by omega
  have hw₁ : |w|≤w := by rw [abs_of_pos hw₀]
  have hw₂ : |w^2|≤w^2 := by rw [abs_of_nonneg (sq_nonneg _)]
  obtain ⟨ha,hb,hc,hf,hg,hv⟩ := coeffs hn hR hr hd₁ hd'
  have hv' : |(R+d^2)^2|≤N^3 := by rw [abs_of_nonneg (sq_nonneg _)]; exact hv
  have hj₀ : j≠0 := by
    have h₁ := not_zero (a:=R-d^2) hn hw hD hd hf (by
      intro h
      unfold f
      rw [show R=d^2 by omega,show (2*d+1)*d^2-2*d^2*(d+1)= -(d^2) by ring]
      exact mul_ne_zero (by positivity) (neg_ne_zero.mpr (by positivity)))
    have h₂ := not_zero (a:=R-d*(d+2)) hn hw hD hd hg (by
      intro h
      unfold g
      rw [show R=d*(d+2) by omega,show (2*d+1)*(d*(d+2))-2*d^2*(d+2)=d*(d+2) by ring]
      positivity)
    intro h
    have h₃ : (R+d^2)^2*((R-d^2)*w+d^2*f R d*D)*((R-d*(d+2))*w+d*(d+1)*g R d*D)=0 := by
      rw [h,zero_mul] at hj
      unfold α β γ at hj
      linear_combination -hj
    exact mul_ne_zero (mul_ne_zero (by positivity) h₁) h₂ h₃
  have hj₁ := congrArg abs hj
  rw [abs_mul,abs_of_pos (by omega : 0<K+d)] at hj₁
  have h₁ := prod (prod hb hd₀) hw₁
  have h₂ := prod hc (pw hd₀ 2)
  have ha' : α R d≠0 := by
    intro h
    rw [h,zero_mul,zero_add] at hj₁
    have h₃ := le_mul_of_one_le_left (by omega : 0≤K+d)
      (show 1≤|j| by have := abs_pos.mpr hj₀; omega)
    have h₄ : K≤2*N^7*w := calc
      _ ≤ K+d := by omega
      _ ≤ |j| *(K+d) := h₃
      _ = _ := hj₁
      _ ≤ N^3*(N^3*N*w+N^3*N^2) := prod hv' (sum h₁ h₂)
      _ ≤ N^3*(N^3*N*w+N^3*(N*w)) := by
        rw [sq N]
        gcongr; omega
      _ = _ := by ring
    have h₅ : w^2≤2*N^13*w := hw'.trans
      ((mul_le_mul_of_nonneg_left h₄ (by positivity : 0≤N^6)).trans (by apply le_of_eq; ring))
    have h₆ := le_of_mul_le_mul_right (show w*w≤2*N^13*w by rwa [←sq]) hw₀
    have h₇ : 2*N^13≤N^500 := calc
      _ ≤ N*N^13 := by gcongr; omega
      _ = N^14 := by ring
      _ ≤ _ := pow_le_pow_right₀ hn₀ (by decide)
    omega
  refine ⟨hj₀,ha',?_⟩
  apply le_of_mul_le_mul_right _ (show 0<K+d by omega)
  calc
    _ = _ := hj₁
    _ ≤ N^3*(N^3*w^2+N^3*N*w+N^3*N^2) := prod hv' (sum (sum (prod ha hw₂) h₁) h₂)
    _ ≤ N^3*(N^3*w^2+N^3*w*w+N^3*w^2) := by gcongr <;> omega
    _ = 3*N^6*w^2 := by ring
    _ ≤ N*N^6*(N^6*K) := by gcongr; omega
    _ = N^13*K := by ring
    _ ≤ _ := by gcongr; omega

theorem impossible_shift {X Y : ℤ}
    (hn : 2^32≤N) (hR : 1≤R) (hr : R≤N)
    (hD : 1≤D) (hd : D≤N) (hK : N^2<K)
    (hk : 16*K≤H) (hk' : N^500*H<K^2) (hk'' : K^3≤N^3*H^2)
    (hd₀ : 0≤d) (hd' : d^8≤N)
    (hx : X=Y+1) (her : X*R=K^3*H-K^2*(H+1)+(1-K)*R)
    (hmod : H^2-1 ∣ D*(H*(X+Y)+1))
    (hp : K+d ∣ (R-H*d^2)*(R-H*d^2-d*(H+1))) : False := by
  have hn₀ : 1≤N := by omega
  have hK' : N≤K := (le_self_pow₀ hn₀ (by decide : 2≠0)).trans hK.le
  by_cases hdz : d=0
  · subst d
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_mul,sub_zero,add_zero,←sq] at hp
    have := (Int.le_of_dvd (by positivity) hp).trans (pow_le_pow_left₀ (by omega) hr _)
    omega
  have hd₁ : 1≤d := by omega
  have hd₂ : d≤N := (le_self_pow₀ hd₁ (by decide : 8≠0)).trans hd'
  obtain ⟨w,hw⟩ := first_normalized hx her hmod
  obtain ⟨hw₁,hw₂,hu⟩ := height_w hn hR hr hD hd hK' hk hk' hk'' hw
  obtain ⟨j,hj⟩ := quotient (second hw hp)
  obtain ⟨hj₀,ha₀,hj₁⟩ := height_j hn hR hr hD hd hK' hd₁ hd' hw₁ hw₂ hj
  obtain ⟨ha,hb,hc,_,_,hv⟩ := coeffs hn hR hr hd₁ hd'
  let n := (R+d^2)^2*D^2
  have hn' : 0<n := by unfold n; positivity
  have hn'' : |n|≤N^5 := by
    rw [abs_of_pos hn',show N^5=N^3*N^2 by ring]
    unfold n
    gcongr
  have h₀ : 65536≤N^16 := (show 65536≤N by omega).trans (le_self_pow₀ hn₀ (by decide))
  have h₁ : (N^16)^25<w := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hn₀ (by decide : 16*25≤500)).trans_lt hw₁
  have h₂ : w^2≤N^16*K :=
    hw₂.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn₀ (by decide)) (by omega))
  have h₃ : N^3*N^5≤N^16 := by rw [← pow_add]; exact pow_le_pow_right₀ hn₀ (by decide)
  have h₄ : N^13≤N^16 := pow_le_pow_right₀ hn₀ (by decide)
  have h₅ : N≤N^16 := le_self_pow₀ hn₀ (by decide)
  have h₆ : |γ R d*n-d*j|≤N^16 := by
    apply (diff (prod hc hn'') (prod (show |d|≤N by rw [abs_le]; omega) hj₁)).trans
    have h₆ : N^3*N^5≤N^13 := by rw [← pow_add]; exact pow_le_pow_right₀ hn₀ (by decide)
    have h₇ : 2*N^14≤N^16 := calc
      _ ≤ N^2*N^14 := by
        exact mul_le_mul_of_nonneg_right
          ((show 2≤N by omega).trans (le_self_pow₀ hn₀ (by decide))) (by positivity)
      _ = _ := by ring
    linarith only [h₆,h₇,pow_le_pow_right₀ hn₀ (by decide : 13≤14)]
  have h₇ : j*D^2*K=α R d*n*w^2+β R d*n*D*w+(γ R d*n-d*j)*D^2 := by
    unfold n
    linear_combination D^2*hj
  have h₈ : (2*w*H-D*S K R)^2=D^2*(2*K^2+2*K*R-R)^2-4*D*w*(2*K^3-2*K^2+R)+4*w^2 := by
    unfold S T at hw
    unfold S
    linear_combination 4*w*hw
  exact no_quadratic h₀ h₁ h₂ hu (by omega)
    (show |R|≤N^16 by rw [abs_of_pos (by omega : 0<R)]; omega)
    ((prod ha hn'').trans h₃) ((prod hb hn'').trans h₃) h₆ (hj₁.trans h₄)
    (show |D|≤N^16 by rw [abs_of_pos (by omega : 0<D)]; omega)
    hj₀ (by omega) (mul_ne_zero ha₀ hn'.ne') h₇ h₈

theorem impossible {X Y E F : ℤ}
    (hn : 2^32≤N) (hR : 1≤R) (hr : R≤N)
    (hD : 1≤D) (hd : D≤N) (hK : N^2<K)
    (hk : 16*K≤H) (hk' : N^500*H<K^2) (hk'' : K^3≤N^3*H^2)
    (hd' : d=0 ∨ d=1 ∨ d=2)
    (hx : X=Y+1) (hy : Y=K*F) (he : E=F+1)
    (her : E*R+K*(H+1)=H*K^2)
    (hmod : H^2-1 ∣ D*(H*(X+Y)+1))
    (hp : K+d ∣ (R-H*d^2)*(R-H*d^2-d*(H+1))) : False := by
  have h₁ : X*R=K^3*H-K^2*(H+1)+(1-K)*R := by
    linear_combination R*hx+R*hy-K*R*he+K*her
  exact impossible_shift hn hR hr hD hd hK hk hk' hk'' (by omega)
    (by rcases hd' with rfl|rfl|rfl <;> omega) hx h₁ hmod hp

end A211384ABC.Tiny

#print axioms A211384ABC.Tiny.impossible_shift
#print axioms A211384ABC.Tiny.impossible
