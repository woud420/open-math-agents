import A211384BridgeFourthDiscriminant

/-!
# A height bound from the fourth-power discriminant
-/

namespace A211384Bridge.Fourth
set_option maxHeartbeats 3700000

variable {H t w n z D k M : ℤ}

private theorem bounds (hm : 100≤M) (hd : 1≤D) (hd' : D≤M)
    (hz : 1≤z) (hz' : z≤M) (hk : |k|≤M) :
    |first z D k|≤M^12 ∧ |last z D k|≤M^12 ∧
    |(6*z^2+2*z*D^2-D^4)*k|≤M^12 := by
  have hm₀ : 1≤M := by omega
  have hD : 0<D := by omega
  have hZ : 0<z := by omega
  have hM : 0<M := by omega
  have h₁ : 2*z+D^2≤3*M^2 := by
    have := pow_le_pow_left₀ hD.le hd' 2
    linarith only [this,hz',le_self_pow₀ hm₀ (by decide : 2≠0)]
  have h₂ : z+D^2≤2*M^2 := by
    have := pow_le_pow_left₀ hD.le hd' 2
    linarith only [this,hz',le_self_pow₀ hm₀ (by decide : 2≠0)]
  have h₃ : z*D^4≤M^5 := by rw [pow_succ' M];gcongr
  have h₄ : |3*z^4+2*z^3*D^2-2*z^2*D^4-3*z*D^6-D^8| ≤ 11*M^8 := by
    rw [abs_le]
    have ha : z^4≤M^8 := (pow_le_pow_left₀ hZ.le hz' _).trans (pow_le_pow_right₀ hm₀ (by decide))
    have hb : z^3*D^2≤M^8 := calc
      _ ≤ M^3*M^2 := by gcongr
      _ = M^5 := by ring
      _ ≤ M^8 := pow_le_pow_right₀ hm₀ (by decide)
    have hc : z^2*D^4≤M^8 := calc
      _ ≤ M^2*M^4 := by gcongr
      _ = M^6 := by ring
      _ ≤ M^8 := pow_le_pow_right₀ hm₀ (by decide)
    have he : z*D^6≤M^8 := calc
      _ ≤ M*M^6 := by gcongr
      _ = M^7 := by ring
      _ ≤ M^8 := pow_le_pow_right₀ hm₀ (by decide)
    constructor <;> linarith only [ha,hb,hc,he,pow_le_pow_left₀ hD.le hd' 8,
      show 0≤z^4 by positivity,show 0≤z^3*D^2 by positivity,show 0≤z^2*D^4 by positivity,
      show 0≤z*D^6 by positivity,show 0≤D^8 by positivity,show 0≤M^8 by positivity]
  refine ⟨?_,?_,?_⟩
  · unfold first
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤z*D^4*(z+D^2)*(2*z+D^2)^2)]
    calc
      _ ≤ M*(11*M^8)+M^5*(2*M^2)*(3*M^2)^2 := by gcongr
      _ = 11*M^9+18*M^11 := by ring
      _ ≤ 11*M^11+18*M^11 := by gcongr;omega
      _ ≤ M^12 := by
        rw [pow_succ M 11];linarith only [mul_le_mul_of_nonneg_right hm (by positivity : 0≤M^11),
          show 0≤M^11 by positivity]
  · unfold last
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(2*z+D^2)^2)]
    have h₅ : |k*(z-D^2)-z*D^4|≤3*M^5 := by
      apply (abs_sub ..).trans
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤z*D^4)]
      have h₆ : |z-D^2|≤2*M^2 := by rw [abs_le];constructor <;>
        linarith only [h₂,show 0<z by omega,sq_nonneg D]
      calc
        _ ≤ M*(2*M^2)+M^5 := by gcongr
        _ = 2*M^3+M^5 := by ring
        _ ≤ 3*M^5 := by linarith only [pow_le_pow_right₀ hm₀ (by decide : 3≤5)]
    calc
      _ ≤ M*(3*M^2)^2*(3*M^5) := by gcongr
      _ = 27*M^10 := by ring
      _ ≤ M^11 := by rw [pow_succ' M 10];gcongr;omega
      _ ≤ M^12 := pow_le_pow_right₀ hm₀ (by decide)
  · rw [abs_mul]
    have h₅ : |6*z^2+2*z*D^2-D^4| ≤ 9*M^4 := by
      have ha : z^2≤M^4 := (pow_le_pow_left₀ hZ.le hz' _).trans (pow_le_pow_right₀ hm₀ (by decide))
      have hb : z*D^2 ≤ M^4 := calc
        _ ≤ M*M^2 := by gcongr
        _ = M^3 := by ring
        _ ≤ M^4 := pow_le_pow_right₀ hm₀ (by decide)
      rw [abs_le]
      constructor <;> linarith only [ha,hb,pow_le_pow_left₀ hD.le hd' 4,
        sq_nonneg z,show 0≤z*D^2 by positivity,show 0≤D^4 by positivity,show 0≤M^4 by positivity]
    calc
      _ ≤ 9*M^4*M := by gcongr
      _ = 9*M^5 := by ring
      _ ≤ M^6 := by rw [pow_succ' M 5];gcongr;omega
      _ ≤ M^12 := pow_le_pow_right₀ hm₀ (by decide)

private theorem gap {a b c : ℤ} (ha : 0<a) (hc : c≠0) (hl : |c|<a)
    (he : b^2=a^2+c) : False := by
  rcases lt_or_gt_of_ne hc with h|h
  · have h₀ : |b|<a := by
      apply lt_of_pow_lt_pow_left₀ 2 ha.le;rw [sq_abs];omega
    have h₁ := pow_le_pow_left₀ (abs_nonneg b) (show |b|≤a-1 by omega) 2
    rw [sq_abs] at h₁
    linarith only [h₁,he,h,hl,neg_le_abs c]
  have h₀ : a < |b| := by
    apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg b);rw [sq_abs];omega
  have h₁ := pow_le_pow_left₀ (show 0≤a+1 by omega) (show a+1 ≤ |b| by omega) 2
  rw [sq_abs] at h₁
  linarith only [h₁,he,h,hl,le_abs_self c,ha]

theorem exclude (hm : 100≤M) (hd : 1≤D) (hd' : D≤M)
    (hz : 1≤z) (hz' : z≤M) (hk : |k|≤M) (hk' : k≠0) (hw : M^20≤w)
    (h : t^2-w^2=(D*t-n*w)*(H+1))
    (h₁ : z*H=(n-w)^2+D*t) (h₂ : k+z*w^2=D^2*(D*t-n*w)) : False := by
  obtain ⟨a,ha⟩ := square h h₁ h₂
  obtain ⟨hs,ht,hu⟩ := bounds hm hd hd' hz hz' hk
  let A := first z D k
  let B := last z D k
  have hM : 1≤M := by omega
  have h₀ : 1≤w := (one_le_pow₀ hM).trans hw
  have h₃ : 0<w := by omega
  have h₅ : 1≤w^2 := one_le_pow₀ h₀
  have h₆ : M^12<w^2 := by
    have h₆ := (pow_lt_pow_right₀ (show 1<M by omega) (by decide : 12<20)).trans_le hw
    exact h₆.trans_le (le_self_pow₀ h₀ (by decide))
  have h₇ : A*w^2+B≠0 := by
    intro h₇
    have hn : A≠0 := fun e => by
      rw [e,zero_mul,zero_add] at h₇
      exact ((nonzero (by omega : 0<D) (by omega : 0<z) hk').resolve_left
        (not_not.mpr e)) h₇
    have h₈ : |A| * w^2 ≤ M^12 := by
      rw [←abs_of_nonneg (sq_nonneg w),←abs_mul,show A*w^2= -B by omega,abs_neg];exact ht
    exact h₆.not_ge ((le_mul_of_one_le_left (sq_nonneg w) (show 1 ≤ |A| by have := abs_pos.mpr hn;omega)).trans h₈)
  have h₈ : |A*w^2+B|≤2*M^12*w^2 := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sq_nonneg w)]
    have hb : |B|≤M^12*w^2 := ht.trans (le_mul_of_one_le_right (by positivity) h₅)
    change |A|≤M^12 at hs
    linarith only [hb,mul_le_mul_of_nonneg_right hs (sq_nonneg w)]
  have h₉ : |4*D^4*k*(A*w^2+B)| ≤ 8*M^17*w^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤4*D^4)]
    calc
      _ ≤ 4*M^4*M*(2*M^12*w^2) := by gcongr
      _ = _ := by ring
  have h₁₀ : 8*M^17<w := by
    apply lt_of_le_of_lt _ (lt_of_lt_of_le (pow_lt_pow_right₀ (show 1<M by omega)
      (by decide : 18<20)) hw)
    rw [pow_succ' M 17];gcongr;omega
  have h₁₁ : w^3 ≤ main w z D k := by
    have hc : 1≤2*z+D^2 := by nlinarith
    have hc' : 2≤z*(2*z+D^2)^2 := by
      apply (show 2≤(2*z+D^2)^2 by nlinarith).trans
      exact le_mul_of_one_le_left (by positivity) hz
    have h₁₂ := mul_le_mul_of_nonneg_right ((abs_le.mp hu).1) h₃.le
    have h₁₃ := mul_le_mul_of_nonneg_right h₆.le h₃.le
    unfold main
    linarith only [h₁₂,h₁₃,mul_le_mul_of_nonneg_right hc' (by positivity : 0≤w^3)]
  have h₁₂ : 0<D := by omega
  have h₁₃ : 0 < main w z D k := lt_of_lt_of_le (by positivity) h₁₁
  refine gap (by positivity) (mul_ne_zero (mul_ne_zero (by positivity) hk') h₇) ?_ ha
  apply h₉.trans_lt
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left h₁₃.le (one_le_pow₀ hd))
  apply lt_of_lt_of_le _ h₁₁
  rw [pow_succ' w 2]
  exact mul_lt_mul_of_pos_right h₁₀ (by positivity)

end A211384Bridge.Fourth
