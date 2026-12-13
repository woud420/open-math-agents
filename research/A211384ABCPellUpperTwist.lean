import A211384ABCPellUpperCarry
import A211384ABCPellUpperMod

/-!
# Two independent twists at the upper sextic

Write A=2dj² and k=DI². In centered coordinates x=3m−2, W=3jr,
Z=9j²Ic² the equations have the form
  W³=A x³+u x+v,   d Z³=d k A² x⁶+L x⁴+J x³+F x²+U x+S.
If kA or kA² is a cube, subtract a matching cube (t xW)³ or
(t x²)³. The first two coefficients violate the congruence in
the carry lemma in both cases.
-/

namespace A211384ABC.UpperSlope

set_option maxHeartbeats 2200000
set_option exponentiation.threshold 2000

def u (d j : ℤ) := j^2*(9*j-15*d)
def v (d j : ℤ) := -j^2*(14*d+9*j)
def L₁ (d j k : ℤ) := k*d^2*j^4*(72*j-60*d)
def J₁ (d j k : ℤ) := k*d^2*j^4*(36*j-56*d)
def L₂ (d j k : ℤ) := k*d^2*j^4*(54*j-30*d)
def J₂ (d j k : ℤ) := k*d^2*j^4*(54*j-28*d)
def F (d j k : ℤ) := k*d*j^4*(405*j^2-540*d*j+225*d^2)
def U (d j k : ℤ) := k*d*j^4*first d j
def S (d j k : ℤ) := k*j^4*constant d j
def B (d j k : ℤ) := -2*k*d^2*j^4*(14*d+9*j)

private theorem bounds {N d j k : ℤ} (hn : 100≤N) (hd : 0<d) (hd' : d≤N)
    (hj : 0<j) (hj' : j≤N) (hk : 0<k) (hk' : k≤N^3) :
    let M:=N^20
    |u d j|≤M ∧ |v d j|≤M ∧ |L₁ d j k|≤M ∧ |J₁ d j k|≤M ∧
      |L₂ d j k|≤M ∧ |J₂ d j k|≤M ∧ |F d j k|≤M ∧ |U d j k|≤M ∧
      |S d j k|≤M ∧ |B d j k|≤M := by
  intro M
  have hn₀ : 0<N := by omega
  have h₁ : 3000*N^10≤M := calc
    _ ≤ N^2*N^10 := by gcongr;nlinarith
    _ = N^12 := by ring
    _ ≤ M := pow_le_pow_right₀ (by omega) (by decide)
  have h₂ : 3000*N^3≤M := le_trans (by gcongr;omega) h₁
  have h₃ : d^2≤N^2 := by gcongr
  have h₄ : j^2≤N^2 := by gcongr
  have h₅ : d*j≤N^2 := by rw [sq];gcongr
  have h₆ : 0≤d*j := by positivity
  have h₇ : 0≤d^2 := by positivity
  have h₈ : 0≤j^2 := by positivity
  have h₉ : k*d^2*j^4 ≤ N^9 := calc
    _ ≤ N^3*N^2*N^4 := by gcongr
    _ = _ := by ring
  have h₁₀ : k*d*j^4 ≤ N^8 := calc
    _ ≤ N^3*N*N^4 := by gcongr
    _ = _ := by ring
  have h₁₁ : k*j^4 ≤ N^7 := calc
    _ ≤ N^3*N^4 := by gcongr
    _ = _ := by ring
  have h₁₂ : |constant d j|≤3000*N^3 := by
    have h₁₃ : d^3 ≤ N^3 := by gcongr
    have h₁₄ : j^3 ≤ N^3 := by gcongr
    have h₁₅ : d^2*j≤N^3 := by rw [pow_succ N];gcongr
    have h₁₆ : d*j^2≤N^3 := by rw [pow_succ' N];gcongr
    rw [abs_le]
    unfold constant
    constructor <;> nlinarith only [h₁₃,h₁₄,h₁₅,h₁₆,
      show 0≤d^3 by positivity,show 0≤j^3 by positivity,show 0≤d^2*j by positivity,
      show 0≤d*j^2 by positivity]
  have h₁₃ : |first d j|≤3000*N^2 := by
    rw [abs_le]
    unfold first
    constructor <;> nlinarith only [h₃,h₄,h₅,h₆,h₇,h₈]
  have h₁₄ : |405*j^2-540*d*j+225*d^2|≤3000*N^2 := by
    rw [abs_le]
    constructor <;> nlinarith only [h₃,h₄,h₅,h₆,h₇,h₈]
  have hsm : N^2*(3000*N) ≤ M := by nlinarith only [h₂]
  have hlin : N^9*(3000*N) ≤ M := by nlinarith only [h₁]
  have hquad : N^8*(3000*N^2) ≤ M := by nlinarith only [h₁]
  have hcub : N^7*(3000*N^3) ≤ M := by nlinarith only [h₁]
  unfold u v L₁ J₁ L₂ J₂ F U S B
  rw [show -2*k*d^2*j^4*(14*d+9*j) = k*d^2*j^4*(-28*d-18*j) by ring]
  simp only [abs_mul,abs_neg,abs_pow,abs_of_pos hd,abs_of_pos hj,abs_of_pos hk]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (show j^2*|9*j-15*d| ≤ N^2*(3000*N) by gcongr;rw [abs_le];omega).trans hsm
  · exact (show j^2*|14*d+9*j| ≤ N^2*(3000*N) by gcongr;rw [abs_le];omega).trans hsm
  · exact (mul_le_mul h₉ (by rw [abs_le];omega) (abs_nonneg _) (by positivity)).trans hlin
  · exact (mul_le_mul h₉ (by rw [abs_le];omega) (abs_nonneg _) (by positivity)).trans hlin
  · exact (mul_le_mul h₉ (by rw [abs_le];omega) (abs_nonneg _) (by positivity)).trans hlin
  · exact (mul_le_mul h₉ (by rw [abs_le];omega) (abs_nonneg _) (by positivity)).trans hlin
  · exact (mul_le_mul h₁₀ h₁₄ (abs_nonneg _) (by positivity)).trans hquad
  · exact (mul_le_mul h₁₀ h₁₃ (abs_nonneg _) (by positivity)).trans hquad
  · exact (mul_le_mul h₁₁ h₁₂ (abs_nonneg _) (by positivity)).trans hcub
  · exact (mul_le_mul h₉ (by rw [abs_le];omega) (abs_nonneg _) (by positivity)).trans hlin

private theorem anisotropic_int {d j : ℤ} (hd : 0<d) (hj : 0<j) :
    first d j * (d*(first d j)^3+54*(14*d+9*j)*(constant d j)^2) ≠ 0 := by
  have h := anisotropic (by omega : 0<d.toNat) (j:=j.toNat)
  rw [Int.toNat_of_nonneg hd.le,Int.toNat_of_nonneg hj.le] at h
  exact h

theorem limit {x W Z N d j k : ℤ}
    (hn : 100≤N) (hx : N^2000≤x) (hd : 0<d) (hd' : d≤N)
    (hj : 0<j) (hj' : j≤N) (hk : 0<k) (hk' : k≤N^3)
    (hw : 0≤W) (hz : 0≤Z)
    (he : W^3=2*d*j^2*x^3+u d j*x+v d j)
    (hq : d*Z^3=d*k*(2*d*j^2)^2*x^6+
       (x*(x*(x*(x*L₁ d j k+J₁ d j k)+F d j k)+U d j k)+S d j k)) :
    ∀ t : ℤ, 0≤t → 2*d*j^2≠t^3 ∧
      2*d*j^2*k≠t^3 ∧ (2*d*j^2)^2*k≠t^3 := by
  intro t ht
  have hn₀ : 0<N := by omega
  have hx₀ : 0<x := (pow_pos hn₀ _).trans_le hx
  let M := N^20
  have hm : N≤M := le_self_pow₀ (by omega) (by decide)
  have hM : 100≤M := hn.trans hm
  have hM' : M^100≤x := by unfold M;rw [←pow_mul];exact hx
  have hd₀ := hd'.trans hm
  have h₀ : 0<2*d*j^2 := by positivity
  obtain ⟨hu,hv,hl₁,hj₁,hl₂,hj₂,hf,hU,hS,hB⟩ := bounds hn hd hd' hj hj' hk hk'
  have h₁ : x^3≤2*W^3 := by
    have h₂ := terms hM hM'
    have h₃ : M≤M^10 := le_self_pow₀ (by omega) (by decide)
    have h₄ := (abs_le.mp hu).1
    have h₅ := (abs_le.mp hv).1
    have h₆ : 4*M≤x := by omega
    have h₇ : 4*M*x≤x^2 := by rw [sq];gcongr
    have h₈ : 4*M≤x^2 := h₆.trans (le_self_pow₀ (by omega) (by decide))
    have h₉ : x^3≤2*d*j^2*x^3 := le_mul_of_one_le_left (by positivity) h₀
    nlinarith only [he,h₉,mul_le_mul_of_nonneg_right h₄ hx₀.le,h₅,h₇,h₈,
      pow_le_pow_right₀ (by omega : 1≤x) (by decide : 2≤3)]
  constructor
  · intro ht'
    have ht₀ : 0<t := by
      by_contra! h
      rw [show t=0 by omega] at ht'
      omega
    have hv₀ := minor hM hM' hw ht₀ hu hv (by rw [he,mul_pow,←ht'])
    have hv₁ : 0<j^2*(14*d+9*j) := by positivity
    unfold v at hv₀
    rw [neg_mul] at hv₀
    omega
  constructor
  · intro ht'
    have ht₀ : 0<t := by
      by_contra! h
      rw [show t=0 by omega] at ht'
      have : 0<2*d*j^2*k := by positivity
      omega
    have hp : x^3≤2*(t*W)^3 := h₁.trans (by
      gcongr
      exact le_mul_of_one_le_left hw ht₀)
    have h₂ : d*(Z^3-(x*(t*W))^3)=
        x*(x*(x*(x*L₂ d j k+J₂ d j k)+F d j k)+U d j k)+S d j k := by
      rw [mul_pow x, mul_pow t, he,←ht',mul_sub,hq]
      unfold L₁ L₂ J₁ J₂ u v
      ring
    have h₃ : x∣d*(t*W)^3-B d j k := by
      refine ⟨d*(2*d*j^2*k)*(2*d*j^2*x^2+u d j),?_⟩
      rw [mul_pow,he,←ht']
      unfold B v
      ring
    exact False.elim (by
      have := carry hM hM' hd hd₀ hz (by positivity) hp hl₂ hj₂ hf hU hS hB h₂ h₃
      have h₄ : d*(first d j)^3+54*(14*d+9*j)*(constant d j)^2=0 := by
        apply mul_left_cancel₀ (show k^3*d^2*j^12≠0 by positivity)
        unfold U S B at this
        linear_combination this
      exact (anisotropic_int hd hj) (by rw [h₄,mul_zero]))
  · intro ht'
    have ht₀ : 0<t := by
      by_contra! h
      rw [show t=0 by omega] at ht'
      have : 0<(2*d*j^2)^2*k := by positivity
      omega
    have hp : x^3≤2*(t*x)^3 := by
      have h₂ : x≤t*x := le_mul_of_one_le_left hx₀.le ht₀
      exact (pow_le_pow_left₀ hx₀.le h₂ 3).trans (by nlinarith only [show 0<(t*x)^3 by positivity])
    have h₂ : d*(Z^3-(x*(t*x))^3)=
        x*(x*(x*(x*L₁ d j k+J₁ d j k)+F d j k)+U d j k)+S d j k := by
      rw [mul_pow x,mul_pow t,←ht',mul_sub,hq]
      ring
    have h₃ : x∣d*(t*x)^3-0 := ⟨d*t^3*x^2,by ring⟩
    have h₄ := carry hM hM' hd hd₀ hz (by positivity) hp hl₁ hj₁ hf hU hS
      (by rw [abs_zero];omega) h₂ h₃
    have h₅ : first d j≠0 := left_ne_zero_of_mul (anisotropic_int hd hj)
    have h₆ : (U d j k)^3≠0 := by unfold U;positivity
    exact h₆ (by rw [h₄];ring)

end A211384ABC.UpperSlope
