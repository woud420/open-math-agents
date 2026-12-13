import A211384ABCEarly

/-!
# Congruences in the critical range for multiplicity five

If the mass test fails, most of H−1 divides X and most of
H+1 divides Y. In fact there is a single D with D^100 < H
such that H²−1 divides D(H(X+Y)+1).
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

set_option maxHeartbeats 2000000
set_option exponentiation.threshold 30000

theorem critical_modulus {X Y H A B : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 20000) :
    ∃ D : ℕ, 0<D ∧ D^100 < H ∧ H^2-1 ∣ D*(H*(X+Y)+1) ∧
      H-1 ∣ 2*D*X ∧ H+1 ∣ 2*D*Y := by
  let T := (Y*H+1)*(X*H+1)
  let G := radical (Nat.gcd (X*Y) T)
  obtain ⟨P,R,D,_,hr,hd,_,hG,hrd⟩ := thin_residual hx hy hh ha hb ht hl hm
  have h₁ : G ∣ H*(X+Y)+1 := by
    have h₂ : G ∣ X*Y := (rad_dvd _).trans (Nat.gcd_dvd_left ..)
    have h₃ : G ∣ T := (rad_dvd _).trans (Nat.gcd_dvd_right ..)
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left h₂ (H^2))).mp
    rw [show X*Y*H^2+(H*(X+Y)+1)=T by unfold T; ring]
    exact h₃
  have h₄ : H^2-1 ∣ D*(H*(X+Y)+1) := by
    rw [hG,mul_comm _ D]
    exact Nat.mul_dvd_mul dvd_rfl h₁
  have h₅ := ((Nat.pow_le_pow_left (Nat.le_mul_of_pos_left D hr) 100).trans_lt hrd)
  have he : H^2-1=(H+1)*(H-1) := by simpa using Nat.pow_two_sub_pow_two H 1
  rw [he] at h₄
  refine ⟨D,hd,h₅,by rw [he]; exact h₄,?_,?_⟩
  · have h₆ := (dvd_mul_left (H-1) (H+1)).trans h₄
    obtain ⟨h,rfl⟩ : ∃ h, H=h+1 := ⟨H-1,by omega⟩
    rw [Nat.add_sub_cancel,show D*((h+1)*(X+Y)+1)=h*(D*(X+Y))+2*D*X by rw [hx];ring] at h₆
    rw [Nat.add_sub_cancel]
    exact (Nat.dvd_add_right (dvd_mul_right ..)).mp h₆
  have h₆ := (dvd_mul_right (H+1) (H-1)).trans h₄
  apply (Nat.dvd_add_right h₆).mp
  rw [show D*(H*(X+Y)+1)+2*D*Y=(H+1)*(D*(X+Y)) by rw [hx]; ring]
  exact dvd_mul_right ..

private theorem root_mod {K E F X H d t D : ℕ}
    (hh : 1<H) (hk : K=H*t) (he : E=F+1) (hx : X=K*F+1)
    (hr : E*(H*d^2)+K*(H+1)=H*K^2) (hd : H-1 ∣ 2*D*X) :
    (H-1:ℤ) ∣ 2*D*((t:ℤ)^3-2*t^2-(d:ℤ)^2*t+d^2) := by
  have h₀ : E*d^2+t*(H+1)=H^2*t^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<H by omega)
    rw [hk] at hr
    linear_combination hr
  have h₁ : (E:ℤ)*d^2+t*(H+1)=H^2*(t:ℤ)^2 := by exact_mod_cast h₀
  have h₂ : (E:ℤ)=F+1 := by exact_mod_cast he
  have h₃ : (X:ℤ)=H*(t:ℤ)*F+1 := by rw [hk] at hx; exact_mod_cast hx
  have h₄ : ((H:ℤ)-1) ∣ 2*D*(X:ℤ) := by
    rw [← show ((H-1:ℕ):ℤ)=H-1 by omega]
    exact_mod_cast hd
  let Z := (H:ℤ)^2*t^3+H*(t:ℤ)^3+t^3-H*(t:ℤ)^2-2*t^2-d^2*(t:ℤ)
  have h₅ : (X:ℤ)*d^2=(H-1)*Z+((t:ℤ)^3-2*t^2-(d:ℤ)^2*t+d^2) := by
    unfold Z
    linear_combination H*t*h₁-H*t*d^2*h₂+d^2*h₃
  have hv := dvd_mul_of_dvd_left h₄ ((d:ℤ)^2)
  rw [mul_assoc _ (X:ℤ),h₅,mul_add] at hv
  exact (dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _)).mp hv

private theorem root_nonzero {t d : ℕ} (ht : 0<t) (hd : 0<d) (hd' : d≤2) :
    (t:ℤ)^3-2*t^2-(d:ℤ)^2*t+d^2 ≠ 0 := by
  rcases show t=1 ∨ t=2 ∨ 3≤t by omega with h|h|h
  · rw [h]; ring_nf; decide
  · rw [h]; push_cast; ring_nf; exact neg_ne_zero.mpr (by positivity)
  obtain ⟨u,hu,h⟩ : ∃ u : ℤ, 0≤u ∧ (t:ℤ)=u+3 := ⟨(t:ℤ)-3,by omega,by omega⟩
  apply ne_of_gt
  rw [h]
  rcases show d=1 ∨ d=2 by omega with rfl|rfl <;> push_cast <;> ring_nf <;> positivity

private theorem first_bound {K E F X H d t D : ℕ} (hh : 1<H)
    (hk : K=H*t) (he : E=F+1) (hx : X=K*F+1)
    (hr : E*(H*d^2)+K*(H+1)=H*K^2) (hd : H-1 ∣ 2*D*X)
    (hD : 0<D) (ht : 0<t) (h₁ : 0<d) (h₂ : d≤2) :
    H ≤ 32*D*t^3 := by
  let Z := (t:ℤ)^3-2*t^2-(d:ℤ)^2*t+d^2
  have hm := root_mod hh hk he hx hr hd
  have hz : Z≠0 := root_nonzero ht h₁ h₂
  have hu : |Z|≤11*(t:ℤ)^3 := by
    have h₀ : (t:ℤ) ≤ (t:ℤ)^2 := le_self_pow₀ (by omega) (by decide)
    have h₁' : (t:ℤ)^2 ≤ (t:ℤ)^3 := pow_le_pow_right₀ (by omega) (by decide)
    have h₂' : (d:ℤ)^2 ≤ 4 := by nlinarith
    unfold Z
    rw [abs_le]
    constructor <;> nlinarith
  have h : (H:ℤ)-1 ≤ 2*D*|Z| := by
    have hm' : (H:ℤ)-1 ∣ |2*D*Z| := by rw [dvd_abs]; exact hm
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*D)] at hm'
    exact Int.le_of_dvd (by have := abs_pos.mpr hz; positivity) hm'
  have h' : H ≤ 2*D*(11*t^3)+1 := by
    have h₃ := h.trans (mul_le_mul_of_nonneg_left hu (by positivity))
    exact_mod_cast (show (H:ℤ) ≤ 2*D*(11*t^3)+1 by omega)
  nlinarith only [h',show 0<D*t^3 by positivity]

private theorem size_t {K E F X H d t : ℕ}
    (hh : 1<H) (hk : K=H*t) (hk' : 4≤K) (he : E=F+1) (hx : X=K*F+1)
    (hr : E*(H*d^2)+K*(H+1)=H*K^2) (hd : d≤2) :
    H^3*t^3 ≤ 16*X := by
  have h₀ : 2*(H+1)≤H*K := by nlinarith
  have h₁ := Nat.mul_le_mul_left K h₀
  have h₂ := Nat.mul_le_mul_left E (Nat.mul_le_mul_left H (Nat.pow_le_pow_left hd 2))
  have h₃ : K^2≤8*E := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<H)
    nlinarith only [hr,h₁,h₂]
  have h₄ : 2≤E := by nlinarith
  have h₅ := Nat.mul_le_mul_left K (h₃.trans (show 8*E≤16*F by omega))
  rw [←mul_pow,←hk]
  nlinarith only [h₅,hx]

theorem critical_first {X Y H A B K E F d : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hh : 1<H)
    (ha : A=X*(Y*H+1)) (hb : B=Y*(X*H+1))
    (ht : (heightThreshold (1/20000) : ℝ) ≤ L X) (hl : 50000*L 2 ≤ L X)
    (hk : 4 ≤ K) (he : E=F+1) (hy' : Y=K*F)
    (hr : E*(H*d^2)+K*(H+1)=H*K^2) (hd : 0<d) (hd' : d≤2) :
    A < mass (A*B) (X*Y) 5 ^ 20000 := by
  by_contra hm
  obtain ⟨D,hD,hD',_,h₀,_⟩ := critical_modulus hx hy hh ha hb ht hl hm
  obtain ⟨_,_,h₁⟩ := early_loss hx hy hh ha hb ht hl hm
  have hK : H ∣ K := ⟨K^2-K-E*d^2,by
    have h₃ : H*K^2=H*(K+E*d^2)+K := by linear_combination -hr
    rw [Nat.mul_sub,Nat.mul_sub]
    have h₄ : H*(K+E*d^2)=H*K+H*(E*d^2) := mul_add ..
    omega⟩
  obtain ⟨t,ht'⟩ := hK
  have ht₀ : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<H*t)
  have hx' : X=K*F+1 := by omega
  have h₂ := first_bound hh ht' he hx' hr h₀ hD ht₀ hd hd'
  have h₃ := size_t hh ht' hk he hx' hr hd'
  have h₄ := lmono (by omega : 0<H) h₂
  have h₅ := lmono (show 0<H^3*t^3 by positivity) h₃
  have h₆ := lmono (pow_pos hD 100) hD'.le
  rw [show (32:ℕ)=2^5 by decide,lmul (by positivity) (by positivity),
    lmul (by positivity) hD,lpow,lpow] at h₄
  rw [show (16:ℕ)=2^4 by decide,lmul (by positivity) (by positivity),
    lmul (by positivity) (by omega),lpow,lpow,lpow] at h₅
  rw [lpow] at h₆
  norm_num at h₄ h₅ h₆
  linarith only [hl,h₁,h₄,h₅,h₆,lpos (by decide : 1<(2:ℕ))]

end A211384ABC

#print axioms A211384ABC.critical_modulus
#print axioms A211384ABC.critical_first
