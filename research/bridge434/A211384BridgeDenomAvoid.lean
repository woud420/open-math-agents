import A211384BridgeLinear
import A211384BridgeCubic

/-!
# A cubic obstruction with variable coefficients

The two estimates for t and F put s u R² X within O(m⁹uR²H²)
of δ³c²H³. If m is sufficiently small this violates Avoid.
-/

namespace A211384Bridge
open A211384ABC
set_option maxHeartbeats 2600000

variable {H X F G s t δ m R u c : ℕ}

private theorem nearby_square {x y e z : ℕ} (h₁ : x≤y+e) (h₂ : y≤x+e)
    (h₃ : x+y≤z) : x^2≤y^2+e*z ∧ y^2≤x^2+e*z := by
  constructor
  · linarith only [Nat.mul_le_mul_left (x+y) h₁,Nat.mul_le_mul_left e h₃]
  linarith only [Nat.mul_le_mul_left (x+y) h₂,Nat.mul_le_mul_left e h₃]

private theorem nearby_product {x y a b e f z w : ℕ}
    (h₁ : x≤y+e) (h₂ : y≤x+e) (h₃ : a≤b+f) (h₄ : b≤a+f)
    (ha : a≤z) (hy : y≤w) :
    x*a≤y*b+(e*z+w*f) ∧ y*b≤x*a+(e*z+w*f) := by
  constructor
  · linarith only [Nat.mul_le_mul_right a h₁,Nat.mul_le_mul_left y h₃,
      Nat.mul_le_mul_left e ha,Nat.mul_le_mul_right f hy]
  linarith only [Nat.mul_le_mul_right a h₂,Nat.mul_le_mul_left y h₄,
    Nat.mul_le_mul_left e ha,Nat.mul_le_mul_right f hy]

private theorem variable_size (hh : 0<H) (hm : 0< m) (hs : 0<s)
    (ht : 0<t) (hg : G≤F) (hf : 12*m^3≤F)
    (hs' : s≤ m) (hx : s*X=t*F*(F+G)+s)
    (h₁ : F*R≤3*m^3*H) (h₂ : t*u≤2*m^3*H) :
    s*u*R^2*X≤2^6*m^9*H^3 := by
  have h₃ : s≤F := by have := Nat.le_self_pow (by decide : 3≠0) m;omega
  have h₄ : s≤t*F^2 := h₃.trans
    ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ ht))
  have h₅ : s*X≤3*t*F^2 := by
    linarith only [hx,h₄,Nat.mul_le_mul_left (t*F) (show F+G≤2*F by omega)]
  linarith only [Nat.mul_le_mul_left (u*R^2) h₅,Nat.mul_le_mul h₂ (Nat.pow_le_pow_left h₁ 2),
    show 0< m^9*H^3 by positivity]

private theorem variable_error (hh : 0<H) (hm : 0< m)
    (hr : 0<R) (hu : 0<u) (hs : 0<s)
    (_hs' : s≤ m) (hg : G≤ m) (hd : δ≤ m) (hc : c≤ m^3)
    (hx : s*X=t*F*(F+G)+s)
    (h₁ : F*R≤3*m^3*H) (h₂ : t*u≤2*m^3*H)
    (h₃ : t*u≤δ^3*H+m*R) (h₄ : δ^3*H≤t*u+m*R)
    (h₅ : F*R≤c*H+(m^2+u)) (h₆ : c*H≤F*R+(m^2+u)) :
    let M := 2^8*m^9*(s*u*R^2)
    let k := 2*δ^3*c^2
    2*(s*u*R^2)*X≤k*H^3+M*H^2 ∧ k*H^3≤2*(s*u*R^2)*X+M*H^2 := by
  dsimp only
  let C := s*u*R^2
  have hC : 0<C := by unfold C;positivity
  have h₇ : c*H≤ m^3*H := Nat.mul_le_mul_right H hc
  have h₈ := nearby_square h₅ h₆ (show F*R+c*H≤4*m^3*H by linarith only [h₁,h₇])
  have h₉ := nearby_product h₃ h₄ h₈.1 h₈.2 (Nat.pow_le_pow_left h₁ 2)
    (Nat.mul_le_mul_right H (Nat.pow_le_pow_left hd 3))
  have h₁₀ : R≤C := (Nat.le_self_pow (by decide) R).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hs hu))
  have h₁₁ : u≤C := (Nat.le_mul_of_pos_left u hs).trans
    (Nat.le_mul_of_pos_right _ (pow_pos hr 2))
  have h₁₂ : (m*R)*(3*m^3*H)^2≤9*m^9*C*H^2 := by
    linarith only [Nat.mul_le_mul_right (9*H^2)
      (Nat.mul_le_mul (Nat.pow_le_pow_right hm (by decide : 7≤9)) h₁₀)]
  have h₁₃ : (m^3*H)*((m^2+u)*(4*m^3*H))≤8*m^9*C*H^2 := by
    have h₁₄ : m^2+u≤2*m^2*C := by
      linarith only [h₁₁,Nat.le_mul_of_pos_right (m^2) hC,
        Nat.le_mul_of_pos_left C (pow_pos hm 2)]
    linarith only [Nat.mul_le_mul_left (4*m^6*H^2) h₁₄,
      Nat.mul_le_mul_right (8*C*H^2) (Nat.pow_le_pow_right hm (by decide : 8≤9))]
  have h₁₄ : (t*u)*(F*R)*G*R≤6*m^9*C*H^2 := by
    linarith only [Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₂ h₁) hg) h₁₀,
      Nat.mul_le_mul_right (6*C*H^2) (Nat.pow_le_pow_right hm (by decide : 7≤9))]
  have h₁₅ : C≤ m^9*C*H^2 :=
    (Nat.le_mul_of_pos_left C (pow_pos hm 9)).trans (Nat.le_mul_of_pos_right _ (pow_pos hh 2))
  have h₁₆ : C*X = (t*u)*(F*R)^2+(t*u)*(F*R)*G*R+C := by
    unfold C
    linarith only [congrArg (fun z => u*R^2*z) hx]
  change 2*C*X ≤ 2*δ^3*c^2*H^3+2^8*m^9*C*H^2 ∧
    2*δ^3*c^2*H^3 ≤ 2*C*X+2^8*m^9*C*H^2
  constructor <;> linarith only [h₉.1,h₉.2,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,hC,
    Nat.zero_le ((t*u)*(F*R)*G*R)]

theorem no_denominator (hav : Avoid X H)
    (hl : 100000*L 2≤L H) (hx' : 999*L H<334*L X)
    (hm' : 30000*L m≤L H) (hh : 2*m^3<H)
    (hd : 0<δ) (ht : 0<t) (hs : 0<s)
    (hd' : δ≤ m) (hs' : s≤ m) (hg' : G≤ m)
    (hf : 12*m^3≤F) (hx : 4*m^3*H<t*F)
    (he : s*X=t*F*(F+G)+s) (hv : t*F+δ ∣ δ*(X*H+1)) : False := by
  obtain ⟨R,u,c,hr,hu,hc,hc',h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    denominator_linear (half_modulus he hv) hh hd ht hs hd' hs' hg' hf hx
  have hm : 0< m := hs.trans_le hs'
  have hH : 0<H := by omega
  have hX : 0<X := Nat.pos_of_mul_pos_left (show 0<s*X by rw [he];positivity)
  have h₇ : G≤F := by have := Nat.le_self_pow (by decide : 3≠0) m;omega
  let C := s*u*R^2
  have hC : 0<C := by unfold C;positivity
  have h₈ := variable_size hH hm hs ht h₇ hf hs' he h₁ h₂
  have h₉ := lmono (Nat.mul_pos hC hX) h₈
  rw [lmul hC hX,lmul (by positivity : 0<2^6*m^9) (pow_pos hH 3),
    lmul (by decide : 0<2^6) (pow_pos hm 9),lpow,lpow,lpow] at h₉
  norm_num at h₉
  have h₁₀ : (2^8*m^9*C)^100≤H := by
    by_contra! h
    have h₁₁ := lmono hH h.le
    rw [lpow,lmul (by positivity) hC,lmul (by decide) (pow_pos hm 9),lpow,lpow] at h₁₁
    norm_num at h₁₁
    linarith only [h₁₁,h₉,hx',hl,hm',lpos (show 1<H by
      have := Nat.one_le_pow 3 m hm;omega)]
  have h₁₁ : 2*δ^3*c^2≤2^8*m^9*C := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ hC)
    linarith only [Nat.mul_le_mul (Nat.pow_le_pow_left hd' 3) (Nat.pow_le_pow_left hc' 2),
      Nat.zero_le (m^9)]
  have h₁₂ := hav _ _ _ (by positivity) hC h₁₁ (Nat.le_mul_of_pos_left C (by positivity)) h₁₀
  obtain ⟨h₁₃,h₁₄⟩ := variable_error hH hm hr hu hs hs' hg' hd' hc' he h₁ h₂ h₃ h₄ h₅ h₆
  exact h₁₂.elim h₁₄.not_gt h₁₃.not_gt

end A211384Bridge
