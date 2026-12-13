import A211384ABCDiagonalSplit

/-!
# Coefficient bounds for the diagonal equation
-/

namespace A211384Bridge.Diagonal
open A211384ABC OAI.NumberTheory.ABC

set_option maxHeartbeats 3500000
set_option exponentiation.threshold 100000000
variable {E F K G H X D Q f g r s j N : ℕ}

private theorem base_logs
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hxl : H^3≤N*X) (hxu : X≤N*H^3)
    (hd' : D≤N) (hq : 0<Q) (hf : 0<f)
    (ht : D*(X*H+1)=(H+1)*Q*f^6) (hx : 0<X) (hh : 1<H) :
    100000000*L N≤L H ∧ 3*L H≤L N+L X ∧ L X≤L N+3*L H ∧
    6*L f≤3*L H+3*L N := by
  have hn₀ : 0<N := by omega
  have hh₀ : 0<H := by omega
  have h₀ := lmono (pow_pos hn₀ _) hn'
  have h₁ := lmono (pow_pos hh₀ _) hxl
  have h₂ := lmono hx hxu
  rw [lpow] at h₀
  rw [lpow,lmul hn₀ hx] at h₁
  rw [lmul hn₀ (by positivity),lpow] at h₂
  norm_num at h₀ h₁ h₂
  refine ⟨h₀,h₁,h₂,?_⟩
  have h₄ : H*f^6 ≤ N*(N*(X*H)) := by
    calc
      _ ≤ (H+1)*Q*f^6 := Nat.mul_le_mul_right _ ((Nat.le_succ H).trans
        (Nat.le_mul_of_pos_right _ hq))
      _ = D*(X*H+1) := ht.symm
      _ ≤ N*(N*(X*H)) := by
        apply Nat.mul_le_mul hd'
        have := Nat.mul_le_mul_right (X*H) (show 2≤N by omega)
        have := Nat.mul_pos hx hh₀
        omega
  have h₅ := lmono (by positivity) h₄
  rw [lmul hh₀ (by positivity),lpow,lmul hn₀ (by positivity),
    lmul hn₀ (by positivity),lmul hx hh₀] at h₅
  norm_num at h₅
  linarith only [h₂,h₅]

theorem bounds
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hxl : H^3≤N*X) (hxu : X≤N*H^3)
    (hd' : D≤N) (hq : 0<Q) (hq' : Q≤N) (hf : 0<f)
    (ht : D*(X*H+1)=(H+1)*Q*f^6)
    (he : E=F+G) (hG : 0<G) (hG₀ : G≤N) (hx : X=K*F+1) (hk : 0<K) (hke : K*G≤N*E) (hh : 1<H)
    (hg : 0<g) (hr : 0<r) (hj : 0<j) (her : E=g*r) (hhj : (H+1)*G=g*j)
    (hrd : radical r ∣ G*Q*f) (hl : E^99999999 ≤ (radical E)^100000000) :
    j≤r ∧ 100000000*L N≤L H ∧ 100000000*L j≤14*L H ∧
    49999995*L H≤100000000*L r ∧ 100000000*L r≤50000010*L H ∧
    100000000*L (G*Q*f/radical r)≤16*L H ∧
    100000000*L (G*Q*(r/radical r))≤6*L H := by
  have hx₀ : 0<X := by omega
  have he₀ : 0<E := by omega
  have hn₀ : 0<N := by omega
  have hh₀ : 0<H := by omega
  obtain ⟨h₀,h₁,h₂,h₃⟩ := base_logs hn hn' hxl hxu hd' hq hf ht hx₀ hh
  have h₄ := lmono hG hG₀
  have h₅ : X≤N*E^2 := by
    calc
      _ ≤ K*E := by rw [he,mul_add];have := Nat.mul_pos hk hG;omega
      _ ≤ N*E*E := Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ hG).trans hke)
      _ = _ := by ring
  have h₆ := lmono hx₀ h₅
  rw [lmul hn₀ (by positivity),lpow] at h₆
  norm_num at h₆
  have h₇ := lmul hg hr
  rw [←her] at h₇
  have h₈ := lmul hg hj
  rw [←hhj,lmul (by omega) hG] at h₈
  have h₉ := lmono (show 0<H+1 by omega) (show H+1≤N*H by
    have := Nat.mul_le_mul_right H (show 2≤N by omega)
    omega)
  rw [lmul hn₀ hh₀] at h₉
  have h₁₀ := lmono hg ((Nat.le_mul_of_pos_right g hj).trans hhj.ge)
  rw [lmul (by omega) hG] at h₁₀
  have h₁₁ := lmono he₀ (show E≤N*X by
    rw [hx,mul_add,mul_one]
    have := Nat.le_mul_of_pos_left (K*F) hn₀
    have := Nat.le_mul_of_pos_left F hk
    omega)
  rw [lmul hn₀ hx₀] at h₁₁
  have h₁₂ := lmono (pow_pos he₀ _) hl
  rw [lpow,lpow] at h₁₂
  norm_num at h₁₂
  have h₁₃ := loss_mono he₀ (show r ∣ E from her ▸ dvd_mul_left ..)
  have h₁₄ := lmono (rad_pos hr) (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hG hq) hf) hrd)
  rw [lmul (Nat.mul_pos hG hq) hf,lmul hG hq] at h₁₄
  have h₁₅ := lmono hq hq'
  have h₁₆ := lpos hh
  have h₁₇ : 49999995*L H≤100000000*L r := by
    linarith only [h₀,h₁,h₄,h₆,h₇,h₉,h₁₀,h₁₆]
  have h₁₈ : 100000000*L r≤50000010*L H := by
    linarith only [h₀,h₂,h₄,h₃,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆]
  have h₁₉ : 100000000*L j≤14*L H := by
    linarith only [h₀,h₁,h₄,h₆,h₇,h₈,h₉,h₁₆,h₁₈]
  have h₂₀ : j≤r := by
    by_contra! h
    linarith only [lmono hr h.le,h₁₇,h₁₉,h₁₆]
  refine ⟨h₂₀,h₀,h₁₉,h₁₇,h₁₈,?_,?_⟩
  · have h := lmul (Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hG hq) hf) hrd) (rad_pos hr)) (rad_pos hr)
    rw [Nat.div_mul_cancel hrd,lmul (Nat.mul_pos hG hq) hf,lmul hG hq] at h
    linarith only [h,h₄,h₁₇,h₀,h₂,h₃,h₁₁,h₁₂,h₁₃,h₁₅,h₁₆]
  have h := Nat.div_pos (Nat.le_of_dvd hr (rad_dvd r)) (rad_pos hr)
  rw [lmul (Nat.mul_pos hG hq) h,lmul hG hq]
  have hm := lmul h (rad_pos hr)
  rw [Nat.div_mul_cancel (rad_dvd r)] at hm
  linarith only [hm,h₄,h₀,h₂,h₁₁,h₁₂,h₁₃,h₁₅,h₁₆]

end A211384Bridge.Diagonal
