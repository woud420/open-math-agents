import A211384BridgeSquareHalf

/-!
# The cofactor of the prime shared by a(p−1) and H+1

For p+1=2q with q prime write a(q)=r², K=rj and H+1=rt.
Reducing DX modulo H−1 gives the relation

    D(t³+8j) ≡ 2D t² j   (mod H−1).

The two integers cannot coincide. The resulting lower bound on t
puts the ratio K above H^1.39.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000

namespace SharedSquare
variable {p H X r K j t D A B c f : ℕ}

theorem congruence (z : Twisted H X D A B c f) (hx : X+r*j=r*j*r^2+1)
    (ht : H+1=r*t) : D*(t^3+8*j) ≡ D*(2*t^2*j) [MOD H-1] := by
  have h₀ : H ≡ 1 [MOD H-1] := ((Nat.modEq_iff_dvd' z.hh.le).mpr dvd_rfl).symm
  have h₁ : D*X ≡ 0 [MOD H-1] := by
    have h₂ := ((h₀.mul_left (X-1)).add_right 1).mul_left D
    rw [z.hu,mul_one,Nat.sub_add_cancel z.pos.1.le] at h₂
    exact h₂.symm.trans (dvd_mul_right ..).modEq_zero_nat
  have h₂ : r*t ≡ 2 [MOD H-1] := by rw [←ht];exact h₀.add_right 1
  have h₃ : D*X*t^3 + D*((r*t)*t^2*j) = D*(t^3+(r*t)^3*j) := by
    linarith only [congrArg (fun x => D*x*t^3) hx]
  have h₄ := (h₁.mul_right (t^3)).add (((h₂.mul_right (t^2)).mul_right j).mul_left D)
  rw [h₃,zero_mul,zero_add] at h₄
  exact ((((h₂.pow 3).mul_right j).add_left (t^3)).mul_left D).symm.trans h₄

theorem distinct (ht : 0<t) (hj : 0<j) : t^3+8*j≠2*t^2*j := by
  intro h
  have h₀ : t≤7 := by
    by_contra! hn
    have h₁ : t<2*j := by
      by_contra! hn'
      linarith only [h,Nat.mul_le_mul_left (t^2) hn',hj]
    have h₂ : j<t := by
      by_contra! hn'
      have h₃ := Nat.pow_le_pow_left (show 8≤t by omega) 2
      linarith only [h,Nat.mul_le_mul_left (t^2) hn',Nat.mul_le_mul_right j h₃,hj]
    have h₃ : t^2≤8*j := by
      linarith only [h,Nat.mul_le_mul_left (t^2) (show t+1≤2*j by omega)]
    linarith only [h₃,h₂,Nat.mul_le_mul_left t (show 8≤t by omega)]
  interval_cases t <;> norm_num at h <;> omega

theorem lower (z : Twisted H X D A B c f) (hx : X+r*j=r*j*r^2+1)
    (ht : H+1=r*t) (hj : 0<j) (ht' : 0<t) :
    H≤2^5*D*t^2*max t j := by
  have h₀ := z.hh
  have h₁ := congruence z hx ht
  have h₂ : t ≤ max t j := le_max_left ..
  have h₃ : j ≤ max t j := le_max_right ..
  have h₄ : j≤t^2*max t j := h₃.trans (Nat.le_mul_of_pos_left _ (pow_pos ht' _))
  have h₅ : t^3≤t^2*max t j := by rw [pow_succ];exact Nat.mul_le_mul_left _ h₂
  have h₆ : D*(t^3+8*j) ≤ 2^4*D*t^2*max t j := by
    linarith only [Nat.mul_le_mul_left D (show t^3+8*j≤16*(t^2*max t j) by omega)]
  have h₇ : D*(2*t^2*j) ≤ 2^4*D*t^2*max t j := by
    linarith only [Nat.mul_le_mul_left (D*t^2) h₃,show 0≤D*t^2*j by omega]
  by_contra! hn
  rw [show 2^5*D*t^2*max t j=2*(2^4*D*t^2*max t j) by ring] at hn
  exact distinct ht' hj (Nat.eq_of_mul_eq_mul_left z.hd (h₁.eq_of_lt_of_lt (by omega) (by omega)))

theorem logs (z : Twisted H X D A B c f) (hx : X+r*j=r*j*r^2+1)
    (ht : H+1=r*t) (hj : 0<j) (hr : 1<r)
    (hl : 100000*L 2≤L H) (hx₀ : 999*L H < 334*L X) (hx₁ : 332*L X < 1000*L H) :
    19*L H < 100*L t ∧ 100*L r < 82*L H ∧ 139*L H < 100*L (r*j) ∧
      55*L H < 100*L j := by
  have h₀ := z.hh
  have ht' := Nat.pos_of_mul_pos_left (show 0<r*t by omega)
  have hr' : 0<r := by omega
  have hD := z.hd
  have hX := z.pos.1
  have hH : 0<H := by omega
  have h₁ := lmono hH (lower z hx ht hj ht')
  have h₂ := lmono (pow_pos hD 100) z.ht
  rw [lmul (by positivity) (by omega),lmul (by positivity) (by positivity),
    lmul (by decide) hD,lpow,lpow] at h₁
  rw [lpow] at h₂
  have h₃ := lmono hH (show H≤r*t by omega)
  have h₄ := lmono (Nat.mul_pos hr' ht') (show r*t≤2*H by omega)
  rw [lmul hr' ht'] at h₃ h₄
  rw [lmul (by decide) hH] at h₄
  have h₅ := lmono (show 0<X by omega)
    (show X≤r*j*r^2 by have := Nat.mul_pos hr' hj;omega)
  have h₆ : r*j*r^2≤2*X := by
    have h₇ := Nat.mul_le_mul_left (r*j) (show 2≤r^2 from hr.trans_le (Nat.le_self_pow (by decide) _))
    omega
  have h₇ := lmono (by positivity) h₆
  rw [lmul (by positivity) (by positivity),lmul hr' hj,lpow] at h₅ h₇
  rw [lmul (by decide) (by omega)] at h₇
  norm_num at h₁ h₂ h₅ h₇
  have h₈ : 19*L H < 100*L t := by
    rcases le_total t j with h|h
    · rw [max_eq_right h] at h₁
      linarith only [hl,h₁,h₂,h₃,h₇,hx₁,lpos h₀]
    rw [max_eq_left h] at h₁
    linarith only [hl,h₁,h₂,lpos h₀]
  have h₉ : 139*L H < 100*(L r+L j) := by
    rcases le_total t j with h|h
    · rw [max_eq_right h] at h₁
      linarith only [hl,h₁,h₂,h₄,h₅,hx₀,lpos h₀]
    rw [max_eq_left h] at h₁
    linarith only [hl,h₁,h₂,h₄,h₅,hx₀,lpos h₀]
  rw [lmul hr' hj]
  exact ⟨h₈,by linarith only [hl,h₄,h₈,lpos h₀],
    h₉,
    by linarith only [hl,h₄,h₅,h₈,hx₀,lpos h₀]⟩

theorem split (hp : p.Prime) {q : ℕ} (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q)
    (hr : r.Prime) (he : a q=r^2) (hd : r ∣ a (p-1)) :
    ∃ j : ℕ, 0<j ∧ a p+r*j=r*j*r^2+1 ∧ a (p-1)/a (q-1)=r*j := by
  obtain ⟨K,hK⟩ := term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩)
  have h₀ := OMA.A211384.prime_increment q hq₀ hq
  have h₁ := OMA.A211384.prime_increment p (by omega) hp
  have h₂ : ¬r ∣ a (q-1) := by
    intro h
    exact hr.not_dvd_one ((Nat.dvd_add_right h).mp (by
      rw [←h₀,he];exact dvd_pow_self _ (by decide)))
  rw [hK] at hd
  obtain ⟨j,hj⟩ := (hr.dvd_mul.mp hd).resolve_left h₂
  rw [hj] at hK
  have h₃ := A211384ABC.pos (q-1) (by omega)
  have h₄ := A211384ABC.pos (p-1) (by omega)
  refine ⟨j,Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (show 0<a (q-1)*(r*j) by omega)),?_,?_⟩
  · rw [←he,h₀,h₁,hK];ring
  rw [hK,Nat.mul_div_cancel_left _ h₃]

end SharedSquare

theorem Early.square_size {p q r H t : ℕ} (h : Early p H) (hp : p.Prime)
    (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q) (hr : r.Prime) (he : a q=r^2)
    (hl : 100000*L 2≤L H) (hd : r ∣ a (p-1)) (ht : H+1=r*t) :
    19*L H < 100*L t ∧ 100*L r < 82*L H ∧ 139*L H < 100*L (a (p-1)/a (q-1)) := by
  obtain ⟨j,hj,hx,hK⟩ := SharedSquare.split hp hq hq₀ hpq hr he hd
  obtain ⟨_,_,_,_,_,z⟩ := h.twist
  obtain ⟨h₁,h₂,h₃,_⟩ := SharedSquare.logs z hx ht hj hr.one_lt hl h.upper h.lower
  rw [hK]
  exact ⟨h₁,h₂,h₃⟩

#print axioms Early.square_size
end A211384Bridge
