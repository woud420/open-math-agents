import A211384BridgeSquareGap

/-!
# A lower bound for the common factor of H+1 and the earlier predecessor

Write K=rj and H+1=rt. Divide the positive quantity
D((2t²−8)j−t³) by H−1. Its quotient A is nonzero and
gcd(t,Dj) divides 2A. The remaining part of t divides the
earlier predecessor F=a(q−1), giving r<8Dj gcd(H+1,F).
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000

namespace SharedSquare
variable {H X D a₀ B c f r j t A F : ℕ}

theorem quotient (z : Twisted H X D a₀ B c f) (hx : X+r*j=r*j*r^2+1)
    (ht : H+1=r*t) (ht₀ : 4≤t) (hj : t≤j) :
    ∃ A : ℕ, 0<A ∧ D*(2*t^2*j)=D*(t^3+8*j)+A*(H-1) ∧
      (t.gcd (D*j)) ∣ 2*A ∧ A*r < 4*D*t*j := by
  have h₀ := z.hh
  have hD := z.hd
  have ht₁ : t^3+8*j<2*t^2*j := by
    have h₁ := Nat.pow_le_pow_left ht₀ 2
    linarith only [Nat.mul_le_mul_left (t^2) hj,Nat.mul_le_mul_right j h₁,show 0<j by omega]
  have h₁ := Nat.mul_lt_mul_of_pos_left ht₁ hD
  obtain ⟨A,hA⟩ := (congruence z hx ht).dvd'
  have h₂ : D*(2*t^2*j)=D*(t^3+8*j)+A*(H-1) := by rw [mul_comm A];omega
  have h₃ := Nat.pos_of_mul_pos_right (show 0<A*(H-1) by omega)
  have h₄ : 4≤H+1 := by
    have hr := Nat.pos_of_mul_pos_right (show 0<r*t by omega)
    exact ht₀.trans ((Nat.le_mul_of_pos_left _ hr).trans ht.ge)
  have h₅ : A*r*t≤2*(A*(H-1)) := by
    rw [mul_assoc,←ht]
    linarith only [Nat.mul_le_mul_left A (show H+1≤2*(H-1) by omega)]
  have h₆ : A*r<4*D*t*j := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    linarith only [h₅,h₂,Nat.mul_pos hD (show 0<t^3+8*j by positivity)]
  refine ⟨A,h₃,h₂,?_,h₆⟩
  have h₇ := Nat.gcd_dvd_left t (D*j)
  have h₈ := Nat.gcd_dvd_right t (D*j)
  have h₉ : t.gcd (D*j) ∣ A*(H+1) := by rw [ht];exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h₇ _) _
  have ha : t.gcd (D*j) ∣ A*(H-1) := by
    have hb : t.gcd (D*j) ∣ D*(t^3+8*j) := by
      rw [mul_add,mul_left_comm D 8]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_pow h₇ (by decide)) _) (dvd_mul_of_dvd_right h₈ _)
    apply (Nat.dvd_add_right hb).mp
    rw [←h₂,←mul_assoc,mul_right_comm D]
    exact dvd_mul_of_dvd_left h₈ _
  have hb := Nat.dvd_sub h₉ ha
  rw [←Nat.mul_sub,show H+1-(H-1)=2 by omega,mul_comm A] at hb
  exact hb

theorem common (z : Twisted H X D a₀ B c f) (hx : X+r*j=r*j*r^2+1)
    (ht : H+1=r*t) (ht₀ : 4≤t) (hj : t≤j) (hr : 0<r)
    (hf : X=r*j*F+1) :
    r<8*D*j*((H+1).gcd F) := by
  obtain ⟨A,h₃,_,hA,hA'⟩ := quotient z hx ht ht₀ hj
  have h₀ : H+1 ∣ D*(r*j*F) := by
    have h₁ : H+1 ∣ D*(X*H+1) := ⟨_,z.hv⟩
    apply (Nat.dvd_add_right h₁).mp
    rw [show D*(X*H+1)+D*(r*j*F)=D*X*(H+1) by rw [hf];ring]
    exact dvd_mul_left ..
  rw [ht,show D*(r*j*F)=r*(D*j*F) by ring] at h₀
  have h₁ := Nat.dvd_of_mul_dvd_mul_left hr h₀
  have h₂ : t ∣ t.gcd (D*j) * ((H+1).gcd F) := by
    have h₃ := Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr h₁
    exact h₃.trans (Nat.mul_dvd_mul dvd_rfl (Nat.dvd_gcd
      ((Nat.gcd_dvd_left ..).trans (show t ∣ H+1 by rw [ht]; exact dvd_mul_left ..)) (Nat.gcd_dvd_right ..)))
  have h₄ := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (show 0<t by omega))
    (Nat.gcd_pos_of_pos_left F (Nat.succ_pos H))) h₂
  have h₅ := h₄.trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (show 0<2*A by omega) hA))
  apply Nat.lt_of_mul_lt_mul_right (a:=t)
  linarith only [Nat.mul_le_mul_left r h₅,Nat.mul_lt_mul_of_pos_right hA'
    (Nat.gcd_pos_of_pos_left F (Nat.succ_pos H))]

theorem t_large (z : Twisted H X D a₀ B c f) (hx : X+r*j=r*j*r^2+1)
    (ht : H+1=r*t) (hj : 0<j) (hr : 1<r)
    (hl : 100000*L 2≤L H) (hx₀ : 999*L H < 334*L X) (hx₁ : 332*L X < 1000*L H)
    (he : X^33<(r^2)^100) : 4≤t ∧ t≤j := by
  obtain ⟨ht₀,_,_,hj₀⟩ := logs z hx ht hj hr hl hx₀ hx₁
  have h₀ := z.hh
  have ht' := Nat.pos_of_mul_pos_left (show 0<r*t by omega)
  have hr' : 0<r := by omega
  constructor
  · by_contra! hh
    have hc := lmono ht' (show t≤2^2 by omega)
    rw [lpow] at hc
    norm_num at hc
    linarith only [ht₀,hl,hc,lpos h₀]
  by_contra! hh
  have h₁ := lmono (pow_pos (Nat.zero_lt_one.trans z.pos.1) 33) he.le
  rw [lpow,lpow,lpow] at h₁
  norm_num at h₁
  have h₂ := lmono (Nat.mul_pos hr' ht') (show r*t≤2*H by omega)
  rw [lmul hr' ht',lmul (by decide) (by omega)] at h₂
  linarith only [hj₀,h₁,h₂,hx₀,hl,lpos h₀,lmono hj hh.le]

end SharedSquare

theorem Early.square_common {p q r H : ℕ} (h : Early p H) (hp : p.Prime)
    (hq : q.Prime) (hq₀ : 3≤q) (hpq : p+1=2*q) (hr : r.Prime) (he : a q=r^2)
    (hb : a (p^2-1)=a (p-1)*(a p*H+1))
    (hl : 100000*L 2≤L H) (hd : r ∣ a (p-1)) (ht : r ∣ H+1) :
    let K := a (p-1)/a (q-1)
    let T := (H+1).gcd (a (q-1))
    a q ^ 100 < (8*K*T)^100*H := by
  intro K T
  obtain ⟨t,ht⟩ := ht
  obtain ⟨j,hj,hx,hK⟩ := SharedSquare.split hp hq hq₀ hpq hr he hd
  obtain ⟨D,A,B,c,f,z⟩ := h.twist
  have h₀ := h.half_lower hp hq hq₀ hpq hb hl
  rw [he] at h₀
  obtain ⟨ht₀,hj'⟩ := SharedSquare.t_large z hx ht hj hr.one_lt hl h.upper h.lower h₀
  have hf : a p=r*j*a (q-1)+1 := by
    rw [←hK,Nat.div_mul_cancel (term_dvd (show q-1 ∣ p-1 from ⟨2,by omega⟩))]
    exact OMA.A211384.prime_increment p (by omega) hp
  have h₁ := SharedSquare.common z hx ht ht₀ hj' hr.pos hf
  have h₂ : a q < 8*K*T*D := by
    rw [he,show K=r*j from hK]
    unfold T
    linarith only [Nat.mul_lt_mul_of_pos_left h₁ hr.pos]
  have h₃ := Nat.pow_lt_pow_left h₂ (by decide : 100≠0)
  rw [mul_pow] at h₃
  exact h₃.trans_le (Nat.mul_le_mul_left _ z.ht)

#print axioms Early.square_common

end A211384Bridge
