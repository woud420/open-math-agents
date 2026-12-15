import A211384ProngFixed

/-!
# A crossing on the first plateau constrains its height

Let a(pj)=gX. Then ug=YH and the initial doubled quotient is u.
Suppose kt<(k+1)(t−1) is a prime crossing with k even, entirely
on the first plateau. Write c for its quotient difference. Then
u divides cR for some 0<R<(H+1)g. In particular, at an exact square
any such crossing forces the total drop to be at most one.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem start_arith {g X Y H u w Z c Δ : ℕ}
    (h₀ : X=Y+1) (hu : 0<u) (h₁ : u*g=Y*H)
    (hw : 0<w) (hw' : w≤g) (hh : 0<H)
    (hδ : 0<Δ) (hδ' : u*Δ≤Y)
    (h₂ : w*(Z+1)=g*X+Δ)
    (h₃ : u∣c*(w*Z)) :
    ∃ R, 0<R ∧ R<(H+1)*g ∧ u∣c*R := by
  have h₄ : H*Δ≤g := by
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [mul_left_comm, h₁,mul_comm Y]
    exact Nat.mul_le_mul_left _ hδ'
  have h₅ : 0<g+Δ-w := by omega
  have h₆ := Nat.mul_lt_mul_of_pos_left (show g+Δ-w<g+Δ by omega) hh
  rw [mul_add] at h₆
  refine ⟨H*(g+Δ-w),Nat.mul_pos hh h₅,by rw [add_mul,one_mul];omega,?_⟩
  have h₇ : w*Z=g*Y+(g+Δ-w) := by
    rw [h₀,mul_add,mul_add,mul_one,mul_one] at h₂;omega
  have h₈ := dvd_mul_of_dvd_left h₃ H
  rw [h₇,mul_add,add_mul,show c*(g*Y)*H=u*(c*g*g) by
    rw [show c*(g*Y)*H=c*g*(Y*H) by ring,←h₁];ring,
    show c*(g+Δ-w)*H=c*(H*(g+Δ-w)) by ring] at h₈
  exact (Nat.dvd_add_right (dvd_mul_right ..)).mp h₈

theorem first_height {p j t k u g m l : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (ht : t.Prime) (hpt : p<t)
    (hl : p*(p-1)<k*t) (hm : k*t<(k+1)*(t-1)) (hr : (k+1)*(t-1)<p^2)
    (hk : 2∣k) (hm' : k*t=2*m) (hl' : (k+1)*(t-1)=2*l)
    (hx : a (p*j)=g*a p) (h₀ : mult 2 (p*j)=u)
    (h₁ : mult 2 m=u) (h₂ : mult 2 l=u) :
    let c := difference k t
    0<c ∧ c≤ scale p ∧ ∃ R, 0<R ∧ R<(scale p+1)*g ∧ u∣c*R := by
  intro c
  have h₃ := OMA.A211384.prime_increment p hp₀ hp
  obtain ⟨hH,hV⟩ := scale_eq hp hp₀ hu
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  obtain ⟨h₄,h₅,_,h₆,_⟩ := center hp hp₀ hu ht hw hpt hl.le hm hr hk hm' hl' h₁ h₂
  refine ⟨Nat.sub_pos_of_lt h₄,h₅,?_⟩
  have h₇ : u*g=a (p-1)*scale p := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hp.pos)
    rw [mul_assoc,←hx,←h₀,←mult_eq,hb]
    have h₈ := hu.2.2.2.2
    rw [mul_add,mul_one] at hV
    rw [mul_right_comm, mul_assoc]
    omega
  obtain ⟨r,hR⟩ := hk
  have h₈ : m=r*t := by rw [hR,mul_assoc] at hm';omega
  obtain ⟨w,h₉⟩ := term_dvd (show t∣m by rw [h₈];exact dvd_mul_left ..)
  rw [mul_comm] at h₉
  have h₁₀ : mult k t=u*w := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ ht.pos)
    rw [←mult_eq,hm',mult_eq 2,h₁,h₉,mul_assoc]
  have h₁₁ := increasing (show p*j< m by omega)
  have h₁₂ := increasing (hm.trans hr)
  have h₁₃ : 0<u := by
    have := mult_lower (d:=p*j) (Nat.mul_pos hp.pos (by omega)) 2
    omega
  rw [hm',mult_eq 2,h₁,←hw,←hb,mult_eq 2 (p*j),h₀] at h₁₂
  have h₁₄ : w≤g := by
    by_contra! h
    have h₁₅ := Nat.mul_le_mul (show g+1≤w by omega) (increasing hpt).le
    rw [add_mul,one_mul,←h₉,←hx] at h₁₅
    have h₁₆ := Nat.mul_le_mul_left u h₁₅
    rw [mul_add] at h₁₆
    have := Nat.le_mul_of_pos_left (a p) h₁₃
    omega
  have h₁₅ := Nat.pos_of_mul_pos_right (show 0<w*a t by rw [←h₉];omega)
  let Δ := a m-a (p*j)
  have h₁₆ : u*Δ≤a (p-1) := by unfold Δ;rw [Nat.mul_sub];omega
  have h₁₇ : w*(a (t-1)+1)=g*a p+Δ := by
    rw [←OMA.A211384.prime_increment t (by omega) ht,←h₉,←hx]
    unfold Δ;omega
  apply start_arith h₃ h₁₃ h₇ h₁₅ h₁₄ hH (Nat.sub_pos_of_lt h₁₁) h₁₆ h₁₇
  apply Nat.dvd_of_mul_dvd_mul_left h₁₃
  rw [mul_left_comm,←mul_assoc u w,←h₁₀,←sq];exact h₆

#print axioms first_height
end A211384Prong
