import A211384ProngInitial
import A211384ProngTwoBoxes

/-!
# A first crossing locates a large jump even when the half rise is large

Suppose the exact square has nonconstant doubling quotient. If it
has not yet dropped by the end of a crossing [kt,(k+1)(t−1)]
with k a multiple of four, then the half rise must exceed Y.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem initial_arith {u v g X Y y : ℕ} (hu : 2≤u) (_hv : 2≤v)
    (hg : 3≤g) (h₀ : X=Y+1) (h₁ : Y=u*g)
    (h₂ : Y∣y) (h₃ : g*X<y) (h₄ : y≤g*X+Y)
    (h₅ : v*y=Y*(X+1)) (hne : u≠v) (hsmall : u<2*g) :
    u=g+3 ∧ v=g+2 ∧ y=g*((g+2)^2-1) := by
  have h₆ : 0<Y := by rw [h₁];positivity
  have h₇ := Nat.mul_le_mul_right g hu
  obtain ⟨r,hr⟩ := h₂
  have h₈ : r=g+1 := by
    rw [h₀,mul_add,mul_one,mul_comm g] at h₃ h₄
    have h₉ : g<r := Nat.lt_of_mul_lt_mul_left (show Y*g<Y*r by omega)
    have h₁₀ : r<g+2 := Nat.lt_of_mul_lt_mul_left (show Y*r<Y*(g+2) by
      rw [mul_add];omega)
    omega
  have h₉ : v*(g+1)=u*g+2 := by
    rw [hr,h₈,mul_left_comm] at h₅
    have := Nat.eq_of_mul_eq_mul_left h₆ h₅
    omega
  rw [mul_add,mul_one] at h₉
  have h₁₀ : v≤u := by
    by_contra! h
    have := Nat.mul_le_mul_right g (show u+1≤v by omega)
    rw [add_mul,one_mul] at this
    omega
  have h₁₁ : u≤v+1 := by
    by_contra! h
    have := Nat.mul_le_mul_right g (show v+2≤u by omega)
    rw [add_mul] at this
    omega
  have h₁₂ : u=v+1 := by omega
  rw [h₁₂,add_mul,one_mul] at h₉
  exact ⟨by omega,by omega,by rw [hr,h₈,h₁,show u=g+3 by omega,
    show (g+2)^2=g^2+4*g+3+1 by ring,Nat.add_sub_cancel];ring⟩

theorem initial_box {p j k t l : ℕ} (hp : p.Prime) (hj₀ : 3≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (ha : a (p^2)=a p^2)
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (ht : t.Prime) (hpt : p<t)
    (hl : p*(p-1)<k*t) (hm : k*t<(k+1)*(t-1))
    (hr : (k+1)*(t-1)<p^2) (hk : 4∣k)
    (hl' : (k+1)*(t-1)=2*l) :
    mult 2 l< mult 2 (p*j) := by
  have hp₀ : 3≤p := by omega
  have h₀ := OMA.A211384.prime_increment p hp₀ hp
  obtain ⟨hb,he,he'⟩ := half_indices hp₀ hj
  have hw : a (p*(p-1))+a p=a (p^2) := by
    rw [ha,exact_start hp hp₀ ha,h₀];ring
  have h₁ := hu.2.2.2.2
  have h₂ : a (p^2-1)=a (p-1)*(a p+1) := by
    rw [ha,h₀] at h₁
    rw [h₀];nlinarith only [h₁]
  let b := p*j
  let e := b+j
  let u := mult 2 b
  let v := mult 2 e
  change 2*b=p*(p-1) at hb
  change 2*e=p^2-1 at he
  have h₃ : p≤b := Nat.le_mul_of_pos_right p (by omega)
  have h₄ : 2∣k := by omega
  obtain ⟨m,hm'⟩ := dvd_mul_of_dvd_left h₄ t
  have h₅ : b< m := by omega
  have h₆ : m<l := by omega
  have h₇ := increasing (show p-1< m by omega)
  have h₈ := increasing (show p-1<l by omega)
  have h₉ := increasing (Nat.mul_lt_mul_of_pos_left h₅ (show 0<2 by decide))
  have h₁₀ := increasing (show 2*l<p^2 by omega)
  rw [hb] at h₉
  have h₁₁ := narrow_decrease h₅ (show a (2*m)≤a (2*b)+a m by
    have := increasing (show 2*m<p^2 by omega)
    rw [hb];omega) (by decide) (by omega)
  have h₁₂ := narrow_decrease h₆ (show a (2*l)≤a (2*m)+a l by omega)
    (by decide) (by omega)
  by_contra! h
  change u≤ mult 2 l at h
  change mult 2 m≤u at h₁₁
  obtain ⟨g,hx⟩ := term_dvd (dvd_mul_right p j)
  rw [mul_comm (a p) g] at hx
  obtain ⟨hc,hc',R,hR,hR',hd⟩ := first_height hp hp₀ hu hj hw ht hpt hl hm hr h₄ hm' hl'
    hx (show mult 2 (p*j)=u from rfl) (by omega) (by omega)
  rw [one_scale hp hp₀ hu ha] at hc' hR'
  rw [show difference k t=1 by omega,one_mul] at hd
  have hus := Nat.le_of_dvd hR hd
  have h₁₃ : a (p-1)=u*g := by
    apply Nat.eq_of_mul_eq_mul_right (pos _ hp.pos)
    rw [mul_assoc,←hx]
    unfold u
    change a (p-1)*a p=mult 2 b*a b
    rw [←mult_eq,hb,exact_start hp hp₀ ha]
  have h₁₄ : v*a e=a (p-1)*(a p+1) := by unfold v;rw [←mult_eq,he,h₂]
  have h₁₅ : a (p-1)∣a e := term_dvd (by unfold e b;rw [←he'];exact dvd_mul_left ..)
  have h₁₆ : 3≤g := by
    have h₁₇ := mult_lower hp.pos j
    rw [mul_comm p j,mult_eq j p] at hx
    have := Nat.eq_of_mul_eq_mul_right (pos _ hp.pos) hx
    omega
  have h₁₇ : g*a p<a e := by rw [←hx];exact increasing (by unfold e b;omega)
  have h₁₈ : a e≤g*a p+a (p-1) := by unfold e b;rw [←hx];omega
  obtain ⟨hu',hv',hy⟩ := initial_arith (mult_lower (by omega : 0<b) 2)
    (mult_lower (by unfold e;omega : 0<e) 2) h₁₆ h₀ h₁₃ h₁₅ h₁₇ h₁₈ h₁₄ hne (by omega)
  change u=g+3 at hu'
  rw [hu',mul_comm] at h₁₃
  have hg : 3∣g := by
    have := (by decide : 3∣a 2).trans (term_dvd (show 2∣p-1 by omega))
    rw [h₁₃] at this
    rcases Nat.prime_three.dvd_mul.mp this with h'|h' <;> omega
  obtain ⟨_,r,_,hr',_,hh⟩ := box_drop hp hp₀ hu hj ha hg h₁₆ h₁₃ hx hy hu' hv'
    ht hpt hl.le hm hr hk
  rw [show r=l by omega] at hh
  omega

#print axioms initial_box
end A211384Prong
