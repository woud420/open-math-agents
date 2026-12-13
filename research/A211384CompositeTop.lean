import A211384CompositeCube
import A211384CompositeResultant

/-!
# The two intermediate indices at a prime cube

Write X=a(p), Y=X−1 and suppose the ratios at p² and p³ are Y+g and
Y+w. At a unit step at p³ we have gw=1+tY and a(p³−1)=Y(XH+1),
where H=Y+g+w+t. If p²+p+1 is prime and g,w small, the divisors at
p²+p and p³−p force H∣Y(Y+1+g). This contradicts the resultant.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 2000000

variable {T p X Y g w t H C R S : ℕ}

theorem prime_endpoint (hx : X=Y+1) (hy : 0<Y)
    {E : ℕ} (hd : X∣E) (hp : E+1∣Y*(X*H+1))
    (h₁ : X*Y<E) (h₂ : H≤2*Y) : E=X*H := by
  obtain ⟨b,hb⟩ := hp
  have hb₀ : 0<b := Nat.pos_of_mul_pos_left (show 0<(E+1)*b by
    rw [←hb]; positivity)
  have hb₁ : b<Y+X := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_left (E+1) h
    have h₄ := Nat.mul_le_mul_left (X*Y) h₂
    have h₅ := Nat.mul_lt_mul_of_pos_right h₁ hy
    nlinarith only [hx,hb,h₃,h₄,h₅,hy,congrArg ((E+1)*·) hx]
  have hm : b ≡ Y [MOD X] := by
    have h₃ : E+1 ≡ 1 [MOD X] := hd.modEq_zero_nat.add_right 1
    have h₄ : X*H+1 ≡ 1 [MOD X] := (dvd_mul_right X H).modEq_zero_nat.add_right 1
    simpa using ((h₃.mul_right b).symm.trans (by rw [hb] : (E+1)*b ≡ Y*(X*H+1) [MOD X])).trans
      (h₄.mul_left Y)
  have hbe : b=Y := by
    rcases le_or_gt b Y with h|h
    · exact hm.eq_of_lt_of_lt (by omega) (by omega)
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp hm.symm)
    omega
  rw [hbe,mul_comm (E+1)] at hb
  exact (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hy hb)).symm

theorem quotient_unique (hx : X=Y+1) (hg : 0<g) (_hy : 0<Y)
    (_hw : 0<w) (ht : 0<t) (h₀ : g*w=1+t*Y) (h₁ : (t+1)^2 < g)
    {e : ℕ} (he : e<w) (hd : X∣e*g) : e=0 := by
  by_contra h
  obtain ⟨k,hk⟩ := hd
  have hk₀ : 0<k := Nat.pos_of_mul_pos_left (show 0<X*k by
    rw [←hk];exact Nat.mul_pos (Nat.pos_of_ne_zero h) hg)
  have hk₁ : k<t := by
    by_contra! hl
    have h₂ := Nat.mul_lt_mul_of_pos_right he hg
    have h₃ := Nat.mul_le_mul_left X hl
    nlinarith only [hk,h₂,h₃,h₀,ht,congrArg (·*t) hx]
  have hd₁ : g∣k*(t-1) := by
    have h₂ := dvd_mul_of_dvd_left (show g∣X*k by rw [←hk];exact dvd_mul_left ..) t
    have h₃ := dvd_mul_of_dvd_left (dvd_mul_right g w) k
    have h₄ : X*k*t=g*w*k+k*(t-1) := by
      have h₅ : k≤k*t := Nat.le_mul_of_pos_right _ ht
      have h₆ : k*(t-1)+k=k*t := by rw [Nat.mul_sub,mul_one];omega
      nlinarith only [h₆,congrArg (·*k) h₀,congrArg (·*k*t) hx]
    exact (Nat.dvd_add_right h₃).mp (h₄ ▸ h₂)
  have h₂ := Nat.le_of_dvd (Nat.mul_pos hk₀ (show 0<t-1 by omega)) hd₁
  rw [sq] at h₁
  exact h₁.not_ge (h₂.trans (Nat.mul_le_mul (by omega) (by omega)))

theorem second_endpoint (hx : X=Y+1) (hy : 0<Y)
    (hg : 0<g) (hw : 0<w) (ht : 0<t) (h₀ : g*w=1+t*Y)
    (h₁ : (t+1)^2 < g) (h₂ : w<Y) (h₃ : g≤Y)
    (hR : R=X*(Y+g)) (hS : S=Y*(X+g))
    (hC : S∣C) (hD : X∣C) (hl : R*Y<C) (hu : C<R*(Y+w)) :
    C=X*S := by
  obtain ⟨b,hb⟩ := hC
  have hs : 0<S := by rw [hS];positivity
  have h₄ : S+g=R := by rw [hR,hS,hx];ring
  have hb₁ : X≤b := by
    by_contra! he
    have h₅ := Nat.mul_le_mul (show S≤R by omega) (show b≤Y by omega)
    omega
  have hb₂ : b<X+w := by
    by_contra! he
    have h₅ := Nat.mul_le_mul_left S he
    have h₆ := Nat.mul_le_mul h₃ h₂.le
    have h₇ : S*(X+w) ≥ R*(Y+w) := by
      nlinarith only [hR,h₆,congrArg (·*(Y+w)) h₄,congrArg (S*·) hx,
        congrArg (·*Y) hx,congrArg (·*g) hx]
    omega
  obtain ⟨e,hbe⟩ := Nat.exists_eq_add_of_le hb₁
  have hd : X∣e*g := by
    have h₅ : X∣R*b := by rw [hR];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    rw [←h₄,add_mul,←hb] at h₅
    have h₆ := (Nat.dvd_add_right hD).mp h₅
    rw [hbe,mul_add] at h₆
    rw [mul_comm e]
    exact (Nat.dvd_add_right (dvd_mul_left ..)).mp h₆
  have he := quotient_unique hx hg hy hw ht h₀ h₁ (by omega : e<w) hd
  rw [hb,hbe,he,add_zero,mul_comm]

theorem square_shift (hp : p.Prime) (hp₃ : 3≤p)
    (hx : a p=Y+1) (hg : 0<g) (hg' : g≤Y)
    (hR : a (p^2)=a p*(Y+g)) : a (p^2-1)=Y*(a p+g) := by
  have h₀ := OMA.A211384.prime_increment p hp₃ hp
  have hd : Y∣a (p^2-1) := by
    rw [show Y=a (p-1) by omega]
    exact term_dvd (by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2))
  have h₁ : a (p^2)=Y*(a p+g)+g := by rw [hR,hx];ring
  have h₂ := square_width hp hp₃
  have h₃ := increasing (show p^2-1<p^2 by nlinarith [Nat.sub_add_cancel (by nlinarith : 1≤p^2)])
  have h₄ := (dvd_mul_right Y (a p+g)).modEq_zero_nat.trans hd.modEq_zero_nat.symm
  have h₅ : a (p^2-1) ≠ Y*(a p+g)-Y := by
    intro h
    have h₅ := Nat.le_mul_of_pos_right Y (show 0<a p+g by omega)
    have h₆ := increasing (show p*(p-1)<p^2-1 by
      rw [Nat.mul_sub,mul_one,←sq];have := Nat.le_self_pow (by decide : 2≠0) p;omega)
    have h₇ := Nat.le_of_dvd (pos _ (show 0<p*(p-1) by exact Nat.mul_pos hp.pos (by omega)))
      ((disjoint_terms h₀ (dvd_refl p) (dvd_refl (p-1))).mul_dvd_of_dvd_of_dvd
        (term_dvd (dvd_mul_right p (p-1))) (term_dvd (dvd_mul_left (p-1) p)))
    rw [show a (p-1)=Y by omega,mul_comm (a p)] at h₇
    have h₈ : g=1 := by omega
    rw [mul_add] at h
    rw [h₈,mul_one] at h
    omega
  rcases lt_trichotomy (Y*(a p+g)) (a (p^2-1)) with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₄)
    omega
  · exact h.symm
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₄.symm)
  omega

theorem top_divisor (hp : p.Prime) (hp₃ : 3≤p) (hΦ : (p^2+p+1).Prime)
    (hx : a p=Y+1) (hg : 0<g) (hw : 0<w) (ht : 0<t)
    (h₀ : g*w=1+t*Y) (h₁ : (t+1)^2 < g)
    (hs : g+w+t ≤ Y) (hR : a (p^2)=a p*(Y+g))
    (hA : a (p^3) = a (p^2)*(Y+w)) (hu : a (p^3)=a (p^3-1)+1) :
    Y+g+w+t∣Y*(Y+1+g) := by
  have hy : 0<Y := by omega
  have hX := pos p hp.pos
  have hY := OMA.A211384.prime_increment p hp₃ hp
  have hS := square_shift hp hp₃ hx hg (by omega) hR
  have hB : a (p^3-1)=Y*(a p*(Y+g+w+t)+1) := by
    rw [hR] at hA
    have h₁ : a p*(Y+g)*(Y+w)=Y*(a p*(Y+g+w+t)+1)+1 := by
      rw [hx]
      nlinarith only [h₀,congrArg (Y*·) h₀]
    omega
  have hE : a (p*(p+1))=a p*(Y+g+w+t) := by
    apply prime_endpoint hx hy (term_dvd (dvd_mul_right ..)) _ _ (by omega)
    · have hi : p^2+p+1∣p^3-1 := by
        refine ⟨p-1,?_⟩
        rw [Nat.mul_sub,mul_one]
        have h₁ : (p^2+p+1)*p=p^3+p^2+p := by ring
        omega
      have hd := term_dvd hi
      rw [hB,OMA.A211384.prime_increment _ (by omega) hΦ,
        Nat.add_sub_cancel,show p^2+p=p*(p+1) by ring] at hd
      exact hd
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (show Y≤Y+g by omega))
    rw [←hR]
    exact increasing (by nlinarith)
  have hC : a (p*(p^2-1))=a p*a (p^2-1) := by
    apply second_endpoint hx hy hg hw ht h₀ h₁ (by omega) (by omega) hR hS
      (term_dvd (dvd_mul_left ..)) (term_dvd (dvd_mul_right ..))
    · have hd : p^2∣p^3 := pow_dvd_pow _ (by decide)
      have hd' : p-1∣p^3-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3)
      have hh := (disjoint_terms hu hd hd').mul_dvd_of_dvd_of_dvd
        (term_dvd (dvd_mul_right (p^2) (p-1))) (term_dvd (dvd_mul_left (p-1) (p^2)))
      rw [show a (p-1)=Y by omega] at hh
      apply lt_of_le_of_lt (Nat.le_of_dvd (pos _ (Nat.mul_pos (pow_pos hp.pos 2)
        (show 0<p-1 by omega))) hh)
      apply increasing
      rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one,←pow_succ,←pow_succ',show 2+1=3 by decide]
      have : p<p^2 := by nlinarith
      have : p^2≤p^3 := Nat.pow_le_pow_right hp.pos (by decide)
      omega
    rw [←hA,pow_succ' p 2]
    exact increasing (Nat.mul_lt_mul_of_pos_left (show p^2-1<p^2 by nlinarith [Nat.sub_add_cancel (by nlinarith : 1≤p^2)]) hp.pos)
  have hi : p*(p+1)∣p*(p^2-1) :=
    Nat.mul_dvd_mul_left _ (by rw [show p^2-1=(p+1)*(p-1) by
      simpa using Nat.pow_two_sub_pow_two p 1];exact dvd_mul_right ..)
  have hd := term_dvd hi
  rw [hE,hC,hS] at hd
  rw [←hx]
  exact Nat.dvd_of_mul_dvd_mul_left hX hd

theorem top_constraints (hT : 53≤T) (hy : T^20 ≤ Y)
    (hg : g≤T^11) (hw : w≤T^11) (ht : 0<t) (he : g*w=1+t*Y) :
    (t+1)^2 < g ∧ g+w+t ≤ Y := by
  have hT₀ : 0<T := by omega
  have h₀ : T^9 ≤ g := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hT₀ 11)
    rw [←pow_add]
    exact hy.trans ((Nat.le_mul_of_pos_left Y ht).trans ((show t*Y≤g*w by omega).trans
      (Nat.mul_le_mul_left _ hw)))
  have h₁ : t ≤ T^2 := by
    apply Nat.le_of_mul_le_mul_right _ (lt_of_lt_of_le (pow_pos hT₀ 20) hy)
    exact (show t*Y ≤ g*w by omega).trans ((Nat.mul_le_mul hg hw).trans
      (by rw [←pow_add,show 11+11=2+20 by decide,pow_add]
          exact Nat.mul_le_mul_left _ hy))
  constructor
  · apply lt_of_lt_of_le _ h₀
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (show t+1≤2*T^2 by omega) 2)
    rw [mul_pow,←pow_mul,show 9=5+2*2 by decide,pow_add]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (show 2^2<T by omega)
      (Nat.le_self_pow (by decide) _)) (by positivity)
  have h₂ : 3*T^11≤T^20 := by
    rw [show 20=9+11 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((show 3≤T by omega).trans (Nat.le_self_pow (by decide) _))
  have := h₁.trans (Nat.pow_le_pow_right hT₀ (by decide : 2≤11))
  omega

theorem cube_prime_cofactor (hp : p.Prime) (hp₃ : 3≤p) (hΦ : (p^2+p+1).Prime)
    (hT : 53≤T) (hy : T^20 ≤ a (p-1)) (hS : (a p)^2 < a (p^2))
    (hu : a (p^3)=a (p^3-1)+1) :
    (a p)^2*(a (p-1)+T^11) < a (p^3) := by
  let Y := a (p-1)
  have hx : a p=Y+1 := OMA.A211384.prime_increment p hp₃ hp
  have hd : p-1∣p^3-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 3)
  have hX := pos p hp.pos
  have h₀ : p∣p^2 := dvd_pow_self _ (by decide)
  have h₁ : p^2∣p^3 := pow_dvd_pow _ (by decide)
  obtain ⟨r,hr⟩ := term_dvd h₀
  obtain ⟨s,hs⟩ := term_dvd h₁
  have hr' : a p<r := Nat.lt_of_mul_lt_mul_left (show a p*a p < a p*r by
    rwa [←sq,←hr])
  have hs' : a p≤s := by
    apply Nat.le_of_mul_le_mul_left _ (pos _ (pow_pos hp.pos 2))
    have h := product_lower hu (pow_pos hp.pos 2) h₁ hp hp₃ hd
    rwa [←hs,pow_succ p 2,mul_comm (a (p^2))]
  obtain ⟨g,hgr⟩ := Nat.exists_eq_add_of_le (show Y≤r by omega)
  obtain ⟨w,hws⟩ := Nat.exists_eq_add_of_le (show Y≤s by omega)
  have hg : 1<g := by omega
  have hw : 0<w := by omega
  have hm : 1 ≡ g*w [MOD Y] := by
    have h₂ : 1≡a (p^3) [MOD Y] := by
      rw [hu]
      exact ((term_dvd hd).modEq_zero_nat.add_right 1).symm
    have h₃ (v : ℕ) : Y+v ≡ v [MOD Y] := by simp [Nat.ModEq]
    rw [hs,hr,hws,hgr,hx] at h₂
    simpa using h₂.trans (((h₃ 1).mul (h₃ g)).mul (h₃ w))
  have hgw : 1<g*w := hg.trans_le (Nat.le_mul_of_pos_right _ hw)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hgw.le).mp hm
  rw [mul_comm Y t] at ht
  have ht₀ : 0<t := Nat.pos_of_mul_pos_right (show 0<t*Y by omega)
  have he : g*w=1+t*Y := by omega
  by_contra! hl
  have h₂ : r≤Y+T^11 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hX 2)
    apply le_trans _ hl
    rw [hs,hr,sq,mul_right_comm (a p) (a p) r]
    exact Nat.mul_le_mul_left _ hs'
  have h₃ : s≤Y+T^11 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hX 2)
    rw [hs] at hl
    exact (Nat.mul_le_mul_right s hS.le).trans hl
  have h₄ : g≤T^11 := by omega
  have h₅ : w≤T^11 := by omega
  obtain ⟨h₆,h₇⟩ := top_constraints hT hy h₄ h₅ ht₀ he
  rw [hgr] at hr
  rw [hws] at hs
  exact resultant_bound hT hy h₄ h₅ ht₀ he rfl (top_divisor hp hp₃ hΦ hx (by omega) hw
    ht₀ he h₆ h₇ hr hs hu)

end A211384Composite

#print axioms A211384Composite.cube_prime_cofactor
