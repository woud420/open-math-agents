import A211384CompositePhi
import A211384BoxStrict

/-!
# A forced large increment at p²+p+1

If the unit step at p³ sits too close to the obvious lower bound X³,
both successive quotients must be close to X. The algebraic condition
in sharp_phi forces a large increment at p²+p+1. In particular,
p²+p+1 cannot be prime, and every proper-divisor lcm there exceeds T.
-/

namespace A211384Composite
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter

set_option maxHeartbeats 2000000

variable {T p X Y g w t H C R S : ℕ}

theorem sharp_indices (hp : p.Prime) (hp₃ : 3≤p)
    (hx : a p=Y+1) (hg : 0<g) (hw : 0<w) (ht : 0<t)
    (h₀ : g*w=1+t*Y) (h₁ : (t+1)^2 < g)
    (hs : g+w+t ≤ Y) (hR : a (p^2)=a p*(Y+g))
    (hA : a (p^3) = a (p^2)*(Y+w)) (hu : a (p^3)=a (p^3-1)+1) :
    ∃ E, Y+1+g ≤ E ∧ E∣Y*(Y+1+g) ∧
      (Y+1)*E+(a (p^2+p+1)-a (p^2+p))∣Y*((Y+1)*(Y+g+w+t)+1) := by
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
  obtain ⟨E,hE⟩ := term_dvd (dvd_mul_right p (p+1))
  have he : Y+1+g ≤ E := by
    have h := increasing (show p^2<p*(p+1) by nlinarith)
    rw [hE,hR] at h
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  refine ⟨E,he,?_,?_⟩
  swap
  · have hi : p^2+p+1∣p^3-1 := by
      refine ⟨p-1,?_⟩
      rw [Nat.mul_sub,mul_one]
      have h₁ : (p^2+p+1)*p=p^3+p^2+p := by ring
      omega
    have hd := term_dvd hi
    have h₁ := increasing (show p^2+p<p^2+p+1 by omega)
    rw [←hx,←hE,show p*(p+1)=p^2+p by ring,Nat.add_sub_of_le h₁.le,←hB]
    exact hd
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

theorem sharp_cube (hp : p.Prime) (hp₃ : 3≤p)
    (hT : 5≤T) (hy : T^5 ≤ a (p-1)) (hS : (a p)^2 < a (p^2))
    (hu : a (p^3)=a (p^3-1)+1)
    (hl : a (p^3) ≤ (a p)^2*(a (p-1)+T^3/32)) :
    T < a (p^2+p+1)-a (p^2+p) := by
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
  have h₂ : r≤Y+T^3/32 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hX 2)
    apply le_trans _ hl
    rw [hs,hr,sq,mul_right_comm (a p) (a p) r]
    exact Nat.mul_le_mul_left _ hs'
  have h₃ : s≤Y+T^3/32 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hX 2)
    rw [hs] at hl
    exact (Nat.mul_le_mul_right s hS.le).trans hl
  have h₄ : 32*g≤T^3 := by omega
  have h₅ : 32*w≤T^3 := by omega
  obtain ⟨_,h₆,h₇⟩ := sharp_constraints hT hy h₄ h₅ ht₀ he
  rw [hgr] at hr
  rw [hws] at hs
  obtain ⟨E,hE,hC,hB⟩ := sharp_indices hp hp₃ hx (by omega) hw ht₀ he h₆ h₇ hr hs hu
  exact sharp_phi hT hy h₄ h₅ ht₀ he rfl hE hB hC

theorem eventual_sharp_cube :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^3)=a (p^3-1)+1 →
      ∀ T : ℕ, 5≤T → T^5≤a (p-1) →
      a (p^3) ≤ (a p)^2*(a (p-1)+T^3/32) →
      ¬(p^2+p+1).Prime ∧ T < a (p^2+p+1)-a (p^2+p) ∧
        T < (p^2+p+1).properDivisors.lcm a := by
  filter_upwards [A211384Vaughan.prime_square_strict,eventually_ge_atTop 3]
    with p h hp₃ hp hu T hT hy hl
  have hs := sharp_cube hp hp₃ hT hy (h hp) hu hl
  refine ⟨?_,hs,?_⟩
  · intro hΦ
    rw [OMA.A211384.prime_increment _ (by omega) hΦ,Nat.add_sub_cancel,
      Nat.add_sub_cancel_left] at hs
    omega
  have hw := recurrence (p^2+p+1) (by omega)
  rw [Nat.add_sub_cancel,add_mul,one_mul] at hw
  have := Nat.div_mul_le_self (a (p^2+p)) ((p^2+p+1).properDivisors.lcm a)
  omega

end A211384Composite

#print axioms A211384Composite.eventual_sharp_cube
