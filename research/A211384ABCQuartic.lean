import A211384CompositePower
import A211384CompositeCube

/-!
# A second modulus at fourth powers

Suppose X=Y+1, a(p²)=X(Y+g) and the two subsequent quotients
are Y+w and Y+z. If g≤Y, the rounding gap at p² is exactly g.
A unit step at p⁴ forces Y(Y+g+1) to divide g(Y+w)(Y+z)−1.
Dividing first by Y gives a small positive carry l when g>1.
Reduction modulo Y+g+1 then precludes three small offsets.
-/

namespace A211384Bridge.Quartic
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Composite Filter Finset
set_option maxHeartbeats 2200000

variable {X Y g w z T p : ℕ}

theorem fourth_carry (hg : 1<g) (hw : 0<w) (hz : 0<z) (hy : 0<Y)
    (h : Y*(Y+g+1) ∣ g*(Y+w)*(Y+z)-1) :
    ∃ l : ℕ, 0<l ∧ g*w*z=1+l*Y ∧
      (Y+g+1) ∣ g*(Y+w+z)+l := by
  obtain ⟨b,hb⟩ := h
  have hh : 1<g*w*z := one_lt_mul_of_lt_of_le hg (by omega : 1≤w) |>.trans_le
    (Nat.le_mul_of_pos_right _ hz)
  have hb' : g*(Y+w)*(Y+z)=1+Y*(Y+g+1)*b := by
    have h₀ : 0<g*(Y+w)*(Y+z) := by positivity
    omega
  have he : g*w*z-1+Y*(g*(Y+w+z))=Y*((Y+g+1)*b) := by
    apply Nat.add_right_cancel (m:=1)
    rw [add_right_comm,Nat.sub_add_cancel hh.le]
    linear_combination hb'
  have hd : Y∣g*w*z-1 := (Nat.dvd_add_left (dvd_mul_right ..)).mp
    (show Y∣g*w*z-1+Y*(g*(Y+w+z)) by rw [he];exact dvd_mul_right ..)
  obtain ⟨l,hl⟩ := hd
  refine ⟨l,Nat.pos_of_mul_pos_left (by omega : 0<Y*l),by rw [mul_comm l];omega,b,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hy
  rw [mul_add,←hl,add_comm]
  exact he

theorem offset_small (hg : 1<g) (hw : 0<w) (hz : 0<z) (hy : 0<Y)
    (hd : Y*(Y+g+1) ∣ g*(Y+w)*(Y+z)-1) :
    Y < w*z ∨ Y < g^2 ∨ Y < g*(w+z) := by
  by_contra! h
  obtain ⟨l,hl,he,hdiv⟩ := fourth_carry hg hw hz hy hd
  have h₀ : l<g := by
    apply Nat.lt_of_mul_lt_mul_right (a:=Y)
    have h₁ := Nat.mul_le_mul_left g h.1
    rw [←mul_assoc,he] at h₁
    omega
  have h₁ : g*(w+z)+l<Y+g+1 := by omega
  have h₂ : g*(g+1)<Y+g+1 := by rw [mul_add,mul_one,←sq];omega
  have h₃ : g*(w+z)+l ≡ g*(g+1) [MOD Y+g+1] := by
    have h₄ := Nat.modEq_zero_iff_dvd.mpr hdiv
    have h₅ := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left (Y+g+1) g)
    apply Nat.ModEq.add_left_cancel' (g*Y)
    rw [←add_assoc,←mul_add,add_assoc,←mul_add,←add_assoc]
    rw [←add_assoc Y w z]
    exact h₄.trans h₅.symm
  have h₄ := Nat.ModEq.eq_of_lt_of_lt h₃ h₁ h₂
  have h₅ : g∣l := (Nat.dvd_add_right (dvd_mul_right ..)).mp
    (show g∣g*(w+z)+l by rw [h₄];exact dvd_mul_right ..)
  exact h₀.not_ge (Nat.le_of_dvd hl h₅)

theorem predecessor (hp : p.Prime) (hp₃ : 3≤p)
    (hy : Y=a (p-1)) (hg : 1<g) (hg' : g≤Y)
    (hs : a (p^2)=a p*(Y+g)) :
    a (p^2-1)=Y*(Y+g+1) := by
  have h₀ := term_dvd (show p-1∣p^2-1 by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2))
  rw [←hy] at h₀
  have hx := OMA.A211384.prime_increment p hp₃ hp
  have h₁ := square_width hp hp₃
  have h₂ := increasing (show p^2-1<p^2 from Nat.sub_lt (pow_pos hp.pos _) (by decide))
  rw [←hy] at hx
  have h₃ : a (p^2)=Y*(Y+g+1)+g := by rw [hs,hx];ring
  have h₄ : a (p^2-1) ≡ Y*(Y+g+1) [MOD Y] :=
    (Nat.modEq_zero_iff_dvd.mpr h₀).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).symm
  rcases lt_trichotomy (a (p^2-1)) (Y*(Y+g+1)) with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₄)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₄.symm)
    omega

theorem quartic_step (hp : p.Prime) (hp₃ : 3≤p) (hy : Y=a (p-1))
    (hu : a (p^4)=a (p^4-1)+1)
    (hg : 1<g) (hw : 0<w) (hz : 0<z)
    (hs : a (p^2)=a p*(Y+g))
    (hq : a (p^4)=a (p^2)*(Y+w)*(Y+z)) :
    Y < w*z ∨ Y < g^2 ∨ Y < g*(w+z) := by
  by_cases hgl : g≤Y
  · have he := predecessor hp hp₃ hy hg hgl hs
    have hd := term_dvd (show p^2-1∣p^4-1 from
      Nat.pow_sub_one_dvd_pow_sub_one p (by decide : 2∣4))
    have hx := OMA.A211384.prime_increment p hp₃ hp
    have h₁ : a (p^2)=Y*(Y+g+1)+g := by rw [hs,hx,←hy];ring
    rw [he] at hd
    apply offset_small hg hw hz (by rw [hy];exact pos _ (by omega))
    have h₂ : 1 ≡ a (p^4) [MOD Y*(Y+g+1)] := by
      rw [hu];exact (Nat.modEq_zero_iff_dvd.mpr hd).symm.add_right 1
    have h₃ : a (p^2) ≡ g [MOD Y*(Y+g+1)] := by rw [h₁];simp [Nat.ModEq]
    rw [hq] at h₂
    have hv : 0<g*(Y+w)*(Y+z) := by
      have : 0<g := by omega
      positivity
    exact (Nat.modEq_iff_dvd' hv).mp
      (h₂.trans ((h₃.mul_right _).mul_right _))
  · exact .inr (.inl ((lt_of_not_ge hgl).trans_le (Nat.le_self_pow (by decide) _)))

theorem fourth_growth (hp : p.Prime) (hp₃ : 3≤p)
    (hs : a p^2 < a (p^2)) (hu : a (p^4)=a (p^4-1)+1) :
    (a p)^3*(a (p-1)+Nat.sqrt (a (p-1))) < a (p^4) := by
  let Y := a (p-1)
  have hx : a p=Y+1 := OMA.A211384.prime_increment p hp₃ hp
  have hy : 0<Y := pos _ (by omega)
  have hX := pos p hp.pos
  obtain ⟨f,hf,_,he,_⟩ := (prime_power_gaps (k:=3) hp hp₃ hu).resolve_left
    (fun h => hs.ne' (h 1 (by decide)))
  have h₁ : a (p^2)=a p*(Y+f 0) := by simpa only [Nat.zero_add,pow_one] using he 0 (by decide)
  have h₂ : a (p^3)=a (p^2)*(Y+f 1) := he 1 (by decide)
  have h₃ : a (p^4)=a (p^3)*(Y+f 2) := he 2 (by decide)
  have hg : 1<f 0 := by
    rw [h₁,sq] at hs
    have := Nat.lt_of_mul_lt_mul_left hs
    omega
  have hw := hf 1 (by decide)
  have hz := hf 2 (by decide)
  have hq : a (p^4)=a (p^2)*(Y+f 1)*(Y+f 2) := by rw [h₃,h₂]
  let D := f 0 + f 1 + f 2 - 2
  have hd : Y<D^2 := by
    have hd₀ : f 0≤D := by unfold D;omega
    have hd₁ : f 1+f 2≤D := by unfold D;omega
    rcases quartic_step hp hp₃ rfl hu hg hw hz h₁ hq with ht|ht|ht
    · exact ht.trans_le (by rw [sq];exact Nat.mul_le_mul (by omega) (by omega))
    · exact ht.trans_le (Nat.pow_le_pow_left hd₀ 2)
    · exact ht.trans_le (by rw [sq];exact Nat.mul_le_mul hd₀ hd₁)
  have ht : Y.sqrt<D := Nat.sqrt_lt.mpr (by rwa [←sq])
  have h₄ : (Y+1)^2*(Y+D)≤(Y+f 0)*(Y+f 1)*(Y+f 2) := by
    obtain ⟨g,hg'⟩ := Nat.exists_eq_add_of_le (show 1≤f 0 by omega)
    obtain ⟨w,hw'⟩ := Nat.exists_eq_add_of_le hw
    obtain ⟨z,hz'⟩ := Nat.exists_eq_add_of_le hz
    rw [show D=1+g+w+z by unfold D;omega,hg',hw',hz']
    ring_nf
    omega
  rw [hq,h₁,mul_assoc (a p) (Y+f 0),mul_assoc (a p),pow_succ' (a p) 2,mul_assoc (a p)]
  apply Nat.mul_lt_mul_of_pos_left _ hX
  rw [hx]
  exact (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left ht Y) (by positivity)).trans_le h₄

theorem fourth_eventually :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^4)=a (p^4-1)+1 →
      (a p)^3*(a (p-1)+Nat.sqrt (a (p-1))) < a (p^4) := by
  filter_upwards [A211384Vaughan.prime_square_strict,eventually_ge_atTop 3] with p hs hp₃ hp hu
  exact fourth_growth hp hp₃ (hs hp) hu

#print axioms fourth_eventually
end A211384Bridge.Quartic
