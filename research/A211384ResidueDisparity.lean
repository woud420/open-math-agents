import A211384ResidueQuartic

/-!
# A gap about the cube in the fifth-power branch

For X=ts=Y+1 and A=t⁵s=B+1, one has s²A=t²X³. The factor 27
in B, together with 3 ∣ Y and 9 ∤ Y, forces s² ≡ t²+3Y modulo 9Y.
Consequently either s>3t or t>6s.
-/

namespace A211384ResidueDisparity
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

private theorem lcm {Y : ℕ} (hy : 3 ∣ Y) (h9 : ¬9 ∣ Y) : Y.lcm 27 = 9*Y := by
  have ht : ∀ i : Fin 28, i.val ∣ 27 → ¬9 ∣ i.val → i.val ∣ 3 := by decide
  have hg : Y.gcd 27 = 3 := by
    apply (Nat.gcd_eq_iff ..).mpr
    refine ⟨hy,by decide,fun d hd hd' => ?_⟩
    exact ht ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd')⟩
      hd' (fun h => h9 (h.trans hd))
  have he := Nat.gcd_mul_lcm Y 27
  rw [hg] at he
  omega

theorem identity {Y B t s : ℕ} (hx : Y+1=t*s) (ha : B+1=t^5*s)
    (hb : Y ∣ B) (h27 : 27 ∣ B) (hy : 3 ∣ Y) (h9 : ¬9 ∣ Y) :
    s^2 ≡ t^2+3*Y [MOD 9*Y] := by
  have he : s^2*(B+1) = t^2*(Y+1)^3 := by rw [hx,ha]; ring
  have hm (q : ℕ) (hq : q ∣ B) : s^2 ≡ t^2*(Y+1)^3 [MOD q] := by
    rw [← he]
    simpa using ((hq.modEq_zero_nat.add_right 1).mul_left (s^2)).symm
  rw [← lcm hy h9]
  apply Nat.mod_lcm
  · have h₁ : Y+1 ≡ 1 [MOD Y] := by rw [Nat.modulus_add_modEq_iff]
    have h₂ : t^2 ≡ t^2+3*Y [MOD Y] := by rw [Nat.modEq_add_mul_modulus_iff]
    apply Nat.ModEq.trans (hm Y hb)
    exact (by simpa using (h₁.pow 3).mul_left (t^2) : t^2*(Y+1)^3 ≡ t^2 [MOD Y]).trans h₂
  apply Nat.ModEq.trans (hm 27 h27)
  have ht : 1 ≤ t^2 := Nat.one_le_pow _ _ (by
    by_contra! h
    rw [show t=0 by omega,zero_mul] at hx
    omega)
  have ht3 : 3 ∣ t^2-1 := by
    have hd : ¬ 3 ∣ t := by
      intro h
      have hd := dvd_mul_of_dvd_left h s
      rw [← hx] at hd
      omega
    have table : ∀ i : Fin 3, i.val ≠ 0 → i.val^2%3=1 := by decide
    have h : t^2%3=1 := by rw [Nat.pow_mod]; exact table ⟨t%3,by omega⟩ (by change t%3≠0; omega)
    omega
  have he' : t^2*(Y+1)^3 =
      (Y^3*t^2+3*Y^2*t^2+3*Y*(t^2-1)) + (t^2+3*Y) := by
    have h : t^2-1+1 = t^2 := by omega
    linear_combination (3*Y)*h.symm
  have hd : 27 ∣ Y^3*t^2+3*Y^2*t^2+3*Y*(t^2-1) := by
    apply dvd_add
    · apply dvd_add
      · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hy 3) _
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 3) (pow_dvd_pow_of_dvd hy 2)) _
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) hy) ht3
  rw [he']
  simpa using hd.modEq_zero_nat.add_right (t^2+3*Y)

theorem ratio {Y t s : ℕ} (hx : Y+1=t*s) (ht : 2 < t) (hs : 2 < s)
    (hm : s^2 ≡ t^2+3*Y [MOD 9*Y]) :
    3*t < s ∨ 6*s < t := by
  have hy : 0 < Y := by nlinarith
  rcases le_or_gt t s with h|h
  · have h₁ := Nat.pow_le_pow_left h 2
    have h₂ := hm.symm.le_of_lt_add (by omega)
    left
    by_contra! hn
    nlinarith only [h₂,hx,Nat.mul_le_mul_right s hn,show 3 < t^2 by nlinarith]
  have h₁ := Nat.pow_le_pow_left h.le 2
  have h₂ : s^2+6*Y ≡ t^2 [MOD 9*Y] := by
    apply Nat.ModEq.trans (hm.add_right _)
    rw [show t^2+3*Y+6*Y=t^2+9*Y by ring,Nat.add_modulus_modEq_iff]
  have h₃ := h₂.le_of_lt_add (by omega)
  right
  by_contra! hn
  nlinarith only [h₃,hx,Nat.mul_le_mul_right t hn,show 6 < s^2 by nlinarith]

theorem gap {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^5) (h9 : ¬9 ∣ a (p-1)) :
    9*a (p^2) < (a p)^3 ∨ 36*(a p)^3 < a (p^2) := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨t,s,_,hx,ha,ht,hs,_⟩ := A211384ResidueQuartic.quartic hp hp5 hu hd h9
  have hxy := (OMA.A211384.prime_increment p hp3 hp).symm.trans hx
  obtain ⟨_,_,_,_,hb,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  obtain ⟨h6,h216,_⟩ := A211384FreeResidue.forced hp hp5 hb
  have hb' : a (p-1) ∣ a (p^2-1) := by rw [hb]; exact dvd_mul_right ..
  have hm := identity hxy (hu.symm.trans ha) hb' ((by decide : 27 ∣ 216).trans h216)
    ((by decide : 3 ∣ 6).trans h6) h9
  rw [ha,hx]
  rcases ratio hxy ht hs hm with h|h
  · left
    have hlt := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
      (show 0 < t^3*s by positivity)
    convert hlt using 1 <;> ring
  right
  have hlt := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
    (show 0 < t^3*s by positivity)
  convert hlt using 1 <;> ring

end A211384ResidueDisparity
