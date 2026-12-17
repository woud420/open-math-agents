import A211384Offset19Pair

/-!
# Combining independent congruences for a cofactor jump

Two deletions give one congruence. The unit step gives a second.
The combined period can be larger than either individual period.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}


variable {p q t : ℕ}

def crossMod (p u q v : ℕ) :=
  (mult p u*a (u-1)).gcd (mult q v*a (v-1))

theorem cross (hp : n=p*u) (hq : n=q*v) :
    mult q v*jump v ≡ mult p u*jump u [MOD crossMod p u q v] := by
  have h₁ := Nat.gcd_dvd_left (mult p u*a (u-1)) (mult q v*a (v-1))
  have h₂ := Nat.gcd_dvd_right (mult p u*a (u-1)) (mult q v*a (v-1))
  have h₃ : mult q v*a v=mult p u*a u := by rw [←mult_eq,←mult_eq,←hp,←hq]
  rw [jump,jump,Nat.mul_sub,Nat.mul_sub]
  exact Nat.ModEq.sub (Nat.mul_le_mul_left _ (increasing.monotone (by omega)))
    (Nat.mul_le_mul_left _ (increasing.monotone (by omega))) (h₃ ▸ Nat.ModEq.refl _)
    (h₂.modEq_zero_nat.trans h₁.modEq_zero_nat.symm)

private theorem combine (ha : r ≡ s [MOD x]) (hb : r ≡ s [MOD y]) :
    r ≡ s [MOD x.lcm y] := by
  rcases le_total r s with he|he
  · exact (Nat.modEq_iff_dvd' he).mpr (Nat.lcm_dvd ((Nat.modEq_iff_dvd' he).mp ha)
      ((Nat.modEq_iff_dvd' he).mp hb))
  exact ((Nat.modEq_iff_dvd' he).mpr (Nat.lcm_dvd ((Nat.modEq_iff_dvd' he).mp ha.symm)
    ((Nat.modEq_iff_dvd' he).mp hb.symm))).symm

def combined (p u q v l m j : ℕ) :=
  (crossMod p u q v).lcm (modulus q v l m j)

def period (p u q v l m j : ℕ) :=
  let S := combined p u q v l m j
  S / S.gcd (mult q v)

theorem simultaneous (h : Bad n) (hp : n=p*u) (hq : n=q*v) (hm : n-1=l*m)
    (hj : j≤m) (hv : 2≤v)
    (hc : mult q v*t ≡ w*(mult p u*jump u) [MOD crossMod p u q v])
    (hr : mult q v*t ≡ w*(mult l m*(a m-a j)+1) [MOD modulus q v l m j]) :
    w*jump v ≡ t [MOD period p u q v l m j] := by
  have h₁ := ((cross hp hq).mul_left w).trans hc.symm
  have h₂ := ((weighted h hq hm hj).mul_left w).trans hr.symm
  have ht := combine h₁ h₂
  rw [mul_left_comm w] at ht
  have hh : 0<mult q v*a (v-1) := by
    have he : a n=mult q v*a v := by rw [hq,mult_eq]
    have hs := pos n (show 0<n from by have := h.1; omega)
    rw [he] at hs
    exact Nat.mul_pos (Nat.pos_of_mul_pos_right hs) (pos _ (by omega))
  exact ht.cancel_left_div_gcd (Nat.lcm_pos (Nat.gcd_pos_of_pos_right _ hh)
    (Nat.gcd_pos_of_pos_left _ hh))

theorem pair_descent (h : Bad n) (hp : n=p*u) (hq : n=q*v) (hm : n-1=l*m)
    (hj : j≤m) (hv : 26≤v) (hv' : v<n) (hc : ¬v.Prime)
    (hu : mult q v*t ≡ w*(mult p u*jump u) [MOD crossMod p u q v])
    (hr : mult q v*t ≡ w*(mult l m*(a m-a j)+1) [MOD modulus q v l m j])
    (hs : t<2*w) (hb : w*M v<t+period p u q v l m j) : Bad v ∧ Earlier n := by
  have hg : jump v≤M v := greedy _ (by omega)
  have h₁ := Nat.mul_le_mul_left w hg
  have h₂ := simultaneous h hp hq hm hj (by omega) hu hr
  have h₃ := increasing (show v-1<v by omega)
  have h₄ : jump v<2 := by
    by_contra! he
    have ht := Nat.mul_le_mul_left w he
    rw [mul_comm _ 2] at ht
    have hp' := hs.trans_le ht
    have hd := (Nat.modEq_iff_dvd' hp'.le).mp h₂.symm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp') hd
    omega
  unfold jump at h₄
  have hh : Bad v := ⟨by omega,hc,by omega,by omega,by omega⟩
  exact ⟨hh,v,hv',hh⟩

theorem pair_exclusion (hp : n=p*u) (hq : n=q*v) (hm : n-1=l*m)
    (hj : j≤m) (hv : 3≤v)
    (hu : mult q v*t ≡ w*(mult p u*jump u) [MOD crossMod p u q v])
    (hr : mult q v*t ≡ w*(mult l m*(a m-a j)+1) [MOD modulus q v l m j])
    (hs : w*M v<t) (hb : t<w+period p u q v l m j) : ¬Bad n := by
  intro h
  have hg : jump v≤M v := greedy _ (by omega)
  have h₁ := (Nat.mul_le_mul_left w hg).trans_lt hs
  have h₂ := simultaneous h hp hq hm hj (by omega) hu hr
  have h₃ := Nat.le_mul_of_pos_right w
    (show 0<jump v from Nat.sub_pos_of_lt (increasing (by omega)))
  have hd := (Nat.modEq_iff_dvd' h₁.le).mp h₂
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₁) hd
  omega

theorem half_pair (h : Bad n) (hp : n=p*u) (hq : n=q*v) (hm : n-1=2*m)
    (ho : p<q) (hp₁ : 1≤p) (hn : q+4≤n)
    (hb : Band (pairMod p u q v 2 m ((n-p)/2) ((n-q)/2))
      (mult p u*jump u+mult 2 m*(a ((n-p)/2)-a ((n-q)/2))) (mult q v*jump v)) :
    let C := (mult p u).gcd (mult q v)
    C ∣ a ((n-p)/2)-a ((n-q)/2) ∧ C ≤ cost ((n-q)/2) ((q-p)/2) := by
  have h₀ : p%2=1 := by
    have h₁ : ¬2∣p := fun he => (show ¬2∣n by omega) (hp ▸ dvd_mul_of_dvd_left he _)
    omega
  have h₁ : q%2=1 := by
    have h₂ : ¬2∣q := fun he => (show ¬2∣n by omega) (hq ▸ dvd_mul_of_dvd_left he _)
    omega
  have ht := short_interval h hp hq hm (by omega : (n-p)/2≤m)
    (by omega : (n-q)/2<(n-p)/2) (by omega) hb
  rw [show (q-p)/2=(n-p)/2-(n-q)/2 by omega]
  exact ht.2

end A211384Offset19
#print axioms A211384Offset19.cross
#print axioms A211384Offset19.simultaneous
#print axioms A211384Offset19.pair_descent
#print axioms A211384Offset19.pair_exclusion
#print axioms A211384Offset19.half_pair
