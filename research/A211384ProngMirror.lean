import A211384ProngNear

/-!
# A cubic bound from both factors of the same interior index

Let Z=F−D=a(j−1), U=F+R=a(j+2), W=R−H−2 with W>0.
Both Z and U divide the term at (j−1)(p+3). Writing t for its
offset from one endpoint, 0<Ht<KH=F+H+2<U. In the left interval
Ht is positive modulo U, but negative modulo Z. In the right
interval the signs are reversed. Either way a cubic lower bound
on the total change from j−1 to j+2 follows.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

private theorem left {K F H Z D R W t n : ℕ} (hK : K*H=F+H+2)
    (hF : F=Z+D) (hR : R=H+2+W) (ht : 0<t) (ht' : t<K) (hh : 0<H)
    (hz : Z∣n) (hu : F+R∣n) (hn : n=F*(K*F+1)+t) :
    Z≤D*D*(D+H+2)+D*H+R*R*W+R*H := by
  have ht₀ := Nat.mul_pos hh ht
  have ht₁ := Nat.mul_lt_mul_of_pos_left ht' hh
  rw [mul_comm H K,hK] at ht₁
  have h₀ : H*n=Z*(F*F+(D+H+2)*(F+D)+H)+(D*D*(D+H+2)+D*H+H*t) := by
    rw [hn,show H*(F*(K*F+1)+t)=K*H*(F*F)+F*H+H*t by ring,hK,hF]
    ring
  have h₁ := dvd_mul_of_dvd_right hz H
  rw [h₀] at h₁
  have h₂ := Nat.le_of_dvd (show 0<D*D*(D+H+2)+D*H+H*t by omega)
    ((Nat.dvd_add_right (dvd_mul_right ..)).mp h₁)
  have h₃ : H*t ≡ R*R*W+R*H [MOD F+R] := by
    have h₄ := dvd_mul_of_dvd_right hu H
    have h₅ := dvd_mul_left (F+R) (W*F)
    have h₆ := dvd_mul_left (F+R) (F*F+H+R*W)
    have h₇ : (H*n+W*F*(F+R))+(R*R*W+R*H)=(F*F+H+R*W)*(F+R)+H*t := by
      rw [hn,show H*(F*(K*F+1)+t)=K*H*(F*F)+F*H+H*t by ring,hK,hR]
      ring
    have h₈ := ((dvd_add h₄ h₅).modEq_zero_nat.add_right (R*R*W+R*H)).symm
    rw [h₇] at h₈
    simpa using (h₈.trans (h₆.modEq_zero_nat.add_right (H*t))).symm
  have h₄ : H*t≤R*R*W+R*H := by
    unfold Nat.ModEq at h₃
    rw [Nat.mod_eq_of_lt (show H*t<F+R by omega)] at h₃
    exact h₃.le.trans (Nat.mod_le _ _)
  omega

private theorem right {K F H Z D R W t n : ℕ} (hK : K*H=F+H+2)
    (hF : F=Z+D) (hR : R=H+2+W) (ht : 0<t) (ht' : t<K) (hh : 0<H)
    (hd : 0<D) (hz : Z∣n) (hu : F+R∣n) (hn : n+t=K*F*(F+1)) :
    F+R≤D*(D+1)*(D+H+2)+R*(R-1)*W := by
  have ht₀ := Nat.mul_pos hh ht
  have ht₁ := Nat.mul_lt_mul_of_pos_left ht' hh
  rw [mul_comm H K,hK] at ht₁
  let B := D*(D+1)*(D+H+2)
  have h₀ : H*n+H*t=Z*(F*(F+1)+(D+H+2)*(F+D+1))+B := by
    unfold B
    rw [←mul_add,hn,show H*(K*F*(F+1))=K*H*(F*(F+1)) by ring,hK,hF]
    ring
  have h₁ : H*t ≡ B [MOD Z] := by
    have h₁ := ((dvd_mul_of_dvd_right hz H).modEq_zero_nat.add_right (H*t)).symm
    rw [h₀] at h₁
    simpa using h₁.trans ((dvd_mul_right Z _).modEq_zero_nat.add_right B)
  have h₂ : H*t≤B := by
    by_contra! h
    have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp h₁.symm)
    have h₄ : 1≤D*(D+1) := Nat.mul_pos hd (by omega)
    have h₅ : D+H+2≤B := Nat.le_mul_of_pos_left _ h₄
    omega
  have h₃ : H*n+W*F*(F+R)+(H*t+R*(R-1)*W)=(F*(F+1)+(R-1)*W)*(F+R) := by
    rw [show H*n+W*F*(F+R)+(H*t+R*(R-1)*W)=H*(n+t)+W*F*(F+R)+R*(R-1)*W by ring,
      hn,show H*(K*F*(F+1))=K*H*(F*(F+1)) by ring,hK,
      show R-1=H+1+W by omega,hR]
    ring
  have h₄ : F+R∣H*t+R*(R-1)*W := by
    apply (Nat.dvd_add_right (dvd_add (dvd_mul_of_dvd_right hu H)
      (dvd_mul_left (F+R) (W*F)))).mp
    rw [h₃]
    exact dvd_mul_left ..
  exact (Nat.le_of_dvd (show 0<H*t+R*(R-1)*W by omega) h₄).trans (Nat.add_le_add_right h₂ _)

private theorem cubic_left {D R H W : ℕ} (hd : 0<D) (hR : R=H+2+W) :
    D*D*(D+H+2)+D*H+R*R*W+R*H≤(D+R)^3 := by
  have h₀ := Nat.mul_le_mul_left (D*D) (show D+H+2≤D+R by omega)
  have h₁ := Nat.mul_le_mul_left D (show H≤R by omega)
  have h₂ := Nat.mul_le_mul_left (R*R) (show W≤R by omega)
  have h₃ := Nat.mul_le_mul_left R (show H≤R by omega)
  have h₄ := Nat.le_mul_of_pos_left (D*R) hd
  have h₅ := Nat.le_mul_of_pos_left (R*R) hd
  nlinarith only [h₀,h₁,h₂,h₃,h₄,h₅,Nat.zero_le (D*R*R),Nat.zero_le (D*D*R)]

private theorem cubic_right {D R H W : ℕ} (hd : 0<D) (hR : R=H+2+W) :
    D*(D+1)*(D+H+2)+R*(R-1)*W≤(D+R)^3 := by
  have h₀ := Nat.mul_le_mul_left (D*(D+1)) (show D+H+2≤D+R by omega)
  have h₁ := Nat.mul_le_mul (Nat.mul_le_mul_left R (Nat.sub_le R 1)) (show W≤R by omega)
  have h₂ := Nat.le_mul_of_pos_left (D*R) hd
  have h₃ := Nat.le_mul_of_pos_right (D*D) (show 0<R by omega)
  nlinarith only [h₀,h₁,h₂,h₃,Nat.zero_le (D*R*R),Nat.zero_le (D*D*R)]

theorem mirror {p j : ℕ} (hp : p.Prime) (hj₀ : 5≤j)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hR : a j+scale p+2≤a (j+2)) :
    a (j-1)≤(a (j+2)-a (j-1))^3 := by
  let K := mult 2 j
  let F := a j
  let Z := a (j-1)
  let D := F-Z
  let R := a (j+2)-F
  let H := scale p
  let n := (p+3)*(j-1)
  have h₀ := increasing (show j-1<j by omega)
  have hd : 0<D := Nat.sub_pos_of_lt h₀
  have hF : F=Z+D := (Nat.add_sub_of_le h₀.le).symm
  have h₁ : R≥H+2 := by unfold R H F;omega
  obtain ⟨W,hW⟩ := Nat.exists_eq_add_of_le h₁
  have hk : K*H=F+H+2 := (bracket hp (by omega) hu hj hw hne hs hs').2.2.2.2
  have hh : 0<H := (scale_eq hp (by omega) hu).1
  have hz : Z∣a n := term_dvd (dvd_mul_left ..)
  have hu' : F+R∣a n := by
    rw [show F+R=a (j+2) from Nat.add_sub_of_le (increasing (show j<j+2 by omega)).le]
    apply term_dvd
    unfold n
    rw [show p+3=2*(j+2) by omega]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  obtain ⟨hl,hr⟩ := before_index hj₀ hj (by omega)
  obtain ⟨t,ht,ht',h⟩ := interior hp hj₀ hu hj hw hne hs hs' hl hr
  rw [show a (j+2)-a (j-1)=D+R by unfold D Z R F;omega]
  rcases h with h|h
  · exact (left hk hF hW ht ht' hh hz hu' h).trans (cubic_left hd hW)
  exact (show Z≤F+R by omega).trans
    ((right hk hF hW ht ht' hh hd hz hu' h).trans (cubic_right hd hW))

#print axioms mirror
end A211384Prong
