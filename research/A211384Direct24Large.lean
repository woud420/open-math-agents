import A211384Direct24Single

/-!
# A one-inequality reduction at a large preceding modulus

Suppose J+1≥2L and the shift-L gcd product is greater than
J+1−L. Then T=L and the two adjacent earlier terms determine
the entire ratio of Q₂(d) and Q₂(d−1). At a least failure
the reduced multiplier fits strictly inside the gcd of X and L.
-/

namespace A211384Direct24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23
variable {L J j s : ℕ}

theorem previous (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (ht : rise d=mult 2 (d-1)) :
    ∃ u v h w, 0<u ∧ 0<v ∧ 0<w ∧ w<h ∧ u.Coprime v ∧
      a d=h*u ∧ mult 2 (d-1)=h*v ∧
      a (d-1)+1=(h-w)*u ∧ mult 2 d=(h-w)*v ∧
      (a d/M d)*w<h ∧ h.Coprime (M (2*d-1)) ∧
      (h-w).Coprime (M (2*d-1)) ∧ v.Coprime (M (2*d-1)) := by
  let L := mult 2 (d-1)
  let H := (a d).gcd L
  let u := missing (a d) L
  let v := missing L (a d)
  have h₀ := pos _ (show 0<d by omega)
  have h₁ := mult_lower (show 0<d-1 by omega) 2
  have h₂ := mult_lower (show 0<d by omega) 2
  have h₃ : H*u=a d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₄ : H*v=L := by
    unfold H v missing
    rw [Nat.gcd_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have h₅ : u.Coprime v := by
    unfold u v missing
    rw [Nat.gcd_comm L]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h₀)
  obtain ⟨_,hc,w,hw,hs,hx,hy⟩ := large_factor hd hn hu he ht
  change a d=a (d-1)+1+u*w at hx
  change L=mult 2 d+v*w at hy
  have hh : w<H := by
    by_contra! h
    have h₆ := Nat.mul_le_mul_right u h
    rw [mul_comm w] at h₆
    omega
  have h₆ : mult 2 d=(H-w)*v := by rw [Nat.sub_mul,h₄,mul_comm w];omega
  have h₇ : (mult 2 d).Coprime (M (2*d-1)) := by
    have h₈ := (meeting (by omega) hu).2.gcd_eq
    rw [mult_eq,Nat.gcd_one_left] at h₈
    exact (Nat.coprime_iff_gcd_eq_one.mpr h₈).of_dvd_left (dvd_mul_right ..)
  rw [h₆] at h₇
  refine ⟨u,v,H,w,missing_pos _ h₀,missing_pos _ (by unfold L;omega),hw,hh,h₅,h₃.symm,
    h₄.symm,?_,h₆,hs,hc,h₇.of_dvd_left (dvd_mul_right ..),h₇.of_dvd_left (dvd_mul_left ..)⟩
  rw [Nat.sub_mul,h₃,mul_comm w]
  omega

theorem large (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (hw : 2*mult 2 (d-1)≤M (2*d-1)+1)
    (hj : M (2*d-1)+1< mult 2 (d-1)+anchor d (mult 2 (d-1)))
    (hg : Nat.gcd (a d) (mult 2 (d-1))≤a d/M d) :
    Bad d ∧ Earlier (2*d) ∧ mult 2 d=mult 2 (d-1) ∧
      3∣mult 2 (d-1) ∧ Fits d (M (2*d-1)) (mult 2 (d-1)) 0 := by
  have h₀ := modulus_pos (show 3≤d by omega)
  have h₁ := pos _ (show 0<d by omega)
  have h₂ := Nat.mul_le_mul_right (M d) hg
  rw [Nat.div_mul_cancel (modulus_dvd (by omega))] at h₂
  have h₃ := Nat.gcd_pos_of_pos_left (mult 2 (d-1)) h₁
  refine paired hd hn hu hj (by omega) ?_
  unfold missing
  exact (Nat.le_div_iff_mul_le h₃).mpr (by rwa [mul_comm])

end A211384Direct24
#print axioms A211384Direct24.large
#print axioms A211384Direct24.previous
