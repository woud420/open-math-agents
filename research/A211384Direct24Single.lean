import A211384Direct24Unit

/-!
# The exceptional drop when the total rise is L

The trial shift is L=Q₂(d−1). If anchoring at L forces T=L
and descent nevertheless fails, then the drop parameter is
a positive multiple of L/gcd(X,L). The common factor with
L exceeds X/M(d), so the odd modulus is coprime to this large
part of L.
-/

namespace A211384Direct24
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23
variable {L J j s : ℕ}

theorem large_factor (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (ht : rise d=mult 2 (d-1)) :
    a d/M d < Nat.gcd (a d) (mult 2 (d-1)) ∧
    Nat.Coprime (Nat.gcd (a d) (mult 2 (d-1))) (M (2*d-1)) ∧
    ∃ w, 0<w ∧ (a d/M d)*w<Nat.gcd (a d) (mult 2 (d-1)) ∧
      a d=a (d-1)+1+missing (a d) (mult 2 (d-1))*w ∧
      mult 2 (d-1)=mult 2 d+missing (mult 2 (d-1)) (a d)*w := by
  let L := mult 2 (d-1)
  let H := (a d).gcd L
  let u := missing (a d) L
  let v := missing L (a d)
  have h₀ := (data (by omega) hu).1
  rw [prior_eq hu,mult_eq 2 (d-1),ht] at h₀
  have h₁ := greedy d (by omega)
  have h₂ := increasing (show d-1<d by omega)
  have h₃ : a (d-1)+1<a d := by
    by_contra! hh
    exact he ⟨d,by omega,by omega,hn,by omega,by omega,by omega⟩
  have h₄ : H*u=a d := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₅ : H*v=L := by
    unfold H v missing
    rw [Nat.gcd_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  have h₆ := pos _ (by omega : 0<d)
  have h₇ : 0<u := missing_pos L h₆
  have h₈ : H.Coprime (M (2*d-1)) := by
    apply (unit_coprime (by omega) hu).of_dvd_left
    rw [stride_eq (by decide : 2≤2) (by omega : 2≤d)]
    exact (Nat.gcd_dvd_left ..).trans (dvd_mul_right ..)
  obtain ⟨w,hw⟩ := unit_divisor (by omega) hu ht
  change a d-a (d-1)-1=u*w at hw
  have hw₀ : 0<w := Nat.pos_of_mul_pos_left (by omega : 0<u*w)
  have hw₁ : a d/M d*w<H := by
    have hh := Nat.mul_lt_mul_of_pos_left (by omega : u*w<M d)
      (Nat.div_pos (Nat.le_of_dvd h₆ (modulus_dvd (by omega : 3≤d))) (modulus_pos (by omega : 3≤d)))
    rw [Nat.div_mul_cancel (modulus_dvd (by omega)),mul_left_comm] at hh
    exact Nat.lt_of_mul_lt_mul_left (by rw [mul_comm u H];omega : u*(a d/M d*w)<u*H)
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hw₀) hw₁,h₈,w,hw₀,hw₁,?_,?_⟩
  · change a d=a (d-1)+1+u*w
    omega
  change L=mult 2 d+v*w
  have h₉ : L*(u*w)=v*w*a d := by
    rw [←h₅,←h₄]
    ring
  change L*a (d-1)+L=mult 2 d*a d at h₀
  rw [←mul_add_one] at h₀
  apply Nat.eq_of_mul_eq_mul_right h₆
  rw [add_mul,←h₀,←h₉,←mul_add,show a (d-1)+1+u*w=a d by omega]

end A211384Direct24
#print axioms A211384Direct24.large_factor
