import A211384GreedyOffset

/-!
# A lower bound from the composite index p+2 before the smaller product
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem lower_gap {p q m : ℕ} (hp : p.Prime) (hq : q.Prime) (he : p+1=2*q)
    (hq₀ : 3≤q) (hm : a (q*p)=m*a q*a p) (hu : ¬Earlier (p^2))
    (hd : ¬(p+2).Prime) (hK : mult 2 (q-1)≤mult 2 q) :
    let K := mult 2 (q-1)
    let L := mult 2 q
    let F := a (q-1)
    let E := a q
    let Z := a (p+2)
    let D := Z-a (p+1)
    let g := a (q*p)-a (q*p-1)
    26≤p+2 →
      ∃ t, 0<t ∧ g+m*F*(D-1+(L-K)*E)=m+Z*t ∧ t<m*F := by
  intro K L F E Z D g hp₂
  have h₀ : 2≤D := by
    have := reserve_le hp₂ (by nlinarith : p+2<p^2) hu
    rw [reserve,if_neg hd,show p+2-1=p+1 by omega] at this
    change 2≤a (p+2)-a (p+1)
    omega
  have h₁ : Z=L*E+D := by
    have h := increasing (show p+1<p+2 by omega)
    have h' : a (p+1)=L*E := by rw [he];exact mult_eq ..
    unfold Z D
    omega
  have h₂ : a p=K*F+1 := by
    rw [OMA.A211384.prime_increment _ (by omega) hp,show p-1=2*(q-1) by omega,mult_eq]
  have h₃ : E=F+1 := OMA.A211384.prime_increment q hq₀ hq
  have h₄ : q*p-1=(q-1)*(p+2) := by rw [Nat.sub_mul,one_mul,mul_add];omega
  obtain ⟨w,hw⟩ := term_dvd (show p+2∣q*p-1 by rw [h₄];exact dvd_mul_left ..)
  change a (q*p-1)=Z*w at hw
  have h₅ : 0<w := Nat.pos_of_mul_pos_left (show 0<Z*w by
    have : 2≤q*p := by nlinarith
    rw [←hw];exact pos _ (by omega))
  have h₆ := increasing (show q*p-1<q*p by have := Nat.mul_pos hq.pos hp.pos;omega)
  have h₇ : 0<m := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (by rw [←hm];exact pos _ (Nat.mul_pos hq.pos hp.pos) : 0<m*a q*a p))
  have h₈ : a (q*p)=m+m*F*(K*E+1) := by
    rw [hm,h₂,show a q=E from rfl,h₃];ring
  have h₉ : K*E+1+(D-1+(L-K)*E)=Z := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right E hK
    change K*E≤L*E at this
    omega
  have h₁₀ : Z*w+g+m*F*(D-1+(L-K)*E)=m+m*F*Z := by
    rw [←hw,show a (q*p-1)+g=a (q*p) from Nat.add_sub_of_le h₆.le,h₈,
      add_assoc,←mul_add,h₉]
  have h₁₁ : m*F≤m*F*(D-1+(L-K)*E) := Nat.le_mul_of_pos_right _ (by omega)
  have h₁₂ := Nat.le_mul_of_pos_right m (show 0<F from pos _ (by omega))
  have h₁₃ : w<m*F := Nat.lt_of_mul_lt_mul_right (show w*Z<m*F*Z by
    rw [mul_comm w];unfold g at *;omega)
  refine ⟨m*F-w,by omega,?_,by omega⟩
  rw [Nat.mul_sub,mul_comm Z (m*F)]
  omega

#print axioms lower_gap
end A211384Greedy
