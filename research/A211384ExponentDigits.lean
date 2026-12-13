import A211384SquareLift

/-!
# Reading the exponent from the predecessor of a prime square

Write X = a(p), Y = X−1, B = a(p²−1), and suppose X^m = B+1.
The first two terms of B/Y modulo Y² are m and binom(m,2) Y.
In particular gcd(B/Y,Y) = gcd(m,Y), with no parity restriction.
When Y exceeds the explicit exponent bound, the ordinary remainder
B/Y modulo Y recovers m exactly. It then also controls the next digit.
-/

namespace A211384ExponentDigits
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

private theorem expand (Y m : ℕ) :
    ∃ k : ℕ, (Y+1)^m = Y*(m + m.choose 2*Y + k*Y^2)+1 := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k*(Y+1)+m.choose 2,?_⟩
    rw [pow_succ,hk,Nat.choose_succ_succ m 1,Nat.choose_one_right]
    ring

theorem digits {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1) :
    let Y := a (p-1)
    let V := a (p^2-1)/Y
    (∃ k : ℕ, V = m + m.choose 2*Y + k*Y^2) ∧
    V ≡ m [MOD Y] ∧
    V.gcd Y = m.gcd Y := by
  let Y := a (p-1)
  let V := a (p^2-1)/Y
  have hy : 0 < Y := positive _ (by omega)
  obtain ⟨k,hk⟩ := expand Y m
  have hA : (Y+1)^m = a (p^2-1)+1 := by
    unfold Y
    rw [← OMA.A211384.prime_increment p hp3 hp,← he,hu]
  have hb : a (p^2-1) = Y*(m+m.choose 2*Y+k*Y^2) := by omega
  have hv : V = m + m.choose 2*Y + k*Y^2 := by
    unfold V
    rw [hb,Nat.mul_div_cancel_left _ hy]
  have hm : V ≡ m [MOD Y] := by
    rw [hv,add_assoc]
    apply Nat.ModEq.symm
    exact (Nat.modEq_iff_dvd' (by omega)).mpr
      (by
        rw [Nat.add_sub_cancel_left]
        exact dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _))
  exact ⟨⟨k,hv⟩,hm,hm.gcd_eq⟩

theorem order_bound {p m S : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 0 < m)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hs : S ∣ a (p^2-1)) :
    let Y := a (p-1)
    let D := (S / S.gcd Y).gcd Y
    D ∣ m ∧ (396*D*Nat.log2 (a p)-14000)^4 ≤ p^10 := by
  let Y := a (p-1)
  let V := a (p^2-1)/Y
  have hy : 0 < Y := positive _ (by omega)
  have hd : Y ∣ a (p^2-1) := term_dvd (by
    simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd 2))
  have h₁ : S / S.gcd Y ∣ V := by
    have hg := Nat.gcd_pos_of_pos_right S hy
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
    unfold V
    rwa [Nat.mul_div_cancel' hd]
  have h₂ : (S / S.gcd Y).gcd Y ∣ V.gcd Y :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans h₁) (Nat.gcd_dvd_right ..)
  have h₃ : V.gcd Y = m.gcd Y := (digits hp hp3 he hu).2.2
  rw [h₃] at h₂
  have hD := h₂.trans (Nat.gcd_dvd_left ..)
  have hb := A211384OrderSquare.growth_bound (hp.one_lt.trans_le (increasing.id_le p)) he
  rw [← pow_mul] at hb
  exact ⟨hD,(Nat.pow_le_pow_left (Nat.sub_le_sub_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 396 (Nat.le_of_dvd hm hD))) 14000) 4).trans hb⟩

theorem recover {p m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hb : p^10 < (396*a (p-1)*Nat.log2 (a p)-14000)^4) :
    let Y := a (p-1)
    let V := a (p^2-1)/Y
    m < Y ∧ V%Y=m ∧ (V/Y)%Y=m.choose 2%Y ∧ ¬ Y^2 ∣ a (p^2-1) := by
  let Y := a (p-1)
  let V := a (p^2-1)/Y
  have hy : 0 < Y := positive _ (by omega)
  have h₀ := A211384OrderSquare.growth_bound (hp.one_lt.trans_le (increasing.id_le p)) he
  rw [← pow_mul] at h₀
  have hm : m < Y := by
    by_contra! h
    have := Nat.pow_le_pow_left (Nat.sub_le_sub_right
      (Nat.mul_le_mul_right (Nat.log2 (a p)) (Nat.mul_le_mul_left 396 h)) 14000) 4
    exact hb.not_ge (this.trans h₀)
  obtain ⟨⟨k,hk⟩,hv,_⟩ := digits hp hp3 he hu
  have hm' : V%Y=m := Eq.trans hv (Nat.mod_eq_of_lt hm)
  have hq : V/Y=m.choose 2+Y*k := by
    have h₁ : V=m+Y*(m.choose 2+Y*k) := by
      change a (p^2-1)/a (p-1)=_
      rw [hk]
      unfold Y
      ring
    rw [h₁,Nat.add_mul_div_left _ _ hy,Nat.div_eq_of_lt hm,zero_add]
  refine ⟨hm,hm',show (V/Y)%Y=_ by rw [hq,Nat.add_mul_mod_self_left],?_⟩
  intro hd
  have h₂ : Y ∣ V := Nat.dvd_div_of_mul_dvd (by simpa [sq] using hd)
  have hmp : 0 < m := by
    by_contra! h
    have h₃ : p^2 ≤ a (p^2) := increasing.id_le _
    rw [he,show m=0 by omega,pow_zero] at h₃
    nlinarith
  have h₄ := Nat.mod_eq_zero_of_dvd h₂
  omega

end A211384ExponentDigits
