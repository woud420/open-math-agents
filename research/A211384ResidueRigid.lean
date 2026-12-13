import A211384ResidueLift

/-!
# Cofactors supported on the smaller term

If a(p²)=XU is one above the previous term, X=a(p)=Y+1 and U=YH+1,
then U divides X^m exactly when U divides (H−1)^m. In the odd case
the quotient is −1 modulo H. For m=3 this forces U=X, X² or X³.
-/

namespace A211384ResidueRigid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

theorem shift {Y X H m : ℕ} (hx : X = Y+1) (hh : 0 < H) :
    Y*H+1 ∣ X^m ↔ Y*H+1 ∣ (H-1)^m := by
  have hc : (Y*H+1).Coprime H := by
    rw [Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left _
  have he : H*X = (Y*H+1)+(H-1) := by
    rw [hx,mul_add,mul_one,mul_comm H Y]
    omega
  have hm : H*X ≡ H-1 [MOD Y*H+1] := by
    rw [he,Nat.modulus_add_modEq_iff]
  have hd := (hm.pow m).dvd_iff (dvd_refl _)
  rw [mul_pow] at hd
  exact ⟨fun h => hd.mp (dvd_mul_of_dvd_right h _),
    fun h => (hc.pow_right m).dvd_of_dvd_mul_left (hd.mpr h)⟩

private theorem sign {H m W Y : ℕ} (hh : 1 < H)
    (hw : (H-1)^m = (Y*H+1)*W) : (W : ZMod H) = (-1)^m := by
  have he := congrArg (fun n : ℕ => (n : ZMod H)) hw.symm
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ H),ZMod.natCast_self,mul_zero,zero_add,one_mul,
    zero_sub] using he

theorem odd {Y X H m : ℕ} (hx : X = Y+1) (hh : 1 < H)
    (ho : Odd (m+1)) (hd : Y*H+1 ∣ X^(m+1)) :
    Y*H+1 ≤ (H-1)^m := by
  obtain ⟨W,hw⟩ := (shift hx (by omega)).mp hd
  have hs := sign hh hw
  have hm : H-1 ≡ W [MOD H] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_sub (by omega : 1 ≤ H),
      ZMod.natCast_self,Nat.cast_one,zero_sub,hs,ho.neg_one_pow]
  have hl := hm.le_of_lt_add (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < H-1 by omega)
  rw [← pow_succ,hw]
  exact Nat.mul_le_mul_left _ hl

theorem even {Y X H m : ℕ} (hx : X = Y+1) (hh : 1 < H)
    (he : Even (m+1)) (hd : Y*H+1 ∣ X^(m+1)) :
    Y*H+1 = (H-1)^(m+1) ∨ Y*H+1 < (H-1)^m := by
  obtain ⟨W,hw⟩ := (shift hx (by omega)).mp hd
  have hs := sign hh hw
  have hm : W ≡ 1 [MOD H] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one,hs,he.neg_one_pow]
  have hW : 0 < W := Nat.pos_of_mul_pos_left
    (hw ▸ pow_pos (show 0 < H-1 by omega) (m+1) : 0 < (Y*H+1)*W)
  by_cases hl : W < 1+H
  · left
    have heq : W = 1 := by have := hm.le_of_lt_add hl; omega
    rw [hw,heq,mul_one]
  right
  apply Nat.lt_of_mul_lt_mul_right
  have lt := Nat.mul_lt_mul_of_pos_left (show H-1 < W by omega) (show 0 < Y*H+1 by omega)
  rw [← hw,pow_succ] at lt
  exact lt

private theorem end_points {Y W : ℕ}
    (hw : W ≡ 1 [MOD Y]) (hle : W ≤ Y+1) (hpos : 0 < W) :
    W = 1 ∨ W = Y+1 := by
  by_cases h : W < 1+Y
  · have := hw.le_of_lt_add h
    omega
  omega

theorem cubic {Y X H : ℕ} (hx : X = Y+1) (hh : 0 < H)
    (hd : Y*H+1 ∣ X^3) :
    Y*H+1 = X ∨ Y*H+1 = X^2 ∨ Y*H+1 = X^3 := by
  by_cases h1 : H = 1
  · left; rw [h1,mul_one,hx]
  have hl := odd (m:=2) hx (by omega : 1 < H) (by decide) hd
  have h2 : Y+2 ≤ H := by
    have h : (H-1)^2+2*H = H^2+1 := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
      rw [ht,Nat.succ_sub_one,Nat.succ_eq_add_one]; ring
    apply Nat.le_of_mul_le_mul_right _ hh
    nlinarith only [h,hl]
  have hX : 0 < X := by omega
  have h3 : X^2 ≤ Y*H+1 := by
    rw [hx]
    nlinarith only [Nat.mul_le_mul_left Y h2]
  obtain ⟨W,hw⟩ := hd
  have hlw : W ≤ X := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hX 2)
    rw [← pow_succ,hw]
    exact Nat.mul_le_mul_right W h3
  have hW : 0 < W := Nat.pos_of_mul_pos_left (hw ▸ pow_pos hX 3 : 0 < (Y*H+1)*W)
  have hm : W ≡ 1 [MOD Y] := by
    have hX' : X ≡ 1 [MOD Y] := by rw [hx,Nat.modulus_add_modEq_iff]
    have hU : Y*H+1 ≡ 1 [MOD Y] := Nat.ModEq.modulus_mul_add
    have he := hX'.pow 3
    rw [hw,one_pow] at he
    simpa only [one_mul] using (hU.mul_right W).symm.trans he
  rcases end_points hm (by omega) hW with h|h
  · right; right; rw [hw,h,mul_one]
  right; left
  apply Nat.eq_of_mul_eq_mul_right hX
  rw [← pow_succ,hw,h,← hx]

theorem fourth {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^4) :
    a (p^2) = (a p)^2 ∨ a (p^2) = (a p)^3 ∨ a (p^2) = (a p)^4 := by
  obtain ⟨L,r,hL,_,_,_,ha⟩ := A211384SquareInterval.decomposition hp hp3 hu
  rw [ha,show (a p)^4 = a p*(a p)^3 by ring,Nat.mul_dvd_mul_iff_left (positive _ hp.pos)] at hd
  have hx := OMA.A211384.prime_increment p hp3 hp
  rcases cubic hx (by omega : 0 < L+r) hd with h|h|h
  · left; rw [ha,h,sq]
  · right; left; rw [ha,h]; ring
  · right; right; rw [ha,h]; ring

end A211384ResidueRigid
