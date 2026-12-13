import A211384ABCSequence

/-!
# Two prime divisors on opposite sides of a unit step

At n and n−1 divide by the terms at odd prime factors p and q.
The difference of the quotients is 1 modulo the gcd of the two
predecessor terms. Equality forces those terms to be consecutive
multiples of their gcd.
-/

namespace A211384Bridge.TwoPrimes
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC
set_option maxHeartbeats 1200000

theorem adjacent {Y R U V : ℕ} (hV : 0<V)
    (h : (Y+1)*U=(R+1)*V+1) (he : U=V+1) :
    Y=Y.gcd R*V ∧ R=Y.gcd R*U := by
  have h' : Y*U=R*V := by rw [add_mul,one_mul,add_mul,one_mul] at h; omega
  have hc : Nat.Coprime V U := by rw [he]; simp
  have hv : V ∣ Y := hc.dvd_of_dvd_mul_right (h' ▸ dvd_mul_left ..)
  obtain ⟨D,hD⟩ := hv
  rw [mul_comm] at hD
  have hR : R=D*U := by
    apply Nat.eq_of_mul_eq_mul_right hV
    rw [←h',hD]
    ring
  rw [hD,hR,Nat.gcd_mul_left,show V.gcd U=1 from hc,mul_one]
  exact ⟨rfl,rfl⟩

theorem split {Y R U V : ℕ} (hy : 0<Y) (hV : 0<V)
    (h : (Y+1)*U=(R+1)*V+1) :
    (Y<R ∧ ((U=V+1 ∧ Y=Y.gcd R*V ∧ R=Y.gcd R*U) ∨
      (V+1+Y.gcd R ≤ U ∧ Y.gcd R*(Y+1)+Y ≤ (R-Y)*V))) ∨
    (R<Y ∧ U+Y.gcd R ≤ V+1 ∧ (Y+1)*Y.gcd R ≤ (Y-R)*V+Y) := by
  have hu : 0<U := Nat.pos_of_mul_pos_left (show 0<(Y+1)*U by omega)
  have h₀ := h
  rw [add_mul,one_mul,add_mul,one_mul] at h₀
  have ht : U ≡ V+1 [MOD Y.gcd R] := by
    have hy₀ := (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left Y R)).mul_right U
    have hr₀ := (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right Y R)).mul_right V
    rw [zero_mul] at hy₀ hr₀
    have hs := (hy₀.add_right U).symm
    rw [zero_add,show Y*U+U=R*V+(V+1) by omega] at hs
    exact hs.trans (by simpa only [zero_add] using hr₀.add_right (V+1))
  rcases lt_trichotomy U (V+1) with hlt|he|hgt
  · have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) ((Nat.modEq_iff_dvd' hlt.le).mp ht)
    have hs : U+Y.gcd R≤V+1 := by omega
    have hr : R<Y := by
      by_contra! hh
      have := Nat.mul_le_mul (Nat.add_le_add_right hh 1) (show U≤V by omega)
      omega
    refine .inr ⟨hr,hs,?_⟩
    have hm := Nat.mul_le_mul_left (Y+1) hs
    rw [mul_add,mul_add,mul_one,h] at hm
    rw [Nat.sub_mul]
    simp only [add_mul,one_mul] at hm
    rw [add_mul,one_mul]
    omega
  · obtain ⟨hY,hR⟩ := adjacent hV h he
    have hg := Nat.gcd_pos_of_pos_left R hy
    have hh : R=Y+Y.gcd R := by calc
      _ = Y.gcd R*(V+1) := by rw [←he,←hR]
      _ = _ := by rw [mul_add,mul_one,←hY]
    exact .inl ⟨by omega,.inl ⟨he,hY,hR⟩⟩
  · have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) ((Nat.modEq_iff_dvd' hgt.le).mp ht.symm)
    have hs : V+1+Y.gcd R≤U := by omega
    have hm := Nat.mul_le_mul_left (Y+1) hs
    rw [mul_add,mul_add,mul_one,h] at hm
    have hr : Y<R := by
      by_contra! hh
      have := Nat.mul_le_mul_right V (Nat.add_le_add_right hh 1)
      omega
    refine .inl ⟨hr,.inr ⟨hs,?_⟩⟩
    rw [Nat.sub_mul]
    rw [mul_comm (Y.gcd R)]
    simp only [add_mul,one_mul] at hm
    rw [add_mul,one_mul]
    omega

#print axioms split
end A211384Bridge.TwoPrimes
