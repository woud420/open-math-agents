import A211384IntervalCosts

/-!
# The exact progression of multipliers at a square

If S divides the predecessor term B at a unit step, let U be S with
its common factor with Y = a(p−1) removed. Then B/Y is divisible
by U and congruent to 1 modulo X = a(p). Its possible values form
a progression of step XU starting at U times the inverse of U modulo X.
The same rule applies to common factors of both endpoints in the last
interval and then gives a progression for the interval width.
-/

namespace A211384Progression
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1000000

def first (X U : ℕ) : ℕ := U * ((U : ZMod X)⁻¹).val

def remove (S Y : ℕ) : ℕ := S / S.gcd Y

private theorem cancel {S Y T : ℕ} (hy : 0 < Y) (hd : S ∣ Y*T) :
    remove S Y ∣ T := by
  have hg := Nat.gcd_pos_of_pos_right S hy
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact hd

theorem progression {X U V : ℕ} (hx : 1 < X) (hd : U ∣ V) (hv : V ≡ 1 [MOD X]) :
    U.Coprime X ∧ U ≤ first X U ∧ ∃ k : ℕ, V = first X U+U*X*k := by
  obtain ⟨w,rfl⟩ := hd
  have hc := Nat.coprime_of_mul_modEq_one w hv
  have hh : (U : ZMod X)*(w : ZMod X)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr hv
  have hi := ZMod.coe_mul_inv_eq_one U hc
  have hw : (U : ZMod X)⁻¹ = (w : ZMod X) := calc
    _ = (U : ZMod X)⁻¹*((U : ZMod X)*(w : ZMod X)) := by rw [hh,mul_one]
    _ = (w : ZMod X) := by rw [← mul_assoc,mul_comm _ (U:ZMod X),hi,one_mul]
  have hw' : 0 < w%X := by
    by_contra! h
    have h₀ : X ∣ w := Nat.dvd_of_mod_eq_zero (by omega)
    have h₁ : X ∣ U*w := dvd_mul_of_dvd_right h₀ _
    have h₂ := (Nat.modEq_zero_iff_dvd).mp (hv.symm.trans (Nat.modEq_zero_iff_dvd.mpr h₁))
    have := Nat.le_of_dvd (by decide : 0 < 1) h₂
    omega
  unfold first
  rw [hw,ZMod.val_natCast]
  refine ⟨hc,Nat.le_mul_of_pos_right _ hw',w/X,?_⟩
  rw [mul_assoc,← mul_add,Nat.mod_add_div]

theorem normalized {X Y T S : ℕ} (hx : 1 < X) (hy : 0 < Y)
    (hd : S ∣ Y*(X*T+1)) :
    let U := remove S Y
    U.Coprime X ∧ U ≤ first X U ∧
      ∃ k : ℕ, X*T+1 = first X U+U*X*k := by
  apply progression hx (cancel hy hd)
  rw [mul_comm]
  apply Nat.ModEq.symm
  exact (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [Nat.add_sub_cancel]; exact dvd_mul_left ..)

theorem predecessor {p S : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : S ∣ a (p^2-1)) :
    let U := remove S (a (p-1))
    U.Coprime (a p) ∧ U ≤ first (a p) U ∧
      ∃ k : ℕ, a (p^2) = a (p-1)*(first (a p) U+U*a p*k)+1 := by
  obtain ⟨L,r,_,_,hb,_,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  rw [hb] at hd
  obtain ⟨hc,hl,k,hk⟩ := normalized (hp.one_lt.trans_le (increasing.id_le p))
    (positive _ (by omega : 0 < p-1)) hd
  exact ⟨hc,hl,k,by rw [hu,hb,hk]⟩

theorem width {p S : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1)
    (hd : S ∣ a (p^2-1)) (hc : S ∣ a (p*(p-1))) :
    let U := remove S (a (p-1))
    ∃ k : ℕ, a (p^2) = a (p*(p-1)) + a (p-1)*(first (a p) U+U*a p*k)+1 := by
  obtain ⟨L,r,_,hc',hb,_,_⟩ := A211384SquareInterval.decomposition hp hp3 hu
  have hw : a (p^2-1) = a (p*(p-1)) + a (p-1)*(a p*r+1) := by
    rw [hb,hc']
    ring
  rw [hw,Nat.dvd_add_right hc] at hd
  obtain ⟨_,_,k,hk⟩ := normalized (hp.one_lt.trans_le (increasing.id_le p))
    (positive _ (by omega : 0 < p-1)) hd
  exact ⟨k,by rw [hu,hw,hk]⟩

theorem obstruction {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (s : Finset ℕ)
    (hs : A211384IntervalCosts.Valid p 1 s) :
    let U := remove (s.lcm a) (a (p-1))
    a (p-1)*first (a p) U < a (p^2) := by
  obtain ⟨_,_,k,hk⟩ := predecessor hp hp3 hu (A211384IntervalCosts.valid_dvd hs)
  rw [hk,mul_add]
  omega

end A211384Progression
