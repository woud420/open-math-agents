import A211384Offset19Descent

/-!
# Divisors of the displacement from a rational target

Write U=a(n)/a(u), V=a(n)/a(v) for any two deletions. A factor
B of U/gcd(U,V) divides a(v). A factor C of a(n−1) is coprime
to both B and V at a unit step. Thus B and C can be used together
to test a proposed numerator for a scaled jump at v.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}


variable {p q t B C : ℕ}

def part (p u q v : ℕ) := mult p u / (mult p u).gcd (mult q v)

theorem part_dvd (hp : n=p*u) (hq : n=q*v) (hn : 0<n) :
    part p u q v ∣ a v := by
  have h₀ : mult p u*a u=a n := by rw [←mult_eq,←hp]
  have h₁ : mult q v*a v=a n := by rw [←mult_eq,←hq]
  have ht : 0<mult p u := Nat.pos_of_mul_pos_right (by rw [h₀];exact pos _ hn)
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.cancel_left_div_gcd ht
  rw [mul_zero,h₁,←h₀]
  exact (dvd_mul_right ..).modEq_zero_nat

private theorem product {x y : ℕ} (hc : B.Coprime C)
    (hb : x ≡ y [MOD B]) (ht : x ≡ y [MOD C]) :
    x ≡ y [MOD B*C] := by
  rcases le_total x y with h|h
  · exact (Nat.modEq_iff_dvd' h).mpr (hc.mul_dvd_of_dvd_of_dvd
      ((Nat.modEq_iff_dvd' h).mp hb) ((Nat.modEq_iff_dvd' h).mp ht))
  exact ((Nat.modEq_iff_dvd' h).mpr (hc.mul_dvd_of_dvd_of_dvd
    ((Nat.modEq_iff_dvd' h).mp hb.symm) ((Nat.modEq_iff_dvd' h).mp ht.symm))).symm

theorem displacement (h : Bad n) (hp : n=p*u) (hq : n=q*v)
    (hb : B∣part p u q v) (hc : C∣a (n-1))
    (hu : B∣w*a (v-1)+t)
    (hv : mult q v*(w*a (v-1)+t) ≡ w [MOD C]) :
    w*jump v ≡ t [MOD B*C] := by
  have hd := hb.trans (part_dvd hp hq (show 0<n by have := h.1;omega))
  have he : mult q v*a v=a n := by rw [←mult_eq,←hq]
  have h₀ : (a n).Coprime C :=
    (show (a n).Coprime (a (n-1)) by rw [h.2.2.2.2];simp).of_dvd_right hc
  have h₁ : B.Coprime C :=
    h₀.of_dvd_left (by rw [←he];exact dvd_mul_of_dvd_right hd _)
  have h₂ : C.Coprime (mult q v) :=
    (h₀.of_dvd_left (by rw [←he];exact dvd_mul_right ..)).symm
  apply Nat.ModEq.add_left_cancel' (w*a (v-1))
  rw [←mul_add,jump,Nat.add_sub_of_le (increasing.monotone (show v-1≤v by omega))]
  apply product h₁ ((dvd_mul_of_dvd_right hd w).modEq_zero_nat.trans hu.modEq_zero_nat.symm)
  apply Nat.ModEq.cancel_left_of_coprime h₂.gcd_eq_one
  rw [mul_left_comm,he,h.2.2.2.2]
  apply Nat.ModEq.trans _ hv.symm
  simpa using (hc.modEq_zero_nat.add_right 1).mul_left w

theorem crt_descent (h : Bad n) (hp : n=p*u) (hq : n=q*v)
    (hb : B∣part p u q v) (hc : C∣a (n-1))
    (hu : B∣w*a (v-1)+t) (hv : mult q v*(w*a (v-1)+t) ≡ w [MOD C])
    (ht : 26≤v) (hv' : v<n) (hcomp : ¬v.Prime)
    (hs : t<2*w) (hm : w*M v<t+B*C) : Bad v ∧ Earlier n := by
  have h₁ := Nat.mul_le_mul_left w (show jump v≤M v from greedy _ (by omega))
  have h₂ := displacement h hp hq hb hc hu hv
  have h₃ := increasing (show v-1<v by omega)
  have h₄ : jump v<2 := by
    by_contra! he
    have hl := Nat.mul_le_mul_left w he
    rw [mul_comm _ 2] at hl
    have hp' := hs.trans_le hl
    have hd := (Nat.modEq_iff_dvd' hp'.le).mp h₂.symm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp') hd
    omega
  unfold jump at h₄
  have hh : Bad v := ⟨by omega,hcomp,by omega,by omega,by omega⟩
  exact ⟨hh,v,hv',hh⟩

theorem unit_descent (h : Bad n) (hp : n=p*u) (hq : n=q*v)
    (ht : 26≤v) (hv' : v<n) (hcomp : ¬v.Prime)
    (hw : w∣a (n-1))
    (hm : M v≤(part p u q v).gcd (a (v-1)+1) *
      w.gcd (mult q v*(a (v-1)+1)-1)) : Bad v ∧ Earlier n := by
  let C := w.gcd (mult q v*(a (v-1)+1)-1)
  have he : 0<mult q v := Nat.pos_of_mul_pos_right
    (show 0<mult q v*a v by rw [←mult_eq,←hq];exact pos _ (by omega))
  have hc : C∣a (n-1) := (Nat.gcd_dvd_left ..).trans hw
  have hc' : mult q v*(a (v-1)+1) ≡ 1 [MOD C] := by
    exact ((Nat.modEq_iff_dvd' (show 1≤mult q v*(a (v-1)+1) from
      Nat.mul_pos he (by omega))).mpr (Nat.gcd_dvd_right ..)).symm
  refine crt_descent (w:=1) (t:=1) h hp hq (Nat.gcd_dvd_left _ (a (v-1)+1)) hc ?_ ?_
    ht hv' hcomp (by decide) ?_
  · rw [one_mul]
    exact Nat.gcd_dvd_right ..
  · rw [one_mul]
    exact hc'
  rw [one_mul]
  unfold C
  omega

end A211384Offset19
#print axioms A211384Offset19.part_dvd
#print axioms A211384Offset19.displacement
#print axioms A211384Offset19.crt_descent
#print axioms A211384Offset19.unit_descent
