import A211384Track20BlockStrict

/-!
# The exact gcd of an odd power plus one and a whole number of geometric periods
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {R J E : ℕ}

theorem repeat_gcd (hR : 1<R) (hJ : J%2=1) (hE : 0<E) (hc : J.Coprime E) :
    (R+1)*((R^J+1).gcd (series ((R^2)^E) (J*t))) =
      (R^J+1)*((R+1).gcd t) := by
  have h₁ : (R^2)^J ≡ 1 [MOD R^J+1] := by
    rw [←pow_mul,mul_comm,pow_mul]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.pow_pos (Nat.pow_pos (show 0<R by omega)))).mpr
    rw [show (R^J)^2-1=(R^J+1)*(R^J-1) by simpa using Nat.pow_two_sub_pow_two (R^J) 1]
    exact dvd_mul_right ..
  have hu := one_lt_pow₀ (one_lt_pow₀ hR (by decide : (2:ℕ)≠0)) hE.ne'
  have h₂ := series_repeat (t:=t) (show 0<J by omega) hc h₁ hu
  have h₃ := (series_odd (R:=R) hJ).mul_right t
  rw [one_mul] at h₃
  rw [Nat.gcd_comm (R^J+1),h₂.gcd_eq,←Nat.gcd_mul_left,←mul_assoc,
    square_series hR,mul_assoc,mul_comm (R+1) (R^J+1),Nat.gcd_mul_left,
    h₃.gcd_eq,Nat.gcd_comm t]

theorem scaled_gcd (hr : 1<r) (hu : u%2=1) (he : 0<x) (ho : 2∣x) (hd : u∣x*t) :
    let g := u.gcd x
    (r^g+1)*((r^u+1).gcd (series (r^x) t)) =
      (r^u+1)*((r^g+1).gcd (t/(u/g))) := by
  intro g
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ he
  have hg₁ : g*(u/g)=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hg₂ : g*(x/g)=x := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have h₀ : u/g∣t := hc.dvd_of_dvd_mul_left (by
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rw [←mul_assoc,hg₁,hg₂];exact hd)
  have hn : ¬2∣g := fun h => by have := h.trans (Nat.gcd_dvd_left u x);omega
  have h₂ : 2∣x/g := (Nat.prime_two.dvd_mul.mp (by rwa [hg₂] : 2∣g*(x/g))).resolve_left hn
  obtain ⟨E,hE⟩ := h₂
  have h₁ : 0<E := by by_contra! h;rw [hE,show E=0 by omega,mul_zero,mul_zero] at hg₂;omega
  have hu₁ : (u/g)%2=1 := by
    by_contra! hh
    have := Nat.mul_dvd_mul_left g (by omega : 2∣u/g)
    rw [hg₁] at this
    have := (dvd_mul_left 2 g).trans this
    omega
  have he₁ : (u/g).Coprime E := hc.of_dvd_right (by rw [hE];exact dvd_mul_left ..)
  have h := repeat_gcd (t:=t/(u/g)) (one_lt_pow₀ hr hg.ne') hu₁ h₁ he₁
  rw [←pow_mul,hg₁,←pow_mul _ 2 E,←hE,←pow_mul,hg₂,Nat.mul_div_cancel' h₀] at h
  exact h

end A211384Track20
#print axioms A211384Track20.repeat_gcd
#print axioms A211384Track20.scaled_gcd
