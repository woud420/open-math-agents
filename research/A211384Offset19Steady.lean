import A211384Offset19Det

/-!
# Rigidity of an aligned comparison

When d−1=lx, set i=kx. Balance forces each final quotient to
divide the corresponding quotient at x. The common multiple
at k(d−1) is exact unless both lower intervals more than double.
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000
variable {d n k l m x y u v i j b c g h w r s T : ℕ}

theorem Balanced.reduced (hb : Balanced k d l m (k*x)) (hx : 0<x)
    (he : d-1=l*x) (hc : (mult k d).Coprime (mult l m)) :
    mult k d ∣ mult k x ∧ mult l m ∣ mult l x := by
  unfold Balanced at hb
  rw [he,mult_eq l x,mult_eq k x,←mul_assoc,←mul_assoc] at hb
  have h := Nat.eq_of_mul_eq_mul_right (pos _ hx) hb
  constructor
  · apply hc.dvd_of_dvd_mul_left
    rw [←h]
    exact dvd_mul_right ..
  apply hc.symm.dvd_of_dvd_mul_left
  rw [h]
  exact dvd_mul_right ..

private theorem lcm_identity (hh : u*x=w*y) (hc : u.Coprime w) (hx : 0<x) :
    x.lcm y = u*x := by
  have hw : w∣x := hc.symm.dvd_of_dvd_mul_left (by rw [hh];exact dvd_mul_right ..)
  apply Nat.lcm_eq_iff.mpr
  refine ⟨dvd_mul_left ..,by rw [hh];exact dvd_mul_left ..,?_⟩
  rintro z ⟨v,rfl⟩ ⟨r,hr⟩
  have hv : w*v=u*r := by
    apply Nat.eq_of_mul_eq_mul_right hx
    calc
      _ = w*(x*v) := by ring
      _ = w*y*r := by rw [hr,mul_assoc]
      _ = _ := by rw [←hh];ring
  obtain ⟨b,hb⟩ := hc.dvd_of_dvd_mul_left (show u∣w*v by rw [hv];exact dvd_mul_right ..)
  exact ⟨b, by rw [hb];ring⟩

theorem steady (h : Bad n) (hn : n=k*d) (hm : n-1=l*m)
    (hk : 2≤k) (hd : 2≤d) (he : d-1=l*x) (hi : k*x≤m)
    (hb : Balanced k d l m (k*x))
    (hs : a d≤2*a (d-1) ∨ a m≤2*a (k*x)) :
    a (n-k)=(a (d-1)).lcm (a (k*x)) ∧
    mult k (d-1)=mult k d ∧ mult l (k*x)=mult l m := by
  have hc := (determinant h hn hm hi).2
  have h₀ : n-k=k*(d-1) := by rw [hn,Nat.mul_sub,mul_one]
  have h₁ : n-k=l*(k*x) := by rw [h₀,he,mul_left_comm]
  have hl := lcm_identity hb hc (pos _ (by omega))
  have h₂ : 0<n-k := by rw [h₀];exact Nat.mul_pos (by omega) (by omega)
  have h₃ : a (n-k)=mult k d*a (d-1) := by
    refine Nat.eq_of_dvd_of_lt_two_mul (pos _ h₂).ne' ?_ ?_
    · rw [←hl]
      exact Nat.lcm_dvd (term_dvd (by rw [h₀];exact dvd_mul_left ..))
        (term_dvd (by rw [h₁];exact dvd_mul_left ..))
    rcases hs with hs|hs
    · apply (increasing (show n-k<n by omega)).trans_le
      rw [hn,mult_eq,mul_left_comm]
      exact Nat.mul_le_mul_left _ hs
    apply (increasing (show n-k<n-1 by omega)).trans_le
    rw [hm,mult_eq,show mult k d*a (d-1)=mult l m*a (k*x) from hb,mul_left_comm]
    exact Nat.mul_le_mul_left _ hs
  refine ⟨h₃.trans hl.symm,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<d-1))
    rw [←mult_eq,←h₀,h₃]
  apply Nat.eq_of_mul_eq_mul_right (pos _ (show 0<k*x by
    exact Nat.pos_of_mul_pos_left (by rw [←h₁];exact h₂ : 0<l*(k*x))))
  rw [←mult_eq,←h₁,h₃]
  exact hb

theorem forced_defect (h : Bad n) (hn : n=k*d) (hm : n-1=l*m)
    (hx : 0<x) (he : d-1=l*x) (hi : k*x≤m)
    (hh : ¬mult k d ∣ mult k x ∨ ¬mult l m ∣ mult l x) :
    let G := a d-a (d-1)
    let H := a m-a (k*x)
    let T := (a (d-1)).gcd (a (k*x))
    mult k d*G+T≤mult l m*H+1 ∨ mult l m*H+1+T≤mult k d*G := by
  intro G H T
  by_contra! h₀
  have hb := (balance h hn hm hi ⟨h₀.2,h₀.1⟩).1
  obtain ⟨hk,hl⟩ := hb.reduced hx he (determinant h hn hm hi).2
  exact hh.elim (· hk) (· hl)

end A211384Offset19
#print axioms A211384Offset19.Balanced.reduced
#print axioms A211384Offset19.steady
#print axioms A211384Offset19.forced_defect
