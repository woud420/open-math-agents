import A211384Offset19TripleShift

/-!
# The gcd of the terms at the two shifted indices
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

private theorem small_match {e g : ℕ} (hy : y=28 ∨ y=32 ∨ y=44 ∨ y=52)
    (hx : 3∣x) (hx' : x<y) (hl : y<2*x)
    (hg : 0<g) (hg' : g<y) (hgd : 12∣g)
    (hex : 4∣x → 4∣e) (h : x*g=y*e) :
    3*y=4*x ∧ 3*g=4*e ∧ x≠24 := by
  have hg₀ : g=12 ∨ g=24 ∨ g=36 ∨ g=48 := by omega
  rcases hy with rfl|rfl|rfl|rfl <;> rcases hg₀ with rfl|rfl|rfl|rfl <;> omega

private theorem small_bound {e g : ℕ} (hy : y=28 ∨ y=32 ∨ y=44 ∨ y=52)
    (hx : 3∣x) (hu : x<48) (he : 0<e) (he' : e<x) (hed : 2∣e)
    (hg : 0<g) (hg' : g<y) (hgd : 12∣g) :
    x*g≤y*e+2056 ∧ y*e≤x*g+2056 := by
  have hg₀ : g=12 ∨ g=24 ∨ g=36 ∨ g=48 := by omega
  rcases hy with rfl|rfl|rfl|rfl <;> rcases hg₀ with rfl|rfl|rfl|rfl <;> omega

theorem shift_gcd {e g A B C : ℕ} (hy : y=28 ∨ y=32 ∨ y=44 ∨ y=52)
    (hx : 3∣x) (hx' : x<y) (hl : y<2*x) (hu : x<48)
    (h₁ : B=x*A+e) (h₂ : C=y*A+g)
    (he : 0<e) (he' : e<x) (hed : 2∣e)
    (hg : 0<g) (hg' : g<y) (hgd : 12∣g)
    (hb : 4∣B) (hc : 360∣C) :
    B.gcd C≤2056 ∨ (3*C=4*B ∧ 3*y=4*x ∧ x≠24 ∧ 540∣B) := by
  have hh : x*C+y*e=y*B+x*g := by rw [h₁,h₂];ring
  have h₀ := small_bound hy hx hu he he' hed hg hg' hgd
  have h₃ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right B C) x
  have h₄ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left B C) y
  rcases lt_trichotomy (x*g) (y*e) with h|h|h
  · have := Nat.le_of_dvd (show 0<y*B-x*C by omega) (Nat.dvd_sub h₄ h₃)
    omega
  · have hd : 4∣x → 4∣e := by
      intro hd
      rwa [h₁,Nat.dvd_add_right (dvd_mul_of_dvd_left hd _)] at hb
    obtain ⟨hm,hn,ht⟩ := small_match hy hx hx' hl hg hg' hgd hd h
    have h₅ : 3*C=4*B := by rw [h₁,h₂,mul_add,mul_add,←mul_assoc,←mul_assoc,hm,hn]
    exact .inr ⟨h₅,hm,ht,by omega⟩
  have := Nat.le_of_dvd (show 0<x*C-y*B by omega) (Nat.dvd_sub h₃ h₄)
  omega

theorem balanced.shifted (hb : balanced t) (hp : t.Prime) (ht : t%32=11)
    (hl : m<t) (hu : 3*t<4*m)
    (h₂ : a (2*m)=28*a m) (h₃ : a (3*m)≤48*a m) (h₄ : a (4*m)≤56*a m) :
    (a (2*t-1)).gcd (a (3*t-1))≤2056 ∨
      (3*a (3*t-1)=4*a (2*t-1) ∧ 3*mult 3 t=4*mult 2 t ∧ mult 2 t≠24 ∧
       540∣a (2*t-1)) := by
  have ha := increasing hl
  have hs := increasing (show 2*m<2*t by omega)
  have hv := increasing (show 2*t<3*m by omega)
  have hw := increasing hu
  have hy : mult 3 t<56 := Nat.lt_of_mul_lt_mul_right
    (show mult 3 t*a t<56*a t by rw [←mult_eq];omega)
  obtain ⟨hr,hy',_⟩ := (allowed (by omega) hp hy hb.2.1).2 ht
  have hx := scale_constant_dvd (by omega) hp hb.1
  rw [show a 2=3 by decide] at hx
  have hx' : mult 2 t< mult 3 t := Nat.lt_of_mul_lt_mul_right (a:=a t) (by
    rw [←mult_eq,←mult_eq];exact increasing (by omega))
  have hl' : mult 3 t<2*mult 2 t := Nat.lt_of_mul_lt_mul_right (a:=a t) (by
    rw [mul_assoc,←mult_eq,←mult_eq];omega)
  have hu' : mult 2 t<48 := Nat.lt_of_mul_lt_mul_right
    (show mult 2 t*a t<48*a t by rw [←mult_eq];omega)
  have h₅ := increasing (show 2*(t-1)<2*t-1 by omega)
  have h₆ := increasing (show 2*t-1<2*t by omega)
  have h₇ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₈ := increasing (show 3*t-1<3*t by omega)
  have h₉ := mult_eq 2 (t-1)
  have h₁₀ := mult_eq 3 (t-1)
  rw [hb.1] at h₉
  rw [hb.2.1] at h₁₀
  have hf := OMA.A211384.prime_increment t (by omega) hp
  rw [mult_eq 2 t,hf,mul_add,mul_one] at h₆
  rw [mult_eq 3 t,hf,mul_add,mul_one] at h₈
  have hd := (by decide : 4∣a 3).trans (term_dvd (show 3∣2*t-1 by omega))
  have hd' := (by decide +kernel : 360∣a 32).trans (term_dvd (show 32∣3*t-1 by omega))
  have he := (by decide : 6∣a 4).trans (term_dvd (show 4∣2*(t-1) by omega))
  have he' := (by decide : 12∣a 6).trans (term_dvd (show 6∣3*(t-1) by omega))
  exact shift_gcd (A:=a (t-1)) (e:=a (2*t-1)-a (2*(t-1))) (g:=a (3*t-1)-a (3*(t-1)))
    hy' hx hx' hl' hu' (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hd hd'

end A211384Offset19
#print axioms A211384Offset19.balanced.shifted
