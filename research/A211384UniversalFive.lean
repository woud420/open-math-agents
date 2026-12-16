import A211384TriFiveGrid
import A211384ShortSample

/-!
# Two short prime intervals exclude a predecessor of the form 25q

Write 4m−1=5s with s=5q and S=a(s). First choose a steady prime t
in (559s/500,m). The third and fourth multipliers there must be
16 and 18. In particular 4a(4t)<81S. A second steady prime u
satisfying 4s<3u<4t and 2m<2u<3s must have multipliers W,V
at 2 and 3 with 3|W, 4|V, W<16 and 9/8<V/W<4/3. This is impossible.
-/

namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GreedyTable.Fifth
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000

variable {m s q t u : ℕ}

theorem five_first_window (hs : 3≤ s)
    (h₂ : a (3*s)=16*a s) (h₃ : a (4*s)=18*a s)
    (h₅ : 4*a (4*t)<93*a s)
    (hp : t.Prime) (ht : s<t) (ht' : 3*t<4*s)
    (hQ : ∀ k, 1≤k → k≤4 → mult k (t-1)=mult k t) :
    mult 3 t=16 ∧ mult 4 t=18 ∧ 4*a (4*t) < 81*a s := by
  have ha := increasing ht
  have hb := increasing ht'
  have hc := increasing (show 3*s<3*t by omega)
  have hd := increasing (show 3*t<4*t by omega)
  have h₆ := scale_constant_dvd (by omega) hp (hQ 3 (by decide) (by decide))
  have h₇ := scale_constant_dvd (by omega) hp (hQ 4 (by decide) le_rfl)
  rw [show a 3=4 by decide] at h₆
  rw [show a 4=6 by decide] at h₇
  have h8 := Nat.lt_of_mul_lt_mul_right (show 2*mult 4 t*a t<3*mult 3 t*a t by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  have h9 := Nat.lt_of_mul_lt_mul_right (show mult 4 t*a t<24*a t by
    rw [←mult_eq];omega)
  rw [mult_eq 3 t,mult_eq 4 t] at hd
  have h10 := Nat.lt_of_mul_lt_mul_right hd
  have he : mult 3 t=16 ∧ mult 4 t=18 := by omega
  have h11 : a (4*t)=18*a t := by rw [mult_eq 4 t,he.2]
  have h12 : a (3*t)=16*a t := by rw [mult_eq 3 t,he.1]
  exact ⟨he.1,he.2,by omega⟩

theorem five_second_window
    (h₁ : 31*a s < 2*a (2*m)) (h₂ : a (3*s)=16*a s) (h₃ : a (4*s)=18*a s)
    (h₄ : 4*a (4*t)<81*a s)
    (hp : u.Prime) (hu : 4*s<3*u) (hu' : 3*u<4*t)
    (hu₂ : m<u) (hu₃ : 2*u<3*s)
    (hQ : ∀ k, 1≤k → k≤3 → mult k (u-1)=mult k u) :
    False := by
  have ha := increasing (show s<u by omega)
  have hb := increasing (show 2*m<2*u by omega)
  have hc := increasing hu₃
  have hd := increasing hu
  have he := increasing hu'
  have h₅ := scale_constant_dvd (by omega) hp (hQ 2 (by decide) (by decide))
  have h₆ := scale_constant_dvd (by omega) hp (hQ 3 (by decide) le_rfl)
  rw [show a 2=3 by decide] at h₅
  rw [show a 3=4 by decide] at h₆
  have h7 := Nat.lt_of_mul_lt_mul_right (show mult 2 u*a u < 16*a u by
    rw [←mult_eq];omega)
  have h8 := Nat.lt_of_mul_lt_mul_right (show 9*mult 2 u*a u < 8*mult 3 u*a u by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  have h9 := Nat.lt_of_mul_lt_mul_right (show 3*mult 3 u*a u < 4*mult 2 u*a u by
    rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
  clear * - h₅ h₆ h7 h8 h9
  omega

theorem five_windows (hs : 2^128 < s) (h : 4*m-1=5*s)
    (h₂ : a (3*s)=16*a s) (h₃ : a (4*s)=18*a s)
    (h₅ : 4*a (4*m-2)<93*a s) (h₆ : a (4*m)=31*a s+1)
    (h₇ : 31*a s<2*a (2*m)) :
    False := by
  norm_num at hs
  have hs' := increasing.id_le s
  have h₈ := increasing.monotone (show s ≤ 559*s/500 by omega)
  obtain ⟨t,hp,ht,ht',htQ⟩ := A211384Short.sample (m:=559*s/500) (n:=4*m) (d:=4) (H:=32)
    (by decide) (by decide) (by norm_num;omega) (by omega) (by omega)
  have h₉ := increasing (show 4*t<4*m-2 by omega)
  have h₁₀ := (five_first_window (by omega) h₂ h₃ (by omega) hp
    (by omega) (by omega) htQ).2.2
  let n := min (4*t) (9*s/2)
  have h₁₁ : 19*3*(4*s/3) ≤ 17*n := by unfold n;omega
  have h₁₂ := increasing (show n<4*m by unfold n;omega)
  have h₁₃ := increasing.monotone (show s ≤ 4*s/3 by omega)
  obtain ⟨u,hu,hl,hl',huQ⟩ := A211384Short.sample (m:=4*s/3) (n:=n) (d:=3) (H:=32)
    (by decide) (by decide) (by norm_num;omega) h₁₁ (by omega)
  unfold n at hl'
  exact five_second_window h₇ h₂ h₃ h₁₀ hu (by omega) (by omega) (by omega) (by omega) huQ

theorem no_twenty_five_exact (hu : Bad (2*(2*m)))
    (hv : mult 2 (2*m)=2) (he : a (2*m)=2*a (2*m-1)+1)
    (hq : q.Prime) (hs : s=5*q) (h : 2*(2*m)-1=5*s) : False := by
  have h₀ : 5000000 < 2*(2*m) := lt_of_not_ge fun hh => bounded _ hh hu
  have hm : 13≤ m := by omega
  obtain ⟨_,hb,_,_,hc,hd⟩ := five_grid hm hu hv he hq hs h
  have hw := (exact_before (by omega) hu hv he).2.2.1
  have h₃ : a (3*s)=16*a s := by rw [mult_eq 3 s,hc]
  have h₄ : a (4*s)=18*a s := by rw [mult_eq 4 s,hd]
  have hl : 2^128 < s := by
    by_contra! hl
    have := forty_three (by omega : 200 ≤ s) hl
    have := increasing.id_le s
    omega
  have h₅ : a (4*m)=2*a (2*m) := by rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv]
  have h₆ : a (4*m-2)=3*a (2*m-1) := by rw [show 4*m-2=2*(2*m-1) by omega,mult_eq,hw]
  exact five_windows hl (by omega : 4*m-1=5*s) h₃ h₄ (by omega)
    (by omega) (by omega)

theorem twenty_five_descent {d : ℕ} (hu : Bad (2*d)) (hv : mult 2 d=2)
    (hq : q.Prime) (h : 2*d-1=25*q) :
    a d≠2*a (d-1)+1 := by
  intro he
  have h₀ : 5000000 < 2*d := lt_of_not_ge fun hh => bounded _ hh hu
  obtain ⟨⟨m,hm⟩,_⟩ := exact_before (by omega) hu hv he
  subst d
  exact no_twenty_five_exact hu hv he hq (rfl : 5*q=5*q) (by omega)

end A211384Edge
#print axioms A211384Edge.five_first_window
#print axioms A211384Edge.five_second_window
#print axioms A211384Edge.five_windows
#print axioms A211384Edge.no_twenty_five_exact
#print axioms A211384Edge.twenty_five_descent
