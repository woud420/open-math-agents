import A211384Direct25Twin

/-!
# A prime-power total rise at a prime square predecessor
-/
namespace A211384Direct25
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC
open A211384Greedy hiding rise
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23 A211384Direct24
variable {r e j : ℕ}

theorem square (hd : 26≤d) (hu : Bad (2*d))
    (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (ht : rise d=3^e) :
    r=2 ∧ (rise d=3 ∨ rise d=9) ∧ ¬3∣d := by
  rw [hi] at hs
  have hp₀ : 3≤p := by by_contra! h;interval_cases p <;> norm_num at hi <;> omega
  obtain ⟨_,_,f,j,_,_,_,_,_,hj,_,h₁⟩ := A211384Track20.before_square hp hp₀ hi hr hs hu.2.2.2.2
  have h₂ : rise d=r^j+1 := by unfold rise;rw [←hu.2.2.2.2,h₁];omega
  have h₅ : r=2 := by
    by_contra! h
    have h₆ := hr.eq_two_or_odd.resolve_left h
    have h₇ : Odd (r^j) := (Nat.odd_iff.mpr h₆).pow
    have h₈ : Odd (3^e) := (show Odd 3 by decide).pow
    rw [ht] at h₂
    obtain ⟨b,hb⟩ := h₇
    obtain ⟨c,hc⟩ := h₈
    omega
  rw [h₅] at h₂
  refine ⟨h₅,?_,?_⟩
  · rcases two_three hj (h₂.symm.trans ht) with h|h <;> rw [h] at h₂ <;> omega
  intro hh
  have h₆ : (p^2)%3=2 := by omega
  rw [Nat.pow_mod] at h₆
  have := Nat.mod_lt p (show 0<3 by decide)
  interval_cases p%3 <;> norm_num at h₆

end A211384Direct25
#print axioms A211384Direct25.square
