import A211384Direct25Square

/-!
# Only nine remains at a least bad double after a prime square
-/
namespace A211384Direct25
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC
open A211384Greedy hiding rise
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Direct22 A211384Direct23 A211384Direct24
variable {r e j : ℕ}

theorem nine (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d))
    (he : ¬Earlier (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (ht : rise d=mult 2 (d-1)) (hl : mult 2 (d-1)=q^e) (hq : q.Prime) :
    r=2 ∧ q=3 ∧ mult 2 (d-1)=9 ∧ rise d=9 ∧
      2≤ mult 2 d ∧ mult 2 d<9 ∧ 3∣a d ∧ ¬3∣d ∧ 2^k%27=8 := by
  obtain ⟨hq',hx,_⟩ := power hd hn hu he ht hq hl
  rw [hq'] at hl
  obtain ⟨hr',h₀,h₁⟩ := square hd hu hp hi hr hs (ht.trans hl)
  have h₂ : rise d=9 := by
    apply h₀.resolve_left
    intro h
    have h₃ : (mult 2 (d-1)).Prime := by rw [←ht,h];decide
    exact h₁ (prime_case hd hn hu he ht h₃).2.2.2.2.1
  obtain ⟨s,_,_,_⟩ := positive hd hn hu he (by omega)
  refine ⟨hr',hq',by omega,h₂,mult_lower (by omega) _,by omega,hx,h₁,?_⟩
  have h₃ := (data (by omega) hu).1
  rw [prior_eq hu,←mult_eq,hu.2.2.2.2,hs,hr',h₂,mult_eq 2 (d-1),←ht,h₂] at h₃
  have h₄ : 2∣d-1 := by
    have h₅ : p%2=1 := by
      rcases hp.eq_two_or_odd with h|h
      · rw [h] at hi;omega
      exact h
    have h₆ : p^2%4=1 := by
      rw [Nat.pow_mod]
      have := Nat.mod_lt p (show 0<4 by decide)
      have h₇ : p%4=1 ∨ p%4=3 := by omega
      rcases h₇ with h|h <;> rw [h]
    omega
  have := (show 3∣a 2 by decide).trans (term_dvd h₄)
  omega

end A211384Direct25
#print axioms A211384Direct25.nine
