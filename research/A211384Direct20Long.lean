import A211384Direct20Block

/-!
# Lower bounds on intervals of five, seven, and eleven steps

The five-step and eleven-step estimates allow either parity at both
ends. The seven-step estimate only needs the final index composite.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384Adjacent

theorem composite_increment (hm : ¬Earlier n) (hi : 26≤ i) (hl : i<n) (hc : ¬i.Prime) :
    a (i-1)+2≤a i := by
  have h := increasing (show i-1< i by omega)
  by_contra! he
  exact hm ⟨i,hl,by omega,hc,by omega,by omega,by omega⟩

theorem three_steps (hm : ¬Earlier n) (hi : 26≤ i) (hl : i+3<n)
    (hc : ¬(i+3).Prime) : a i+5≤a (i+3) := by
  rcases (show 2∣ i ∨ 2∣ i+1 by omega) with h|h
  · have h₀ := (pair hm hi (by omega) h).1
    have h₁ := composite_increment hm (by omega) hl hc
    rw [show i+3-1=i+2 by omega] at h₁
    omega
  have h₀ := even_jump hm (by omega) (by omega) h
  have h₁ := (pair hm (by omega) (by omega) h).1
  rw [show i+1+2=i+3 by omega] at h₁
  rw [Nat.add_sub_cancel] at h₀
  omega

theorem five_steps (hm : ¬Earlier n) (hi : 26≤ i) (hl : i+5<n) :
    a i+8≤a (i+5) := by
  rcases (show 2∣ i ∨ 2∣ i+1 by omega) with h|h
  · exact five hm hi hl h
  have h₀ := even_jump hm (by omega) (by omega) h
  have h₁ := (pair hm (by omega) (by omega) h).1
  have h₂ := (pair hm (by omega : 26≤ i+3) (by omega) (by omega)).1
  rw [Nat.add_sub_cancel] at h₀
  rw [show i+1+2=i+3 by omega] at h₁
  rw [show i+3+2=i+5 by omega] at h₂
  omega

theorem seven_steps (hm : ¬Earlier n) (hi : 26≤ i) (hl : i+7<n)
    (hc : ¬(i+7).Prime) : a i+14≤a (i+7) := by
  rcases (show 2∣ i ∨ 2∣ i+1 by omega) with h|h
  · have h₀ := block hm hi (by omega) h
    have h₁ := composite_increment hm (by omega) hl hc
    rw [show i+7-1=i+6 by omega] at h₁
    omega
  have h₀ := even_jump hm (by omega) (by omega) h
  have h₁ := block hm (by omega) (by omega) h
  rw [show i+1+6=i+7 by omega] at h₁
  rw [Nat.add_sub_cancel] at h₀
  omega

theorem eight_four (hm : ¬Earlier n) (hi : 26≤ i) (hl : i+8<n) (he : 4∣ i) :
    a i+24≤a (i+8) := by
  have h₀ := four hm hi (by omega) he
  have h₁ := four hm (by omega : 26≤ i+4) (by omega) (by omega)
  rw [show i+4+4=i+8 by omega] at h₁
  omega

theorem ten_even (hm : ¬Earlier n) (hi : 26≤ i) (hl : i+10<n) (he : 2∣ i) :
    a i+27≤a (i+10) := by
  rcases (show 4∣ i ∨ 4∣ i+2 by omega) with h|h
  · have h₀ := eight_four hm hi (by omega) h
    have h₁ := (pair hm (by omega : 26≤ i+8) (by omega) (by omega)).1
    rw [show i+8+2=i+10 by omega] at h₁
    omega
  have h₀ := (pair hm hi (by omega) he).1
  have h₁ := eight_four hm (by omega) (by omega) h
  rw [show i+2+8=i+10 by omega] at h₁
  omega

theorem eleven_steps (hm : ¬Earlier n) (hi : 26≤ i) (hl : i+11<n) :
    a i+28≤a (i+11) := by
  rcases (show 2∣ i ∨ 2∣ i+1 by omega) with h|h
  · have h₀ := ten_even hm hi (by omega) h
    have h₁ := increasing (show i+10< i+11 by omega)
    omega
  have h₀ := increasing (show i< i+1 by omega)
  have h₁ := ten_even hm (by omega) (by omega) h
  rw [show i+1+10=i+11 by omega] at h₁
  omega

end A211384Direct20
#print axioms A211384Direct20.eleven_steps
