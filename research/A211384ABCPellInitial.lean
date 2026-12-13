import A211384ABCPellStop
import A211384ABCRoots

/-!
# Removing the first stopping step for bounded H

At m=3 the stopping root is the original pair of cubic families.
The Belyi estimates in A211384ABCRoots cover both, improving the
exponent of simple-prime mass to seven.
-/

namespace A211384ABC
open A211384BoxHalf Filter

set_option maxHeartbeats 1400000

theorem initial_root {E K L H : ℕ} (hr : ChainRoot E K L H 1) :
    ∃ d R : ℕ, 1≤d ∧ d≤2 ∧ E*R+K*(H+1)=H*K^2 ∧
      (R=H*d^2 ∨ R=H*d^2+d*(H+1)) := by
  obtain ⟨d,R,hd,hd',_,_,he,_,_,_,i,hi,h⟩ := hr
  rw [show i=0 by omega] at h
  simp only [x,pow_zero,mul_one] at h
  exact ⟨d,R,hd,hd',he,by exact_mod_cast h⟩

theorem initial_fixed {H : ℕ} (hh : 2≤H) :
    ∀ᶠ E : ℕ in atTop, ∀ K L X Y S T : ℕ, 0<Y → X=Y+1 → Y=K*(E-1) →
      S=X*(Y*H+1) → T=Y*(X*H+1) → ChainRoot E K L H 1 →
      S < mass (S*T) (X*Y) 1 ^ 7 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_roots hh)
  filter_upwards [eventually_gt_atTop (N^2)] with E hE K L X Y S T hy hx hk hs ht hr
  obtain ⟨d,R,hd,hd',he,h⟩ := initial_root hr
  have h₀ : H ≤ R := by
    have h₀ := Nat.le_mul_of_pos_right H (pow_pos (by omega : 0<d) 2)
    omega
  have h₁ : E ≤ K^2 := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    rw [mul_comm (K^2)]
    exact (Nat.mul_le_mul_left E h₀).trans (by omega)
  have h₂ : N ≤ K := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  exact (hN K h₂ d (X*H+1) S T X Y E (E-1) R hd hd' (by omega) hk hx hy rfl hs ht he h).2

theorem initial_bounded (C : ℕ) :
    ∀ᶠ E : ℕ in atTop, ∀ H ∈ Finset.Icc 2 C, ∀ K L X Y S T : ℕ, 0<Y →
      X=Y+1 → Y=K*(E-1) → S=X*(Y*H+1) → T=Y*(X*H+1) → ChainRoot E K L H 1 →
      S < mass (S*T) (X*Y) 1 ^ 7 := by
  apply (eventually_all_finset _).mpr
  intro H hh
  exact initial_fixed (Finset.mem_Icc.mp hh).1

end A211384ABC

#print axioms A211384ABC.initial_bounded
