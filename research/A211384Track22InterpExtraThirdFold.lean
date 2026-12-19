import A211384Track22InterpExtraThree

/-!
# Filling the small gaps in the threefold placement
-/
namespace A211384Rounding

variable {s x n i d v u r : Nat}

theorem Prior.interp_extra_third_fold (h : Prior n) (hx : 1<x) (hd : 0<d) (hv : 0<v)
    (ho : ¬2∣d) (ho' : ¬2∣v)
    (hl : s≤5*d) (hu : 14*d<3*s) (ha : s≤14*v) (hb : 2*(14*v)<3*s)
    (hn : 2*(3*(s*x))<n) :
    (Q 3 x*a (s*x))^3≤a (3*(s*x)-1)^2*a (2*(3*(s*x))) := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hu (by omega : 0<x)
  have h₂ := Nat.mul_lt_mul_of_pos_right hb (by omega : 0<x)
  rw [Nat.mul_assoc,Nat.mul_assoc] at h₁
  rw [Nat.mul_assoc,Nat.mul_assoc (14),Nat.mul_assoc 3] at h₂
  have hi := Nat.le_mul_of_pos_left x hv
  have h₃ := h.tri_repeat (m:=3) (by decide : 0<3) (by decide) hx (by decide : 0<1) (by
    rw [Nat.one_mul,show 3^3=27 by decide];omega)
  rw [Nat.one_mul,show 3^3=27 by decide] at h₃
  have h₄ := h.interp_extra_fold (i:=14) (r:=27) (s:=s) (m:=3*s) hx (by decide : 0<2)
    hv (by decide) (.inr ho') (by decide) (by rwa [Nat.mul_comm v])
    (by rwa [Nat.mul_comm v]) (by rw [Nat.mul_assoc];omega)
  rw [Nat.mul_assoc 3] at h₄
  have h₅ := h.product (by decide : 0<14) hd hx (.inr ho) (by omega)
  have h₆ := Nat.le_trans (Nat.mul_le_mul_right (a (s*x)) h₃) h₄
  have h₇ := Nat.le_trans (Nat.mul_le_mul_right (a (d*x)) h₆) (by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans h₅ (Nat.mul_le_mul_right _ (term_mono
      (by omega : 14*(d*x)≤3*(s*x)-1)))))
  have h₈ := h.interp_extra_upper hx hd hl (by omega) hn
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [Nat.mul_pow,Nat.pow_succ (a (s*x)) 2,Nat.pow_two (a (3*(s*x)-1))]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ h₈))) ?_
  have hh := Nat.mul_le_mul_left (a (2*(3*(s*x)))) h₇
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl)))

theorem Prior.interp_extra_third_all (h : Prior n) (hx : 1<x) (hs : IsPrime s)
    (hl : s=19 ∨ s=29 ∨ s=37 ∨ 47≤s) (hn : 2*(3*(s*x))<n) :
    (Q 3 x*a (s*x))^3≤a (3*(s*x)-1)^2*a (2*(3*(s*x))) := by
  by_cases hd : s=53 ∨ s=61 ∨ s=71
  · rcases hd with rfl|rfl|rfl
    · exact h.interp_extra_third_fold hx (by decide : 0<11) (by decide : 0<5) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hn
    · exact h.interp_extra_third_fold hx (by decide : 0<13) (by decide : 0<5) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) hn
    exact h.interp_extra_third_fold hx (by decide : 0<15) (by decide : 0<7) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hn
  have ho := odd_prime_not_even hs (by omega)
  have hh : s≠51 ∧ s≠63 ∧ s≠81 := by
    have h₁ : ¬3∣s := by intro ht;have := hs.factors 3 ht;omega
    exact ⟨fun he=>h₁ (by rw [he];decide),fun he=>h₁ (by rw [he];decide),
      fun he=>h₁ (by rw [he];decide)⟩
  exact h.interp_extra_third (i:=(s+9)/10) hx (by omega) (by omega) (by omega) hn

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_extra_third_fold
#print axioms A211384Rounding.Prior.interp_extra_third_all
