import A211384Track22SpanBack

/-!
# A composite predecessor for every sufficiently large deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem jump_136 (hm : MinimalJump w) : 136≤w := by
  have hh : ∀ i : Fin 136, 82≤i.val → a i.val≤2*a (i.val-1) := by decide +kernel
  exact Nat.le_of_not_lt fun hl=>Nat.not_le_of_lt hm.2.1 (hh ⟨w,hl⟩ hm.large)

theorem Prior.least_jump (h : Prior n) (hm : MinimalJump w) (hw : w<n) :
    ∃ r y, IsPrime r ∧ w=r*y ∧ (∀ d, 1<d → d∣w → r≤d) ∧
      ¬IsPrime y ∧ r*r≤y ∧ 28≤y := by
  obtain ⟨r,⟨hr,hd⟩,hk⟩ := least_of_exists (P:=fun r => IsPrime r ∧ r∣w)
    (prime_factor (by have := hm.1;omega : 1<w))
  have hl : ∀ d, 1<d → d∣w → r≤d := by
    intro d hd' hv
    obtain ⟨s,hs,ht⟩ := prime_factor hd'
    exact Nat.le_trans (Nat.le_of_not_lt fun hu=>hk s hu ⟨hs,Nat.dvd_trans ht hv⟩)
      (Nat.le_of_dvd (by omega) ht)
  obtain ⟨y,rfl⟩ := hd
  have hp := hr.large
  have ht := jump_136 hm
  have hh := hm.2.1
  have hy : 1<y := by
    have := Nat.pos_of_mul_pos_left (by omega : 0<r*y)
    by_cases he : y=1
    · subst y
      rw [Nat.mul_one] at hh ht
      rw [prime_step hr (by omega)] at hh
      have := positive (by omega : 0<r-1)
      omega
    omega
  have hc : ¬IsPrime y := by
    intro he
    have := h.step_semi hr he hw
    omega
  obtain ⟨s,x,hs,he,hx,_⟩ := big_factor hy hc
  have h₁ := hl s hs.large (Nat.dvd_trans ⟨x,he⟩ (Nat.dvd_mul_left ..))
  have h₂ := hl x hx (Nat.dvd_trans (by rw [he];exact Nat.dvd_mul_left .. : x∣y) (Nat.dvd_mul_left ..))
  have h₃ := Nat.mul_le_mul h₁ h₂
  rw [←he] at h₃
  refine ⟨r,y,hr,rfl,hl,hc,h₃,?_⟩
  apply Nat.le_of_not_lt
  intro he'
  by_cases hi : r≤5
  · have := Nat.mul_le_mul hi (by omega : y≤27)
    omega
  have := Nat.mul_le_mul (by omega : 6≤r) (by omega : 6≤r)
  omega

end A211384Rounding
#print axioms A211384Rounding.jump_136
#print axioms A211384Rounding.Prior.least_jump
