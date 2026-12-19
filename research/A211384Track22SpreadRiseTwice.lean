import A211384Track22SpreadRiseChain

/-!
# Paying for one backward step in the odd residue class
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.rise_residue (hg : AboveTwo) (b t C K : Nat) (hC : 2≤C) :
    ∃ m, 1<m ∧ ∀ n x k, NoOneRise n b t C → OffsetEven n b x → 0<k → k≤K →
      ¬3∣k → k<x → m∣x-k → Q 2 (2*(x-1))≤C*b := by
  obtain ⟨u,hu⟩ := hg.odd_small b 1
  obtain ⟨v,hv⟩ := hg.rise_floor b t C (K+2)
  obtain ⟨m,hm,he⟩ := offset_high_multiple (u+v+K+t+10)
  refine ⟨m,hm,?_⟩
  intro n x k hs h hk hk' ho hl hd
  have hr := Nat.le_of_dvd (by omega : 0<x-k) hd
  have hh := Nat.le_of_dvd (by omega : 0<m)
    (he _ (by omega : 1<u+v+K+t+10) (Nat.le_refl _))
  have hy := many_three_mul ho (Nat.dvd_trans (he 3 (by decide) (by omega)) hd) (by omega)
  have hn := h.below
  have ht : Q 2 (2*x-1)≤b := by
    apply Nat.le_of_not_lt
    intro hf
    have ha := step_small (by omega) h.low hf
    obtain ⟨d,hd₁,hd₂,hd₃⟩ := hv n x hs ⟨⟨h,ha⟩,hy⟩ (by omega)
    have h₁ := Nat.dvd_trans (he d (by omega) (by omega)) hd
    have h₂ := Nat.le_of_dvd hk ((Nat.dvd_sub_iff_right (by omega) hd₃).mp h₁)
    omega
  rw [show 2*(x-1)=2*x-1-1 by omega]
  apply offset_back_large (by omega) ht
  apply Nat.le_of_not_lt
  intro ha
  have hr := high_reset (by omega : 3≤2*x-1)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hC) ha)
  by_cases he' : 3∣2*x-1
  · have := hu _ _ h.before (by omega) (by omega) (by omega) (.inl he') ht
    omega
  exact hs _ (by omega) (by omega) (by omega) (by omega) ht hr ha

theorem AboveTwo.rise_one_twice (hg : AboveTwo) (b t C : Nat) (hC : 2≤C) :
    ∃ m, 1<m ∧ ∀ n x, NoOneRise n b t C → OffsetEven n b x → 1<x → m∣x-1 → False := by
  obtain ⟨j,hj⟩ := hg.two_power_bound (C*b)
  obtain ⟨m,hm,he⟩ := hg.rise_residue b t C 1 hC
  refine ⟨m*2^j, Nat.lt_of_lt_of_le hm
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2))),?_⟩
  intro n x hs h hx hd
  have h₁ := he n x 1 hs h (by decide) (by decide) (by decide) hx
    (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
  have h₂ := Nat.dvd_trans (Nat.dvd_mul_left (2^j) m) hd
  have := h.below
  have := hj _ _ j h.before (by omega) (by omega) h₁ (Nat.dvd_mul_left_of_dvd h₂ 2)
  omega


end A211384Rounding
#print axioms A211384Rounding.AboveTwo.rise_residue
#print axioms A211384Rounding.AboveTwo.rise_one_twice
