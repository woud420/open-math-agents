import A211384Track22JointManyChain

/-!
# Two backward steps cost nothing in a suitable congruence class
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem many_three_mul (hd : ¬3∣d) (he : 3∣x-d) (hl : d≤x) : ¬3∣x := by
  intro hh
  exact hd ((Nat.dvd_sub_iff_right hl hh).mp he)

theorem AboveTwo.many_residue (hg : AboveTwo) (b t K : Nat) :
    ∃ m, 1<m ∧ ∀ n x k, ManyNoOne n b t → OffsetEven n b x → 0<k → k≤K →
      ¬3∣k → k<x → m∣x-k → Q 2 (2*(x-1))≤b := by
  obtain ⟨u,hu⟩ := hg.many_odd_back b t
  obtain ⟨v,hv⟩ := hg.many_floor b t (K+2)
  obtain ⟨m,hm,he⟩ := offset_high_multiple (u+v+K+10)
  refine ⟨m,hm,?_⟩
  intro n x k hs h hk hk' ho hl hd
  have hr := Nat.le_of_dvd (by omega : 0<x-k) hd
  have hh := Nat.le_of_dvd (by omega : 0<m)
    (he _ (by omega : 1<u+v+K+10) (Nat.le_refl _))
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
  exact hu _ _ hs h.before (by omega) (by omega) (by omega) (by omega) ht

theorem AboveTwo.many_one_twice (hg : AboveTwo) (b t : Nat) :
    ∃ m, 1<m ∧ ∀ n x, ManyNoOne n b t → OffsetEven n b x → 1<x → m∣x-1 → False := by
  obtain ⟨j,hj⟩ := hg.two_power_bound b
  obtain ⟨m,hm,he⟩ := hg.many_residue b t 1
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
#print axioms A211384Rounding.many_three_mul
#print axioms A211384Rounding.AboveTwo.many_residue
#print axioms A211384Rounding.AboveTwo.many_one_twice
