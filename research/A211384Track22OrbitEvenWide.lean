import A211384Track22OrbitDirectPartial

/-!
# A prime term of separation with a width condition only for a multiple of four
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_even_wide (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hw : r=2 → 2∣(p-1)/2 → a (p*p-1)<a (p*(p-1))+a (p*((p-1)/2)))
    (ht : d=r*t) (hr : 1<r) (hr' : r=2 ∨ ¬2∣r)
    (hg : Q r (t*x)<Q r (p-1)) :
    Q p x + a p ≤ Q p (p-1) := by
  have hi := lt_index hd (by omega : 0<x)
  have ho := odd_prime_not_even hp (by omega)
  have h₀ := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
  have h₁ : r*(t*x)=p-1 := by rw [←Nat.mul_assoc,←ht,he]
  have h₂ := Nat.le_mul_of_pos_left x h₀
  have hu : Q r (t*x)<Q r (p*(t*x)) := by
    apply Nat.lt_of_not_ge
    intro hh
    rcases hr' with rfl|ho'
    · by_cases htv : 2∣t*x
      · have hv : p*p-1=2*(p*(t*x)+t*x) := by
          have h₄ : p*p=p*(2*(t*x)+1) := by rw [show 2*(t*x)+1=p by omega]
          rw [Nat.mul_succ,Nat.mul_left_comm p] at h₄
          omega
        have hn := lt_index hp.large (by omega : 0<p)
        specialize hw rfl (by rw [←h₁,show 2*(t*x)/2=t*x by omega];exact htv)
        rw [hv,←h₁,show 2*(t*x)/2=t*x by omega,←Nat.mul_left_comm 2 p] at hw
        have hk : Q 2 (p*(t*x)+t*x) ≤ Q 2 (p*(t*x)) := by
          apply Nat.le_of_not_lt
          intro hf
          have := Nat.mul_le_mul hf (term_mono (Nat.le_add_right (p*(t*x)) (t*x)))
          rw [Nat.succ_mul,quot,quot] at this
          omega
        have hm := h.orbit_arc_binary (by omega : 1<t*x) hp (by omega) (by omega) hh
          (Nat.le_trans hk hh)
        rw [h₁] at hm
        omega
      have h₃ := h.row (by decide : 0<2) (by omega : 0<t*x) hp.large (.inr htv)
        (by rw [Nat.mul_comm (t*x) p,Nat.mul_left_comm,h₁];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      rw [Nat.mul_comm (t*x) p] at h₃
      have hm := orbit_arc_prime hp (by omega : 1<t*x) (by omega) (Nat.le_trans h₃ hh)
      rw [h₁] at hm
      omega
    have h₃ := h.row (by omega : 0<r) (by omega : 0<t*x) hp.large (.inl ho')
      (by rw [Nat.mul_comm (t*x) p,Nat.mul_left_comm,h₁];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    rw [Nat.mul_comm (t*x) p] at h₃
    have hl := Nat.le_mul_of_pos_right (Q r (t*x)) (positive (by omega : 0<t*x))
    rw [quot,h₁] at hl
    have ha := gap (Nat.mul_le_mul_left r (Nat.sub_le p 1))
    have hb := Nat.mul_le_mul_right (a (p-1)) hg
    rw [Nat.succ_mul,quot] at hb
    have hc := Nat.mul_le_mul_right (a p) (Nat.le_trans h₃ hh)
    rw [quot,prime_step hp (by omega),Nat.mul_succ] at hc
    have := Nat.mul_lt_mul_of_pos_left (by omega : p-1<p) (by omega : 0<r)
    omega
  have h₃ := h.row (by omega : 0<p) h₀ hx (.inl ho)
    (by
      have h₄ := lt_index hr (by omega : 0<t*x)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  have h₅ := Nat.mul_lt_mul_of_pos_right hu (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<t*x)))
  rw [quot,Nat.mul_left_comm r p,h₁,←quot p (p-1),←quot p (t*x),
    ←Nat.mul_assoc,Nat.mul_comm (Q r (t*x)),Nat.mul_assoc,quot,h₁] at h₅
  have hk := Nat.lt_of_le_of_lt h₃ (Nat.lt_of_mul_lt_mul_right h₅)
  have hd₀ := orbit_mesh_left hp (by omega) (show x ∣ p-1 by rw [←he];exact Nat.dvd_mul_left ..)
  have hd₁ := orbit_mesh_left hp (by omega) (Nat.dvd_refl (p-1))
  have hh : ∀ i, 0<i → a i ∣ Q i p → a p ∣ Q p i := by
    intro i hi' hd'
    obtain ⟨v,hv⟩ := hd'
    refine ⟨v,Nat.eq_of_mul_eq_mul_right (positive hi') ?_⟩
    rw [quot,Nat.mul_comm p,←quot i p,hv];ac_rfl
  have hd₂ := Nat.dvd_sub (hh _ (by omega) hd₁) (hh _ (by omega) hd₀)
  have hd₃ := Nat.le_of_dvd (by omega : 0<Q p (p-1)-Q p x) hd₂
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_even_wide
