import A211384Track22FiniteShareLockedPeak

/-!
# The two required multiplier steps have superpolynomially small relative increments
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem share_power_weight (k m b : Nat) :
    ∃ w, ∀ n t j, Prior n → w≤15*t → 15*t≤n → j≤(15*t)^m →
      k*j*(15*t)^b≤a (t/2) := by
  obtain ⟨w,hw⟩ := prior_power_uniform k (m+b)
  refine ⟨w+15*60,?_⟩
  intro n t j h ht hn hj
  have hv : 15*t≤(2*(t/2))^3 := by
    have h₁ := Nat.mul_le_mul_right (2*(t/2)) (by omega : 30≤2*(t/2))
    have h₂ := Nat.pow_le_pow_right (by omega : 0<2*(t/2)) (by decide : 2≤3)
    rw [Nat.pow_two] at h₂
    omega
  have ha := hw n (15*t) (t/2) h (by omega) hv (by omega)
  rw [Nat.pow_add,←Nat.mul_assoc k] at ha
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k hj)) ha

def ShareCalm (x t b : Nat) :=
  ∀ d, d=6*t ∨ d=10*t →
    x^b<multiplier d ∧ x^b*a d≤(x^b+1)*a (d-1)

theorem share_calm_uniform (k m b : Nat) :
    ∃ w, ∀ q x j, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<j → multiplier (2*q*x)*j≤x^m →
      ¬ThreeDistinct (residual (lossDiv 2 q x) j) →
      ∃ t, x=15*t ∧ ShareCalm x t b := by
  obtain ⟨w,hw⟩ := share_locked_uniform k m
  obtain ⟨v,hv⟩ := share_power_weight k m b
  refine ⟨w+v+26,?_⟩
  intro q x j h hx hs hf hh hj hm he
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left x (by omega : 0<2*q)
  obtain ⟨t,r,s,ht,_,_,_,_,_,_,_,hr,hs'⟩ := hw q x 1 j h (by omega) hs hf hh
    (by decide) (by rw [Nat.one_pow];omega) hj
    (by rw [show a 1=1 by decide,Nat.mul_one]
        exact Nat.le_trans hm (Nat.pow_le_pow_left (by omega) _)) he
  subst x
  have ha := hv _ t _ h.before (by omega) hn hm
  refine ⟨t,rfl,?_⟩
  intro d hd
  rcases hd with rfl|rfl
  · exact hs'.smooth (by omega) ha
  exact hr.smooth (by omega) ha

end A211384Rounding
#print axioms A211384Rounding.share_power_weight
#print axioms A211384Rounding.share_calm_uniform
