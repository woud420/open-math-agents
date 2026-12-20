import A211384Track22FiniteShareCalm
import A211384Track22FiniteShareReturn

/-!
# The second large modulus is strictly inside the interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ShareInterior (n x c m b : Nat) :=
  ∃ t d, x=15*t ∧ 5*t<d ∧ d<6*t ∧
    a (3*t)*a (5*t)<c*d^(m+1)*modulus d ∧
    TieMarkedTriple d b ∧ OddObstruction n d (c*d^(m+1))

theorem share_interior (k m b : Nat) (hb : 3≤b) :
    ∃ w, ∀ q x j, Peak 2 q x → w≤x →
      (test 2 q x).oneSided (a (x-1)+2) → (test 2 q x).fits (a (x-1)+2) →
      a (x-1)<k*(slots 2 q x+1) → 0<j → multiplier (2*q*x)*j≤x^m →
      ¬ThreeDistinct (residual (lossDiv 2 q x) j) →
      ShareInterior (2*q*x) x (k*3^m) m b := by
  obtain ⟨w,hw⟩ := tie_gap_uniform k m
  obtain ⟨v,hv⟩ := tie_marked_uniform b (k*3^m) (m+1) hb
  obtain ⟨u,hu⟩ := ratio_obstruction_uniform (k*3^m) (m+1)
  obtain ⟨l,hl⟩ := share_calm_uniform k m 0
  obtain ⟨r,hr⟩ := share_power_weight (6*k) m 0
  refine ⟨w+3*(v+u)+l+r+26,?_⟩
  intro q x j h hx hs hf hh hj hm he
  obtain ⟨t,rfl,ht⟩ := hl q x j h (by omega) hs hf hh hj hm he
  have hq := h.pair.right.large
  have hn := Nat.le_mul_of_pos_left (15*t) (by omega : 0<2*q)
  have hc : ¬IsPrime (15*t) := by
    intro hp
    have := hp.factors 3 (by omega)
    omega
  have hd := Nat.pos_of_dvd_of_pos (tie_share_dvd 2 q (15*t)).1
    (q_pos (by decide : 0<2) (by omega : 0<15*t))
  rw [share_loss_div (by decide : 1<2) hq (by omega),←residual_cancel hd] at he
  have hp := mul_pos_of_step (Nat.mul_pos (by omega : 0<2*q) (by omega : 0<15*t))
  have hg := hw _ (2*(15*t)) h.before (by omega)
  obtain ⟨s,hs',hi⟩ := share_pair_rise h.before (by omega) hn hq hc
    (h.step_resets (by omega) (by omega) hs hf).2.1 hh (Nat.mul_pos hp hj)
    (hg.weaken (Nat.mul_le_mul_left _ (Nat.le_trans hm (Nat.pow_le_pow_left (by omega) _)))) he
  rw [show s=t by omega] at hi
  have ha := (ht _ (Or.inl rfl)).2
  rw [Nat.pow_zero,Nat.one_mul] at ha
  have h₁ := Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ ha)
  rw [←Nat.mul_assoc, Nat.mul_comm _ (1+1)] at h₁
  have h₂ := hr _ t _ h.before (by omega) hn hm
  rw [Nat.pow_zero,Nat.mul_one,Nat.mul_assoc 6] at h₂
  obtain ⟨d,hd,hj',hk⟩ := lane_modulus (by omega : 2≤5*t) (by omega : 5*t≤6*t-1)
    (Nat.le_trans h₂ (term_mono (by omega : t/2≤3*t))) (by omega) h₁
  have hv' := Nat.le_trans hm (Nat.pow_le_pow_left (by omega : 15*t≤3*d) m)
  rw [Nat.mul_pow] at hv'
  have hk' : a (3*t)*a (5*t)<k*3^m*d^(m+1)*modulus d := by
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_assoc k (3^m)]
    exact Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hv')))
  exact ⟨t,d,rfl,hd,by omega,hk',
    hv _ d (3*t) (5*t) h.before (by omega) (by omega) (by omega) (by omega) hk',
    hu _ d (3*t) (5*t) h.before (by omega) (by omega) (by omega) (by omega) hk'⟩

end A211384Rounding
#print axioms A211384Rounding.share_interior
