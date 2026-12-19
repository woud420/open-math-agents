import A211384Track22Cost

/-!
# A low doubling quotient at three times a power of two propagates back
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.two_three (h : Prior n) (hx : 1<x) (hy : 2*(3*(2*x))<n)
    (hc : Q 2 (2*x)≤b) (hd : Q 2 (3*(2*x))≤b)
    (hm : a (3*(2*x))≤b*modulus (3*(2*x))) (he : cover 3 2 (2*x)) :
    a (5*x)≤b*b*b*a (2*x) := by
  have ht := cost_square hd hm (pair_cost threePrime (by decide : 0<2) (by omega) he)
  rw [Nat.mul_comm (a (3*x))] at ht
  have hi := h.force_ratio hx hy (by decide : 0<2) (by decide : 0<5)
    (.inr (by decide)) (by omega) ht
  have hu := Nat.mul_le_mul_right (a (2*x)) hc
  rw [quot] at hu
  rw [Nat.mul_assoc (b*b)]
  exact Nat.le_trans hi (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega)) hu))

theorem step_small (hx : 3≤x) (hc : Q 2 x≤b) (hb : b<Q 2 (x-1)) :
    a x ≤ b*modulus x := by
  have hp := priced_step hx hc hb
  have hd := Nat.dvd_sub (Nat.dvd_mul_left (modulus x) (b+1)) (modulus_dvd hx)
  have hi := Nat.le_of_dvd (by omega : 0<(b+1)*modulus x-a x) hd
  rw [Nat.add_mul,Nat.one_mul] at hi hp
  omega

theorem AboveTwo.back_six (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n x, Prior n → t≤x → 2*(3*(2*x))<n → cover 3 2 (2*x) →
      Q 2 (2*x)≤b → Q 2 (3*(2*x))≤b → Q 2 (3*(2*x)-1)≤b := by
  obtain ⟨w,hw⟩ := hg (b*b*b) 5 2 (by decide) (by decide)
  refine ⟨w+2,?_⟩
  intro n x h hx hy he hc hd
  apply Nat.le_of_not_lt
  intro hh
  exact Nat.not_le_of_lt (hw (2*x) (5*x) (by omega) (by omega))
    (h.two_three (by omega) hy hc hd (step_small (by omega) hd hh) he)

theorem AboveTwo.back_power_three (hg : AboveTwo) (b : Nat) :
    ∃ t, ∀ n k, Prior n → t≤2^k → 2*(3*2^k)<n →
      Q 2 (3*2^k)≤b → Q 2 (3*2^k-1)≤b := by
  obtain ⟨w,hw⟩ := hg.back_six b
  refine ⟨2*w+4,?_⟩
  intro n k h hx hy hd
  have hi := twoPrime.power_cover 3 k
  have hc := h.scale twoPrime (by omega : 1<2^k) (by decide : 0<3)
    (.inr (by decide)) hy
  cases k with
  | zero => rw [Nat.pow_zero] at hx;omega
  | succ k =>
    rw [Nat.pow_succ'] at hx hi hy hd hc ⊢
    exact hw n (2^k) h (by omega) hy hi (Nat.le_trans hc hd) hd

end A211384Rounding
#print axioms A211384Rounding.Prior.two_three
#print axioms A211384Rounding.step_small
#print axioms A211384Rounding.AboveTwo.back_six
#print axioms A211384Rounding.AboveTwo.back_power_three
