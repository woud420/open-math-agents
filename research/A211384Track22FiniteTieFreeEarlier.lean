import A211384Track22FiniteTieFreeGap

/-!
# The shared factor can contain any sequence value up to the eighth root of the index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_earlier_gap (b k : Nat) :
    ∃ r, ∀ n d w, Prior n → r≤d → 0<w → w^8≤d → TieGap n d (b*d^k*a w) := by
  obtain ⟨r,hr⟩ := tie_long_gap (b*3) k
  refine ⟨r+1,?_⟩
  intro n d w h hd hw hm
  have hd' : 0<d := by omega
  constructor
  · intro v hv he
    have h₁ := Nat.pow_le_pow_left hm 24
    rw [←Nat.pow_mul,Nat.mul_comm 8,Nat.pow_mul] at h₁
    have h₂ : d*w^24≤v^24 := by
      apply Nat.le_of_not_lt
      intro hh
      have h₃ := Nat.pow_lt_pow_left hh (by decide : 8≠0)
      rw [Nat.mul_pow,←Nat.pow_mul] at h₃
      have h₄ := Nat.le_trans (Nat.mul_le_mul_left (d^8) h₁)
        (Nat.le_of_eq (Nat.pow_add d 8 24).symm)
      have h₅ := Nat.pow_le_pow_left he 32
      rw [←Nat.pow_mul] at h₅
      have hv' : 0<v := by by_contra! ht;rw [show v=0 by omega] at he;simp at he;omega
      exact Nat.not_lt_of_le (Nat.le_trans h₄ (Nat.le_trans h₅
        (Nat.pow_le_pow_right hv' (by decide)))) h₃
    have ht := hr n d v w h hw (by omega) (Nat.le_trans h₂
      (Nat.pow_le_pow_left (by omega) _)) hv
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by omega : b≤b*3))) ht.1
  intro v i hv hi he
  have h₁ := Nat.pow_le_pow_left hm 4
  rw [←Nat.pow_mul] at h₁
  have h₂ : d*w^24≤d^8 := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.pow_le_pow_right hw
      (show 24≤8*4 by decide)) h₁))
    rw [←@Nat.pow_succ' d 4]
    exact Nat.pow_le_pow_right hd' (by decide)
  have h₃ := Nat.pow_le_pow_left he 8
  rw [Nat.mul_pow d,←Nat.pow_mul,←Nat.pow_mul] at h₃
  have h₄ : d*(6*w*i)^24≤(12*v)^24 := by
    rw [Nat.mul_assoc, Nat.mul_pow, Nat.mul_pow w, Nat.mul_left_comm d,←Nat.mul_assoc d,
      show 12*v=6*(2*v) by omega, Nat.mul_pow 6 (2*v)]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ h₂) h₃)
  obtain ⟨h₅,h₆⟩ := hr n d v _ h (Nat.mul_pos (by omega : 0<6*w) hi) (by omega) h₄ hv
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (h.tie_rectangle hw hi (by omega)))
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h₅)

end A211384Rounding
#print axioms A211384Rounding.tie_earlier_gap
