import A211384Track22CofaceAsk

/-!
# The only discount on the earlier lifted quotient is its gcd with the deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem coface_ask_eq (hp : 0<p) (hq : 0<q) (hr : 0<r) (hi : 0< i) :
    cofaceAsk p q (r*i) i=residual (Q q (p*i)) (Q r (p*i)) := by
  have he : ∀ b, cofaceAsk p q (r*i) i∣b ↔
      residual (Q q (p*i)) (Q r (p*i))∣b := by
    intro b
    rw [coface_ask_spec hp hq (Nat.mul_pos hr hi) hi (Nat.dvd_mul_left ..),
      residual_spec (q_pos hq (Nat.mul_pos hp hi)),Nat.mul_comm p q,
      Nat.mul_assoc q p,Nat.mul_left_comm p r,←quot q (p*i),←quot r (p*i),←Nat.mul_assoc b]
    exact ⟨Nat.dvd_of_mul_dvd_mul_right (positive (Nat.mul_pos hp hi)),
      fun hd=>Nat.mul_dvd_mul_right hd _⟩
  exact Nat.dvd_antisymm ((he _).mpr (Nat.dvd_refl _)) ((he _).mp (Nat.dvd_refl _))

def cofaceOverlap (p q r i : Nat) := Nat.gcd (Q q (p*i)) (Q r (p*i))

theorem coface_ask_mul (hp : 0<p) (hq : 0<q) (hr : 0<r) (hi : 0< i) :
    cofaceAsk p q (r*i) i*cofaceOverlap p q r i=Q q (p*i) := by
  rw [coface_ask_eq hp hq hr hi,cofaceOverlap,residual_mul]

end A211384Rounding
#print axioms A211384Rounding.coface_ask_eq
#print axioms A211384Rounding.coface_ask_mul
