import A211384Track22StepSixRange

/-!
# Only very small powers of two survive an odd deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def shortSix (x : Nat) := ∀ d y, 1<d → ¬2∣d → x=d*y → y<23 ∧ Q 2 y≤5

set_option maxRecDepth 5000 in
theorem shortSix.unique (h : shortSix x) (hx : 243≤x)
    (hr : IsPrime r) (ho : r≠2) (he : x=r*y) :
    y=1 ∨ y=2 ∨ y=4 ∨ y=8 ∨ y=16 := by
  have hp := hr.large
  obtain ⟨hy,hq⟩ := h r y hp (by exact odd_prime_not_even hr (by omega)) he
  have hl := Nat.pos_of_mul_pos_left (by omega : 0<r*y)
  have hm : ∀ k : Fin 23, Q 2 k.val≤5 →
      k.val≤8 ∨ k.val=16 ∨ k.val=18 ∨ k.val=22 := by decide +kernel
  have ht := hm ⟨y,hy⟩ hq
  change y≤8 ∨ y=16 ∨ y=18 ∨ y=22 at ht
  rcases ht with ht|ht
  · have no (d j : Nat) (hd : 1<d) (ho : ¬2∣d) (hf : y=d*j) : False := by
      have hv := (h d (r*j) hd ho (by rw [he,hf,Nat.mul_left_comm])).1
      have hd' : d≤8 := Nat.le_trans (Nat.le_mul_of_pos_right d
        (Nat.pos_of_mul_pos_left (by omega : 0<d*j))) (by omega)
      have := Nat.mul_le_mul (show d≤7 by omega) (show r*j≤22 by omega)
      rw [←Nat.mul_left_comm r,←hf,←he] at this
      omega
    by_cases ht' : y=1 ∨ y=2 ∨ y=4 ∨ y=8
    · omega
    by_cases hv : 2∣y
    · exact False.elim (no 3 2 (by decide) (by decide) (by omega))
    exact False.elim (no y 1 (by omega) hv (by omega))
  rcases ht with rfl|rfl|rfl
  · omega
  · have := (h 3 (6*r) (by decide) (by decide) (by omega)).1
    omega
  have ha := h 11 (2*r) (by decide) (by decide) (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.shortSix.unique
