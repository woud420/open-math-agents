import A211384Track22RectBack
import A211384Track22Local

/-!
# Greedy step tests at a first failed comparison
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def rectFits (x y z b B : Nat) :=
  (a (back x z)*a (y-3)+b*a (z-1))*B<a x*a y*a (z-1)

theorem FirstRect.at_index (h : FirstRect x y z w) (hz : 3≤z)
    (he : a (w-6)+b≤a w) (hi : 1<i) (hl : i≤z) (hd : d∣a i)
    (hf : ¬rectFits x y z b (proposal a i d z)) :
    a i=a (i-1)+1 ∧ a z-(a i+(z-i))<d := by
  have hh := gap (by omega : i-1≤i)
  apply (proposal_excess (by omega) hd (gap hl)).mp
  exact Nat.lt_of_not_ge fun hv => hf (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ hv) (h.width hz he))

theorem six_gain (hw : 12≤w) : a (w-6)+8≤a w := by
  have hb := block_gain (by decide : 0<2) (by omega : 0<(w-5)/2)
    (by omega : (w-5)/2≤w/2)
  have := gap (by omega : w-6≤2*((w-5)/2))
  have := gap (by omega : 2*(w/2)≤w)
  have ha : a 2=3 := by decide
  rw [ha] at hb
  omega

theorem FirstRect.rounding (h : FirstRect x y z w) (hz : 3≤z)
    (hi : 1<i) (hl : i≤z) (hd : d∣a i)
    (hf : ¬rectFits x y z 8 (proposal a i d z)) :
    a i=a (i-1)+1 :=
  (h.at_index hz (six_gain (by have := h.corner.1.height;omega)) hi hl hd hf).1

end A211384Rounding
#print axioms A211384Rounding.FirstRect.at_index
#print axioms A211384Rounding.six_gain
#print axioms A211384Rounding.FirstRect.rounding
