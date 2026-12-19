import A211384Track22OffsetKRise

/-!
# Strict increase along every admissible pair of multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Strictness for composite multipliers follows by taking the two
prime factors in the last comparison, after all remaining factors. -/
theorem StrictBefore.offset_row (h : StrictBefore n) (hk : 1<k) (hm : 1<m) (hz : 1<z)
    (ho : ¬2∣k ∨ ¬2∣m) (hg : 12<k*(m*z)) (hn : k*(m*z)<n) :
    Q k z<Q k (m*z) := by
  obtain ⟨r,hr,c,he⟩ := prime_factor hk
  obtain ⟨s,hs,b,hf⟩ := prime_factor hm
  subst k
  subst m
  have hc := Nat.pos_of_mul_pos_left (by omega : 0<r*c)
  have hb := Nat.pos_of_mul_pos_left (by omega : 0<s*b)
  have ht : Pair r s := ⟨hr,hs,ho.imp (fun hh he => hh (by rw [he];exact Nat.dvd_mul_right ..))
    (fun hh he => hh (by rw [he];exact Nat.dvd_mul_right ..))⟩
  have hx := Nat.lt_of_lt_of_le hz (Nat.le_mul_of_pos_left _ hc)
  have hy := Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left _ hb)
  have he : r*s*(b*(c*z))=r*c*(s*b*z) := by ac_rfl
  have hi := h r s _ ht hy (by rw [he];exact hg) (by rw [he];exact hn)
  have hv := Nat.le_mul_of_pos_left (r*(b*(c*z))) (by have := hs.large;omega : 0<s)
  rw [Nat.mul_left_comm s r,←Nat.mul_assoc r s,he] at hv
  have hu : ¬2∣r ∨ ¬2∣b := ho.imp
    (fun hh hd => hh (Nat.dvd_trans hd (Nat.dvd_mul_right ..)))
    (fun hh hd => hh (Nat.dvd_trans hd (Nat.dvd_mul_left ..)))
  have hj := Nat.lt_of_le_of_lt (h.prior.row (by have := hr.large;omega : 0<r)
    hb hx hu (Nat.lt_of_le_of_lt hv hn)) hi
  have hh : ¬2∣c ∨ ¬2∣s*b := ho.imp_left
    (fun hh hd => hh (Nat.dvd_trans hd (Nat.dvd_mul_left ..)))
  have ha := Nat.le_mul_of_pos_left (c*(s*b*z)) (by have := hr.large;omega : 0<r)
  rw [←Nat.mul_assoc r c] at ha
  have hu := h.prior.row hc (by omega : 0<s*b) hz hh (Nat.lt_of_le_of_lt ha hn)
  rw [q_mul hc (by omega : 0<z),q_mul hc (Nat.mul_pos (by omega : 0<s*b) (by omega : 0<z)),
    Nat.mul_left_comm c (s*b),Nat.mul_assoc s b]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hj (q_pos hc (by omega)))
    (Nat.mul_le_mul_left _ hu)

end A211384Rounding
#print axioms A211384Rounding.StrictBefore.offset_row
