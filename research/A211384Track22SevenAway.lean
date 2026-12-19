import A211384Track22SevenNear

/-!
# A fourfold interval fits strictly inside the larger sevenfold interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem away_placement (hq : 100≤q) (hl : 7*q<2*r)
    (hs : 7*q≤r+3) (ht : 14*q≤r ∨ r≤7*q+3) :
    ∃ k, 0<k ∧ ¬2∣k ∧ r≤k*(2*q) ∧ 4*(k*(2*q))≤6*r := by
  rcases ht with he|he
  · obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by omega : 0<2*q) (by omega : 0<r)
    exact ⟨k,hk,ho,h₁,by omega⟩
  exact ⟨5,by decide,by decide,by omega,by omega⟩

theorem Prior.away_seven (h : Prior n) (hq : 1<q) (_hr : 1<r)
    (hn : 2*(7*r)<n) (hc : Q 2 q≤b) (hh : Q 2 (7*r)≤b)
    (ho : ¬2∣k) (hk : 0<k) (hs : r≤k*(2*q)) (ht : 4*(k*(2*q))≤6*r)
    (hl : Q 7 r≤b^5*Q 7 q) : a (14*r)≤b^7*a (6*r) := by
  have hu := h.row (by decide : 0<4) hk (by omega : 1<2*q) (.inr ho) (by omega)
  have hi := Nat.mul_le_mul_right (a q) hc
  rw [quot] at hi
  have he : Q 7 q≤b*Q 4 (k*(2*q)) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
    rw [quot,Nat.mul_comm b,Nat.mul_assoc]
    have hv := Nat.mul_le_mul hu hi
    rw [quot] at hv
    exact Nat.le_trans (term_mono (by omega)) hv
  have hw := Nat.mul_le_mul (Nat.le_refl (Q 4 (k*(2*q)))) (term_mono hs)
  rw [quot] at hw
  have h₁ := Nat.le_trans hw (term_mono ht)
  have hh' := Nat.mul_le_mul_right (a (7*r)) hh
  rw [quot,show 2*(7*r)=14*r by omega] at hh'
  have h₂ := Nat.le_trans hl (Nat.mul_le_mul_left _ he)
  have h₃ := Nat.mul_le_mul_right (a r) h₂
  rw [quot,Nat.mul_assoc (b^5),Nat.mul_assoc b] at h₃
  rw [show 7=1+(5+1) from rfl,Nat.pow_add,Nat.pow_one,Nat.pow_add,Nat.pow_one,
    Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans hh' (Nat.mul_le_mul_left _ (Nat.le_trans h₃
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁))))

end A211384Rounding
#print axioms A211384Rounding.away_placement
#print axioms A211384Rounding.Prior.away_seven
