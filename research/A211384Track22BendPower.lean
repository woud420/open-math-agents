import A211384Track22BendReset

/-!
# The only obstruction under the shared bound is a simultaneous reset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Crossing.one_side (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2))
    (hn : ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z))) :
    (∀ d, 0<d → ¬(test p q z).fits (proposal a z d z)) ∧ a z=a (z-1)+1 := by
  have hl := h.share_low (by omega) hs
  obtain ⟨hu,hv⟩ := h.share_small hs
  by_cases hp : a (p*z)=modulus (p*z)
  · exact False.elim (h.left_reset hp (fun hq => hn ⟨hp,hq⟩) hl hu)
  by_cases hq : a (q*z)=modulus (q*z)
  · exact False.elim (h.right_reset hp hq hl hv)
  exact h.shared hp hq hs

theorem Crossing.share_iff (h : Crossing p q z)
    (hs : share p q z (a (z-1)+2)) :
    (∃ i d, 1<i ∧ i≤z ∧ d∣a i ∧ ¬(test p q z).fits (proposal a i d z)) ↔
    ¬(a (p*z)=modulus (p*z) ∧ a (q*z)=modulus (q*z)) := by
  constructor
  · rintro ⟨_,_,_,_,_,hf⟩ ⟨hp,hq⟩
    exact hf (h.reset hp hq proposal_pos)
  intro hn
  exact ⟨z,1,by have := h.hz;omega,Nat.le_refl _,Nat.one_dvd _,
    (h.one_side hs hn).1 1 (by decide)⟩

theorem Peak.power_failure (h : Peak p q (r^(k+2))) (hr : IsPrime r)
    (hs : share p q (r^(k+2)) (a (r^(k+2)-1)+2)) :
    ∀ d, 0<d → ¬(test p q (r^(k+2))).fits (proposal a (r^(k+2)) d (r^(k+2))) := by
  have hz := Nat.pow_le_pow_left (show 2≤r from hr.large) (k+2)
  have ht := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k+2)
  exact ((h.crossing (by omega)).one_side hs (h.exclude_power hr)).1

end A211384Rounding
#print axioms A211384Rounding.Crossing.one_side
#print axioms A211384Rounding.Crossing.share_iff
#print axioms A211384Rounding.Peak.power_failure
