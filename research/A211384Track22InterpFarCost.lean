import A211384Track22InterpNear

/-!
# A squared jump cost at the cofactor
-/
namespace A211384Rounding

variable {r s x n u v k j : Nat}

theorem Prior.interp_far_cost (h : Prior n) (hx : 1<x)
    (hn : r*(s*x)<n) (he : Q r (s*x)=Q r x)
    (hk : 0<k) (hu : 0<u) (hv : 0<v) (hl : r≤u*k) (hl' : s≤v*k)
    (ho : ¬2∣u ∨ ¬2∣v) (hi : u*(v*k)<r*s) :
    a (r*(s*x))*a x ≤ a (u*(v*(k*x)))*a (k*x) := by
  have h₀ := Nat.mul_lt_mul_of_pos_right hi (by omega : 0<x)
  rw [Nat.mul_assoc,Nat.mul_assoc v,Nat.mul_assoc r] at h₀
  have h₁ := Nat.mul_le_mul_right x hl
  have h₂ := Nat.mul_le_mul_right x hl'
  rw [Nat.mul_assoc] at h₁ h₂
  rw [face_product he]
  exact Nat.le_trans (Nat.mul_le_mul (term_mono h₁) (term_mono h₂))
    (h.product hu hv (by have := Nat.le_mul_of_pos_left x hk;omega) ho (by omega))

def InterpFarCost (r s : Nat) :=
  (∃ u v, 0<u ∧ 0<v ∧ r≤u*2 ∧ s≤v*2 ∧ (¬2∣u ∨ ¬2∣v) ∧ u*(v*2)<r*s) ∧
  (∃ u v j, 0<u ∧ 0<v ∧ r≤u*3 ∧ s≤v*3 ∧ (¬2∣u ∨ ¬2∣v) ∧ u*(v*3)≤j ∧
    ¬2∣j ∧ 2*j<r*s)

theorem Prior.interp_far_pair (h : Prior n) (hx : 1<x)
    (hn : r*(s*x)<n) (he : Q r (s*x)=Q r x)
    (hc : InterpFarCost r s) :
    a (r*(s*x))^2 ≤ a (r*(s*x)-1)^2*Q 3 x := by
  obtain ⟨⟨u,v,hu,hv,hl,hl',ho,hi⟩,⟨b,c,j,hb,hc',hlb,hlc,h₁,h₂,h₃,h₄⟩⟩ := hc
  have h₅ := h.interp_far_cost hx hn he (by decide : 0<2) hu hv hl hl' ho hi
  have h₆ := h.interp_far_cost hx hn he (by decide : 0<3) hb hc' hlb hlc h₁ (by omega)
  have h₇ := Nat.mul_lt_mul_of_pos_right hi (by omega : 0<x)
  rw [Nat.mul_assoc,Nat.mul_assoc v,Nat.mul_assoc r] at h₇
  have h₈ := Nat.mul_lt_mul_of_pos_right h₄ (by omega : 0<x)
  rw [Nat.mul_assoc,Nat.mul_assoc r] at h₈
  have h₉ := Nat.mul_le_mul_right x h₂
  rw [Nat.mul_assoc,Nat.mul_assoc c] at h₉
  have hh := h.interp_move (by decide : 0<2) hx (by omega : 0<j) (.inr h₃) (by omega)
  have ha : a (r*(s*x))*a x ≤ a (r*(s*x)-1)*a (2*x) := Nat.le_trans h₅ (Nat.mul_le_mul_right _ (term_mono (by omega)))
  have hd : a (r*(s*x))≤a (r*(s*x)-1)*Q 2 x := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rwa [Nat.mul_assoc,quot]
  have ht := Nat.le_trans (Nat.mul_le_mul hd h₆)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (term_mono h₉)))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [Nat.pow_two,Nat.pow_two,Nat.mul_assoc (a (r*(s*x))),Nat.mul_assoc _ (Q 3 x),quot]
  refine Nat.le_trans ht ?_
  rw [Nat.mul_assoc,Nat.mul_assoc (a (r*(s*x)-1)),←Nat.mul_assoc (Q 2 x)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_trans hh (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_far_cost
#print axioms A211384Rounding.Prior.interp_far_pair
