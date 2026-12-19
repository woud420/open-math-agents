import A211384Track22InterpFar

/-!
# Shifting the doubled cofactor for two small odd pairs
-/
namespace A211384Rounding

variable {r s x d k u v t n : Nat}

theorem Prior.interp_far_small (h : Prior n) (hx : 1<x) (hs : 4≤s)
    (hn : 3*(s*x)<n) (he : Q 3 (s*x)=Q 3 x)
    (hd : 0<d) (hk : ¬2∣k) (hv : 0<v) (ho : ¬2∣d ∨ ¬2∣v)
    (hl : 9≤u) (hb : s≤2*t) (hu : 2*(k*d)<3*s) (hw : d*v<3*s)
    (hi : s≤2*d ∧ t≤k*d ∧ u≤v ∨ u≤2*d ∧ s≤k*d ∧ t≤v ∨
      t≤2*d ∧ u≤k*d ∧ s≤v) :
    a (3*(s*x))^2 ≤ a (3*(s*x)-1)^2*Q 2 (t*x) := by
  have ht := Nat.mul_lt_mul_of_pos_right hu (by omega : 0<x)
  have hu' := Nat.mul_lt_mul_of_pos_right hw (by omega : 0<x)
  rw [Nat.mul_assoc,Nat.mul_assoc k,Nat.mul_assoc] at ht
  rw [Nat.mul_assoc,Nat.mul_assoc] at hu'
  have hh := Nat.le_mul_of_pos_left x hd
  have ha := h.product (by decide : 0<2) (by omega : 0<k) (by omega : 1<d*x) (.inr hk) (by omega)
  have hc := h.product hd hv hx ho (by omega)
  have hm := Nat.le_trans ha (Nat.mul_le_mul_right _ (term_mono (by omega : 2*(k*(d*x))≤3*(s*x)-1)))
  have hp := Nat.le_trans hc (Nat.mul_le_mul_right _ (term_mono (by omega : d*(v*x)≤3*(s*x)-1)))
  have h₀ : a (u*x)*(a (s*x)*a (t*x))≤a (3*(s*x)-1)^2*a x := by
    have h₁ : a (u*x)*(a (s*x)*a (t*x))≤a (2*(d*x))*a (k*(d*x))*a (v*x) := by
      rw [←Nat.mul_assoc 2,←Nat.mul_assoc k]
      rcases hi with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃⟩
      · rw [Nat.mul_comm (a (u*x))]
        exact Nat.mul_le_mul (Nat.mul_le_mul (term_mono (Nat.mul_le_mul_right _ h₁))
          (term_mono (Nat.mul_le_mul_right _ h₂))) (term_mono (Nat.mul_le_mul_right _ h₃))
      · rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul (Nat.mul_le_mul (term_mono (Nat.mul_le_mul_right _ h₁))
          (term_mono (Nat.mul_le_mul_right _ h₂))) (term_mono (Nat.mul_le_mul_right _ h₃))
      rw [Nat.mul_comm (a (s*x)),←Nat.mul_assoc,Nat.mul_comm (a (u*x))]
      exact Nat.mul_le_mul (Nat.mul_le_mul (term_mono (Nat.mul_le_mul_right _ h₁))
        (term_mono (Nat.mul_le_mul_right _ h₂))) (term_mono (Nat.mul_le_mul_right _ h₃))
    exact Nat.le_trans h₁ (Nat.le_trans (Nat.mul_le_mul_right _ hm)
      (by rw [Nat.pow_two,Nat.mul_assoc,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp))
  have h₁ := Nat.mul_le_mul_right x (show 9<3*s by omega)
  rw [Nat.mul_assoc] at h₁
  have h₂ := Nat.le_trans (h.product (by decide : 0<3) (by decide : 0<3) hx (.inl (by decide)) (by omega))
    (Nat.mul_le_mul_right _ (term_mono (by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right x hl)))
  have h₃ := Nat.mul_le_mul_right x hb
  rw [Nat.mul_assoc] at h₃
  have h₄ := Nat.mul_le_mul h₂ (Nat.mul_le_mul (Nat.le_refl (a (s*x))) (term_mono h₃))
  rw [←Nat.pow_two,←Nat.pow_two] at h₄
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n:=2)
    (positive (by omega : 0<x))) (positive (Nat.mul_pos (by omega : 0<t) (by omega : 0<x))))
  rw [←Nat.mul_assoc,←Nat.mul_pow,face_product he,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_right (a (t*x)) h₄)
  rw [←quot 2 (t*x)]
  have h₅ := Nat.mul_le_mul_right (a x*(Q 2 (t*x)*a (t*x))) h₀
  rw [Nat.pow_two (a x)]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₅ (Nat.le_of_eq (by ac_rfl)))


theorem Prior.interp_far_seven (h : Prior n) (hx : 1<x) (hn : 3*(7*x)<n)
    (he : Q 3 (7*x)=Q 3 x) :
    a (3*(7*x))^2 ≤ a (3*(7*x)-1)^2*Q 2 (4*x) :=
  h.interp_far_small hx (by decide) hn he (d:=2) (k:=5) (v:=9) (u:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem Prior.interp_far_thirteen (h : Prior n) (hx : 1<x) (hn : 3*(13*x)<n)
    (he : Q 3 (13*x)=Q 3 x) :
    a (3*(13*x))^2 ≤ a (3*(13*x)-1)^2*Q 2 (7*x) :=
  h.interp_far_small hx (by decide) hn he (d:=5) (k:=3) (v:=7) (u:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_far_small
#print axioms A211384Rounding.Prior.interp_far_seven
#print axioms A211384Rounding.Prior.interp_far_thirteen
