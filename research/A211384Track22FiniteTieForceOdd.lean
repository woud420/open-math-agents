import A211384Track22FiniteTieForceDouble

/-!
# An overlapping odd deletion can be charged twice using both endpoints
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_odd_same (h : Prior n) (hp : 11≤p) (hr : p<r)
    (hh : 5*r<6*p) (hi : 1< i)
    (hu : p*(r*i)≤2*u) (hw : 5*(p*(r*i))≤6*w) (hn : w<n) :
    a (r*i)*(Q p i*(Q p i*a i))≤a u*a w := by
  obtain ⟨z,hz,hz',h₁,h₂⟩ := tie_odd_pair_scale hp hr hh
  have h₃ := Nat.mul_le_mul_right i h₁
  have h₄ := Nat.mul_le_mul_right i h₂
  rw [Nat.mul_assoc] at h₃
  rw [show 6*(3*(z*z))*i=6*(z*(z*(3*i))) by ring,Nat.mul_assoc 5,Nat.mul_assoc p] at h₄
  have h₅ := h.product hz hz (by omega : 1<3*i) (.inl hz') (by omega)
  rw [Nat.mul_left_comm 3 z] at h₃
  have h₆ := Nat.mul_le_mul_right i hr.le
  have h₇ := Nat.le_trans (Nat.mul_le_mul
    (term_mono (by omega : r*i≤z*(3*i))) (term_mono (by omega : p*i≤z*(3*i))))
    (Nat.le_trans h₅ (Nat.mul_le_mul_right _ (term_mono (by omega : z*(z*(3*i))≤w))))
  have h₈ := Nat.mul_le_mul_left p (Nat.mul_le_mul_right i (by omega : 6≤r))
  rw [show p*(6*i)=2*(3*(p*i)) by ring] at h₈
  have h₉ := h.product (by decide : 0<3) (by omega : 0<p) (by omega : 1< i)
    (.inl (by decide)) (by omega)
  have ha := Nat.le_trans (Nat.mul_le_mul_left (a (3*i))
    (term_mono (Nat.mul_le_mul_left p (Nat.le_refl i))))
    (Nat.le_trans h₉ (Nat.mul_le_mul_right _ (term_mono (by omega : 3*(p*i)≤u))))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0< i))
  rw [quot,Nat.mul_assoc (a (r*i)),Nat.mul_assoc (Q p i),Nat.mul_comm (a (p*i)),
    ←Nat.mul_assoc (Q p i),quot]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_right (a (p*i)) h₇)
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul_left (a w) ha)
      (Nat.le_of_eq (by ac_rfl)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_odd_same
