import A211384Track22FiniteCofaceRoute

/-!
# Descent from a missing pair of first occurrences or an underfunded block
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem face_route_descent (h : Peak p q z) (hz : 27≤z) (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (ht : IsPrime t)
    (he : n+k+1=(requirement p q z).factorization t)
    (hd : ¬FaceRoute p q z t n k 1) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.test_descent (by omega) hc
  intro hf
  obtain ⟨hx,ha,hb⟩ := h.step_resets (by omega) (by omega) hs hf
  have hp := h.pair.left
  have hq := h.pair.right
  have hh := face_debt_left hp.large (Nat.zero_lt_of_lt hq.large) (Nat.zero_lt_of_lt h.base) 1 t
  have hw := face_debt_left hq.large (Nat.zero_lt_of_lt hp.large) (Nat.zero_lt_of_lt h.base) 1 t
  rw [need_symm q p] at hw
  have hr (d : Nat) : residual d 1=d := by simp [residual]
  rw [hr] at hh hw
  obtain ⟨i,hi⟩ := face_mark_exists hp h.base hx ha ht (n:=n) (by omega)
  obtain ⟨j,hj⟩ := face_mark_exists hq h.base hx hb ht (n:=k) (by omega)
  exact hd (h.face_route ht Nat.zero_lt_one he hi hi hj hj)

end A211384Rounding
#print axioms A211384Rounding.face_route_descent
