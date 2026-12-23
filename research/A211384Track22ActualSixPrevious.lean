import A211384Track22ActualSixEnd

/-!
# The exceptional preceding quotient forces a short terminal interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem FirstTilt.six_extra (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1)) :
    Q 2 (3*z-1) = Q 2 z+1 ∧ Q 3 z = 2*Q 2 z ∧
    Q 2 z = Q 2 (3*z)+1 ∧ a (3*z)=2*a (2*z) := by
  obtain ⟨he,hr⟩ := (h.six_pre_level hp hz hu.le).resolve_left (by omega)
  have hv := h.six_options hp hu.le
  have hh := Nat.mul_le_mul_right (a z) hr.le
  have ht := Nat.mul_le_mul_right (a z) hr.ge
  rw [quot,Nat.mul_assoc,quot] at hh ht
  exact ⟨he,hr,by omega,by omega⟩

theorem FirstTilt.six_slack (h : FirstTilt n z (2*z) (3*z)) (hp : z.Prime)
    (hz : 150 ≤ z) (hu : Q 2 z < Q 2 (3*z-1)) :
    ∃ r, a (3*z-1)+4*a z=a (3*z)+r ∧
      a n-a (n-2)+(Q 2 z+1)*r=4*a z ∧ (Q 2 z+1)*r < 4*a z := by
  have hn := h.six_eq
  obtain ⟨he,hr,hd,ha⟩ := h.six_extra hp hz hu
  have hl := Nat.mul_le_mul_right (a z) (six_price hp).1
  rw [pitch (by decide : 1 < 3) hp.pos] at hl
  have hs := step_le (show 3 ≤ 3*z by omega)
  let r := a (3*z-1)+4*a z-a (3*z)
  have hh : a (3*z-1)+4*a z=a (3*z)+r := by unfold r;omega
  have h₁ := congrArg ((Q 2 z+1)*·) hh
  have h₂ := quot 2 (3*z-1)
  have h₃ := quot 2 (3*z)
  have h₄ := quot 2 z
  rw [he,show 2*(3*z-1)=n-2 by omega] at h₂
  rw [show 2*(3*z)=n by omega] at h₃
  rw [Nat.mul_add,Nat.mul_add (Q 2 z+1) (a (3*z)),h₂,
    Nat.add_mul (Q 2 z) 1 (4*a z),Nat.mul_left_comm (Q 2 z) 4,h₄,Nat.one_mul,
    Nat.add_mul,Nat.one_mul,show Q 2 z*a (3*z) = a n+a (3*z) by
      rw [hd,Nat.add_mul,Nat.one_mul,h₃]] at h₁
  have := gap (show n-2 ≤ n by omega)
  exact ⟨r,hh,by omega,by omega⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.FirstTilt.six_extra
#print axioms A211384Rounding.LastFall.FirstTilt.six_slack
