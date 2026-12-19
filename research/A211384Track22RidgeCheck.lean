import A211384Track22RidgeBound

/-!
# The original inequality under the single-side estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem ridgeBound.one {T L g : Nat}
    (h : ridgeBound x y k d (side x k g b) T L)
    (hk : 0<k) (hl : 0<L) (hb : 0<b) (ht : b≤t) (hv : w≤t)
    (hh : L≤T*(side x k g t*side y d g t*w)) :
    L≤T*(k*d*w) ∧ 2*y<d*w ∧ 2*x<k*w := by
  obtain ⟨hu,hv'⟩ := h.small hk hl hb ht rfl (Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hv)))
  have he := Nat.le_trans hh (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right w (Nat.mul_le_mul (Nat.le_of_eq hu) hv')))
  have hc : T*(k*(2*y))<L := by
    rcases Nat.lt_or_ge (side x k g b) (2*k) with ha|ha
    · apply h.2.2
      have hh' : side x k g t≤side x k g b := side_anti hb ht
      rcases ridge_small ha with h₂|h₂ <;> omega
    exact h.twice ha
  have hh' := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hc he)
  rw [Nat.mul_assoc k d] at hh'
  have h₁ := Nat.lt_of_mul_lt_mul_left hh'
  have h₂ := Nat.le_trans (Nat.le_of_eq (by ac_rfl : 2*x*d=2*(x*d)))
    (Nat.mul_le_mul_left _ h.1)
  rw [Nat.mul_left_comm] at h₂
  rw [show k*(d*w)=k*w*d by ac_rfl] at hh'
  exact ⟨he,h₁,Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt h₂ hh')⟩

def Test.oneSided (r : Test) (b : Nat) :=
  ridgeBound r.xp r.xq r.kp r.kq (r.first b) r.top r.left ∨
    ridgeBound r.xq r.xp r.kq r.kp (r.second b) r.top r.left

theorem Test.oneSided_both {r : Test} (h : r.oneSided b)
    (hk : 0<r.kp) (hd : 0<r.kq) (hl : 0<r.left) (hb : 0<b)
    (hf : r.fits b) (hr : r.fits r.value) :
    r.left≤r.top*(r.kp*r.kq*r.value) ∧ 2*r.xp<r.kp*r.value ∧ 2*r.xq<r.kq*r.value := by
  have ht := Nat.le_max_left b r.value
  have hv := Nat.le_max_right b r.value
  have hh := Test.combine hr hf
  rcases h with h|h
  · obtain ⟨he,h₁,h₂⟩ := ridgeBound.one h hk hl hb ht hv hh
    exact ⟨he,h₂,h₁⟩
  unfold Test.fits at hh
  rw [Nat.mul_comm (side ..)] at hh
  rw [Nat.mul_comm r.kp r.kq]
  exact ridgeBound.one h hd hl hb ht hv hh

end A211384Rounding
#print axioms A211384Rounding.ridgeBound.one
#print axioms A211384Rounding.Test.oneSided_both
