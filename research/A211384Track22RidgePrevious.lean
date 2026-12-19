import A211384Track22RidgeDescent

/-!
# Comparing each side to the previous quotient at a passing test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem ridgeBound.previous {g T L : Nat}
    (h : ridgeBound x y k d (side x k g b) T L) (hk : 0<k) (hl : 0<L)
    (hb : 0<b) (ht : b≤t) (hv : w≤t)
    (hh : L≤T*(side x k g t*side y d g t*w)) :
    T*(k*(2*y))<L ∧ T*(2*x*d)<L := by
  have ha := (h.small hk hl hb ht rfl (Nat.le_trans hh
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv)))).1
  have hc : T*(k*(2*y))<L := by
    rcases Nat.lt_or_ge (side x k g b) (2*k) with h₁|h₁
    · apply h.2.2
      have hh' : side x k g t≤side x k g b := side_anti hb ht
      rcases ridge_small h₁ with h₂|h₂ <;> omega
    exact h.twice h₁
  refine ⟨hc,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ ?_) hc⟩
  rw [Nat.mul_assoc 2,Nat.mul_left_comm k]
  exact Nat.mul_le_mul_left _ h.1

theorem Test.oneSided_previous {r : Test} (h : r.oneSided b)
    (hk : 0<r.kp) (hd : 0<r.kq) (hl : 0<r.left) (hb : 0<b)
    (hf : r.fits b) (hr : r.fits r.value) :
    r.top*(r.kp*(2*r.xq))<r.left ∧ r.top*(2*r.xp*r.kq)<r.left := by
  have ht := Nat.le_max_left b r.value
  have hv := Nat.le_max_right b r.value
  have hh := Test.combine hr hf
  rcases h with h|h
  · exact ridgeBound.previous h hk hl hb ht hv hh
  unfold Test.fits at hh
  rw [Nat.mul_comm (side ..)] at hh
  rw [Nat.mul_comm r.kp (2*r.xq),Nat.mul_comm (2*r.xp) r.kq]
  exact (ridgeBound.previous h hd hl hb ht hv hh).symm

theorem ridge_row {U V T G : Nat}
    (ha : G≤2*T) (hb : V*w≤y) (he : x≤y)
    (hl : T*(k*(2*y))<G*(U*V*w+x)) :
    k≤U := by
  have hh := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_right _ ha)
  rw [show T*(k*(2*y))=2*T*(k*y) by ac_rfl,Nat.mul_assoc U] at hh
  have hi := Nat.lt_of_mul_lt_mul_left hh
  apply Nat.le_of_not_lt
  intro ht
  have hh' := Nat.mul_le_mul_right y (show U+1≤k from ht)
  rw [Nat.succ_mul] at hh'
  have := Nat.mul_le_mul_left U hb
  omega

end A211384Rounding
#print axioms A211384Rounding.ridgeBound.previous
#print axioms A211384Rounding.Test.oneSided_previous
#print axioms A211384Rounding.ridge_row
