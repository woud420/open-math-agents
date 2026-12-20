import A211384Track22FiniteSevenOdd

/-!
# Both costs for the odd case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.seven_odd_upper (h : Prior n)
    (hp : IsPrime p) (hr : IsPrime r) (hs : IsPrime s) (ht : IsPrime t)
    (hl : 3≤p) (hi : p<r) (hj : r<s) (hk : s<t) (hu : t<u) (hv : u<v) (hw : v<w)
    (hx : 0<x) (hg : p*p<u)
    (hc : SevenCover p r s t u v w (r*(s*(t*(u*(v*(w*x)))))))
    (he : d=p*(r*(s*(t*(u*(v*(w*x))))))) (hn : d≤n) :
    RootCharge d ∧ 8*d*modulus d≤a (d-1)^3 := by
  have hm := h.seven_odd hp hr hs ht hl hi hj hk hu hv hw hx hg hc he hn
  have h₁ := Nat.mul_le_mul (by omega : 4≤r) (Nat.mul_le_mul (by omega : 5≤s)
    (Nat.mul_le_mul (by omega : 1≤u) (Nat.mul_le_mul (by omega : 1≤v)
      (Nat.mul_le_mul (by omega : 1≤w) hx))))
  have h₂ := Nat.mul_le_mul (by omega : 1≤u) (Nat.mul_le_mul (by omega : 1≤v)
    (Nat.mul_le_mul (by omega : 4≤r) (Nat.mul_le_mul (by omega : 5≤s)
      (Nat.mul_le_mul (by omega : 1≤t) hx))))
  have h₃ := Nat.mul_le_mul hi.le (Nat.mul_pos (by omega : 0<s) (Nat.mul_pos
    (by omega : 0<u) (Nat.mul_pos (by omega : 0<v) hx)))
  rw [Nat.mul_one] at h₃
  have h₄ : d≤(r*(s*(u*(v*(w*x)))))*(u*(v*(r*(s*(t*x))))) := by
    rw [he]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h₃) (Nat.le_of_eq (by ac_rfl))
  refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ (slot_root_aux (by omega) (by omega) h₄)) hm,?_⟩
  have h₅ := Nat.mul_le_mul (corner_linear (by omega : 15≤r*(s*(u*(v*(w*x))))))
    (corner_linear (by omega : 15≤u*(v*(r*(s*(t*x))))))
  have h₆ := Nat.mul_le_mul (by decide : 8≤3*3) h₄
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans h₆
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) h₅))) hm

end A211384Rounding
#print axioms A211384Rounding.Prior.seven_odd_upper
