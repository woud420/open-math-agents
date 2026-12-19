import A211384Track22EndEither

/-!
# Moving the initial two factors to the interval before an odd jump
-/
namespace A211384Rounding

variable {q r s k m x y n : Nat}

theorem Prior.interp_move (h : Prior n) (hk : 0<k) (hx : 1<x) (hy : 0<y)
    (hi : ¬2∣k ∨ ¬2∣y) (hn : k*(y*x)<n) :
    Q k x*a (y*x)≤a (k*(y*x)) := by
  have hh := Nat.mul_le_mul_right (a (y*x)) (h.row hk hy hx hi hn)
  rwa [quot] at hh

theorem Prior.interp_split_low (h : Prior n) (hx : 1<x) (hq : 0<q)
    (hs : 0<s) (ho : ¬2∣s) (hk : 0<k) (hn : r*(s*x)<n)
    (hl : 3*(k*s+q)≤r*s) :
    Q k x*Q 3 (q*x)*a (s*x) ≤ a (r*(s*x)-1) := by
  obtain ⟨i,hi,hi',hj⟩ := ceil_mul hq (Nat.mul_pos hk hs)
  have ht := Nat.mul_lt_mul_of_pos_right
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj (by decide : 0<3)) hl)
    (by omega : 0<x)
  rw [Nat.mul_assoc 3,Nat.mul_assoc i,Nat.mul_assoc r] at ht
  have hu := Nat.mul_le_mul_right x hi'
  rw [Nat.mul_assoc,Nat.mul_assoc] at hu
  have he := h.interp_move hk hx hs (.inr ho) (by omega)
  have hv := h.interp_move (by decide : 0<3)
    (Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left x hq)) hi (.inl (by decide)) (by omega)
  rw [Nat.mul_comm (Q k x),Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans he (term_mono hu)))
    (Nat.le_trans hv (term_mono (by omega)))

theorem interp_odd_near (hx : 0<x) (hy : 0<y) :
    ∃ i, 0<i ∧ ¬2∣i ∧ y≤i*x ∧ i*x<y+2*x := by
  obtain ⟨i,hi,hl,hu⟩ := ceil_mul hx hy
  by_cases he : 2∣i
  · exact ⟨i+1,by omega,by omega,by rw [Nat.succ_mul];omega,by rw [Nat.succ_mul];omega⟩
  exact ⟨i,hi,he,hl,by omega⟩

theorem Prior.interp_split_high (h : Prior (2*q*(r*(s*x)))) (hx : 1<x) (hq : 0<q)
    (hs : 0<s) (hk : 0<k) (hm : 0<m) (ho : ¬2∣m)
    (hu : 4*(m*((s+2)*q)+2*k)≤2*q*(r*s)) :
    Q 4 (k*x)*Q m (3*(q*x))*a (s*(q*x)) ≤ a (2*q*(r*(s*x))) := by
  obtain ⟨i,hi,hi',hj⟩ := ceil_mul (by decide : 0<3) hs
  obtain ⟨j,hj',hv,h₁,h₂⟩ := interp_odd_near hk
    (Nat.mul_pos hm (Nat.mul_pos (Nat.mul_pos hi (by decide : 0<3)) hq))
  have h₃ := Nat.mul_le_mul_left m (Nat.mul_le_mul_right q (by omega : i*3≤s+2))
  have h₄ := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (by omega : j*k<m*((s+2)*q)+2*k) (by decide : 0<4)) hu)
    (by omega : 0<x)
  rw [Nat.mul_assoc 4,Nat.mul_assoc j,Nat.mul_assoc (2*q),Nat.mul_assoc r] at h₄
  have h₅ := Nat.mul_le_mul_right x h₁
  rw [Nat.mul_assoc m,Nat.mul_assoc (i*3),Nat.mul_assoc i,Nat.mul_assoc j] at h₅
  have h₆ := h.interp_move hm (by have := Nat.le_mul_of_pos_left x hq;omega : 1<3*(q*x))
    hi (.inl ho) (by omega)
  have h₇ := h.interp_move (by decide : 0<4)
    (Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left x hk)) hj' (.inr hv) h₄
  have h₈ := Nat.mul_le_mul_right (q*x) hi'
  rw [Nat.mul_assoc] at h₈
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono h₈)) (Nat.le_trans h₆ (term_mono h₅))))
    (Nat.le_trans h₇ (term_mono (Nat.le_of_lt h₄)))

end A211384Rounding
#print axioms A211384Rounding.Prior.interp_move
#print axioms A211384Rounding.Prior.interp_split_low
#print axioms A211384Rounding.interp_odd_near
#print axioms A211384Rounding.Prior.interp_split_high
