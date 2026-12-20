import A211384Track22FiniteTieWeightedOdd

/-!
# Uniform polynomial bounds for three odd deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_weight_special (h : Prior n)
    (hu : 11≤u) (hy : 0<y) (hn : 3*(u*y)<n) (hl : TiePaid n (30*(u*y)) x) :
    Q 2 (15*y)*(Q 2 (15*x)*(6*(30*(u*y))^2))≤a (3*(u*y)) := by
  have hv := Nat.mul_le_mul_right y hu
  by_cases hh : u≤80000
  · have h₁ := Nat.mul_le_mul_right y hh
    have h₂ := hl.1.1 _ (by omega : 30*(u*y)≤160000*(15*y)) (by omega)
    have h₃ := Nat.mul_le_mul_left (Q 2 (15*y)) h₂
    rw [quot] at h₃
    exact Nat.le_trans h₃ (term_mono (by omega))
  let b := (u-10)/20*2+1
  have hb : 0<b ∧ ¬2∣b ∧ 10*b≤u ∧ u≤30*b := by unfold b;omega
  have h₁ := Nat.mul_le_mul_right y hb.2.2.1
  have h₂ := Nat.mul_le_mul_right y hb.2.2.2
  rw [Nat.mul_assoc] at h₁ h₂
  have h₃ := hl.1.1 _ (by rw [Nat.mul_left_comm b];omega :
    30*(u*y)≤160000*(b*(15*y))) (by rw [Nat.mul_left_comm b];omega)
  have h₄ := h.scale twoPrime (by omega : 1<15*y) hb.1 (.inr hb.2.1)
    (by rw [Nat.mul_left_comm b];omega)
  have h₅ := Nat.mul_le_mul h₄ h₃
  rw [quot] at h₅
  exact Nat.le_trans h₅ (term_mono (by rw [Nat.mul_left_comm b];omega))

theorem Prior.tie_weight_fee (h : Prior n)
    (hr : IsPrime r) (hs : IsPrime s) (hu : IsPrime u)
    (hf : 3≤r) (hi : r<s) (hj : s<u) (hv : 11≤u) (hy : 0<y)
    (hn : v<n) (hl : TiePaid n (2*(r*(s*(u*y)))) x) (hd : 5*(2*(r*(s*(u*y))))≤6*v) :
    Q 2 (s*(u*y))*Q 2 (r*(u*y))*Q 2 (r*(s*y))*(Q 2 (15*x)*(6*(2*(r*(s*(u*y))))^2))≤
      a v := by
  by_cases he : r≠3 ∨ s≠5
  · exact h.tie_weight_odd hr hs hu hf hi hj hv hy hn hl hd he
  obtain ⟨rfl,rfl⟩ := (by omega : r=3 ∧ s=5)
  have ha := h.tie_weight_special hv hy (by omega) (hl.mono (by omega))
  have hb := h.five_pair (by decide : 1<3) (by decide : 3<5)
    (Nat.mul_pos (by omega : 0<u) hy)
    (by have := Nat.mul_le_mul hv hy;omega : 4*(5*(u*y))+6≤v) (by omega) hn
  rw [Nat.mul_assoc (Q .. * _),show 3*(5*y)=15*y by omega,
    show 2*(3*(5*(u*y)))=30*(u*y) by omega]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha) hb

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_weight_special
#print axioms A211384Rounding.Prior.tie_weight_fee
