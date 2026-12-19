import A211384Track22TriGain

/-!
# Two disjoint doubling intervals in a short final gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem tri_close_places (hx : 10000≤x) (ht : 10*x≤t) (hy : 2*t≤y)
    (hw : 40*y≤(y-2*t)*x) :
    ∃ k m u v, ¬2∣k ∧ ¬2∣m ∧ 0<k ∧ 0<m ∧
      51*x≤100*u ∧ 100*u≤65*x ∧ 51*x≤100*v ∧ 100*v≤65*x ∧
      t≤k*u ∧ 2*(k*u)≤m*v ∧ m*v≤y := by
  obtain ⟨k,hk,ho,h₁,h₂⟩ := odd_above (by omega : 0<10*x) (by omega : 0<16*t)
  obtain ⟨m,hm,ho',h₃,h₄⟩ := odd_above (by omega : 0<10*x) (by omega : 0<16*y)
  rw [Nat.mul_left_comm k 10] at h₁ h₂
  rw [Nat.mul_left_comm m 10] at h₃ h₄
  obtain ⟨u,_,hu,hu'⟩ := ceil_mul hk (by omega : 0<t)
  let v := y/m
  have hv : m*v≤y ∧ y<m*v+m := by
    unfold v
    have hl := Nat.div_add_mod y m
    have hr := Nat.mod_lt y hm
    omega
  rw [Nat.mul_comm u] at hu hu'
  have hi := Nat.mul_le_mul_left k hx
  have hj := Nat.mul_le_mul_left m hx
  rw [Nat.mul_comm k 10000] at hi
  rw [Nat.mul_comm m 10000] at hj
  have he : 2*k+m≤y-2*t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<x)
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  refine ⟨k,m,u,v,ho,ho',hk,hm,?_,?_,?_,?_,hu,by omega,hv.1⟩
  · apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_left_comm k 51,Nat.mul_left_comm k 100]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hk
    rw [Nat.mul_left_comm k 65,Nat.mul_left_comm k 100]
    omega
  · apply Nat.le_of_mul_le_mul_left _ hm
    rw [Nat.mul_left_comm m 51,Nat.mul_left_comm m 100]
    omega
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm m 65,Nat.mul_left_comm m 100]
  omega

theorem tri_disjoint (hi : t≤i) (hj : 2*i≤j) (hy : j≤y) :
    Q 2 j*Q 2 i*a t≤a (2*y) := by
  have he := Nat.mul_le_mul_left (Q 2 i) (term_mono hi)
  rw [quot] at he
  have hh := Nat.mul_le_mul_left (Q 2 j) (Nat.le_trans he (term_mono hj))
  rw [quot] at hh
  rw [Nat.mul_assoc]
  exact Nat.le_trans hh (term_mono (by omega))

theorem Prior.tri_close_left (h : Prior n) (hd : 1<d) (hx : 1000*d≤w) (hh : 10000≤w)
    (hl : 21*w≤10*x) (ht : 10*x≤t) (hy : 2*t≤y)
    (hw : 40*y≤(y-2*t)*x) (hn : 2*y<n) (hc : Q 2 w≤b) (hf : Q 2 x≤b) :
    Q 2 d^4*a t≤b^4*a (2*y) := by
  obtain ⟨ha,_⟩ := h.tri_band hd hx hh hl (by omega) hc hf
  obtain ⟨k,m,u,v,hk,hm,hi,hj,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := tri_close_places (by omega) ht hy hw
  have he := h.scale twoPrime (by omega : 1<u) hi (.inr hk) (by omega)
  have hr := h.scale twoPrime (by omega : 1<v) hj (.inr hm) (by omega)
  have hs := Nat.mul_le_mul (Nat.le_trans (ha v h₃ h₄) (Nat.mul_le_mul_left _ hr))
    (Nat.le_trans (ha u h₁ h₂) (Nat.mul_le_mul_left _ he))
  rw [←Nat.pow_add,Nat.mul_mul_mul_comm,←Nat.pow_add] at hs
  apply Nat.le_trans (Nat.mul_le_mul_right (a t) hs)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (tri_disjoint h₅ h₆ h₇)

end A211384Rounding
#print axioms A211384Rounding.tri_close_places
#print axioms A211384Rounding.tri_disjoint
#print axioms A211384Rounding.Prior.tri_close_left
