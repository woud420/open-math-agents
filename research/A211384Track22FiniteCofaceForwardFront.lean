import A211384Track22FiniteCofaceForwardEven

/-!
# Pairing the first and third binary deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.forward_front (h : Prior n) (hw : w<n) (ht : TieLeast 2 (2*x))
    (hx : 0<x) (hd : 3*(2*x)≤4*w) (hi : Removed 2 x i)
    (hj : Removed 2 x j) (hk : Removed 2 x k) (hij : j< i) (hjk : k<j) :
    Q 2 i*Q 2 k*a k≤a w := by
  obtain ⟨r,s,t,u,hr,hs,ht',h₁,h₂,h₃,hu,hx',hi',hj',hk'⟩ :=
    delete_triple ht hx hi hj hk hij hjk
  have hr' := odd_prime_not_even hr (by omega)
  have hs' := odd_prime_not_even hs (by omega)
  have ht₀ := odd_prime_not_even ht' (by omega)
  have ht₁ : t≠9 := by rintro rfl;have := ht'.factors 3 (by decide);omega
  have hs₀ := Nat.mul_pos (by omega : 0<s) hu
  rw [hx',Nat.mul_left_comm s t] at hd
  rw [hi',hk',Nat.mul_left_comm s t]
  exact h.half_pair (by omega) (by omega) (by omega) (by omega) hr' hs₀ (by omega) hw

theorem forward_six_split {l : List Nat} (ht : TieLeast 2 (2*x))
    (hx : 0<x) (ho : l.Pairwise (· > ·)) (hl : ∀ i∈l, Removed 2 x i)
    (hm : 3≤l.length) :
    ∃ i j k, ∃ e : List Nat, Removed 2 x i ∧ Removed 2 x j ∧ Removed 2 x k ∧
      j< i ∧ k<j ∧ (j::e).Pairwise (· > ·) ∧
      (∀ y∈j::e, Removed 2 x y ∧ 5*y≤x) ∧ l=i::j::k::e := by
  obtain ⟨i,j,k,e,hi,hj,hk,h₁,h₂,ho',hl',rfl⟩ := delete_three_left ho hl hm
  obtain ⟨r,s,t,u,hr,hs,_,h₃,h₄,_,_,hx',_,hj',_⟩ := delete_triple ht hx hi hj hk h₁ h₂
  have hs' := odd_prime_not_even hs (by omega)
  have hv : 5*j≤x := by
    rw [hj',hx',Nat.mul_left_comm r s]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨i,j,k,e,hi,hj,hk,h₁,h₂,List.pairwise_cons.mpr
    ⟨fun y hy=>lt_trans (hl' y hy).2 h₂,ho'⟩,?_,rfl⟩
  exact List.forall_mem_cons.mpr ⟨⟨hj,hv⟩,fun y hy=>⟨(hl' y hy).1,by have := (hl' y hy).2;omega⟩⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_front
#print axioms A211384Rounding.forward_six_split
