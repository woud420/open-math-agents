import A211384Track22FourOddPlan

/-!
# Using one common doubling quotient for all the paired factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fo_pair_place (hx : 90*d≤x) (ht : 2*x+5*d≤t) (hg : t+10*d≤3*x ∨ 3*x+8*d≤t) (hd : 1<d) :
    ∃ j u, 0<j ∧ 2*x+4*d≤3*u ∧ 4*u≤3*x ∧ t≤2*(j*u) ∧ 3*(j*u)≤2*t := by
  let v := (2*x+4*d+2)/3
  have hv : 2*x+4*d≤3*v ∧ 3*v≤2*x+4*d+2 := by unfold v; omega
  by_cases ha : t≤4*v
  · exact ⟨2,v,by decide,hv.1,by omega,by omega,by omega⟩
  by_cases hb : t≤3*x
  · let u := (t+3)/4
    have hu : t≤4*u ∧ 4*u≤t+3 := by unfold u;omega
    exact ⟨2,u,by decide,by omega,by omega,by omega,by omega⟩
  by_cases he : t≤6*v
  · exact ⟨3,v,by decide,hv.1,by omega,by omega,by omega⟩
  obtain ⟨i,hi,h₁,h₂⟩ := ceil_mul (by omega : 0<2*v) (by omega : 0<t)
  rw [Nat.mul_left_comm i 2] at h₁ h₂
  exact ⟨i,v,hi,hv.1,by omega,h₁,by omega⟩

theorem Prior.fo_pair_fit (h : Prior n) (hy : 1<y) (hd : 1<d)
    (hx : 90*d≤x) (ht : 2*x+5*d≤t) (hg : t+10*d≤3*x ∨ 3*x+8*d≤t) (hs : 8*y≤x)
    (hn : 2*t<n) (ha : Q 2 x≤b) (hb : Q 2 t≤b) :
    ∃ w, 1<w ∧ 3*w≤2*t ∧ Q 2 d*Q 2 y≤b^2*Q 2 w := by
  obtain ⟨j,u,hj,h₁,h₂,h₃,h₄⟩ := fo_pair_place hx ht hg hd
  obtain ⟨i,hi,ho,h₅,h₆⟩ := odd_above (by omega : 0<y) (by omega : 0<u)
  obtain ⟨k,hk,ho',h₇,h₈⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have h₉ := h.scale twoPrime hy hi (.inr ho) (by omega)
  have h₀ := h.scale twoPrime hd hk (.inr ho') (by omega)
  have hu := Nat.le_trans (Nat.mul_le_mul h₀ h₉) (tri_overlap (by omega) h₅ (by omega)
    h₇ (by omega : 2*(k*d)≤3*u) ha)
  have hv := h.fo_compress (by omega : 1<u) (by decide) hj (.inl (by decide))
    (Nat.le_refl _) h₄ h₃ hn hb
  refine ⟨j*u,by omega,h₄,?_⟩
  rw [Nat.pow_two,Nat.mul_assoc]
  exact Nat.le_trans hu (Nat.mul_le_mul_left _ hv)

end A211384Rounding
#print axioms A211384Rounding.fo_pair_place
#print axioms A211384Rounding.Prior.fo_pair_fit
