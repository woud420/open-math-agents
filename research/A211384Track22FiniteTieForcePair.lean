import A211384Track22FiniteTieForcePush

/-!
# Any two deletion quotients leave room for the budget at a reduced endpoint
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_pair_offset (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hi : Removed p x i) (hj : Removed p x j)
    (hl : j< i) (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v) (hn : v<n) :
    ∃ y, 0<y ∧ y<n ∧ x≤(2*p+1)^8*y ∧ a x*(Q p i*(Q p j*a y))≤a u*a v := by
  have hp' := hp.1.large
  have hm := Nat.mul_le_mul_right x hp'
  have hi' := hp.large hs hx hi
  have hj' := hp.large hs hx hj
  have h₁ := hi.lt hx
  have h₂ := (hp.fit hs hx hi hv).2.1
  by_cases he : x≤(2*p+1)^8*j
  · exact ⟨j,by omega,by omega,he,h.tie_pair_both hp hx hi hj hl hu hv hn⟩
  obtain ⟨y,hy,hs',ht⟩ := tie_shift_cut hp' (by omega) (by omega : (2*p+1)^8*j<x)
  have h₃ := Nat.le_mul_of_pos_left y (by omega : 0<3*p)
  have h₄ := Nat.le_mul_of_pos_left (3*p*y) (by omega : 0<3*p)
  have h₅ := h.tie_push hp' (by omega : 1<j) hy (by omega)
  refine ⟨y,by omega,by omega,hs',Nat.mul_le_mul (term_mono (by omega)) ?_⟩
  apply Nat.le_trans (Nat.mul_le_mul_left _ h₅)
  by_cases hi'' : i≤3*p*y
  · exact Nat.le_trans (h.tie_push hp' (by omega) hi'' (by omega))
      (term_mono (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (by omega : 3*p*y≤ i)))
    (by rw [quot];exact term_mono h₂)

theorem Prior.tie_single_offset (h : Prior n) (hp : TieLeast p (p*x))
    (hx : 0<x) (hs : SmallFour (p*x)) (hi : Removed p x i)
    (hu : p*x≤2*u) (hv : 5*(p*x)≤6*v) (hn : v<n) :
    ∃ y, 0<y ∧ y<n ∧ x≤(2*p+1)^8*y ∧ a x*(Q p i*a y)≤a u*a v := by
  have hp' := hp.1.large
  have hm := Nat.mul_le_mul_right x hp'
  have hi' := hp.large hs hx hi
  have h₁ := hi.lt hx
  have h₂ := (hp.fit hs hx hi hv).2.1
  by_cases he : x≤(2*p+1)^8*i
  · exact ⟨i,by omega,by omega,he,Nat.mul_le_mul (term_mono (by omega))
      (by rw [quot];exact term_mono h₂)⟩
  obtain ⟨y,hy,hs',ht⟩ := tie_shift_cut hp' (by omega) (by omega : (2*p+1)^8*i<x)
  have h₃ := Nat.le_mul_of_pos_left y (by omega : 0<3*p)
  have h₄ := Nat.le_mul_of_pos_left (3*p*y) (by omega : 0<3*p)
  exact ⟨y,by omega,by omega,hs',Nat.mul_le_mul (term_mono (by omega))
    (Nat.le_trans (h.tie_push hp' (by omega) hy (by omega)) (term_mono (by omega)))⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_pair_offset
#print axioms A211384Rounding.Prior.tie_single_offset
