import A211384Track22FiniteCofaceForwardFront

/-!
# A fourth power bound in a short interval for even indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem forward_short_fee (ht : TieLeast 2 (2*x)) (hx : 0<x) (hd : 3*(2*x)≤4*w)
    (hl : ∀ i∈l, Removed 2 x i) :
    fee 2 l*(l.map a).prod≤a w^l.length := by
  induction l with
  | nil => simp [fee_nil]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    have hi' := ht.removed_top hx hi
    have hv : Q 2 i*a i≤a w := by rw [quot];exact term_mono (by omega)
    rw [fee_cons,List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ']
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul hv (ih hl))

theorem Prior.forward_even_fee (h : Prior n) (hw : w<n) (ht : TieLeast 2 (2*x))
    (hs : SmallFour (2*x)) (hx : 0<x) (hd : 3*(2*x)≤4*w)
    (hl : ∀ i∈l, Removed 2 x i) (ho : l.Pairwise (· > ·)) (hc : l.length≤6) :
    (fee 2 l*a x)^2*a (Nat.sqrt (2*x))^2≤a w^8 := by
  have hx' : a x≤a w := term_mono (by omega)
  have hv : 0<Nat.sqrt (2*x) := Nat.le_sqrt.mpr (by omega)
  have hr : a (Nat.sqrt (2*x))≤a w := by
    apply term_mono
    have := Nat.sqrt_le (2*x)
    by_contra! hh
    have := Nat.mul_le_mul (by omega : 2≤Nat.sqrt (2*x)) hh.le
    omega
  by_cases hm : l.length≤2
  · have ha := List.prod_pos (show ∀ y∈l.map a,0<y by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
      exact positive (Nat.pos_of_dvd_of_pos (hl _ hi).dvd hx))
    have hh := le_trans (Nat.le_mul_of_pos_right _ ha) (forward_short_fee ht hx hd hl)
    have hh' := le_trans hh (Nat.pow_le_pow_right (positive (by omega : 0<w)) hm)
    exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul hh' hx') 2)
      (Nat.pow_le_pow_left hr 2)) (le_of_eq (by ring))
  obtain ⟨i,j,k,e,hi,hj,hk,hij,hjk,ho',hl',rfl⟩ := forward_six_split ht hx ho hl (by omega)
  have hh := h.forward_even_tail hw ht hs hx hd hl' ho' (by simp at hc ⊢;omega)
  have hf := h.forward_front hw ht hx hd hi hj hk hij hjk
  have hf' := le_trans (Nat.le_mul_of_pos_right _ (positive
    (Nat.pos_of_dvd_of_pos hk.dvd hx))) hf
  have hu := Nat.pow_le_pow_right (positive hv) (by decide : 2≤3)
  rw [fee_cons] at hh
  rw [fee_cons,fee_cons,fee_cons]
  exact le_trans (le_of_eq (by ring)) (le_trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul hf' hx') 2)
      (le_trans (Nat.mul_le_mul_left _ hu) hh)) (le_of_eq (by ring)))

end A211384Rounding
#print axioms A211384Rounding.forward_short_fee
#print axioms A211384Rounding.Prior.forward_even_fee
