import A211384Track22FiniteShareBinary

/-!
# Removing an arbitrary common factor from a binary rounding test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem TieGap.binary (h : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x)
    (hn : x≤n) (hc : ¬IsPrime x) (hl : ∀ i∈l, Removed 2 x i)
    (ho : l.Pairwise (· > ·)) (he : ¬TieCluster x l) :
    fee 2 l*c≤a (x-1) := by
  have hd : 2*x≤(x-1)^6 := by
    have h₁ := Nat.mul_le_mul_left (x-1) (by omega : 3≤x-1)
    have h₂ := Nat.pow_le_pow_right (by omega : 0<x-1) (by decide : 2≤6)
    rw [Nat.pow_two] at h₂
    omega
  have hv := fun i hi=>(hl i hi).share_bounds (by omega) hc
  have ht : TieSparse 2 l := by
    intro d hd i hi j hj hu hv hw
    have hh' : 6*i≤d := Nat.le_of_not_lt
      (fun ha=>he (.inr ⟨d,hd,i,hi,j,hj,hu,hv,hw,ha⟩))
    rw [show tieStride 2=3 by decide]
    omega
  have hr : ∀ i∈l, ∀ j∈l, j< i → i<2*j →
      a 1*(Q 2 i*(Q 2 j*a j))≤a 1*a (x-1) := by
    intro i hi j hj hs hs'
    exact Nat.mul_le_mul_left _ (hh.share_pair (by omega) (hl i hi) (hl j hj) hs hs' hn
      (fun h₁=>he (.inl ⟨i,hi,j,hj,h₁⟩)))
  have ht' := h.both hh twoPrime (by omega : x-1<n) hd
    (fun i hi=>⟨(hv i hi).1,(hv i hi).2.2⟩) (tie_remove_order (by omega) ho hl) ht
    (fun i hi=>(hv i hi).2.1) hr (Nat.le_refl _)
  exact Nat.le_of_mul_le_mul_left ht' (positive (by decide : 0<1))

theorem TieFree.binary {l : List Nat} (h : TieFree 2 x b (K 2 (q*x)*j) l)
    (hh : Prior n) (hx : 6≤x) (hn : x≤n) (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (hq : 1<q) (hb : 0<b) (hj : 0<j) (hu : a (x-1)<k*tieShare 2 q x)
    (hg : TieGap n (2*x) (k*(j*b^(x.log2+1)))) : TieCluster x l := by
  have hp := h.share twoPrime hq (by omega) hm
  have hr := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hj (Nat.pow_pos hb))
    (fee_pos (by decide : 0<2) (by omega : 0<x) h.deleted)) hp
  by_contra! he
  have ht := hg.binary hh hx hn hc h.deleted h.sorted he
  exact Nat.not_lt_of_ge ht (Nat.lt_of_lt_of_le hu (Nat.le_trans
    (Nat.mul_le_mul_left _ hr) (Nat.le_of_eq (by ac_rfl))))

end A211384Rounding
#print axioms A211384Rounding.TieGap.binary
#print axioms A211384Rounding.TieFree.binary
