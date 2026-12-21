import A211384Track22FiniteGreedyOriginEdgeShift

/-!
# A failure of the private multiplier comparison can be paid only by an overlap involving the uppermost layer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

theorem origin_edge_fall {A B C L H W R : Nat}
    (ha : 0<A) (hc : 0<C) (hr : 0<R) (hl : 0<L)
    (hw : W*(C*A) < B*B) (h₁ : B∣L*A) (h₂ : H*B∣R*C) :
    W*H < R*L := by
  have hx := Nat.le_of_dvd (Nat.mul_pos hl ha) h₁
  have hy := Nat.le_of_dvd (Nat.mul_pos hr hc) h₂
  apply Nat.lt_of_mul_lt_mul_right (a:=B*A)
  apply lt_of_le_of_lt _ (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hw hr) _)
  · convert Nat.mul_le_mul_left W (Nat.mul_le_mul_right A hy) using 1 <;> ac_rfl
  · convert Nat.mul_le_mul_left R (Nat.mul_le_mul (Nat.le_refl B) hx) using 1 <;> ac_rfl

theorem OriginBranchSet.edge_fall (h : OriginBranchSet D b p p z d k l)
    (hs : OriginStrip D b) (hp : IsPrime p) (hz : 0<z) (hl : l⊆originCaps p z) (hi : i∈l) :
    originWeight z d k i * (∏ u∈originTipping p l i,D (p*(p*u))) <
      originEdgeBill D p p z l i * (∏ u∈originTipping p l i,D (p*u)) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have ht := Nat.mul_pos hp' hp'
  have hv : ∀ j∈l,0<j := fun _ hj=>((origin_caps_iff hz).mp (hl hj)).1.1.1
  have h₀ : 0<1 := by decide
  have ha : ∀ q,0<q → 0<originDelta (originBranchLeaf D q) l i :=
    fun _ hq=>Nat.pos_of_dvd_of_pos (residual_dvd ..) (hs.term (Nat.mul_pos hq (hv _ hi)))
  have hw := h.2.2.row hi h.2.1 (hs.leaves_pos hp' hv) (hs.leaves_pos hp' hv)
    (hs.leaves_pos ht hv) (hs.leaves_pos h₀ hv)
  have h₁ := (hs.edge_shift hp h₀ hz hl hi).1
  rw [Nat.mul_one] at h₁
  rw [←origin_edge_gain_high hp hv hi,←origin_edge_gain_low hp hv hi]
  apply origin_edge_fall (ha _ h₀) (ha _ ht)
    (Finset.prod_pos (fun _ _=>hs.edge_charge_pos (Nat.mul_pos ht hz) _ _)) _ hw h₁
    (hs.edge_shift hp hp' hz hl hi).2
  apply Finset.prod_pos
  intro u hu
  exact hs.pos (Nat.pos_of_dvd_of_pos ((origin_till_iff (Nat.mul_pos hp' h₀) hv hi).mp
    (Finset.mem_sdiff.mp hu).1).1 (Nat.mul_pos (Nat.mul_pos hp' h₀) (hv _ hi)))

end A211384Rounding
#print axioms A211384Rounding.OriginBranchSet.edge_fall
