import A211384Track22FiniteGreedyOriginVoucherCost

/-!
# Retaining exact private deficits while spending a common factor on every selected row
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_identity_strip : OriginStrip multiplier 1 := by
  intro v _
  simp

theorem origin_identity_leaf (q : Nat) (hl : ∀ j∈l,0<j) (hq : 0<q) :
    l.lcm (originBranchLeaf multiplier q) = l.lcm (originLeaf q) := by
  obtain ⟨h₁,h₂⟩ := (show
      l.lcm (originBranchLeaf multiplier q) ∣ l.lcm (originLeaf q) ∧
      l.lcm (originLeaf q) ∣ l.lcm (originBranchLeaf multiplier q) from by
    constructor <;> apply Finset.lcm_mono_fun
    · exact fun _ hi=>(origin_identity_strip.bounds (Nat.mul_pos hq (hl _ hi))).1
    intro i hi
    have hv := (origin_identity_strip.bounds (Nat.mul_pos hq (hl _ hi))).2
    rw [one_pow,Nat.mul_one] at hv
    exact hv)
  exact Nat.dvd_antisymm h₁ h₂

theorem origin_identity_delta (hq : 0<q) (hl : ∀ j∈l,0<j) (hi : i∈l) :
    originDelta (originBranchLeaf multiplier q) l i = originDelta (originLeaf q) l i := by
  have hh : originBranchLeaf multiplier q i = originLeaf q i := by
    obtain ⟨h₁,h₂⟩ := origin_identity_strip.bounds (Nat.mul_pos hq (hl _ hi))
    apply Nat.dvd_antisymm h₁
    simpa only [one_pow,Nat.mul_one] using h₂
  rw [originDelta,originDelta,hh,
    origin_identity_leaf q (fun _ hj=>hl _ (Finset.mem_erase.mp hj).2) hq]

theorem OriginBranchSet.voucher (h : OriginBranchSet multiplier 1 p p z d k l)
    (hp : 0<p) (hz : 0<z) (hi : i∈l) :
    originWeight z d k i < originVoucher p l i := by
  have h₀ : 0<1 := by decide
  have ht := Nat.mul_pos hp hp
  have hv : ∀ j∈l,0<j := fun _ hj=>((prime_rows_iff hz).mp (h.1 hj)).1.1
  have hx := h.2.2.row hi h.2.1 (origin_identity_strip.leaves_pos hp hv)
    (origin_identity_strip.leaves_pos hp hv) (origin_identity_strip.leaves_pos ht hv)
    (origin_identity_strip.leaves_pos h₀ hv)
  rw [origin_identity_delta hp hv hi,origin_identity_delta ht hv hi,
    origin_identity_delta h₀ hv hi,←pow_two (originDelta (originLeaf p) l i)] at hx
  apply Nat.lt_of_mul_lt_mul_right (a:=originDelta (originLeaf (p*p)) l i*originDelta (originLeaf 1) l i)
  exact lt_of_lt_of_le hx (Nat.le_of_dvd
    (Nat.mul_pos (origin_voucher_pos hp (hv _ hi) l) (Nat.mul_pos
      (origin_increment_pos ht (hv _ hi) l) (origin_increment_pos h₀ (hv _ hi) l)))
    ((residual_spec (Nat.pow_pos (origin_increment_pos hp (hv _ hi) l))).mp (Nat.dvd_refl _)))

end A211384Rounding
#print axioms A211384Rounding.OriginBranchSet.voucher
#print axioms A211384Rounding.origin_identity_delta
