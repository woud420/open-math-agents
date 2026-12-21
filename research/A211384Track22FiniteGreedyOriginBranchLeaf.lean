import A211384Track22FiniteGreedyOriginBranchMass

/-!
# Retaining exact modulus quotients costs one allowance for the entire family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat} {D : Nat→Nat}

def originBranchSpan (b p z : Nat) := b^((p*z).log2+1)

theorem OriginStrip.leaves_pos (h : OriginStrip D b) (hp : 0<p) (hl : ∀ j∈l,0<j) :
    0<l.lcm (originBranchLeaf D p) := Nat.pos_of_ne_zero
      (Finset.lcm_ne_zero_iff.mpr (fun _ hj=>(h.term (Nat.mul_pos hp (hl _ hj))).ne'))

theorem OriginStrip.retain (h : OriginStrip D b) (hp : 0<p) (hz : 0<z)
    (hl : l⊆primeRows z) :
    l.lcm (originBranchLeaf D p)∣l.lcm (originLeaf p) ∧
    l.lcm (originLeaf p)∣l.lcm (originBranchLeaf D p)*originBranchSpan b p z := by
  constructor
  · exact Finset.lcm_mono_fun (fun _ hj=>(h.bounds
      (Nat.mul_pos hp ((prime_rows_iff hz).mp (hl hj)).1.1)).1)
  apply Finset.lcm_dvd
  intro j hj
  have hv := ((prime_rows_iff hz).mp (hl hj)).1
  apply Nat.dvd_trans (h.bounds (Nat.mul_pos hp hv.1)).2
  apply Nat.mul_dvd_mul (Finset.dvd_lcm (f:=originBranchLeaf D p) hj)
  apply pow_dvd_pow
  exact Nat.add_le_add_right
    (tie_log_drop (Nat.mul_pos hp hv.1) (Nat.mul_lt_mul_of_pos_left hv.2.1 hp)
      (Nat.mul_dvd_mul_left _ hv.2.2)).le _

theorem OriginStrip.partial (h : OriginStrip D b) (hb : 0<b) (hp : 0<p)
    (hi : CornerIndex z i) :
    originLeaf p i≤originBranchSpan b p z * originBranchLeaf D p i := by
  have hh := Nat.mul_pos hp hi.1
  rw [Nat.mul_comm]
  apply Nat.le_of_dvd (Nat.mul_pos (h.term hh) (Nat.pow_pos hb))
  apply Nat.dvd_trans (h.bounds hh).2
  apply Nat.mul_dvd_mul_left
  apply pow_dvd_pow
  exact Nat.add_le_add_right (tie_log_drop hh (Nat.mul_lt_mul_of_pos_left hi.2.1 hp)
    (Nat.mul_dvd_mul_left _ hi.2.2)).le _

theorem OriginStrip.cell (h : OriginStrip D b) (hb : 0<b) (hp : 0<p) (hq : 0<q)
    (hi : CornerIndex z i) (hv : Q p i≤Q p (q*i)) :
    originBranchLeaf D p i * originBranchLeaf D q i ≤
      (originBranchSpan b (p*q) z*originBranchSpan b 1 z) *
        (originBranchLeaf D (p*q) i*originBranchLeaf D 1 i) := by
  have hh := Nat.mul_le_mul_right (a i*a (q*i)) hv
  rw [←Nat.mul_assoc,quot,Nat.mul_left_comm _ (a i),quot,←Nat.mul_assoc p] at hh
  apply le_trans (Nat.mul_le_mul
    (Nat.le_of_dvd (positive (Nat.mul_pos hp hi.1)) (h.bounds (Nat.mul_pos hp hi.1)).1)
    (Nat.le_of_dvd (positive (Nat.mul_pos hq hi.1)) (h.bounds (Nat.mul_pos hq hi.1)).1))
  apply le_trans hh
  have hx := Nat.mul_le_mul (h.partial hb (Nat.mul_pos hp hq) hi) (h.partial hb (by decide : 0<1) hi)
  rw [originLeaf,originLeaf,Nat.one_mul] at hx
  convert hx using 1 <;> ac_rfl

end A211384Rounding
#print axioms A211384Rounding.OriginStrip.cell
#print axioms A211384Rounding.OriginStrip.retain
