import A211384Track22RecoverPulseChain

/-!
# A finite cover of a doubling interval by overlapping windows
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem mesh_overlap (hs : s ≤ u) (hk : 2*i ≤ k) :
    ((k+1)*u+s)*(i-1) ≤ k*u*i := by
  have hv := Nat.mul_le_mul_right u hk
  have hw := Nat.mul_le_mul_right i hs
  rw [Nat.mul_sub,Nat.mul_one]
  apply Nat.sub_le_iff_le_add.mpr
  nlinarith only [hv,hw,show 0 ≤ s by omega,show 0 ≤ u by omega]

theorem mesh_growth (hu : s ≤ u)
    (he : ∀ r, 2*i*u ≤ r → ∃ p, r < p ∧ p ≤ r+s ∧ ¬surge i c p) (k : ℕ) :
    a ((2*i+k)*u*i) ≤ c^k*a (2*i*u*i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.add_assoc]
    obtain ⟨p,hp,hl,hn⟩ := he ((2*i+k+1)*u)
      (Nat.mul_le_mul_right u (by omega))
    unfold surge at hn
    have hh := (Nat.mul_le_mul_right (i-1) hl).trans (mesh_overlap (i:=i) hu (by omega))
    have hv := (term_mono (Nat.mul_le_mul_right i hp.le)).trans (le_of_not_gt hn)
    rw [Nat.pow_succ',Nat.mul_assoc c]
    exact hv.trans (Nat.mul_le_mul_left _ ((term_mono hh).trans ih))

theorem mesh_sides (hu : 2*i ≤ u)
    (hl : 2*i*i*u ≤ x) (hr : x < 2*i*i*(u+1)) :
    2*i*u*i ≤ x ∧ 2*x ≤ (2*i+(2*i+2))*u*i := by
  constructor
  · rwa [Nat.mul_right_comm (2*i) u]
  have ht := Nat.mul_le_mul_right i hu
  nlinarith only [ht,hr]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.mesh_overlap
#print axioms A211384Rounding.LastFall.mesh_growth
#print axioms A211384Rounding.LastFall.mesh_sides
