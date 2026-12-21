import A211384Track22FiniteGreedyOriginQuadPick

/-!
# Any private imbalance forces excess on both sides or on the opposite lifted family
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_quad_choice {o O e E : Nat}
    (hd : x≤e) (hy : y≤e) (hc : i≤E) (hh : j≤E) (hx : O≤ i) (hu : O≤j)
    (ht : e-E+(o-O)<x-i+(y-j)) :
    (max i j < min x y ∧ o < min x y) ∨ (i<x ∧ i<E) ∨ (j<y ∧ j<E) := by
  omega

variable {l : Finset Nat}

theorem origin_leaf_mono (hd : x∣y) (hy : 0<y) (b : Nat) :
    originDamped 1 1 (Nat.lcmUpto b) x ∣ originDamped 1 1 (Nat.lcmUpto b) y := by
  apply Finset.lcm_dvd
  exact fun _ hi=>Finset.dvd_lcm (Nat.mem_divisors.mpr
    ⟨Nat.dvd_trans (Nat.mem_divisors.mp hi).1 hd,hy.ne'⟩)

theorem origin_leaf_order (hd : x∣y) (hy : 0<y) (hi : 0< i) (b t : Nat) :
    (originLeafD x b i).factorization t ≤ (originLeafD y b i).factorization t :=
  joint_value_dvd (origin_damped_pos (by decide) (Nat.mul_pos (Nat.pos_of_dvd_of_pos hd hy) hi))
    (origin_damped_pos (by decide) (Nat.mul_pos hy hi))
    (origin_leaf_mono (Nat.mul_dvd_mul_right hd _) (Nat.mul_pos hy hi) b) t

theorem origin_leaf_mix (hd : x∣y) (hy : 0<y) (hz : 0<z) (hl : l⊆primeRows z) (b t : Nat) :
    (l.lcm (originLeafD x b)).factorization t ≤ (l.lcm (originLeafD y b)).factorization t := by
  exact joint_value_dvd (origin_leaf_positive (Nat.pos_of_dvd_of_pos hd hy) hz hl b)
    (origin_leaf_positive hy hz hl b) (Finset.lcm_mono_fun (fun _ hi=>origin_leaf_mono
      (Nat.mul_dvd_mul_right hd _) (Nat.mul_pos hy ((prime_rows_iff hz).mp (hl hi)).1.1) b)) t

theorem origin_quad_delta (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z) (hi : i∈l) (b : Nat) :
    0<originDelta (originLeafD p b) l i :=
  Nat.pos_of_dvd_of_pos (residual_dvd ..) (Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi)
    (origin_leaf_positive hp hz hl b))

def originQuadHit (x b i t : Nat) := (originLeafD x b i).factorization t
def originQuadRest (x b i t : Nat) (l : Finset Nat) :=
  ((l.erase i).lcm (originLeafD x b)).factorization t

end A211384Rounding
#print axioms A211384Rounding.origin_quad_choice
#print axioms A211384Rounding.origin_leaf_mix
