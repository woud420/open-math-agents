import A211384Track22FiniteGreedyOriginPrimes

/-!
# Uniform simultaneous prime tests with no bound on the top multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originScale (p q z : Nat) := 4*rootIndex (min p q) z

theorem origin_scale (hp : 3≤p) (hq : 3≤q) :
    ∃ m, 0<m ∧ 4*m≤originScale p q z ∧ z<(p^originScale p q z+1)^(m+1) ∧
      z<(q^originScale p q z+1)^(m+1) := by
  let l := min p q
  have hl : 3≤l := by unfold l;omega
  let m := rootIndex l z
  have hm : 0<m := by unfold m rootIndex;omega
  have hh : l^m≤l^originScale p q z := Nat.pow_le_pow_right (by omega) (by
    change m≤4*m;omega)
  have ht : z<(l^originScale p q z+1)^(m+1) :=
    lt_of_lt_of_le (rootIndex_size hl) (Nat.pow_le_pow_left (Nat.add_le_add_right hh _) _)
  exact ⟨m,hm,le_rfl,lt_of_lt_of_le ht (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.pow_le_pow_left (min_le_left ..) _) _) _),
    lt_of_lt_of_le ht (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.pow_le_pow_left (min_le_right ..) _) _) _)⟩

theorem origin_uniform (b u : Nat) (hb : 0<b) :
    ∃ w, ∀ p q z, Peak p q z → w≤z → 3≤p → 3≤q →
      (test p q z).oneSided (a (z-1)+2) → (test p q z).fits (a (z-1)+2) →
      a (z-1)<2*(slots p q z+1) → OriginPrimes p q z (originScale p q z) b u 101376 := by
  obtain ⟨w,hw⟩ := span_corner_fee (2*b) (2*u)
  let e := 2^(2^11)
  refine ⟨max (w+27) (e*e),?_⟩
  intro p q z h hz hp hq hs hf hh
  have hv := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
  obtain ⟨m,hm,hk,ht,hu⟩ := origin_scale (z:=z) hp hq
  have hl := Nat.le_sqrt.mpr (show e*e≤z by omega)
  have hg : 2^11≤Nat.log 2 (Nat.sqrt z) := Nat.le_log_of_pow_le (by decide) hl
  have hj : 11≤Nat.log 2 (Nat.log 2 (Nat.sqrt z)) := Nat.le_log_of_pow_le (by decide) hg
  exact h.origin_primes (by omega) hs hf hh hp hq hm hk ht hu hb (d:=25344) rfl
    (by omega) (hw _ _ _ h.before (by omega) hv le_rfl)

end A211384Rounding
#print axioms A211384Rounding.origin_scale
#print axioms A211384Rounding.origin_uniform
