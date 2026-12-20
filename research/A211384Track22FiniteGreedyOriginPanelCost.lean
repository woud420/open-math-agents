import A211384Track22FiniteGreedyOriginPanelRow

/-!
# Exact recovery of the shifted term from the earlier prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originLeaf (q i : Nat) := a (q*i)
def originCrown (p q i : Nat) := a (p*q*i)

theorem origin_term_recover (hq : IsPrime q) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (q*z)=modulus (q*z)) :
    a (q*z) = (primeRows z).lcm (originLeaf q) := by
  have hz' := Nat.zero_lt_of_lt hz
  have hq' := Nat.zero_lt_of_lt hq.large
  have hv : a z∣(primeRows z).lcm (originLeaf q) := by
    rw [ha]
    apply (part_spec ..).mpr
    intro i hi hl hd
    obtain ⟨j,hj,hm⟩ := prime_cut_above (show CornerIndex z i from ⟨hi,hl,hd⟩)
    exact Nat.dvd_trans (divides (Nat.dvd_trans hm (Nat.dvd_mul_left _ q)))
      (Finset.dvd_lcm (f:=originLeaf q) ((prime_rows_iff hz').mpr hj))
  apply Nat.dvd_antisymm
  · rw [←quot q z,face_old_exact hq hz ha hb]
    obtain ⟨m,hm⟩ := hv
    rw [hm]
    rw [Nat.mul_comm _ m]
    apply Nat.mul_dvd_mul_right
    apply Finset.lcm_dvd
    intro i hi
    rw [cofaceFree,residual_spec (positive (Nat.mul_pos hq' ((prime_rows_iff hz').mp hi).1.1)),
      Nat.mul_comm m,←hm]
    exact Finset.dvd_lcm (f:=originLeaf q) hi
  apply Finset.lcm_dvd
  exact fun _ hi=>divides (Nat.mul_dvd_mul_left _ ((prime_rows_iff hz').mp hi).1.2.2)

theorem origin_crown_bound (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (ha : a z=modulus z) (hb : a (p*z)=modulus (p*z)) (hc : a (q*z)=modulus (q*z)) :
    (primeRows z).lcm (originCrown p q) ∣ K p (q*z)*a (q*z) := by
  have hz' := Nat.zero_lt_of_lt hz
  rw [face_new_exact hp hq hz ha hb hc]
  apply Finset.lcm_dvd
  intro i hi
  have hv := ((prime_rows_iff hz').mp hi).1
  rw [originCrown,Nat.mul_comm p q]
  exact (coface_ask_spec (Nat.zero_lt_of_lt hq.large) (Nat.zero_lt_of_lt hp.large)
    hz' hv.1 hv.2.2).mp (Finset.dvd_lcm hi)

end A211384Rounding
#print axioms A211384Rounding.origin_term_recover
#print axioms A211384Rounding.origin_crown_bound
