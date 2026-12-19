import A211384Track22OffsetKSmaller

/-!
# A short period modulo twice the base gives a prime power offset
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_collision (hz : 0<z) (ho : ¬2∣r) :
    ∃ i j, i<j ∧ j≤z ∧ r^i%(2*z)=r^j%(2*z) := by
  let f (i : Nat) := r^i%(2*z)/2
  have hi (i : Nat) : f i<z := by
    unfold f
    have := Nat.mod_lt (r^i) (by omega : 0<2*z)
    omega
  have hh (i : Nat) : ¬2∣r^i := by
    induction i with
    | zero => rw [Nat.pow_zero];decide
    | succ i ih =>
      rw [Nat.pow_succ]
      exact offset_not_even ih ho
  apply Classical.byContradiction
  intro hn
  have ha (i j : Nat) (hl : i<j) (hu : j≤z) : f i≠f j := by
    intro he
    have hu' := Nat.mod_add_div (r^i) (2*z)
    have hv' := Nat.mod_add_div (r^j) (2*z)
    rw [Nat.mul_assoc] at hu' hv'
    have := hh i
    have := hh j
    unfold f at he
    exact hn ⟨i,j,hl,hu,by omega⟩
  have hd : ((List.range (z+1)).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=z+1))
    intro i j h₁ h₂ he
    rw [List.mem_range] at h₁ h₂
    rcases Nat.lt_or_gt_of_ne he with h₃|h₃
    · exact ha i j h₃ (by omega)
    exact (ha j i h₃ (by omega)).symm
  have hx : (List.range (z+1)).map f ⊆ List.range z := by
    intro i he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    exact List.mem_range.mpr (hi j)
  have hn' := hd.length_le_of_subset hx
  rw [List.length_map,List.length_range,List.length_range] at hn'
  omega

theorem offset_period (hz : 0<z) (hr : IsPrime r) (hc : ¬r∣2*z) :
    ∃ d, 0<d ∧ d≤z ∧ 2*z∣r^d-1 := by
  have hs := hr.large
  have ho : ¬2∣r := by
    intro hh
    have he := (hr.factors _ hh).resolve_left (by decide)
    exact hc (by rw [←he];exact Nat.dvd_mul_right ..)
  obtain ⟨i,j,hi,hj,he⟩ := offset_collision hz ho
  refine ⟨j-i,by omega,by omega,?_⟩
  apply ((hr.coprime_of_not_dvd hc).symm.pow_right i).dvd_of_dvd_mul_left
  rw [Nat.mul_sub,Nat.mul_one,←Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt hi)]
  have h₁ := Nat.mod_add_div (r^i) (2*z)
  have h₂ := Nat.mod_add_div (r^j) (2*z)
  rw [he] at h₁
  rw [show r^j-r^i=2*z*(r^j/(2*z))-2*z*(r^i/(2*z)) by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)

end A211384Rounding
#print axioms A211384Rounding.offset_collision
#print axioms A211384Rounding.offset_period
