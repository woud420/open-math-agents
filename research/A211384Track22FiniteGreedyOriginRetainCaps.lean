import A211384Track22FiniteGreedyOriginRetainUnion

/-!
# One local grid for each possible outer prime deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def originCaps (p z : Nat) := (primeRows z).filter (fun i=>¬p∣z/i)

theorem origin_caps_iff (hz : 0<z) : i∈originCaps p z ↔ PrimeCut z i ∧ ¬p∣z/i := by
  rw [originCaps,Finset.mem_filter,prime_rows_iff hz]

theorem origin_caps_count (hz : 0<z) (ho : z.primeFactors.card≤s) (p : Nat) :
    (originCaps p z).card≤s := by
  apply le_trans _ ho
  apply Finset.card_le_card_of_injOn (fun i=>z/i)
  · intro i hi
    obtain ⟨⟨hi,hp⟩,_⟩ := (origin_caps_iff hz).mp hi
    exact Nat.mem_primeFactors.mpr ⟨prime_iff.mp hp,hi.complement.2.1,hz.ne'⟩
  intro i hi j hj he
  have hu := ((origin_caps_iff hz).mp hi).1.1.complement
  have hv := ((origin_caps_iff hz).mp hj).1.1.complement
  apply Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hu.1)
  exact hu.2.2.trans (by rw [show z/i=z/j from he];exact hv.2.2.symm)

theorem origin_cap_above (hz : 0<z) (hi : CornerIndex z i) (he : ¬p∣z/i) :
    ∃ j∈originCaps p z,i∈originRows p j := by
  obtain ⟨r,hr⟩ := Nat.nonempty_primeFactors.mpr hi.complement.1
  obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp hr
  have h₁ := Nat.dvd_trans hd hi.complement.2.1
  have h₂ := (Nat.dvd_div_iff_mul_dvd h₁).mpr (Nat.dvd_trans (Nat.mul_dvd_mul_right hd i)
    (dvd_of_eq hi.complement.2.2))
  have h₃ := Nat.div_dvd_of_dvd h₁
  have h₄ : CornerIndex z (z/r) :=
    ⟨Nat.div_pos (Nat.le_of_dvd hz h₁) hr.pos,Nat.div_lt_self hz hr.one_lt,h₃⟩
  refine ⟨z/r,(origin_caps_iff hz).mpr ⟨⟨h₄,?_⟩,?_⟩,
    (origin_rows_iff h₄.1).mpr ⟨h₂,?_⟩⟩
  · rw [Nat.div_div_self h₁ hz.ne'];exact prime_iff.mpr hr
  · rw [Nat.div_div_self h₁ hz.ne'];exact fun h=>he (Nat.dvd_trans h hd)
  intro h
  apply he
  rw [Nat.dvd_div_iff_mul_dvd hi.2.2]
  exact Nat.dvd_trans ((Nat.dvd_div_iff_mul_dvd h₂).mp h) h₃

theorem origin_layer_target (hz : 0<z) (hi : i∈originLayer z k) (hj : CornerIndex z j)
    (hd : i∈originRows p j) (hk : k≤m) : i∈originLocal p j m := by
  by_cases he : i=j
  · rw [he];exact Finset.mem_insert_self ..
  have hv := origin_layer_row hz hi
  have hu := ((origin_rows_iff hj.1).mp hd).1
  have hs : j/i∣z/i := (Nat.dvd_div_iff_mul_dvd hv.2.2).mpr
    (by rw [Nat.mul_div_cancel' hu];exact hj.2.2)
  have ht := Nat.div_pos (Nat.le_of_dvd hj.1 hu) hv.1
  refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hd,Finset.mem_filter.mpr
    ⟨(corner_row_iff hj.1).mpr ⟨hv.1,Nat.lt_of_le_of_ne (Nat.le_of_dvd hj.1 hu) he,hu⟩,?_⟩⟩)
  intro r hr
  have h₁ := joint_value_dvd ht (Nat.zero_lt_of_lt hv.complement.1) hs r
  have h₂ := (Finset.mem_filter.mp hi).2 r (Nat.primeFactors_mono hj.2.2 hz.ne' hr)
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hr).1.pos h₁)
    (lt_of_lt_of_le h₂ hk)

end A211384Rounding
#print axioms A211384Rounding.origin_layer_target
#print axioms A211384Rounding.origin_cap_above
#print axioms A211384Rounding.origin_caps_count
