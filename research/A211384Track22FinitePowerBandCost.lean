import A211384Track22FinitePowerBandFall

/-!
# The last strict decrease has a large increment

A strict endpoint drop in a narrow interval forces an index
where the quotient has already fallen to its final value.
At this index the preceding term is less than the final
quotient times the actual increment.
-/

namespace A211384Rounding.PowerLoss

variable {m x z i j q U L R V : ℕ}

theorem band_last (hx : x < z)
    (hw : a (m*z) ≤ a (m*x)+a x) (hd : Q m z < Q m x) :
    ∃ t, x < t ∧ t ≤ z ∧ Q m z < Q m (t-1) ∧
      ∀ k, t ≤ k → k ≤ z → Q m k = Q m z := by
  have hex : ∃ i, x ≤ i ∧ Q m i = Q m z := ⟨z,hx.le,rfl⟩
  let t := Nat.find hex
  have ht : x ≤ t ∧ Q m t = Q m z := Nat.find_spec hex
  have ht' : t ≤ z := Nat.find_min' hex ⟨hx.le,rfl⟩
  have hxt : x < t := lt_of_le_of_ne ht.1
    (fun h => hd.ne (ht.2.symm.trans (congrArg (Q m) h.symm)))
  refine ⟨t,hxt,ht',?_,?_⟩
  · have h₁ := band_antitone hw (by omega : x ≤ t-1) (by omega : t-1<t) ht'
    rw [ht.2] at h₁
    exact lt_of_le_of_ne h₁ (fun h => absurd
      (show t ≤ t-1 from Nat.find_min' hex ⟨by omega,h.symm⟩) (by omega))
  · intro k hk hk'
    rcases eq_or_lt_of_le hk with rfl | h
    · exact ht.2
    rcases eq_or_lt_of_le hk' with rfl | h'
    · rfl
    exact le_antisymm ((band_antitone hw ht.1 h hk').trans_eq ht.2)
      (band_antitone hw (by omega) h' le_rfl)

theorem band_cost (hm : 0 < m) (ht : 0 < i) (he : Q m i = V)
    (hd : V < Q m (i-1)) :
    a (i-1) < V*(a i-a (i-1)) := by
  have h₁ := strict_index (Nat.mul_lt_mul_of_pos_left
    (show i-1 < i by omega) hm)
  have h₂ := Nat.mul_le_mul_right (a (i-1)) (show V+1 ≤ Q m (i-1) from hd)
  rw [Nat.add_mul,Nat.one_mul,quot] at h₂
  rw [← quot m i,he] at h₁
  rw [Nat.mul_sub]
  omega

theorem band_multiplier (ht : 3 ≤ i) (hd : a (i-1) < V*(a i-a (i-1))) :
    a i ≤ V*modulus i := by
  have ha := step_le ht
  obtain ⟨k,hk⟩ := modulus_dvd ht
  have hb := Nat.mul_le_mul_left V (show a i-a (i-1) ≤ modulus i by omega)
  by_contra! h
  have hh : V < k := Nat.lt_of_mul_lt_mul_left
    (by rw [Nat.mul_comm (modulus i),← hk];exact h :
      modulus i * V < modulus i * k)
  have hc := Nat.mul_le_mul_right (modulus i) hh
  rw [Nat.succ_mul,Nat.mul_comm k,← hk] at hc
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.band_last
#print axioms A211384Rounding.PowerLoss.band_multiplier
