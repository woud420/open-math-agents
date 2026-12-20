import A211384Track22FiniteGreedyOriginRates

/-!
# On equal sides a second prime is required independently of the size of the first charge
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem origin_equal_foot (hp : 0<p) (hi : CornerIndex z i) :
    originFoot p p z i∣lossDiv p p i := by
  have hh := origin_foot_top hp hp hi
  rwa [originTop,if_pos rfl,Nat.one_mul] at hh

theorem OriginLabel.equal (h : OriginLabel p p z b c k l i t)
    (hp : 0<p) (hz : 0<z) (hi : CornerIndex z i) :
    k<originRepeat p p z i l ∧ t∣lossDiv p p i ∧
      (originRepeat p p z i l).Coprime (lossDiv p p i) := by
  have hu := h.2.1
  rw [originTop,if_pos rfl,Nat.one_mul] at hu
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_left _
    (origin_foot_pos hp hp hz hi.1))) hu,
    Nat.dvd_trans h.prime.2 (Nat.dvd_trans (residual_dvd ..) (origin_equal_foot hp hi)),
    Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left ..)
      (residual_coprime_pair (q_pos hp (Nat.mul_pos hp hi.1)))⟩

def OriginCompensation (p z i t w : Nat) (l : Finset Nat) :=
  IsPrime t ∧ 0<w ∧ t^w∣riseNum p p i ∧ ¬t∣lossDiv p p i ∧
  (t^w∣riseSideCost p p z i ∨ ∃ j∈l,j≠i ∧ t^w∣risePart p p z j)

theorem OriginFamily.second (h : OriginFamily p p z (originCutoff z b*c) k m l)
    (hp : 0<p) (hz : 0<z) (hi : i∈l) (he : OriginLabel p p z b c k l i t)
    (hd : 0<d) (hk : Nat.lcmUpto (d*d)≤k) :
    ∃ s w,s≠t ∧ d<s^w ∧ OriginCompensation p z i s w l := by
  have hv := fun j hj=>((prime_rows_iff hz).mp (h.rows (x:=j) hj)).1
  obtain ⟨hu,ht,hc⟩ := he.equal hp hz (hv i hi)
  obtain ⟨s,n,hs,_,hsn,hdiv⟩ := origin_prime (Nat.zero_lt_of_lt hu) (b:=d*d)
    fun h₁=>Nat.not_lt_of_ge (le_trans (Nat.le_of_dvd (Nat.lcmUpto_pos _) h₁) hk) hu
  obtain ⟨w,hw,hw',hw'',hh⟩ := origin_halves hd hs hsn
    (Nat.dvd_trans hdiv (Nat.gcd_dvd_right ..))
  have h₁ := Nat.dvd_trans hw'' hdiv
  have h₂ : ¬s∣lossDiv p p i := by
    intro hv'
    have h₃ := Nat.dvd_gcd (Nat.dvd_trans (dvd_pow_self s hw.ne') h₁) hv'
    rw [show Nat.gcd _ _=1 from hc] at h₃
    exact (Nat.ne_of_gt hs.large) (Nat.eq_one_of_dvd_one h₃)
  refine ⟨s,w,fun h'=>h₂ (h' ▸ ht),hw',hs,hw,Nat.dvd_trans h₁ (Nat.gcd_dvd_left ..),h₂,?_⟩
  rcases hh with hh|hh
  · exact .inl hh
  obtain ⟨j,hj,hj'⟩ := rise_attain_power (l:=l.erase i) (risePart p p z)
    (fun j hj=>rise_part_pos hp hp (hv j (Finset.mem_erase.mp hj).2).1) hs hw hh
  exact .inr ⟨j,(Finset.mem_erase.mp hj).2,(Finset.mem_erase.mp hj).1,hj'⟩

end A211384Rounding
#print axioms A211384Rounding.origin_equal_foot
#print axioms A211384Rounding.OriginLabel.equal
#print axioms A211384Rounding.OriginFamily.second
