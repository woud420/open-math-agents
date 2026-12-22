import A211384Track22FinitePowerProductStep

/-!
# A linear bound when either endpoint quotient is nonincreasing

Set e=qJ−bD−1>0 and wU=vV. If qJ≤U then w≤q. If also
b≤v, then wb≤vq, a contradiction. In fact e is at least U
when w=q, or exceeds U when b=v. If b<v then w>q and qJ>U.
-/

namespace A211384Rounding.PowerLoss

variable {p z c L R U V J D q w v b e : ℕ}

theorem TwoSteps.no_fall (t : TwoSteps U V J D q w v b)
    (hc : q*J ≤ U) : w ≤ q := by
  have h := t.strict
  rw [Nat.mul_add] at h
  by_contra! hh
  have := Nat.mul_le_mul_right U hh
  rw [Nat.succ_mul] at this
  omega

theorem TwoSteps.cross (t : TwoSteps U V J D q w v b) (hd : D ≤ J)
    (hv : b ≤ v) : q < w ∧ U < q*J := by
  have hh := (t.det hd).1
  have h₁ := Nat.mul_le_mul_right q hv
  rw [Nat.mul_comm b] at h₁
  have h₂ := Nat.lt_of_mul_lt_mul_right (h₁.trans_lt hh)
  exact ⟨h₂,lt_of_not_ge fun h => h₂.not_ge (t.no_fall h)⟩

theorem TwoSteps.equal_left (t : TwoSteps U V J D q w v b) (hd : D ≤ J)
    (hw : w = q) : V ≤ q*J-(b*D+1) := by
  obtain ⟨e,he,he',h₀,_⟩ := t.difference hd
  have h₁ := t.lower
  rw [hw] at h₁
  have hv : V ∣ e := by
    rw [h₁] at h₀
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_left ..)).mpr (h₀ ▸ Nat.dvd_mul_left ..)
  rw [←he',Nat.add_sub_cancel]
  exact Nat.le_of_dvd he hv

theorem TwoSteps.slender (t : TwoSteps U V J D q w v b) (hd : D ≤ J)
    (hc : q*J ≤ U) : w < q ∧ v < b := by
  have hn := t.order
  exact ⟨(t.no_fall hc).lt_of_ne (by intro h;have := t.equal_left hd h;omega),
    lt_of_not_ge fun h => (t.cross hd h).2.not_ge hc⟩

theorem TwoSteps.cost (t : TwoSteps U V J D q w v b) (hd : D ≤ J)
    (hc : q*J ≤ U) :
    v*U < w*(b-v)*U ∧ (q-w)*U < (b-v)*V := by
  obtain ⟨hw,hv⟩ := t.slender hd hc
  obtain ⟨e,he,_,h₀,_⟩ := t.difference hd
  have hm := (t.det hd).1
  have hh : v < w*(b-v) := by
    have h₁ := Nat.mul_le_mul_left v hw
    rw [Nat.mul_succ,Nat.mul_comm v w] at h₁
    rw [Nat.mul_sub]
    omega
  refine ⟨Nat.mul_lt_mul_of_pos_right hh t.pos,?_⟩
  rw [Nat.sub_mul,Nat.sub_mul,← t.lower]
  have := Nat.mul_le_mul_right U hw.le
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.TwoSteps.slender
