import A211384Track22FinitePowerProductInitial

/-!
# Comparing two adjacent pairs without restricting q

Suppose a(pz)=a(pz−1)+1 and (p−1)T=z−1. With
U=a(z−1), V=a(pT), J and D the jumps at z and pT+1,
write q(U+J)=b(V+D)+1, wU=vV. When 1<J and D≤J
there is a positive integer e=qJ−bD−1 with V | we.
-/

namespace A211384Rounding.PowerLoss

variable {p z T H U V J D q w v b e : ℕ}

structure TwoSteps (U V J D q w v b : ℕ) : Prop where
  pos : 0 < U
  order : U+J < V
  jump : 1 < J
  nonzero : 0 < v
  lower : w*U = v*V
  upper : q*(U+J) = b*(V+D)+1
  strict : w*U < q*(U+J)

theorem TwoSteps.smaller (t : TwoSteps U V J D q w v b) :
    b < q ∧ v < w := by
  have h := t.order
  have hh := t.upper
  have hw := t.pos
  have hv := t.nonzero
  constructor
  · by_contra! he
    have := Nat.mul_le_mul he (show U+J ≤ V+D by omega)
    omega
  · by_contra! he
    have := Nat.mul_le_mul_right U he
    have := Nat.mul_lt_mul_of_pos_left (show U < V by omega) hv
    have := t.lower
    omega

theorem TwoSteps.difference (t : TwoSteps U V J D q w v b) (hd : D ≤ J) :
    ∃ e, 0 < e ∧ e+(b*D+1)=q*J ∧ q*U+e=b*V ∧
      V ∣ w*e ∧ U ∣ v*e := by
  have h := t.smaller.1
  have := Nat.mul_le_mul_left b hd
  have h₁ := Nat.mul_le_mul_right J h
  rw [Nat.succ_mul] at h₁
  have := t.jump
  have he : b*D+1 < q*J := by omega
  let e := q*J-(b*D+1)
  have h₂ : q*U+e=b*V := by
    have hh := t.upper
    rw [Nat.mul_add,Nat.mul_add] at hh
    unfold e;omega
  refine ⟨e,by unfold e;omega,by unfold e;omega,h₂,?_,?_⟩
  · have hw : V ∣ w*(q*U) := by
      rw [Nat.mul_left_comm,t.lower];exact dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _
    apply (Nat.dvd_add_iff_right hw).mpr
    rw [←Nat.mul_add,h₂]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _
  · have hu : U ∣ v*(q*U) := dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _
    apply (Nat.dvd_add_iff_right hu).mpr
    rw [←Nat.mul_add,h₂,Nat.mul_left_comm,←t.lower]
    exact dvd_mul_of_dvd_right (Nat.dvd_mul_left ..) _

theorem TwoSteps.quadratic (t : TwoSteps U V J D q w v b) (hd : D ≤ J) :
    U < q*(q*J-(b*D+1)) := by
  obtain ⟨e,he,he',_,_,hv⟩ := t.difference hd
  have h₀ := t.strict
  rw [t.lower] at h₀
  have h₁ := t.order
  have h₂ := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt
    (Nat.mul_le_mul_left v h₁.le) h₀)
  rw [←he',Nat.add_sub_cancel]
  exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos t.nonzero he) hv)
    (Nat.mul_lt_mul_of_pos_right h₂ he)

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.TwoSteps.quadratic
