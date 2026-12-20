import A211384Track22FiniteCofacePrice

/-!
# A test on earlier terms for every prescribed pair of levels
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FaceRoute (p q z t n k m : Nat) :=
  ∃ i j, FaceMark p z t n i ∧ FaceMark p z t (n+m-1) i ∧
    FaceMark q z t k j ∧ FaceMark q z t (k+m-1) j ∧
    t^m∣Nat.gcd (multiplier (p*i)) (multiplier (q*j)) ∧
    t^m∣cornerJoint p q i j ∧
    (∀ v, v∣z → v<z → i∣v → j∣v → t^m∣lossDiv p q v) ∧
    (∀ r v, z=r*v → 1<r → 1<v → i∣v →
      slots p q z*G p r v < faceTrim p z v*G p r (q*v)) ∧
    (∀ r v, z=r*v → 1<r → 1<v → j∣v →
      slots p q z*G q r v < faceTrim q z v*G q r (p*v))

theorem Peak.face_route (h : Peak p q z) (ht : IsPrime t) (hm : 0<m)
    (he : n+k+m=(requirement p q z).factorization t)
    (h₁ : FaceMark p z t n i) (h₂ : FaceMark p z t (n+m-1) i)
    (h₃ : FaceMark q z t k j) (h₄ : FaceMark q z t (k+m-1) j) :
    FaceRoute p q z t n k m := by
  have hp := h.pair.left
  have hq := h.pair.right
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hz := Nat.zero_lt_of_lt h.base
  have hi := h₁.1
  have hj := h₃.1
  have he' : n+k+m=(residual (requirement p q z) 1).factorization t := by
    simpa [residual] using he
  have hd := face_block hp.large hq.large hz Nat.zero_lt_one ht hm he' h₁ h₂ h₃ h₄
  have hr := Nat.dvd_trans hd (Nat.dvd_trans (face_cell_raw hp.large hq' hz Nat.zero_lt_one
    hi.1 hj.1) (residual_dvd ..))
  refine ⟨i,j,h₁,h₂,h₃,h₄,Nat.dvd_trans hd (face_cell_charge hp hq hz hi hj),
    Nat.dvd_trans hr (corner_raw_joint hp' hq' hi.1 hj.1 hi.2.2 hj.2.2 hi.2.1 hj.2.1),?_,?_,?_⟩
  · intro v hv hl hu hw
    exact Nat.dvd_trans hr (corner_earlier hp' hq' hi.1 hj.1 (Nat.pos_of_dvd_of_pos hv hz)
      hl hv hu hw)
  · rintro r v rfl hr hv _
    exact face_before_price h hr hv
  rintro r v rfl hr hv _
  rw [slots_swap]
  exact face_before_price h.symm hr hv

end A211384Rounding
#print axioms A211384Rounding.Peak.face_route
