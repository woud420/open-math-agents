import A211384Track22FourBoundOneBase

/-!
# The smaller complementary factor and all its shared primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

variable {R S F : Nat}

theorem SingleRow.ratio (f : SingleRow n b p A w s)
    (h : p*A=R*(S*F)) (hs : s∣F) (hr : 1<R) (hl : R<S) (hn : S≤6*R) :
    R%3=2 := by
  have hf := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (show 0<R*(S*F) by rw [←h];have := f.low.1;omega))
  have hp := Nat.mul_pos (show 0<S by omega) hf
  have ht := f.space (show R*F∣p*A from ⟨S,by rw [h];ac_rfl⟩) ⟨R,by rw [h,Nat.mul_comm R]⟩
    (Nat.dvd_mul_left_of_dvd hs R) (Nat.dvd_mul_left_of_dvd hs S)
    (Nat.mul_lt_mul_of_pos_right hl hf)
  have he : S*F%3=2 := by
    rcases f.unit (show S*F∣p*A from ⟨R,by rw [h,Nat.mul_comm R]⟩) with hu|hu
    · have := ht.2 (by rw [h];exact lt_index hr hp) hu
      have := Nat.mul_le_mul_right F hn
      rw [Nat.mul_assoc] at this
      omega
    exact hu
  have hv := f.one
  rw [h] at hv
  exact (row_inverse hv).trans he

theorem SingleRow.share (f : SingleRow n b p A w s)
    (h : p*A=R*(S*F)) (hs : s∣F) (hr : 1<R) (hl : R<S) (hn : S≤6*R)
    (hx : Factor F x) (he : x≠s) : x%3=1 := by
  have hp := f.ratio h hs hr hl hn
  obtain ⟨k,hk⟩ := hx.dvd
  have hh : s∣k := factor_of_other ⟨f.key,hs⟩ hk hx.prime (Ne.symm he)
  have hf := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (show 0<R*(S*(x*k)) by rw [←hk,←h];have := f.low.1;omega)))
  have hu := f.space (show R*k∣p*A from ⟨x*S,by rw [h,hk];ac_rfl⟩)
    (show S*k∣p*A from ⟨R*x,by rw [h,hk];ac_rfl⟩)
    (Nat.dvd_mul_left_of_dvd hh R) (Nat.dvd_mul_left_of_dvd hh S)
    (Nat.mul_lt_mul_of_pos_right hl hf)
  have ht : S*k%3=2 := by
    rcases f.unit (show S*k∣p*A from ⟨R*x,by rw [h,hk];ac_rfl⟩) with hv|hv
    · have hh' : 1<R*x := Nat.lt_of_lt_of_le hr
        (Nat.le_mul_of_pos_right R (by have := hx.prime.large;omega))
      have := hu.2 (by rw [h,hk,show R*(S*(x*k))=R*x*(S*k) by ac_rfl]
                       exact lt_index hh' (Nat.mul_pos (by omega) hf)) hv
      have := Nat.mul_le_mul_right k hn
      rw [Nat.mul_assoc] at this
      omega
    exact hv
  have hv := f.one
  rw [h,hk,show R*(S*(x*k))=x*(R*(S*k)) by ac_rfl] at hv
  rw [row_inverse hv,Nat.mul_mod,hp,ht]

theorem SingleRow.shared (f : SingleRow n b p A w s)
    (h : p*A=R*(S*F)) (hs : s∣F) (hr : 1<R) (ht : 1<S)
    (hc : RowClose (R*F) (S*F)) :
    (R%3=2 ∨ S%3=2) ∧ (∀ x, Factor F x → x≠s → x%3=1) ∧
      (R<S → R%3=2) ∧ (S<R → S%3=2) := by
  have hf := Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (show 0<R*(S*F) by rw [←h];have := f.low.1;omega))
  have hn : R≠S := fun e=>hc.ne (by rw [e])
  rcases Nat.lt_or_gt_of_ne hn with he|he
  · have hl := Nat.le_of_mul_le_mul_right (show S*F≤6*R*F by
      rw [Nat.mul_assoc];exact hc.right) hf
    have hh := f.ratio h hs hr he hl
    exact ⟨.inl hh,fun _=>f.share h hs hr he hl,fun _=>hh,by omega⟩
  have hl := Nat.le_of_mul_le_mul_right (show R*F≤6*S*F by
    rw [Nat.mul_assoc];exact hc.left) hf
  rw [Nat.mul_left_comm] at h
  have hh := f.ratio h hs ht he hl
  exact ⟨.inr hh,fun _=>f.share h hs ht he hl,by omega,fun _=>hh⟩

end A211384Rounding
#print axioms A211384Rounding.SingleRow.ratio
#print axioms A211384Rounding.SingleRow.share
#print axioms A211384Rounding.SingleRow.shared
