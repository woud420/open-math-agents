import A211384Track22FiniteRungMany

/-!
# Reciprocal intervals preserve the overlap bound
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem rung_power_upper (h : Prior n) (hp : IsPrime p) (hz : 0<z) (hn : z≤n)
    (hs : SmallFour z) (hr : r∈z.primeFactors) (hw : 0<w)
    (ht : p^k*w<r) (ho : 2<p) :
    Q p (w*(z/r))^k≤Q (p^k) (w*(z/r)) ∧ (p^k)*(w*(z/r))≤z-1 := by
  have hi := rung_delete_gt hz hs hr
  have hx := Nat.lt_of_lt_of_le hi (Nat.le_mul_of_pos_left (z/r) hw)
  have hv := Nat.mul_lt_mul_of_pos_right ht (by omega : 0<z/r)
  rw [Nat.mul_assoc,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1] at hv
  have he := h.tie_lift_repeat (by omega : 0<p) (odd_prime_not_even hp ho) hx
    (by decide : 0<1) (t:=k) (by rw [Nat.one_mul];omega)
  rw [Nat.one_mul,←quot (p^k)] at he
  exact ⟨Nat.le_of_mul_le_mul_right he (positive (by omega)),by omega⟩

def RungPack (z p k m : Nat) :=
  ∃ e, ScalePacket z (p^k) (p^k) e ∧ m<e.card

theorem rung_width (ht : ∀ r∈z.primeFactors,p^k<r)
    (he : ¬RungPack z p k m) : ScaleWidth (p^k) z.primeFactors m := by
  intro i hi
  let e := z.primeFactors.filter (fun j=>i≤j ∧ j<p^k*i)
  apply Nat.le_of_not_lt
  intro hh
  apply he
  refine ⟨e,⟨?_,?_⟩,hh⟩
  · intro j hj
    have hv := (Finset.mem_filter.mp hj).1
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hv
    exact ⟨⟨prime_iff.mpr hp,hd⟩,ht _ hv⟩
  intro u hu v hv
  exact Nat.lt_of_lt_of_le (Finset.mem_filter.mp hu).2.2
    (Nat.mul_le_mul_left _ (Finset.mem_filter.mp hv).2.1)

theorem rung_width_image (ht : 1<v) (hw : 0<w)
    (hl : ScaleWidth v z.primeFactors m) :
    ScaleWidth v (z.primeFactors.image (fun r=>w*(z/r))) m := by
  intro i hi
  let s := z.primeFactors.filter (fun r=>i≤w*(z/r) ∧ w*(z/r)<v*i)
  have hs : ∀ j∈s, ∀ r∈s, r<v*j := by
    intro j hj r hr
    obtain ⟨hj,_,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨hr,hr',_⟩ := Finset.mem_filter.mp hr
    have he (u : Nat) (hu : u∈z.primeFactors) : u*(w*(z/u))=w*z := by
      rw [Nat.mul_left_comm,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hu).2.1]
    have ht : w*(z/j)<v*(w*(z/r)) := Nat.lt_of_lt_of_le hj' (Nat.mul_le_mul_left v hr')
    have hh := Nat.mul_lt_mul_of_pos_left ht (Nat.mem_primeFactors.mp hj).1.pos
    rw [he _ hj,←he r hr] at hh
    exact Nat.lt_of_mul_lt_mul_right (a:=w*(z/r)) (by rw [Nat.mul_assoc,Nat.mul_left_comm v];exact hh)
  have hf : s.Nonempty := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,Nat.le_refl _,lt_index ht (Nat.mul_pos hw (tie_mass_div hj).1)⟩⟩
  let b := s.min' hf
  have hb := s.min'_mem hf
  have ht : s⊆z.primeFactors.filter (fun j=>b≤j ∧ j<v*b) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,Finset.min'_le _ _ hj,hs _ hb _ hj⟩
  rw [Finset.filter_image]
  exact Nat.le_trans Finset.card_image_le
    (Nat.le_trans (Finset.card_le_card ht) (hl _ (Finset.mem_filter.mp hb).1))

end A211384Rounding
#print axioms A211384Rounding.rung_power_upper
#print axioms A211384Rounding.rung_width
#print axioms A211384Rounding.rung_width_image
