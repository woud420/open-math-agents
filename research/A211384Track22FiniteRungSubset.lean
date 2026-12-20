import A211384Track22FiniteRungOddBase

/-!
# Interval bounds on a selected subset of the prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

theorem rung_sub_width (hl : l⊆z.primeFactors) (ht : ∀ r∈l,p^k<r)
    (he : ¬RungPack z p k m) : ScaleWidth (p^k) l m := by
  intro i hi
  let e := l.filter (fun j=>i≤j ∧ j<p^k*i)
  apply Nat.le_of_not_lt
  intro hh
  apply he
  refine ⟨e,⟨?_,?_⟩,hh⟩
  · intro j hj
    have hv := (Finset.mem_filter.mp hj).1
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp (hl hv)
    exact ⟨⟨prime_iff.mpr hp,hd⟩,ht _ hv⟩
  intro u hu v hv
  exact Nat.lt_of_lt_of_le (Finset.mem_filter.mp hu).2.2
    (Nat.mul_le_mul_left _ (Finset.mem_filter.mp hv).2.1)

theorem rung_sub_image (hm : l⊆z.primeFactors) (ht : 1<v) (hw : 0<w)
    (hl : ScaleWidth v l m) :
    ScaleWidth v (l.image (fun r=>w*(z/r))) m := by
  intro i hi
  let s := l.filter (fun r=>i≤w*(z/r) ∧ w*(z/r)<v*i)
  have hs : ∀ j∈s, ∀ r∈s, r<v*j := by
    intro j hj r hr
    obtain ⟨hj,_,hj'⟩ := Finset.mem_filter.mp hj
    obtain ⟨hr,hr',_⟩ := Finset.mem_filter.mp hr
    have he (u : Nat) (hu : u∈l) : u*(w*(z/u))=w*z := by
      rw [Nat.mul_left_comm,Nat.mul_div_cancel' (Nat.mem_primeFactors.mp (hm hu)).2.1]
    have ht : w*(z/j)<v*(w*(z/r)) := Nat.lt_of_lt_of_le hj' (Nat.mul_le_mul_left v hr')
    have hh := Nat.mul_lt_mul_of_pos_left ht (Nat.mem_primeFactors.mp (hm hj)).1.pos
    rw [he _ hj,←he r hr] at hh
    exact Nat.lt_of_mul_lt_mul_right (a:=w*(z/r)) (by rw [Nat.mul_assoc,Nat.mul_left_comm v];exact hh)
  have hf : s.Nonempty := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact ⟨j,Finset.mem_filter.mpr ⟨hj,Nat.le_refl _,lt_index ht (Nat.mul_pos hw (tie_mass_div (hm hj)).1)⟩⟩
  let b := s.min' hf
  have hb := s.min'_mem hf
  have ht : s⊆l.filter (fun j=>b≤j ∧ j<v*b) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,Finset.min'_le _ _ hj,hs _ hb _ hj⟩
  rw [Finset.filter_image]
  exact Nat.le_trans Finset.card_image_le
    (Nat.le_trans (Finset.card_le_card ht) (hl _ (Finset.mem_filter.mp hb).1))

end A211384Rounding
#print axioms A211384Rounding.rung_sub_width
#print axioms A211384Rounding.rung_sub_image
