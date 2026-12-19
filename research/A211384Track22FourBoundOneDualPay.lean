import A211384Track22FourBoundOneDualRound

/-!
# Cost estimates for regular, exceptional and terminal centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleDual.bill (f : SingleDual n b p A t) (g : DualRate p k j m)
    (hd : Removed p A d) (ht : t≤d) :
    Q p d≤b^(2*m)*halfQ (p*d)^(j+1) ∧
    ((p*d)%3=1 → Q p d≤b^(2*m)*halfQ (p*d)^(k+1)) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  obtain ⟨h₃,h₄,hn⟩ := f.part_pair hd.dvd (by omega)
  have h₅ := Nat.mul_le_mul_right d h₀
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) h₃
  constructor
  · have hv := f.before.single_cube (by omega : 10000≤d) (by omega) hn h₃ h₄
      (Nat.mul_le_mul_right _ g.three)
    rw [←quot p] at hv
    apply Nat.le_trans (Nat.le_of_mul_le_mul_right hv (positive (by omega)))
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
  intro he
  have hh := f.third hd ht he
  apply Nat.le_trans (f.before.twin_upper (by omega) h₀ g.five hn h₃ h₄ hh)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))


theorem SingleDual.last_bill (f : SingleDual n b p A t) (g : DualRate p k j m)
    (hd : Removed p A d) (ht : t≤d) : Q p d≤b^(2*m)*halfQ A^(k+1) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  obtain ⟨h₃,h₄,hn⟩ := f.part_pair hd.dvd (by omega)
  have h₅ := f.top hd (by omega)
  have hv := Nat.le_mul_of_pos_left d (by omega : 0<p)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (by omega)) h₃
  have hi := f.part (Nat.dvd_mul_left A p) (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k≠0 by have := g.small;omega)
  have hh := f.before.single_half (by omega) hv h₅ hi.2.1 h₃ h₄ hi.2.2
    (Nat.mul_le_mul_right _ g.five)
  rw [←quot p] at hh
  apply Nat.le_trans (Nat.le_of_mul_le_mul_right hh (positive (by omega)))
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

theorem SingleBaseTwo.final (f : SingleBaseTwo n b p A t) (hd : Removed p A d)
    (ht : t≤d) : halfQ (p*d)≤b*halfQ A := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := f.top hd (by omega)
  have h₃ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  obtain ⟨i,hi,ho,hl,hu⟩ := odd_above (by omega : 0<(p*d+1)/2) (by omega : 0<(A+1)/2)
  have hv := f.part (Nat.dvd_mul_left A p) (by omega)
  exact f.before.fo_compress (by omega : 1<(p*d+1)/2) (by decide : 0<2) hi
    (.inr ho) hl (by omega) (by omega : A≤2*((A+1)/2)) hv.2.1 hv.2.2

theorem SingleDual.top_bill (f : SingleDual n b p A t) (g : DualRate p k j m) (ht : t≤A) :
    halfQ A^m≤b*Q p A := by
  have h₀ := f.bound
  have h₁ := f.large
  have := g.fit
  have h₂ := Nat.mul_le_mul_right A (show 2^m+1≤p from g.fit)
  rw [Nat.add_mul,Nat.one_mul] at h₂
  have hh := f.before.single_put (by omega : 10000≤A)
    (by rw [Nat.mul_add,Nat.mul_one];omega : 2^m*(A+1)≤p*A) f.low.2.1 f.low.2.2
  apply Nat.le_of_mul_le_mul_right _ (positive f.pos)
  rwa [Nat.mul_assoc,quot]

end A211384Rounding
#print axioms A211384Rounding.SingleDual.bill
#print axioms A211384Rounding.SingleDual.last_bill
#print axioms A211384Rounding.SingleBaseTwo.final
#print axioms A211384Rounding.SingleDual.top_bill
