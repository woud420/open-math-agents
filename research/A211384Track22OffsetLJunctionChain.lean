import A211384Track22OffsetLJunctionLead

/-!
# The complete cost estimate for a least prime of residue one
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


theorem OffJunction.chain (f : OffJunction n b p A t) (g : JunctionRate p k j m)
    (ht : 24*t*t≤d) (ho : (d::l).Pairwise (· < ·)) (hl : ∀ i∈d::l, Removed p A i) :
    halfQ (p*d)*fee p (d::l) ≤ b^(11*m+8*m*l.length)*(b^(2*m)*halfQ A^m) := by
  have h₀ := f.lo
  have h₁ := f.large
  have h₂ := g.pay
  have hh := Nat.le_mul_of_pos_right (24*t) (by omega : 0<t)
  have hb := Nat.lt_of_lt_of_le (q_pos (by decide) (Nat.lt_trans Nat.zero_lt_one f.low.1))
    f.low.2.2
  have hd := hl _ (.head _)
  have h₃ := Nat.le_mul_of_pos_left d (by omega : 0<p)
  obtain ⟨_,hc,_⟩ := f.part_pair hd.dvd (by omega)
  have h₄ (i) (hi : 0< i) : halfQ (p*d)≤b*thirdQ (p*d)^i :=
    Nat.le_trans (off_junction_half (by omega) hc)
      (Nat.mul_le_mul_left _ (Nat.le_self_pow (Nat.ne_of_gt hi) _))
  by_cases he : ∃ x∈d::l, ∃ y∈d::l, x<y ∧ y≤6*x
  · obtain ⟨x,hx,y,hy,hu,hv⟩ := he
    have h₅ := (List.pairwise_cons.mp ho).1
    have h₆ : d≤x := by rcases List.mem_cons.mp hx with h|h;omega;exact Nat.le_of_lt (h₅ x h)
    have h₇ := (List.mem_cons.mp hy).resolve_left (by omega)
    rcases List.mem_cons.mp hx with h|h
    · subst x
      apply Nat.le_trans (Nat.mul_le_mul_right _ (h₄ (k+1) (by omega)))
      rw [Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (f.meet g ht ho hl h₇ hv))
      rw [←Nat.mul_assoc,←Nat.pow_succ']
      have := g.lower
      have := Nat.mul_le_mul_right l.length (by omega : 4*m≤8*m)
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
    have hm : 0<halfQ (p*d) := q_pos (by decide) (by omega)
    have hv' : halfQ (p*d)≤b^(2*m)*halfQ (p*d)^1 := by
      rw [Nat.pow_one];exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)
    have h₈ := solo_pay hm hb hv' (f.bill g.toSoloRate hd (by omega)).1
      (by have := g.room;omega : 1+(j+1)≤2*(k+1))
    rw [show 2*m+2*m=4*m by omega] at h₈
    apply Nat.le_trans (f.lead g ht ho hl h h₇ hu hv h₈)
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))
  have hw : ∀ x∈d::l, ∀ y∈d::l, x<y → 6*x<y := by
    intro x hx y hy hu
    exact Nat.lt_of_not_ge (fun hv=>he ⟨x,hx,y,hy,hu,hv⟩)
  have := g.lower
  apply Nat.le_trans (Nat.mul_le_mul_right _ (h₄ m (by omega)))
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (f.run g.toSoloRate (by omega) ho hl hw))
  rw [←Nat.mul_assoc,←Nat.pow_mul,←Nat.pow_succ',Nat.mul_succ]
  have := Nat.mul_le_mul_right l.length (by omega : 4*m≤8*m)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb (by omega))

end A211384Rounding
#print axioms A211384Rounding.OffJunction.chain
