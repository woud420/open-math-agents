import A211384Track22SpanLeast

/-!
# Composite quotient comparisons forced by every large jump
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def NeighborDrop (r y : Nat) :=
  ∃ i, 26≤i ∧ y-2≤i ∧ i<y ∧ ¬IsPrime i ∧ Q r i<Q r y

def DeletionDrop (z : Nat) :=
  ∃ r y, IsPrime r ∧ r*y∣z ∧ MinimalJump (r*y) ∧
    (∀ d, 1<d → d∣r*y → r≤d) ∧ ¬IsPrime y ∧ r*r≤y ∧ 28≤y ∧
    NeighborDrop r y ∧
    ∀ t x, 1<t → 3≤x → r*y=t*x →
      Q t (x-1)<Q t x ∧ (28≤x → NeighborDrop t x)

theorem Prior.deletion_drop (h : Prior n) (hz : 3≤z) (hn : z<n)
    (hh : 2*a (z-1)<a z) : DeletionDrop z := by
  obtain ⟨w,hw,hm⟩ := minimal_jump hz hh
  have hv := Nat.le_of_dvd (by omega : 0<z) hw
  obtain ⟨r,y,hr,rfl,hl,hc,hs,hy⟩ := h.least_jump hm (by omega)
  refine ⟨r,y,hr,hw,hm,hl,hc,hs,hy,minimal_composite_any hm hr.large hy,?_⟩
  intro t x ht hx he
  rw [he] at hm
  exact ⟨minimal_loss hm ht hx,minimal_composite_any hm ht⟩

theorem Peak.all_deletions (h : Peak p q z) (hz : 24≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    DeletionDrop z ∧ DeletionDrop (p*z) ∧ DeletionDrop (q*z) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := h.step_required hz hb hs hf
  have hp := h.pair.left.large
  have hq := h.pair.right.large
  have hu := lt_index hp (by omega : 0<z)
  have hv := lt_index hq (by omega : 0<z)
  have hw := lt_index hp (by omega : 0<q*z)
  have hx := lt_index hq (by omega : 0<p*z)
  rw [←Nat.mul_assoc] at hw
  rw [Nat.mul_left_comm,←Nat.mul_assoc] at hx
  exact ⟨h.before.deletion_drop (by omega) (by omega) h₁,
    h.before.deletion_drop (by omega) hx h₂,h.before.deletion_drop (by omega) hw h₃⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.deletion_drop
#print axioms A211384Rounding.Peak.all_deletions
