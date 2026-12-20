import A211384Track22FiniteTieBoostSharp
import A211384Track22InterpTieScale

/-!
# Charging every projected divisor in a single doubled interval
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_local (h : Peak 2 q z) (hw : Widest 2 q z) (hq : z<q)
    (hd : 1<d) (hh : 2*d≤q ∨ d=q ∧ 2∣z) (hu : 0<u) (hv : u≤v)
    {l : List Nat} (hl : l.Pairwise (· > ·))
    (ht : ∀ i∈l, u< i ∧ i≤v ∧ ∃ r, z=r*i ∧ 1<r ∧ ¬2∣r) :
    Q 2 d^l.length*a (q*u) ≤ (Q 2 z-1)^l.length*a (q*v) := by
  have hp := h.pair.right.large
  induction l generalizing v with
  | nil => simpa using term_mono (Nat.mul_le_mul_left q hv)
  | cons i l ih =>
    obtain ⟨hi,hv,r,he,hr,ho⟩ := ht i (.head _)
    obtain ⟨hh',hl⟩ := List.pairwise_cons.mp hl
    have hv' := ih (by omega : u≤ i-1) hl (by
      intro j hj
      obtain ⟨hj',_,hh⟩ := ht j (.tail _ hj)
      have : j< i := hh' j hj
      exact ⟨hj',by omega,hh⟩)
    have h₁ := h.tie_scale hw hq hr ho he
    have h₂ : 2*d≤q ∨ d=q ∧ 2∣i := by
      rcases hh with hh|⟨hh,hz⟩
      · exact .inl hh
      rw [he] at hz
      exact .inr ⟨hh,(Nat.prime_two.dvd_mul.mp hz).resolve_left ho⟩
    have h₃ := h.before.tie_charge hp (by omega : 1< i) (by
      rw [Nat.mul_assoc]
      have := Nat.le_mul_of_pos_left i (by omega : 0<r)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) hd h₂
    rw [List.length_cons,Nat.pow_succ',Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hv') ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.le_of_lt h₃)
      (Nat.mul_le_mul (by omega) (term_mono (Nat.mul_le_mul_left q hv))))

theorem Peak.tie_octave (h : Peak 2 q z) (hw : Widest 2 q z) (hq : z<q)
    (hd : 1<d) (hh : 2*d≤q ∨ d=q ∧ 2∣z)
    (hu : 0<u) (he : z=r*u) (hr : 1<r) (ho : ¬2∣r)
    {l : List Nat} (hl : l.Pairwise (· > ·))
    (ht : ∀ i∈l, u< i ∧ i≤2*u ∧ ∃ r, z=r*i ∧ 1<r ∧ ¬2∣r) :
    Q 2 d^l.length ≤ (Q 2 z-1)^(l.length+1) := by
  have hv := h.tie_local hw hq hd hh hu (by omega) hl ht
  have hp := h.pair.right.large
  have hl' := h.tie_scale hw hq hr ho he
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos (by omega : 0<q) hu))
  rw [Nat.pow_succ,Nat.mul_assoc]
  rw [Nat.mul_left_comm q 2,←quot 2 (q*u)] at hv
  exact Nat.le_trans hv (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_local
#print axioms A211384Rounding.Peak.tie_octave
