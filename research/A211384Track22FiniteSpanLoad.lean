import A211384Track22FiniteSpanNearMinimum

/-!
# An explicit variable shift for a product of quotient bounds
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def spanStride (p : Nat) := if p=2 then 2 else 1

def spanShift (p d k : Nat) :=
  let j := (k-1)/d
  if p=2 ∧ ¬2∣j then j+2 else j+1

def spanNext (p d k : Nat) := p*(spanShift p d k*d)

def spanLoad (p : Nat) : List Nat → Nat
  | [] => 2
  | d::l => spanNext p d (spanLoad p l)

theorem span_shift (h : IsPrime p) (hd : 0<d) (hk : 0<k) :
    0<spanShift p d k ∧ (p≠2 ∨ ¬2∣spanShift p d k) ∧
    k≤spanShift p d k*d ∧ spanShift p d k*d<k+spanStride p*d := by
  let j := (k-1)/d
  have h₁ : j*d≤k-1 := Nat.div_mul_le_self _ _
  have h₂ : k-1<(j+1)*d := Nat.lt_mul_div_succ _ hd |>.trans_eq (Nat.mul_comm ..)
  have h₃ := h.large
  rw [Nat.succ_mul] at h₂
  unfold spanShift spanStride
  change 0<(if p=2 ∧ ¬2∣j then j+2 else j+1) ∧ _
  simp only [show (k-1)/d=j from rfl]
  generalize hj : (k-1)/d = z at *
  rw [show j=z from hj] at h₁ h₂ ⊢
  clear hj j
  split <;> split <;> simp only [Nat.succ_mul] <;> omega

theorem span_next (h : IsPrime p) (hd : 0<d) (hk : 0<k) :
    k≤spanNext p d k ∧ spanNext p d k<p*(k+spanStride p*d) := by
  have h₀ := h.large
  have hh := span_shift h hd hk
  exact ⟨Nat.le_trans hh.2.2.1 (Nat.le_mul_of_pos_left _ (by omega)),
    Nat.mul_lt_mul_of_pos_left hh.2.2.2 (by omega)⟩

theorem span_load_pos (h : IsPrime p) (hd : ∀ d∈l, 1<d) : 1<spanLoad p l := by
  induction l with
  | nil => rw [spanLoad];decide
  | cons d l ih =>
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp hd
    have hi := ih hl
    exact Nat.lt_of_lt_of_le hi (span_next h (by omega) (by omega)).1

theorem Prior.span_load (h : Prior n) (hp : IsPrime p) (hd : ∀ d∈l, 1<d)
    (hn : spanLoad p l<n) :
    fee p l*a 2 ≤ a (spanLoad p l) := by
  induction l with
  | nil => rw [fee_nil,spanLoad,Nat.one_mul]
  | cons d l ih =>
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp hd
    have hi := span_load_pos hp hl
    have h₁ := (span_next hp (by omega : 0<d) (by omega : 0<spanLoad p l)).1
    rw [spanLoad] at hn
    obtain ⟨hj,ho,hu,_⟩ := span_shift hp (by omega : 0<d) (by omega : 0<spanLoad p l)
    have hh := h.scale hp hd hj ho hn
    rw [fee_cons,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul hh (Nat.le_trans
      (ih hl (Nat.lt_of_le_of_lt h₁ hn)) (term_mono hu))) (Nat.le_of_eq (quot ..))

end A211384Rounding
#print axioms A211384Rounding.span_shift
#print axioms A211384Rounding.span_next
#print axioms A211384Rounding.span_load_pos
#print axioms A211384Rounding.Prior.span_load
