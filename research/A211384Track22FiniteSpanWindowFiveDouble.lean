import A211384Track22FiniteSpanWindowFiveFull

/-!
# Combining the two even resets into one list of quotients
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem span_double_deleted (hl : ∀ d, d∈l ↔ Removed 2 x d) :
    ∀ d, d∈l.map (2*·) ↔ Removed 2 (2*x) d := by
  intro d
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨r,hr,hr',he⟩ := (hl _).mp hu
    exact ⟨r,hr,hr',by rw [he,Nat.mul_left_comm]⟩
  rintro ⟨r,hr,hr',he⟩
  obtain ⟨u,hu⟩ := (hr.coprime_of_not_dvd (by
    intro hh
    have := (twoPrime.factors r hh).resolve_left (by have := hr.large;omega)
    omega)).dvd_of_dvd_mul_left (show r∣2*x from ⟨d,he⟩)
  rw [hu,Nat.mul_left_comm] at he
  exact ⟨u,(hl _).mpr ⟨r,hr,hr',hu⟩,Nat.mul_left_cancel
    (by have := hr.large;omega : 0<r) he⟩

theorem span_fee_double (hl : ∀ i∈l, 0< i) :
    fee 2 (l.map (2*·))*fee 2 l=fee 4 l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd := hl _ (.head _)
    rw [List.map_cons,fee_cons,fee_cons,fee_cons,Nat.mul_mul_mul_comm,
      ih (fun _ hi=>hl _ (.tail _ hi)),←q_mul (by decide : 0<2) hd]

theorem span_five_double (hx : 0<x) (hl : ∀ d, d∈l ↔ Removed 2 x d)
    (ha : a (2*x)=modulus (2*x)) (hb : a (2*(2*x))=modulus (2*(2*x))) :
    a (2*(2*x))≤fee 4 l*a x := by
  have h₁ := deletion_bound twoPrime hx hl
    (by rw [Nat.one_mul];exact Nat.le_of_eq ha : a (2*x)≤1*modulus (2*x))
  have h₂ := deletion_bound twoPrime (by omega : 0<2*x) (span_double_deleted hl)
    (by rw [Nat.one_mul];exact Nat.le_of_eq hb : a (2*(2*x))≤1*modulus (2*(2*x)))
  rw [Nat.one_mul] at h₁ h₂
  have h₃ := Nat.mul_le_mul_right (a x) (Nat.mul_le_mul h₂ h₁)
  rw [Nat.mul_assoc,quot,quot,span_fee_double
    (fun _ hi=>Nat.pos_of_dvd_of_pos ((hl _).mp hi).dvd hx)] at h₃
  exact h₃

end A211384Rounding
#print axioms A211384Rounding.span_double_deleted
#print axioms A211384Rounding.span_fee_double
#print axioms A211384Rounding.span_five_double
