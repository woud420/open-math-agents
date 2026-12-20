import A211384Track22DeletionList
import A211384Track22Row

/-!
# Repeated prime resets at any scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem rung_deleted (hp : IsPrime p) (hl : ∀ d, d∈l ↔ Removed p x d) :
    ∀ d, d∈l.map (p*·) ↔ Removed p (p*x) d := by
  intro d
  rw [List.mem_map]
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨r,hr,hr',he⟩ := (hl _).mp hu
    exact ⟨r,hr,hr',by rw [he,Nat.mul_left_comm]⟩
  rintro ⟨r,hr,hr',he⟩
  obtain ⟨u,hu⟩ := (hr.coprime_of_not_dvd (by
    intro hh
    have := (hp.factors r hh).resolve_left (by have := hr.large;omega)
    omega)).dvd_of_dvd_mul_left (show r∣p*x from ⟨d,he⟩)
  rw [hu,Nat.mul_left_comm] at he
  exact ⟨u,(hl _).mpr ⟨r,hr,hr',hu⟩,Nat.mul_left_cancel
    (by have := hr.large;omega : 0<r) he⟩

theorem rung_fee (hp : 0<p) (hl : ∀ i∈l, 0< i) :
    fee p (l.map (p*·))*fee p l=fee (p*p) l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    have hd := hl _ (.head _)
    rw [List.map_cons,fee_cons,fee_cons,fee_cons,Nat.mul_mul_mul_comm,
      ih (fun _ hi=>hl _ (.tail _ hi)),←q_mul hp hd]

theorem rung_same (hp : IsPrime p) (hx : 0<x) (hl : ∀ d, d∈l ↔ Removed p x d)
    (ha : a (p*x)=modulus (p*x)) (hb : a (p*(p*x))=modulus (p*(p*x))) :
    a (p*(p*x))≤fee (p*p) l*a x := by
  have hp' : 0<p := by have := hp.large;omega
  have h₁ := deletion_bound hp hx hl
    (by rw [Nat.one_mul];exact Nat.le_of_eq ha : a (p*x)≤1*modulus (p*x))
  have h₂ := deletion_bound hp (Nat.mul_pos hp' hx) (rung_deleted hp hl)
    (by rw [Nat.one_mul];exact Nat.le_of_eq hb : a (p*(p*x))≤1*modulus (p*(p*x)))
  rw [Nat.one_mul] at h₁ h₂
  have h₃ := Nat.mul_le_mul_right (a x) (Nat.mul_le_mul h₂ h₁)
  rw [Nat.mul_assoc,quot,quot,rung_fee hp'
    (fun _ hi=>Nat.pos_of_dvd_of_pos ((hl _).mp hi).dvd hx)] at h₃
  exact h₃

end A211384Rounding
#print axioms A211384Rounding.rung_deleted
#print axioms A211384Rounding.rung_fee
#print axioms A211384Rounding.rung_same
