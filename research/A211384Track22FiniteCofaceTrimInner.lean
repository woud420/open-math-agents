import A211384Track22FiniteCofaceTrimProject

/-!
# A large multiplier at the deleted index pushes the required spike strictly earlier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.trim_project_fee (h : Prior n) (hp : IsPrime p) (hr : 1<r) (hx : 1<x)
    (hn : p*(r*x)≤n) (ha : TallJump p (r*x)) (he : a (p*(r*x))=modulus (p*(r*x)))
    (hu : 0<u) (hu' : u<p) (ho : ¬2∣u ∨ ¬2∣r)
    (hb : 7*trimFuel p (r*x) x*(a (u*x)+(p*x-u*x)*b)≤a (r*x-1)*G p r x*a (u*x)) :
    ∃ d, u*x<d ∧ d≤p*x ∧ b<modulus d := by
  by_contra! hf
  have hz := Nat.mul_pos (Nat.zero_lt_of_lt hr) (by omega : 0<x)
  have hv := Nat.le_of_dvd (trim_fuel_pos (Nat.zero_lt_of_lt hp.large))
    (trim_fuel_div hp hz (Nat.dvd_mul_left x r) he)
  have ht := Nat.le_mul_of_pos_left x hu
  have hl := face_window_fee (by omega : 2≤u*x) (Nat.mul_le_mul_right x hu'.le) hf
  exact Nat.not_le_of_lt (h.trim_project hp hr hx hn ha he hu hu' ho)
    (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 7 hv) hl) hb)

theorem Prior.trim_inner (h : Prior n) (hp : IsPrime p) (hr : 1<r) (hx : 1<x)
    (hn : p*(r*x)≤n) (ha : TallJump p (r*x)) (he : a (p*(r*x))=modulus (p*(r*x)))
    (hu : 0<u) (hu' : u<p) (ho : ¬2∣u ∨ ¬2∣r)
    (hm : 2≤multiplier (p*x))
    (hb : 14*trimFuel p (r*x) x*(a (u*x)+(p*x-1-u*x)*b)≤a (r*x-1)*G p r x*a (u*x)) :
    ∃ d, u*x<d ∧ d<p*x ∧ b<modulus d := by
  by_contra! hf
  have hz := Nat.mul_pos (Nat.zero_lt_of_lt hr) (by omega : 0<x)
  have hv := Nat.le_of_dvd (trim_fuel_pos (Nat.zero_lt_of_lt hp.large))
    (trim_fuel_div hp hz (Nat.dvd_mul_left x r) he)
  have ht := Nat.le_mul_of_pos_left x hu
  have hh := Nat.mul_lt_mul_of_pos_right hu' (by omega : 0<x)
  have hl := face_window_fee (b:=b) (by omega : 2≤u*x) (by omega : u*x≤p*x-1)
    (fun d hd hd'=>hf d hd (by omega))
  have hw := Nat.mul_le_mul_right (modulus (p*x)) hm
  rw [multiplier_eq (by omega : 0<p*x)] at hw
  have hy := step_le (by omega : 3≤p*x)
  have hf' : a (p*x)≤2*(a (u*x)+(p*x-1-u*x)*b) := by omega
  apply Nat.not_le_of_lt (h.trim_project hp hr hx hn ha he hu hu' ho)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 7 hv) hf')
  rwa [←Nat.mul_assoc,Nat.mul_right_comm 7]

end A211384Rounding
#print axioms A211384Rounding.Prior.trim_project_fee
#print axioms A211384Rounding.Prior.trim_inner
