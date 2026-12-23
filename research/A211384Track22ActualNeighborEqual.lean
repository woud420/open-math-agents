import A211384Track22ActualNeighborSmall

/-!
# A single quotient and remainder test for a descending step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem short_quotient_window (hp : 0 < p) (hb : 0 < b) (hx : b+1 = x) (hy : x < y)
    (hw : Q p y*(a y-a b) < a b) :
    let d := a (p*y)-a (p*x)
    let c := Q p y - d/a b
    (a x = a b+1 ↔ Q p y*(a y-a b) < d%a b + 2*c) := by
  dsimp only
  have hl := strict_index (show b < x by omega)
  have hh := strict_index hy
  obtain ⟨ht,hf⟩ := short_quotient_floor hb (by omega : b < x) hy hw
  have he := Nat.mod_add_div (a (p*y)-a (p*x)) (a b)
  have ha := Nat.mul_le_mul_right (a b) ht
  have hx' := Nat.mul_le_mul_left (Q p x) hl.le
  have hy' := Nat.mul_le_mul_left (Q p y) (hl.trans hh).le
  have ht' := term_mono (Nat.mul_le_mul_left p hy.le)
  have hv := q_pos hp (show 0 < x by omega)
  rw [hf,Nat.mul_comm (a b),Nat.sub_mul] at he
  rw [quot] at hx' hy'
  rw [hf,Nat.sub_sub_self ht,Nat.mul_sub,quot]
  constructor
  · intro hj
    have hr := quot p x
    rw [hj,Nat.mul_add,Nat.mul_one] at hr
    omega
  intro hj
  have hv' : Q p x*a x < Q p x*(a b+2) := by
    rw [quot,Nat.mul_add,Nat.mul_comm (Q p x) 2];omega
  have := Nat.lt_of_mul_lt_mul_left hv'
  omega

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.short_quotient_window
