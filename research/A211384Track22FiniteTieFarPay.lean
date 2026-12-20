import A211384Track22FiniteTieFarInterval

/-!
# Uniform absorption of the doubling quotient at a long deletion
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_shift (h : Prior n) (ht : 600≤t) (hx : 0<x) (hn : 5*(t*x)<n) :
    Q 2 (15*x)*a (2*(t*x))≤a (5*(t*x)) := by
  let k := (t/12)*2-1
  have hk : 0<k ∧ ¬2∣k ∧ 2*t≤15*k ∧ 30*k≤5*t := by unfold k;omega
  have he := Nat.mul_le_mul_right x hk.2.2.1
  have hf := Nat.mul_le_mul_right x hk.2.2.2
  rw [Nat.mul_assoc,Nat.mul_assoc 15,Nat.mul_left_comm 15 k] at he
  rw [Nat.mul_assoc,Nat.mul_assoc 5,show 30*(k*x)=2*(k*(15*x)) by
    rw [Nat.mul_left_comm k];omega] at hf
  have hp := h.scale twoPrime (by omega : 1<15*x) hk.1 (.inr hk.2.1) (by omega)
  have hi := Nat.mul_le_mul hp (term_mono he)
  rw [quot] at hi
  exact Nat.le_trans hi (term_mono hf)

theorem Prior.tie_fifteen_pay (h : Prior n) (ht : 200000000≤t) (hx : 0<x)
    (hd : 5*(t*x)<d) (he : d≤160000*v) (hn : v<n) :
    Q 2 (15*x)*d≤a v := by
  have hv := Nat.mul_le_mul_right x ht
  let b := v/(5*x)
  have hb := Nat.div_add_mod v (5*x)
  have hh := Nat.mod_lt v (by omega : 0<5*x)
  rw [show 5*x*(v/(5*x))=5*(b*x) by unfold b;ac_rfl] at hb
  have ha : 600≤b := by
    by_contra! ho
    have := Nat.mul_le_mul_right x (by omega : b≤600)
    omega
  have hz := h.tie_fifteen_shift ha hx (by omega)
  have h₁ := h.small_cube (by omega : 324≤2*(b*x)) (by omega)
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul (by omega : 800≤2*(b*x))
    (by omega : 800≤2*(b*x))) (Nat.le_refl (2*(b*x)))
  exact Nat.le_trans (Nat.mul_le_mul_left _ (by omega : d≤a (2*(b*x))))
    (Nat.le_trans hz (term_mono (by omega)))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_shift
#print axioms A211384Rounding.Prior.tie_fifteen_pay
