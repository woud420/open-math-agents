import A211384Track22InterpPackPredecessor

/-!
# The integer difference at the two prime predecessors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_gap (hq : IsPrime q) (hl : 3≤q) (hz : 1<z) (ht : z≤q)
    (hw : u*interior q z<a (2*q)) :
    Q (z-1) q<Q z (q-1) ∧
    u*(Q z (q-1)-Q (z-1) q)*a q < Q 2 q*a q+u*Q z (q-1) := by
  have he := prime_step hq hl
  have hh : q*(z-1)≤z*(q-1) := by
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_one,Nat.mul_one,Nat.mul_comm q z]
    omega
  have hi : z*(q-1)≤q*z-1 := by
    have := Nat.le_mul_of_pos_right z (by omega : 0<q)
    rw [Nat.mul_sub,Nat.mul_one,Nat.mul_comm q z]
    omega
  have ha : Q z (q-1)*a q=a (z*(q-1))+Q z (q-1) := by
    rw [he,Nat.mul_succ,quot]
  have hb : Q (z-1) q*a q=a (q*(z-1)) := by rw [quot,Nat.mul_comm]
  have hc := term_mono hh
  have hd := term_mono hi
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=a q)
    have := q_pos (by omega : 0<z) (by omega : 0<q-1)
    omega
  have hm : (Q z (q-1)-Q (z-1) q)*a q≤interior q z+Q z (q-1) := by
    rw [interior,Nat.sub_mul]
    omega
  rw [Nat.mul_assoc u,quot]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hm)
    (by rw [Nat.mul_add];omega)

theorem tie_gap_cost (hq : IsPrime q) (hl : 3≤q) (hz : 1<z) (ht : z≤q)
    (hw : u*interior q z<a (2*q)) (hu : 1<u)
    (hm : u*Q z q≤a q) :
    Q (z-1) q<Q z (q-1) ∧ u*(Q z (q-1)-Q (z-1) q)≤Q 2 q := by
  obtain ⟨hi,hg⟩ := tie_gap hq hl hz ht hw
  have hp := q_pos (by omega : 0<z) (by omega : 0<q)
  have hh := lt_index hu hp
  have hc : Q z (q-1)≤a q := by
    apply Nat.le_of_not_lt
    intro hx
    have := unit_carry (by omega : 0<z) (by omega : 1<q) (prime_step hq hl)
      (Nat.le_refl _) (Nat.le_of_lt hx)
    omega
  have hv := unit_carry (by omega : 0<z) (by omega : 1<q) (prime_step hq hl)
    hc (Nat.le_refl _)
  have := Nat.mul_le_mul_left u hv
  refine ⟨hi,Nat.le_of_not_lt fun hx=>?_⟩
  have hy := Nat.mul_le_mul_right (a q) (show Q 2 q+1≤_ from hx)
  rw [Nat.succ_mul] at hy
  omega

end A211384Rounding
#print axioms A211384Rounding.tie_gap
#print axioms A211384Rounding.tie_gap_cost
