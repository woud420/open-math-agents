import A211384Track22TopSide

/-!
# Lower bounds from the last terms before the three multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem prev_index (hp : 1<p) (_hx : 1<x) : p*(x-1)≤p*x-1 := by
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem prior_bound (hp : 1<p) (hq : 1<q) (hz : 1<z)
    (hd : Q p (q*z)<Q p z) :
    Q p (q*z-1)*a (q*z-1)<Q p z*a (q*z) := by
  have hh := gap (prev_index hp (Nat.lt_trans hz (lt_index hq (by omega))))
  have hv := lt_index hp (Nat.mul_pos (by omega : 0<q) (by omega : 0<z))
  have := gap (by omega : p*(q*z)-1≤p*(q*z))
  rw [quot]
  have hm := (value_top (by omega) (by omega)).mp hd
  rw [Nat.mul_assoc,value] at hm
  omega

theorem top_interior (_hp : 1<p) (hq : 1<q) (hz : 1<z)
    (hd : Q p (q*z)<Q p z) :
    a (p*q*z-1)*a z<a (p*z)*a (q*z) := by
  have hh := Nat.mul_lt_mul_of_pos_right ((value_top (by omega) (by omega)).mp hd)
    (positive (by omega : 0<z))
  rw [value,Nat.mul_right_comm (Q p z),quot] at hh
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono (Nat.sub_le ..))) hh

theorem above_predecessor (hp : 1<p) (hz : 3≤z)
    (hh : 2*a (p*z-1)<a (p*z)) : a (p*z)=modulus (p*z) :=
  Classical.byContradiction fun hn => Nat.not_le_of_lt hh (twice_prev hp hz hn)

theorem prime_at_edge (hp : 1<p) (hq : 1<q) (hz : 3≤z)
    (hd : Q p (q*z)<Q p z) (hh : 2*Q p z≤Q p (q*z-1)) :
    2*a (q*z-1)<a (q*z) ∧ a (q*z)=modulus (q*z) := by
  have hv := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hh) (prior_bound hp hq (by omega) hd)
  rw [Nat.mul_comm 2,Nat.mul_assoc] at hv
  have hl := Nat.lt_of_mul_lt_mul_left hv
  exact ⟨hl,above_predecessor hq hz hl⟩

end A211384Rounding
#print axioms A211384Rounding.prev_index
#print axioms A211384Rounding.prior_bound
#print axioms A211384Rounding.top_interior
#print axioms A211384Rounding.above_predecessor
#print axioms A211384Rounding.prime_at_edge
