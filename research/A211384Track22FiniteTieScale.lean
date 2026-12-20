import A211384Track22InterpTieScale
import A211384Track22FiniteTiePrice

/-!
# Descent unless a repeated factor of two already lowers a doubling quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.tie_scale_drop (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hm : Q 2 z*packCeiling z^packHeight z≤a q) :
    ∃ k d, 1<d ∧ ¬2∣d ∧ z=d*2^k ∧ Q 2 (2^k*q)<Q 2 z ∧
      Q 2 z≤Q 2 q ∧ ∃ j, j<k ∧ Q 2 (2*(2^j*q))<Q 2 (2^j*q) := by
  obtain ⟨ho,hi,ht,_⟩ := h.tie_remainder hz hb hs hf he hq hm
  have hu : Q 2 z≤Q 2 q := Nat.le_trans (Nat.le_mul_of_pos_right _ hi) ht
  obtain ⟨k,d,hd,hr⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : z≠0) 2 (by decide)
  rw [Nat.mul_comm] at hr
  have hp : 1<d := by
    have := Nat.pos_of_mul_pos_right (by omega : 0<d*2^k)
    apply Nat.lt_of_le_of_ne (by omega)
    intro hh
    rw [←hh,Nat.one_mul] at hr
    have hc : ¬ThreeDistinct z := by
      rintro ⟨r,s,t,ha,hb',_,hne,_,_,hd,hd',_⟩
      have hh' {x} (hx : IsPrime x) (hl : x∣z) : x=2 := by
        rw [hr] at hl
        exact (twoPrime.factors _ ((prime_iff.mp hx).dvd_of_dvd_pow hl)).resolve_left
          (by have := hx.large;omega)
      exact hne ((hh' ha hd).trans (hh' hb' hd').symm)
    have := h.tie_even_pair hw hz hb hs hf ho hc
    omega
  have hv := h.tie_scale hw hq hp hd hr
  rw [Nat.mul_comm q] at hv
  exact ⟨k,d,hp,hd,hr,hv,hu,tie_doubling (Nat.lt_of_lt_of_le hv hu)⟩

theorem Peak.earlier_tie_scale (h : Peak 2 q z) (hw : Widest 2 q z) (hz : 26≤z)
    (hc : ¬Nat.Prime z) (hs : (test 2 q z).oneSided (a (z-1)+2))
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hm : Q 2 z*packCeiling z^packHeight z≤a q)
    (hl : ∀ j, 2^(j+1)∣z → Q 2 (2^j*q)≤Q 2 (2*(2^j*q))) :
    FailedComposite 2 q z ∧ Earlier (2*q*z) := by
  apply h.test_descent hz hc
  intro hf
  obtain ⟨k,d,_,_,hr,_,_,j,hj,ht⟩ := h.tie_scale_drop hw hz (by omega) hs hf he hq hm
  exact Nat.not_le_of_lt ht (hl j (by
    rw [hr]
    exact Nat.dvd_trans (Nat.pow_dvd_pow _ hj) (Nat.dvd_mul_left ..)))

end A211384Rounding
#print axioms A211384Rounding.Peak.tie_scale_drop
#print axioms A211384Rounding.Peak.earlier_tie_scale
