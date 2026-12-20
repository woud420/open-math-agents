import A211384Track22FiniteTieFar

/-!
# The weighted modulus cannot have exactly two distinct factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tie_fifteen_close (h : Prior n) (ht : 600≤t) (hx : 0<x) (hn : 5*(t*x)<n)
    (hq : 3≤q) (hd : q*y≤6*(t*x)) (hv : q<6) :
    3*Q 2 (15*x)*(q*a y)≤15*a (5*(t*x)) := by
  have ha := Nat.mul_le_mul_right y hq
  let k := (t/12)*2-1
  have hk : 0<k ∧ ¬2∣k ∧ 2*t≤15*k ∧ 30*k≤5*t := by unfold k;omega
  have he := Nat.mul_le_mul_right x hk.2.2.1
  have hf := Nat.mul_le_mul_right x hk.2.2.2
  rw [Nat.mul_assoc,Nat.mul_assoc 15,Nat.mul_left_comm 15 k] at he
  rw [Nat.mul_assoc,Nat.mul_assoc 5,show 30*(k*x)=2*(k*(15*x)) by
    rw [Nat.mul_left_comm k];omega] at hf
  have hp := h.scale twoPrime (by omega : 1<15*x) hk.1 (.inr hk.2.1) (by omega)
  have hi := Nat.mul_le_mul hp (term_mono (by omega : y≤k*(15*x)))
  rw [quot] at hi
  have hb := Nat.le_trans hi (term_mono hf)
  have hh := Nat.mul_le_mul_right (Q 2 (15*x)*a y) (by omega : 3*q≤15)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh (Nat.mul_le_mul_left 15 hb))

theorem Prior.tie_fifteen_two (h : Prior n) (ht : 600≤t) (hx : 0<x) (hn : 5*(t*x)<n)
    (hp : IsPrime p) (hq : IsPrime q) (hi : p<q) (hy : 0<y)
    (hc : ¬ThreeDistinct (p*(q*y))) (hl : 5*(t*x)<p*(q*y)) (hd : p*(q*y)≤6*(t*x)) :
    Q 2 (15*x)*(p*(q*y))*modulus (p*(q*y))≤a (3*(t*x))*a (5*(t*x)) := by
  have hp' := hp.large
  have hu := Nat.mul_pos (by omega : 0<q) hy
  have hw := Nat.mul_pos (by omega : 0<p) hy
  have hm := Nat.le_of_dvd (pair_pos (by omega) (by omega) hy)
    (offset_cover_pair hp hq (all_or_extra hp hq (by omega) hc))
  have ha : L p q y*a y≤a (p*y)*a (q*y) := by
    unfold L
    have hh : a y≤Nat.gcd (a (p*y)) (a (q*y)) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (positive hw)) (Nat.dvd_gcd
        (divides (Nat.dvd_mul_left ..)) (divides (Nat.dvd_mul_left ..)))
    exact Nat.le_trans (Nat.mul_le_mul_left _ hh)
      (Nat.le_of_eq (by rw [Nat.mul_comm,Nat.gcd_mul_lcm]))
  have hb := A211384Rounding.small_scale hu hp' (by omega : p*(q*y)≤2*(3*(t*x)))
  have hh : 3*Q 2 (15*x)*(q*a (p*y))*y≤a (5*(t*x))*a y := by
    by_cases hg : 6≤q
    · have hg' : y≤a y := by
        by_cases h₀ : y=1
        · subst y;decide
        exact Nat.le_of_lt (above (by omega))
      exact Nat.mul_le_mul (h.tie_fifteen_far ht hx hn hw hg
        (by rw [Nat.mul_left_comm];exact hd)) hg'
    have ht' := Nat.mul_le_mul ht hx
    have hy' := Nat.mul_le_mul_right y (Nat.mul_le_mul (by omega : p≤5) (by omega : q≤5))
    rw [Nat.mul_assoc] at hy'
    have h₀ := Nat.le_mul_of_pos_left y (Nat.mul_pos (by omega : 0<p) (by omega : 0<q))
    rw [Nat.mul_assoc] at h₀
    have h₄ := Nat.mul_le_mul_right y (Nat.mul_le_mul hp' (by omega : 3≤q))
    rw [Nat.mul_assoc p q] at h₄
    have h₁ := h.small_21 (by omega : 40≤y) (by omega)
    have h₂ := h.tie_fifteen_close ht hx hn (by omega : 3≤q)
      (by rw [Nat.mul_left_comm];exact hd) (by omega)
    have h₃ := Nat.mul_le_mul_right y h₂
    rw [Nat.mul_comm 15 (a _), Nat.mul_assoc (a _) 15] at h₃
    exact Nat.le_trans h₃ (Nat.mul_le_mul_left _ (by omega))
  apply Nat.le_of_mul_le_mul_right _ (positive hy)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3)
  have h₁ := Nat.mul_le_mul_left (3*(Q 2 (15*x)*(p*q*y))) (Nat.le_trans (Nat.mul_le_mul_right _ hm) ha)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans h₁
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans (Nat.mul_le_mul hb hh)
      (Nat.le_of_eq (by ac_rfl)))))

end A211384Rounding
#print axioms A211384Rounding.Prior.tie_fifteen_close
#print axioms A211384Rounding.Prior.tie_fifteen_two
