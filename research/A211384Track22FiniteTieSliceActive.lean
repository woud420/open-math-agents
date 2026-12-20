import A211384Track22FiniteTieSliceSparse

/-!
# Each active index carries an earlier quotient divisibility failure
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieActive.prior (h : TieActive p q x b i) (hp : 1<p) (hq : 0<q) (hx : 0<x) :
    ¬Q q x∣Q q (p*i) := by
  have ht := h.1
  have hv := h.2.1
  have hh := h.2.2.1
  have hu : a (q*(p*i))∣modulus (p*(q*x)) := by
    rw [Nat.mul_left_comm q p]
    exact ((part_spec ..).mp (Nat.dvd_refl _)) _
      (Nat.mul_pos (by omega) (Nat.mul_pos hq ht))
      (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hv hq) (by omega))
      (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hh))
  rw [←pitch hp (Nat.mul_pos hq hx),←quot q x,Nat.mul_left_comm (K p (q*x)),←quot q (p*i)] at hu
  intro he
  apply h.2.2.2.1
  exact Nat.dvd_of_mul_dvd_mul_left (q_pos hq hx)
    (Nat.dvd_trans (Nat.mul_dvd_mul_right he _) hu)

theorem TieActive.powers (h : TieActive p q x b i) (hr : IsPrime r)
    (hs : x=r*j) (hj : ¬i∣j) (hu : r^k∣x) : r^k∣i := by
  have ht : ¬r∣x/i := by
    rintro ⟨c,hc⟩
    have he := Nat.div_mul_cancel h.2.2.1
    rw [hc,Nat.mul_assoc,hs] at he
    exact hj (by rw [←Nat.mul_left_cancel (by have := hr.large;omega : 0<r) he];exact Nat.dvd_mul_left ..)
  exact tie_row_power hr h.2.2.1 ht hu

theorem TieActive.large (h : TieActive 2 q x (Nat.factorial b) i) (hb : 3≤b) :
    1< i ∧ b<multiplier (2*i) ∧ b*a (2*i)≤(b+1)*a (2*i-1) := by
  have ht := h.1
  have hm : b<multiplier (2*i) := Nat.lt_of_not_ge fun he=>h.2.2.2.2
    (Nat.dvd_factorial (mul_pos_of_step (by omega)) he)
  have hi : 1< i := by
    by_contra! he
    rw [show i=1 by omega,show multiplier (2*1)=3 by decide] at hm
    omega
  exact ⟨hi,hm,shift_mult_le (by omega) hm⟩

end A211384Rounding
#print axioms A211384Rounding.TieActive.prior
#print axioms A211384Rounding.TieActive.powers
#print axioms A211384Rounding.TieActive.large
