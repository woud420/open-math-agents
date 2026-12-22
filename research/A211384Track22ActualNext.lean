import A211384Track22ActualGreedy
import A211384Track22OrbitBowUniversal
import A211384Track22Bridge

/-!
# Earlier losses in the original sequence at any prime-square unit step
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

def Before (b i n : ℕ) :=
  ∃ j, i ≤ j ∧ b^(j+2) < n ∧
    OMA.S_oeis_a211384.a (b^(j+2)) / OMA.S_oeis_a211384.a (b^(j+1)) <
      OMA.S_oeis_a211384.a (b^(j+1)) / OMA.S_oeis_a211384.a (b^j)

theorem Lost.before (h : Lost b i n) (hd : ¬ b ∣ n) : Before b i n := by
  obtain ⟨j,hj,hl,he⟩ := h
  have hn : b^(j+2) ≠ n := by
    intro hx
    apply hd
    rw [←hx,Nat.pow_succ']
    exact Nat.dvd_mul_right ..
  refine ⟨j,hj,lt_of_le_of_ne hl hn,?_⟩
  simp only [←a_eq]
  rw [Q,Q,←Nat.pow_succ',←Nat.pow_succ'] at he
  exact he

theorem square_price (hp : p.Prime) (hl : 3 ≤ p)
    (hu : a (p^2)=a (p^2-1)+1) :
    0 < orbitBowScale p (p^2) ∧ a (p^2) ≤ orbitBowScale p (p^2)*a p^2 := by
  have ht : p < p^2 := by
    rw [sq]; exact lt_index hp.one_lt hp.pos
  have hd : p-1 ∣ p^2-1 := by
    refine ⟨p+1,?_⟩
    rw [Nat.pow_two,Nat.sub_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  obtain ⟨s,hs,he,_,_⟩ := orbit_bow_scale_factor (prime_iff.mpr hp) hl
    (dvd_pow_self p (by decide : 2 ≠ 0)) hd ht hu
  have hy := positive (by omega : 0 < p-1)
  have hw : orbitBowScale p (p^2)=s := by
    rw [orbitBowScale,he,Nat.mul_div_cancel_left _ (positive hp.pos),
      Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hy]
  have hx : a (p-1)*s+1 ≤ s*a p := by
    rw [prime_step (prime_iff.mpr hp) hl,Nat.mul_add,Nat.mul_one,Nat.mul_comm s]
    omega
  rw [hw,he,sq (a p),Nat.mul_left_comm s]
  exact ⟨hs,Nat.mul_le_mul_left _ hx⟩

theorem Checked.prime_square (h : Checked b i c) (hb : b.Prime)
    (hp : p.Prime) (hl : 3 ≤ p) (hd : b < p) (hx : b^i ≤ p)
    (hu : a (p^2)=a (p^2-1)+1) (hs : orbitBowScale p (p^2) ≤ c) :
    Before b i (p^2) := by
  apply (h.square hx ((square_price hp hl hu).2.trans (Nat.mul_le_mul_right _ hs))).before
  intro he
  rw [sq] at he
  have hh := (hb.dvd_mul.mp he).elim id id
  exact hd.ne ((Nat.prime_dvd_prime_iff_eq hb hp).mp hh)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.Lost.before
#print axioms A211384Rounding.LastFall.square_price
#print axioms A211384Rounding.LastFall.Checked.prime_square
