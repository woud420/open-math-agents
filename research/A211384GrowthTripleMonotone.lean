import A211384GrowthTripleFloor

/-!
# Earlier decreases at prime scales with at least one odd prime
-/
namespace A211384GrowthTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384Tri A211384GreedyTable.Fifth
set_option maxHeartbeats 2500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y l : ℕ}


/-- The inequality is symmetric in the two primes. Both may be odd. -/
def Decrease (N : ℕ) : Prop :=
  ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ (p≠2 ∨ q≠2) ∧
    1<z ∧ p*q*z<N ∧ mult p (q*z) < mult p z

theorem small (he : ¬Decrease N) : ¬SmallDrop N := by
  rintro ⟨p,q,z,hp,hq,ho,hz,hl,h⟩
  exact he ⟨p,q,z,hp.elim (by rintro rfl;exact Nat.prime_two)
    (by rintro rfl;exact Nat.prime_three),hq,by omega,hz,hl,h⟩

theorem mono_prime (he : ¬Decrease N) (hp : p.Prime) (hd : 1<d) (hv : 0<v)
    (ho : ¬2∣p ∨ ¬2∣v) (hl : p*v*d<N) :
    mult p d ≤ mult p (v*d) := by
  by_contra! hh
  rw [mul_comm v] at hh
  obtain ⟨q,r,hq,hr,hh⟩ := local_drop hv hh
  have hr' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hr hv)
  have hl' : p*q*(d*r) < N := by
    rw [show p*q*(d*r)=p*(q*r)*d by ring]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hv hr))).trans_lt hl
  apply he
  refine ⟨p,q,d*r,hp,hq,ho.imp ?_ ?_,hd.trans_le (Nat.le_mul_of_pos_right _ hr'),hl',?_⟩
  · rintro h rfl
    exact h dvd_rfl
  · rintro h rfl
    exact h ((dvd_mul_right ..).trans hr)
  rw [mul_comm q];exact hh

theorem mono_product (he : ¬Decrease N) (hx : 0<x) (hd : 1<d) (hv : 0<v)
    (ho : ¬2∣x ∨ ¬2∣v) (hl : x*v*d<N) :
    mult x d ≤ mult x (v*d) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx' : x=1
    · subst x
      have h (a₁ : ℕ) (ha : 0<a₁) : mult 1 a₁=1 := by
        rw [mult,one_mul,Nat.div_self (pos _ ha)]
      rw [h _ (by omega),h _ (Nat.mul_pos hv (by omega))]
    obtain ⟨p,hp,t,ht⟩ := Nat.exists_prime_and_dvd hx'
    have ht' := Nat.pos_of_mul_pos_left (show 0<p*t by omega)
    have ht₀ : t<x := by rw [ht];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht'
    have h₀ := ih t ht₀ ht' (ho.imp_left fun h ht' =>
      h (ht.symm ▸ dvd_mul_of_dvd_right ht' _))
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht₀.le)).trans_lt hl)
    have h₁ := mono_prime he hp (hd.trans_le (Nat.le_mul_of_pos_left _ ht')) hv
      (ho.imp_left fun h hp' => h (ht.symm ▸ dvd_mul_of_dvd_left hp' _))
      (show p*v*(t*d)<N by rw [ht] at hl; convert hl using 1; ring)
    have prod (j : ℕ) (hj : 0<j) : mult x j = mult p (t*j)*mult t j := by
      apply Nat.eq_of_mul_eq_mul_right (pos _ hj)
      rw [←mult_eq,mul_assoc,←mult_eq t j,←mult_eq p,ht,mul_assoc]
    rw [prod d (by omega),prod _ (Nat.mul_pos hv (by omega)),mul_left_comm t v]
    exact Nat.mul_le_mul h₁ h₀

theorem super (he : ¬Decrease N) (hx : 0<x) (hy : 0<y) (hd : 1<d)
    (ho : ¬2∣x ∨ ¬2∣y) (hl : x*y*d<N) :
    a (x*d)*a (y*d) ≤ a (x*y*d)*a d := by
  have h := Nat.mul_le_mul_right (a d) (mono_product he hx hd hy ho hl)
  have h' := Nat.mul_le_mul_right (a (y*d)) h
  rwa [←mult_eq x d,mul_right_comm (mult x (y*d)),←mult_eq x,←mul_assoc x y] at h'

theorem reset (he : ¬Decrease (2*n)) (hn : 501≤n) (hv : mult 2 n=2) :
    a n=M n ∧ 256*a (n-1)<a n := by
  have h₀ := double_floor (small he) (show 500 ≤ n-1 by omega) (by omega)
  have h₁ := Nat.mul_le_mul_right (a (n-1)) h₀
  rw [←mult_eq] at h₁
  have h₂ := increasing (show 2*(n-1)<2*n by omega)
  rw [mult_eq 2 n,hv] at h₂
  have h₃ := greedy n (by omega)
  rcases (drop_two (by omega) hv (by omega)).2.1 with h|h <;> exact ⟨by omega,by omega⟩

end A211384GrowthTriple
#print axioms A211384GrowthTriple.small
#print axioms A211384GrowthTriple.mono_prime
#print axioms A211384GrowthTriple.mono_product
#print axioms A211384GrowthTriple.super
#print axioms A211384GrowthTriple.reset
