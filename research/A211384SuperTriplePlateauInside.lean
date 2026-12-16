import A211384SuperTriplePlateauSpread

/-!
# Interior decreases in an array of prime squares times primes

When x/y is large, take p just above y and q just above x/y.
Failure of the product estimate implies a decrease at every p²q.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


variable {N K : ℕ}

def Inside (x y p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ y < p ∧ x < q*p ∧ x*y < p*p*q ∧ 20*(p*p*q) < 21*(x*y) ∧
  Q p (q*p) < a p ∧ Q p (q*p) < Q p p

theorem interior_test {b : ℕ} (hy : 3 ≤ y) (hb : 100 ≤ b)
    (hl : b*y ≤ x) (hu : x < (b+1)*y)
    (hp : p.Prime) (hp₀ : y < p) (hp₁ : 100*p ≤ 101*y)
    (hq : q.Prime) (hq₀ : b < q) (hq₁ : 100*q ≤ 101*b)
    (hN : 21*(x*y) ≤ 20*N) (hh : a N ≤ a x*a y) :
    Inside x y p q := by
  have hx : x < q*p := hu.trans_le (Nat.mul_le_mul hq₀ hp₀.le)
  have h₀ : x*y < p*p*q := by
    rw [show p*p*q=q*p*p by ring]
    exact (Nat.mul_lt_mul_of_pos_right hx (by omega : 0 < y)).trans_le
      (Nat.mul_le_mul_left _ hp₀.le)
  have h₁ : 20*(p*p*q) < 21*(x*y) := by
    have ht := Nat.mul_le_mul (Nat.pow_le_pow_left hp₁ 2) hq₁
    have hb₀ : 0 < b*y*y := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith only [ht,hb₀,Nat.mul_le_mul_right y hl]
  have h₂ : p*(p*q) ≤ N := by
    rw [←mul_assoc]
    omega
  have hm := test_square hp (by omega) hp₀ hq.pos (by rw [mul_comm];exact hx.le) h₂ hh
  exact ⟨hp,hq,hp₀,hx,h₀,h₁,by rw [mul_comm q];exact hm⟩

theorem interior_array (hk : 0 < K) :
    ∃ R : ℕ, 0 < R ∧ ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, R*y ≤ x →
      ∀ N : ℕ, 21*(x*y) ≤ 20*N → a N ≤ a x*a y →
      ∃ f g : Fin K ↪ ℕ, ∀ i j, Inside x y (f i) (g j) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (short_primes hk)
  refine ⟨M+100,by omega,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 3] with y hy hy₀
  intro x hx N hN hh
  have hb := (Nat.le_div_iff_mul_le (show 0<y by omega)).mpr hx
  obtain ⟨f,hf⟩ := hM y hy
  obtain ⟨g,hg⟩ := hM (x/y) (by omega)
  refine ⟨f,g,?_⟩
  intro i j
  obtain ⟨hp,hp₀,hp₁⟩ := hf i
  obtain ⟨hq,hq₀,hq₁⟩ := hg j
  exact interior_test hy₀ (by omega : 100 ≤ x/y) (Nat.div_mul_le_self ..)
    (by rw [mul_comm];exact Nat.lt_mul_div_succ x (by omega)) hp hp₀ hp₁ hq hq₀ hq₁ hN hh

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.interior_array
