import A211384SuperTriplePlateauSpread

/-!
# Losses on an interior array at every fixed base

For a fixed base d≥3, compare a(pd) to a(y) with p just above y.
A prime q just above x/d makes pqd interior to (xy,1.05xy) and
a(qd) larger than a(x). Any bounded product ratio at 1.05xy
therefore implies unbounded losses for the entire prime array.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


variable {N K b B : ℕ}

def InteriorLoss (x y p q d B : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ y < p ∧ x < q*d ∧ x*y < p*q*d ∧
    20*(p*q*d) < 21*(x*y) ∧ B*Q p (q*d) < Q p d

theorem interior_fixed
    (hy : 3 ≤ y) (hd : 3 ≤ d) (hb : 100 ≤ b)
    (hl : b*d ≤ x) (hu : x < (b+1)*d)
    (hp : p.Prime) (hp₀ : y < p) (hp₁ : 100*p ≤ 101*y)
    (hq : q.Prime) (hq₀ : b < q) (hq₁ : 100*q ≤ 101*b)
    (hN : 21*(x*y) ≤ 20*N) (hh : a N ≤ C*(a x*a y))
    (he : C*B*a d*a y < a (p*d)) :
    InteriorLoss x y p q d B := by
  have hx : x < q*d := hu.trans_le (Nat.mul_le_mul_right _ hq₀)
  have hx₀ : 0 < x := (Nat.mul_pos (by omega : 0 < b) (by omega : 0 < d)).trans_le hl
  have h₀ : x*y < p*q*d := by
    rw [show p*q*d=q*d*p by ring]
    exact (Nat.mul_lt_mul_of_pos_right hx (by omega : 0 < y)).trans_le
      (Nat.mul_le_mul_left _ hp₀.le)
  have h₁ : 20*(p*q*d) < 21*(x*y) := by
    have ht := Nat.mul_le_mul_right d (Nat.mul_le_mul hp₁ hq₁)
    have hb₀ : 0 < b*d*y := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith only [ht,hb₀,Nat.mul_le_mul_right y hl]
  have h₂ : p*(q*d) ≤ N := by
    rw [←mul_assoc]
    omega
  refine ⟨hp,hq,hp₀,hx,h₀,h₁,?_⟩
  apply Nat.lt_of_mul_lt_mul_right (a := a d)
  apply Nat.lt_of_mul_lt_mul_right (a := a (q*d))
  calc
    _ = B*a d*(Q p (q*d)*a (q*d)) := by ring
    _ ≤ B*a d*(C*(a x*a y)) := by
      rw [mul_Q]; exact Nat.mul_le_mul_left _ ((increasing.monotone h₂).trans hh)
    _ = (C*B*a d*a y)*a x := by ring
    _ < a (p*d)*a x := Nat.mul_lt_mul_of_pos_right he (apos hx₀)
    _ ≤ _ := by rw [mul_Q]; exact Nat.mul_le_mul_left _ (increasing.monotone hx.le)

theorem fixed_array (hk : 0 < K) (hd : 3 ≤ d) (C B : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x →
      ∀ N : ℕ, 21*(x*y) ≤ 20*N → a N ≤ C*(a x*a y) →
      ∃ f g : Fin K ↪ ℕ, ∀ i j, InteriorLoss x y (f i) (g j) d B := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (short_primes hk)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 3,
    eventually_ge_atTop ((M+100)*d),above_two (C*B*a d) d 1 (by decide) (by omega)]
    with y hy hy₀ hd' he
  intro x hx N hN hh
  have hb := (Nat.le_div_iff_mul_le (show 0<d by omega)).mpr (hd'.trans hx)
  obtain ⟨f,hf⟩ := hM y hy
  obtain ⟨g,hg⟩ := hM (x/d) (by omega)
  refine ⟨f,g,?_⟩
  intro i j
  obtain ⟨hp,hp₀,hp₁⟩ := hf i
  obtain ⟨hq,hq₀,hq₁⟩ := hg j
  exact interior_fixed hy₀ hd (by omega : 100 ≤ x/d) (Nat.div_mul_le_self ..)
    (by rw [mul_comm];exact Nat.lt_mul_div_succ x (by omega)) hp hp₀ hp₁ hq hq₀ hq₁ hN hh
      (he _ (by rw [one_mul,mul_comm (f i)]; exact Nat.mul_le_mul_left d hp₀.le))

theorem arrays (hk : 0 < K) (C B U : ℕ) :
    ∀ᶠ y : ℕ in atTop, ∀ x : ℕ, y ≤ x →
      ∀ N : ℕ, 21*(x*y) ≤ 20*N → a N ≤ C*(a x*a y) →
      ∀ d : ℕ, 3 ≤ d → d ≤ U →
      ∃ f g : Fin K ↪ ℕ, ∀ i j, InteriorLoss x y (f i) (g j) d B := by
  have hb : ∀ᶠ y : ℕ in atTop, ∀ d : Fin (U+1), 3 ≤ d.val →
      ∀ x : ℕ, y ≤ x → ∀ N : ℕ, 21*(x*y) ≤ 20*N → a N ≤ C*(a x*a y) →
      ∃ f g : Fin K ↪ ℕ, ∀ i j, InteriorLoss x y (f i) (g j) d.val B := by
    apply eventually_all.mpr
    intro d
    by_cases hd : 3 ≤ d.val
    · filter_upwards [fixed_array hk hd C B] with _ h _ using h
    exact Eventually.of_forall fun _ h => (hd h).elim
  filter_upwards [hb] with y hy x hx N hN hh d hd hu
  exact hy ⟨d,by omega⟩ hd x hx N hN hh

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.arrays
