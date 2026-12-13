import A211384WideEndpoint

/-!
# All earlier divisors in a short final window

For any j dividing p−1, compare the term x at pj to each y at
pj+t, 1≤t≤j. If the doubling multiplier i=(p−1)/j changes,
then (y−x)² A must exceed x² times a power of A. The alternative
is an unchanged multiplier with the whole increase bounded by X.
-/

namespace A211384Wide
open A211384ABC OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective Filter
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 10000

theorem drop_bound {A X x u y v : ℕ}
    (hx : 0<X) (hx' : X≤x) (he : x*u+X=A) (hxy : x<y) (h₁ : x*u<y*v)
    (hv : v<u) :
    x^2*((y-x)*(u-v)) < (y-x)^2*A := by
  have hx₀ : 0<x := by omega
  have hd : 0<y-x := by omega
  have h₂ : x*(u-v) < (y-x)*v := by
    rw [Nat.mul_sub,Nat.sub_mul]
    have := Nat.mul_le_mul_left x hv.le
    omega
  have h₃ := Nat.mul_lt_mul_of_pos_left h₂ (Nat.mul_pos hx₀ hd)
  calc
    _ = (x*(y-x))*(x*(u-v)) := by ring
    _ < (x*(y-x))*((y-x)*v) := h₃
    _ = (y-x)^2*(x*v) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left x hv.le).trans (by omega))

def Flat (A X x y : ℕ) : Prop :=
  ∃ u : ℕ, 0<u ∧ x*u+X=A ∧ y*u<A ∧ (y-x)*u<X

def Forced (A X x y : ℕ) : Prop :=
  (∃ K : ℕ, X<K ∧ x^2*K < (y-x)^2*A ∧ A^499 < (radical A)^1000*K^4100)

private theorem arithmetic {A X x u y v : ℕ} (hx : 4≤X) (hx' : X≤x) (ha : X^2∣A)
    (hd : X∣x) (he : x*u+X=A) (hxy : x<y) (h₁ : x*u<y*v) (h₂ : y*v<A)
    (ht : (heightThreshold (1/1000):ℝ) ≤ L A/2)
    (h₃ : (radical A)^1000 * X^4100 ≤ A^499) :
    Flat A X x y ∨ Forced A X x y := by
  rcases endpoint hx hx' ha hd he hxy h₁ h₂ ht h₃ with ⟨_,rfl⟩|⟨hv,hK,hK'⟩
  · exact .inl ⟨_,Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) h₁),he,h₂,
      by rw [Nat.sub_mul];omega⟩
  exact .inr ⟨_,hK,drop_bound (by omega) hx' he hxy h₁ hv,hK'⟩

theorem endpoint_gap :
    ∀ᶠ p : ℕ in atTop, window p=a p → a p^2∣a (p^2) →
      (radical (a (p^2)))^1000 * a p^4100 ≤ a (p^2)^499 →
      ∀ j t : ℕ, j∣p-1 → 0<t → t≤j →
      let A := a (p^2)
      let X := a p
      let x := a (p*j)
      let y := a (p*j+t)
      Flat A X x y ∨ Forced A X x y := by
  have h₀ : Tendsto (fun p : ℕ => p^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide : 2≠0) _) tendsto_id
  filter_upwards [eventually_ge_atTop 100,
    (A211384Wide.L_atTop.comp h₀).eventually (eventually_ge_atTop
      (2*(heightThreshold (1/1000):ℝ)))] with p hp ht hw ha he j t hj ht₀ ht' A X x y
  obtain ⟨k,hk⟩ := hj
  have hk₀ := Nat.pos_of_mul_pos_left (show 0<j*k by omega)
  have hj₀ : 0<j := by omega
  have hp₀ : 0<p := by omega
  have h₁ : k*(p*j)=p*(p-1) := by rw [hk];ring
  have h₂ : k*(p*j+t)<p^2 := by
    have h₂ := Nat.mul_le_mul_left k ht'
    rw [mul_comm k j,←hk] at h₂
    rw [mul_add,h₁,Nat.mul_sub,mul_one,sq]
    have := Nat.le_mul_of_pos_left p hp₀
    omega
  have h₃ := increasing (Nat.mul_lt_mul_of_pos_left
    (show p*j<p*j+t by omega) hk₀)
  have h₄ := increasing h₂
  obtain ⟨u,hu⟩ := term_dvd (dvd_mul_left (p*j) k)
  obtain ⟨v,hv⟩ := term_dvd (dvd_mul_left (p*j+t) k)
  rw [hu,hv] at h₃
  rw [hv] at h₄
  rw [h₁] at hu
  unfold window at hw
  have h₅ : x*u+X=A := by
    dsimp [x,X,A]
    rw [←hu]
    have := increasing (show p*(p-1)<p^2 by
      rw [sq];exact Nat.mul_lt_mul_of_pos_left (by omega) hp₀)
    omega
  change 2*(heightThreshold (1/1000):ℝ)≤L A at ht
  exact arithmetic (le_trans (show 4≤p by omega) (increasing.id_le p))
    (increasing.monotone (Nat.le_mul_of_pos_right p hj₀)) ha
    (term_dvd (dvd_mul_right ..)) h₅ (increasing (by omega)) h₃ h₄ (by linarith only [ht]) he

theorem perfect_gap :
    ∀ᶠ p : ℕ in atTop, ∀ m : ℕ, 11≤ m → window p=a p → a (p^2)=a p^m →
      ∀ j t : ℕ, j∣p-1 → 0<t → t≤j →
      let A := a (p^2)
      let X := a p
      let x := a (p*j)
      let y := a (p*j+t)
      Flat A X x y ∨ ∃ K : ℕ, X<K ∧ x^2*K < (y-x)^2*A ∧ X^(499*m) < X^1000*K^4100 := by
  filter_upwards [endpoint_gap,eventually_ge_atTop 100] with p h hp m hm hw ha j t hj ht₀ ht'
    A X x y
  have hx := pos p (by omega)
  have h₁ : a p^2∣a (p^2) := by rw [ha];exact pow_dvd_pow _ (by omega)
  have h₂ : (radical (a (p^2)))^1000 * a p^4100 ≤ a (p^2)^499 := by
    rw [ha,rad_pow _ (by omega : 0< m),←pow_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_dvd hx (rad_dvd _)) 1000)).trans
      (by rw [←pow_add];exact Nat.pow_le_pow_right hx (by omega))
  rcases h hw h₁ h₂ j t hj ht₀ ht' with he|⟨K,hK,h₃,h₄⟩
  · exact .inl he
  rw [ha,rad_pow _ (by omega : 0< m),←pow_mul,mul_comm m] at h₄
  exact .inr ⟨K,hK,h₃,h₄.trans_le (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_of_dvd hx (rad_dvd _)) 1000))⟩

#print axioms perfect_gap
end A211384Wide
