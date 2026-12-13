import A211384ABCPellSizes

/-!
# Sharper size estimates for the Pell coefficients

After the powers of P are separated, all ten powers of the remaining
small factors fit together inside one further power of P.
-/

namespace A211384ABC

set_option maxHeartbeats 2200000

private theorem ten_bound {c P Q x : ℤ} {m : ℕ} (hc : 2≤c) (hm : 3≤m)
    (hp : (100*c)^(100*m)<P) (hq : Q=c^(m-1)) (hx : 0≤x)
    (h : x ≤ (100*c)^6*Q^2) : x^10 ≤ P := by
  have hc₀ : 0<c := by omega
  calc
    _ ≤ ((100*c)^6*Q^2)^10 := pow_le_pow_left₀ hx h _
    _ ≤ ((100*c)^6*((100*c)^(m-1))^2)^10 := by rw [hq]; gcongr; omega
    _ = (100*c)^((6+(m-1)*2)*10) := by rw [pow_mul,pow_add,pow_mul]
    _ ≤ (100*c)^(100*m) := pow_le_pow_right₀ (by omega) (by omega)
    _ ≤ P := hp.le

private theorem big_bound {c P Q x : ℤ} {m : ℕ} (hc : 2≤c) (hm : 3≤m)
    (hp : (100*c)^(100*m)<P) (hq : Q=c^(m-1)) (hx : 0≤x)
    (h : x ≤ (100*c)^6*Q^2*P^2) : x^10 ≤ P^21 := by
  have hc₀ : 0<c := by omega
  have hp' : 0<P := (show 0<(100*c)^(100*m) by positivity).trans hp
  apply (pow_le_pow_left₀ hx h 10).trans
  rw [mul_pow,← pow_mul P,show 21=1+2*10 by decide,pow_add,pow_one]
  exact mul_le_mul_of_nonneg_right (ten_bound hc hm hp hq (by positivity) le_rfl)
    (by positivity)

theorem pell_sharp_sizes {c P Q A B d u v W : ℤ} {m : ℕ}
    (hc : 2≤c) (ha : 0<A) (hab : A<B) (hb : B≤4*c)
    (hd : 0<d) (hd' : d≤2) (hu : 0<u) (hv : 0<v) (huv : u*v=P+2*c)
    (hm : 3≤m) (hp : (100*c)^(100*m)<P) (hq : Q=c^(m-1))
    (hw : W=(A^2+B^2)*c+A*B*P) :
    (4*c*u*Q)^10 ≤ P^21 ∧ (4*c*W*v*Q)^10 ≤ P^21 ∧ P^2-4*c^2 ≤ P^2 ∧
    (A*d*Q^2)^10 ≤ P ∧ (B^2*v*Q^2*(A*P+3*c*A-c*B))^10 ≤ P^21 := by
  obtain ⟨h₀,hq₀,_⟩ := pell_slack hc hm hp hq
  have hc₀ : 0<c := by omega
  have hb₀ : 0<B := by omega
  have hp₀ : 0<P := by omega
  have hu' : u ≤ 2*P := (le_mul_of_one_le_right hu.le (by omega : 1≤v)).trans (by omega)
  have hv' : v ≤ 2*P := (le_mul_of_one_le_left hv.le (by omega : 1≤u)).trans (by omega)
  obtain ⟨_,_,hn₁,_,hn₂,_,hd₀,_,hw₀,_,hδ,hδ',_,_⟩ :=
    pell_sizes hc ha hab hb hd hd' hu hv huv hm hp hq hw
  have h₁ : W ≤ (100*c)^2*P := by
    have h₂₀ : A*B ≤ (4*c)^2 := by rw [sq]; gcongr; omega
    have h₂₁ : A^2+B^2 ≤ 2*(4*c)^2 := by nlinarith
    rw [hw]
    nlinarith only [mul_le_mul_of_nonneg_right h₂₀ hp₀.le,
      mul_le_mul_of_nonneg_right h₂₁ hc₀.le, mul_le_mul_of_nonneg_left h₀.le (sq_nonneg c),
      mul_nonneg (sq_nonneg c) hp₀.le]
  have hq₂ : Q ≤ Q^2 := le_self_pow₀ (by omega) (by decide)
  have hP₂ : P ≤ P^2 := le_self_pow₀ (by omega) (by decide)
  have hc₁ : 8*c ≤ (100*c)^4 :=
    (show 8*c ≤ 100*c by omega).trans (le_self_pow₀ (by omega) (by decide))
  have hc₂ : (100*c)^4 ≤ (100*c)^6 := pow_le_pow_right₀ (by omega) (by decide)
  refine ⟨big_bound hc hm hp hq hn₁.le ?_,big_bound hc hm hp hq hn₂.le ?_,
    sub_le_self _ (by positivity),ten_bound hc hm hp hq hd₀.le ?_,
    big_bound hc hm hp hq (by positivity) ?_⟩
  · calc
      _ ≤ 4*c*(2*P)*Q := by gcongr
      _ = (8*c)*Q*P := by ring
      _ ≤ (100*c)^6*Q^2*P^2 := by
        have h := hc₁.trans hc₂
        gcongr
  · calc
      _ ≤ 4*c*((100*c)^2*P)*(2*P)*Q := by gcongr
      _ = ((8*c)*(100*c)^2)*Q*P^2 := by ring
      _ ≤ ((100*c)^4*(100*c)^2)*Q^2*P^2 := by gcongr
      _ = _ := by rw [← pow_add]
  · have h : A*d ≤ (100*c)^6 :=
      (show A*d ≤ 8*c by nlinarith).trans (hc₁.trans hc₂)
    exact mul_le_mul_of_nonneg_right h (by positivity)
  calc
    _ ≤ B^2*(2*P)*Q^2*(2*P*A) := by gcongr
    _ = (B^2*(4*A))*Q^2*P^2 := by ring
    _ ≤ ((100*c)^2*(100*c))*Q^2*P^2 := by
      have h₀ : B^2*(4*A) ≤ (100*c)^2*(100*c) :=
        mul_le_mul (pow_le_pow_left₀ hb₀.le (by omega) 2) (by omega) (by positivity) (by positivity)
      gcongr
    _ ≤ _ := by rw [← pow_succ]; gcongr <;> omega

end A211384ABC

#print axioms A211384ABC.pell_sharp_sizes
