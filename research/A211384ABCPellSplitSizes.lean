import A211384ABCPellSharpSizes

/-!
# Sharper size estimates for the Pell coefficients

After the powers of P are separated, all ten powers of the remaining
small factors fit together inside one further power of P.
-/

namespace A211384ABC

set_option maxHeartbeats 2200000

private theorem ten_split {c P Q x : ℤ} {m : ℕ} (hc : 2≤c) (hm : 3≤m)
    (hp : (100*c)^(100*m)<P) (hq : Q=c^(m-1)) (hx : 0≤x)
    (h : x ≤ (100*c)^6*Q^2) : x^10 ≤ P := by
  have hc₀ : 0<c := by omega
  calc
    _ ≤ ((100*c)^6*Q^2)^10 := pow_le_pow_left₀ hx h _
    _ ≤ ((100*c)^6*((100*c)^(m-1))^2)^10 := by rw [hq]; gcongr; omega
    _ = (100*c)^((6+(m-1)*2)*10) := by rw [pow_mul,pow_add,pow_mul]
    _ ≤ (100*c)^(100*m) := pow_le_pow_right₀ (by omega) (by omega)
    _ ≤ P := hp.le

private theorem big_split {c P Q x : ℤ} {m : ℕ} (hc : 2≤c) (hm : 3≤m)
    (hp : (100*c)^(100*m)<P) (hq : Q=c^(m-1)) (hx : 0≤x)
    (h : x ≤ (100*c)^6*Q^2*P^3) : x^10 ≤ P^31 := by
  have hc₀ : 0<c := by omega
  have hp' : 0<P := (show 0<(100*c)^(100*m) by positivity).trans hp
  apply (pow_le_pow_left₀ hx h 10).trans
  rw [mul_pow,← pow_mul P,show 31=1+3*10 by decide,pow_add,pow_one]
  exact mul_le_mul_of_nonneg_right (ten_split hc hm hp hq (by positivity) le_rfl)
    (by positivity)

theorem pell_split_sizes {c P Q A B d u v W : ℤ} {m : ℕ}
    (hc : 2≤c) (ha : 0<A) (hab : A<B) (hb : B≤4*c)
    (hd : 0<d) (hd' : d≤2) (hu : 0<u) (hv : 0<v) (huv : u*v=P+2*c)
    (hm : 3≤m) (hp : (100*c)^(100*m)<P) (hq : Q=c^(m-1))
    (hw : W=(A^2+B^2)*c+A*B*P) :
    let U := P^2-4*c^2
    (4*c*Q*U)^10 ≤ P^31 ∧ (4*c*W*Q*U)^10 ≤ P^31 := by
  intro U
  obtain ⟨h₀,hq₀,_⟩ := pell_slack hc hm hp hq
  have hc₀ : 0<c := by omega
  have hb₀ : 0<B := by omega
  have hp₀ : 0<P := by omega
  obtain ⟨_,_,_,_,_,_,_,_,hw₀,_,_,_,_,_⟩ :=
    pell_sizes hc ha hab hb hd hd' hu hv huv hm hp hq hw
  have h₁ : W ≤ (100*c)^2*P := by
    have h₂₀ : A*B ≤ (4*c)^2 := by rw [sq]; gcongr; omega
    have h₂₁ : A^2+B^2 ≤ 2*(4*c)^2 := by nlinarith
    rw [hw]
    nlinarith only [mul_le_mul_of_nonneg_right h₂₀ hp₀.le,
      mul_le_mul_of_nonneg_right h₂₁ hc₀.le, mul_le_mul_of_nonneg_left h₀.le (sq_nonneg c),
      mul_nonneg (sq_nonneg c) hp₀.le]
  have hq₂ : Q ≤ Q^2 := le_self_pow₀ (by omega) (by decide)
  have hU₀ : 0<U := by unfold U; nlinarith
  have hU : U ≤ P^2 := sub_le_self _ (by positivity)
  have hsmall : 4*c ≤ (100*c)^4 :=
    (show 4*c ≤ 100*c by omega).trans (le_self_pow₀ (by omega) (by decide))
  have h₂ : 4*c*W*Q*U ≤ (100*c)^6*Q^2*P^3 := by
    calc
      _ ≤ (100*c)^4*((100*c)^2*P)*Q^2*P^2 :=
        mul_le_mul (mul_le_mul (mul_le_mul hsmall h₁ hw₀.le (by positivity))
          hq₂ hq₀.le (by positivity)) hU hU₀.le (by positivity)
      _ = _ := by ring
  have h₃ : 4*c*Q*U ≤ 4*c*W*Q*U :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by omega : 1 ≤ W)) hq₀.le) hU₀.le
  exact ⟨big_split hc hm hp hq (by positivity) (h₃.trans h₂),
    big_split hc hm hp hq (by positivity) h₂⟩

end A211384ABC

#print axioms A211384ABC.pell_split_sizes
