import A211384Track22FiniteSquareDifferenceStep

/-!
# Exact doubling forces a power of two

Integer values uniformly close to a real power have vanishing high
differences. Combining this with dilation by two forces the dilation
coefficient to be an integral power of two.
-/
namespace A211384Rounding

open private scaleDiff.constant scaleDiff.step scaleDiff.scale from
  A211384Track22FiniteSquareDifferenceStep

private theorem scaleDiff.root (f : ℝ → ℝ) {k x : ℕ} {c : ℝ}
    (h : ∀ i : ℕ, i≤k → f (2*((x:ℝ)+i))=c*f (x+i))
    (hv : ∀ i : ℕ, i≤x+k → scaleDiff 1 f k (x+i) = 0)
    (hp : f x≠0) : ∃ j : ℕ, c=2^j := by
  induction k with
  | zero => exact False.elim (hp (by simpa [scaleDiff] using hv 0 (by omega)))
  | succ k ih =>
    have ht := scaleDiff.scale f (c:=c) (x:=x) (k:=k) (fun i hi => h i (by omega))
    have hu := scaleDiff.step f (x:=2*x) (k:=k) (by
      intro i hi
      rw [show (2:ℝ)*x+i=x+↑(x+i) by push_cast;ring]
      exact hv _ (by omega))
    have hh := scaleDiff.constant f (x:=x) (k:=k) (j:=x) (by
      intro i hi
      exact hv _ (by omega))
    rw [←two_mul] at hh
    rw [hu,hh] at ht
    by_cases he : scaleDiff 1 f k x=0
    · exact ih (fun i hi=>h i (by omega)) (fun i hi=>by
        rw [scaleDiff.constant f (j:=i) (by intro j hj; exact hv j (by omega)),he])
    exact ⟨k,mul_right_cancel₀ he ht.symm⟩

private theorem scaleDiff.error (f g : ℝ → ℝ) (k : ℕ) {x ε : ℝ}
    (h : ∀ i : ℕ, i≤k → |f (x+i) - g (x+i)|≤ε) :
    |scaleDiff 1 f k x - scaleDiff 1 g k x|≤2^k*ε := by
  induction k generalizing x with
  | zero => simpa [scaleDiff] using h 0 le_rfl
  | succ k ih =>
    have ht := ih (x:=x+1) (by
      intro i hi
      rw [show x+1+i=x+↑(i+1) by push_cast;ring]
      exact h _ (by omega))
    have hu := ih (x:=x) (fun i hi=> h i (by omega))
    rw [scaleDiff.succ,scaleDiff.succ,abs_le,pow_succ]
    rw [abs_le] at ht hu
    constructor <;> linarith

private theorem scaleDiff.int (f : ℝ → ℝ) (k : ℕ) {x : ℝ}
    (h : ∀ i : ℕ, i≤k → ∃ z : ℤ, f (x+i)=z) :
    ∃ z : ℤ, scaleDiff 1 f k x = z := by
  induction k generalizing x with
  | zero => simpa [scaleDiff] using h 0 le_rfl
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih (x:=x+1) (by
      intro i hi
      rw [show x+1+i=x+↑(i+1) by push_cast;ring]
      exact h _ (by omega))
    obtain ⟨v,hv⟩ := ih (x:=x) (fun i hi=>h i (by omega))
    exact ⟨u-v,by rw [scaleDiff.succ,hu,hv,Int.cast_sub]⟩

theorem scaleDiff.dilation (f : ℝ → ℝ) {k x : ℕ} {c s : ℝ}
    (hk : 1≤k) (hx : 16*k^2≤x) (hs : 0≤s) (ht : s≤k)
    (h : ∀ i : ℕ, i≤2*k → f (2*((x:ℝ)+i))=c*f (x+i))
    (hv : ∀ m : ℕ, x≤m → m≤2*x+4*k → (∃ z : ℤ, f m=z) ∧
      |f m - (m:ℝ)^s| ≤ 1/(4*2^(2*k)))
    (hp : f x≠0) : ∃ j : ℕ, c=2^j := by
  refine scaleDiff.root f h ?_ hp
  intro i hi
  have hw (j : ℕ) (hj : j≤2*k) :
      (∃ z : ℤ, f ((x:ℝ)+i+j)=z) ∧
      |f ((x:ℝ)+i+j) - ((x:ℝ)+i+j)^s| ≤ 1/(4*2^(2*k)) := by
    simpa only [Nat.cast_add] using hv (x+i+j) (by omega) (by omega)
  have he := scaleDiff.error f (fun y=> y^s) (2*k)
    (x:=(x:ℝ)+i) (fun j hj=> (hw _ hj).2)
  have h₀ : (16:ℝ)*k^2≤x := by exact_mod_cast hx
  have hh := scaleDiff.rpow hk (show 16*(k:ℝ)^2≤x+i by linarith) hs ht
  rw [abs_le] at he hh
  obtain ⟨z,hz⟩ := scaleDiff.int f (2*k) (x:=(x:ℝ)+i) (fun j hj=> (hw _ hj).1)
  rw [hz] at he
  rw [show (2:ℝ)^(2*k)*(1/(4*2^(2*k)))=1/4 by field_simp] at he
  have ha : |(z:ℝ)|<1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hb : |z|<1 := by exact_mod_cast ha
  rw [hz,Int.abs_lt_one_iff.mp hb,Int.cast_zero]

end A211384Rounding
#print axioms A211384Rounding.scaleDiff.dilation
