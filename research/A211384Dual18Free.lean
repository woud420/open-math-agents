import A211384Dual18Pair

/-!
# A first-low version of the sixth quotient estimate

An odd prime between x and 10x/9 has doubling quotient divisible by
three and at least four. Applying this twice removes the earlier
counterexample assumption in the fifth-row bound.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {d p q r x y v t k m n : ℕ} {S : Finset ℕ}


theorem ample_six (hl : FirstLow d) (hm : 2^127≤ m)
    (hn : 20*m≤9*n) (hu : n≤2*d) : 6*a m < a n := by
  obtain ⟨f,hf⟩ := A211384AP.MidAP.many_three hm
  obtain ⟨hp,ht,ht',_⟩ := hf 0
  have hs : 600≤ m := (by decide : 600≤2^127).trans hm
  have h₁ := prime_multiple hp (by omega)
  have h₂ := before_low hl (by omega : 8≤f 0) (by omega)
  have h₃ := Nat.mul_le_mul_right (a (f 0)) (by omega : 6 ≤ mult 2 (f 0))
  rw [←mult_eq] at h₃
  have h₄ := increasing ht
  have h₅ := increasing (show 2*f 0<n by omega)
  omega

theorem first_five (hl : FirstLow d) (hm : 2^127≤ m) (hu : 5*m≤2*d) :
    36*a m < a (5*m) := by
  let k := (20*m+8)/9
  have hx : 600≤ m := (by decide : 600≤2^127).trans hm
  have h₁ := ample_six (n:=k) hl hm (by unfold k;omega) (by unfold k;omega)
  have h₂ := ample_six (m:=k) hl (by unfold k;omega) (by unfold k;omega) hu
  omega

open A211384Low18

private theorem fifth_free (hl₀ : FirstLow d) (hu₀ : 6*m≤2*d) (hm : 2^128≤ m) (hb : a (6*m) ≤ 49*a m)
    (hlow : ∀ i, m≤ i → i<3*m → 4≤ mult 2 i)
    (hp : t.Prime) (hl : m<t) (hu : 5*t<6*m) (ht : t%16=7) (hr : 2*r=5*t-1) :
    a (5*(t-1))+49*a (r-1)+a m ≤ a (5*t)+49*a r := by
  have hm₀ : 200≤ m := (by decide : 200≤2^128).trans hm
  have hm₁ : m ≤ a m := increasing.id_le _
  have h₀ := increasing hl
  have h₁ := increasing hu
  have h₂ := increasing (show 5*(t-1)<5*t by omega)
  have h₃ := increasing (show r-1<r by omega)
  have h₄ := increasing.monotone (show m≤r-1 by omega)
  have h₅ := increasing (show 2*(r-1)<2*r by omega)
  have h₆ := increasing (show 5*(t-1)<2*(r-1) by omega)
  have h₇ := increasing (show 2*r<5*t by omega)
  have hv := Nat.lt_of_mul_lt_mul_right (show mult 5 t*a t<49*a t by rw [←mult_eq];omega)
  have hw := first_five hl₀ (((by decide : 2^127≤2^128).trans hm).trans hl.le) (by omega)
  rw [mult_eq 5 t] at hw
  have hw' := Nat.lt_of_mul_lt_mul_right hw
  by_contra! h
  have hs := bounded_steady (by decide) hm hp hl hu hb (by decide : 1≤5) le_rfl (by omega)
  have hd := scale_constant_dvd (by omega) hp hs
  rw [show a 5=7 by decide] at hd
  apply fifth_split (by omega) hp ht hr (hlow r (by omega) (by omega)) hs (by omega)
  have h₉ : mult 2 r ≤ 49 :=
    Nat.le_of_mul_le_mul_right (show mult 2 r*a r≤49*a r by rw [←mult_eq];omega)
      (pos _ (by omega))
  apply le_antisymm
  · by_contra! h'
    have hx := Nat.mul_le_mul_right (a (r-1)) h'
    rw [Nat.succ_mul,←mult_eq] at hx
    have hy := Nat.mul_le_mul_right (a r-a (r-1)) h₉
    rw [Nat.mul_sub,←mult_eq] at hy
    omega
  by_contra! h'
  have hx := Nat.mul_le_mul_right (a r) h'
  rw [Nat.succ_mul,←mult_eq] at hx
  have hy := Nat.mul_le_mul_left (mult 2 (r-1)) h₃.le
  rw [←mult_eq] at hy
  omega

theorem first_sixth (hd : FirstLow d) (hm : 600≤ m)
    (hu₀ : 6*m≤2*d) :
    49*a m < a (6*m) := by
  rcases le_total m (2^128) with hh|hh
  · have := A211384Universal.Budget.effective (z:=6*m) hm hh (by omega)
    omega
  by_contra! hb
  obtain ⟨f,hf⟩ := Rotate.seven A211384Six18.scanned (m:=m) (by norm_num at hh ⊢;omega)
    (k:=3000) (by decide)
  let r (i : Fin 3000) := (5*f i-1)/2
  let b (i : Fin 3000) := a (5*f i)+49*a (r i)
  have hc (i : Fin 3000) : a (5*(f i-1))+49*a (r i-1)+a m ≤ b i := by
    obtain ⟨hp,hl,hu,ht⟩ := hf i
    exact fifth_free hd hu₀ hh hb (fun i hi hu => before_low hd (by omega) (by omega)) hp hl hu ht (by unfold r;omega)
  have h₀ (i : Fin 3000) : (i.val+1)*a m ≤ b i := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (hc ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 3000 := by omega
      have h₁ := f.strictMono (show (⟨i,hi'⟩ : Fin 3000) < ⟨i+1,hi⟩ by simp)
      have h₂ := (ih hi').trans (Nat.add_le_add
        (increasing.monotone (show 5*f ⟨i,hi'⟩ ≤ 5*(f ⟨i+1,hi⟩-1) by omega))
        (Nat.mul_le_mul_left 49 (increasing.monotone
          (show r ⟨i,hi'⟩ ≤ r ⟨i+1,hi⟩-1 by unfold r;omega))))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₂ _).trans (hc ⟨i+1,hi⟩)
  have h₁ := h₀ 2451
  change 2452*a m ≤ a (5*f 2451)+49*a (r 2451) at h₁
  have h₂ := (hf 2451).2.2.1
  have h₃ := increasing h₂
  have h₄ := increasing (show r 2451<6*m by unfold r;omega)
  omega

end A211384Dual18
#print axioms A211384Dual18.first_sixth
