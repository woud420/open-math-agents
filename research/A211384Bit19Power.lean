import A211384Edge18Least
import A211384APFourGrowth
import A211384APSeventhSample

/-!
# Power growth from a single global fourfold estimate
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}


theorem seven_halves (hm : 600≤ m) (hn : 7*m≤2*n) : 8*a m≤a n := by
  rcases le_total m (2^128) with h|h
  · have := A211384Universal.Budget.effective (m:=m) (z:=n) hm h (by omega)
    omega
  obtain ⟨f,hf⟩ := A211384AP.Seventh.many_four (m:=m) (by norm_num at h ⊢;omega)
  by_contra! hb
  have hc (i : Fin 100001) : a (3*(f i-1))+a m ≤ a (3*f i) := by
    obtain ⟨hp,hl,hu,ht⟩ := hf i
    have h₀ := increasing hl
    have h₁ := increasing (show 3*f i<n by omega)
    have h₂ := Nat.lt_of_mul_lt_mul_right
      (show mult 3 (f i)*a (f i)<8*a (f i) by rw [←mult_eq];omega)
    by_contra! hh
    apply h₂.not_ge
    exact A211384AP.Four.triple_gap (by omega) hp ht
      (bounded_steady (by decide) h hp hl (by omega : 3*f i<n) hb.le (by decide) le_rfl hh)
  have step (i : Fin 100001) : (i.val+1)*a m ≤ a (3*f i) := by
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero =>
      simp only [zero_add,one_mul]
      exact (Nat.le_add_left ..).trans (hc ⟨0,hi⟩)
    | succ i ih =>
      have hi' : i < 100001 := by omega
      have h₁ := f.strictMono (show (⟨i,hi'⟩ : Fin 100001) < ⟨i+1,hi⟩ by simp)
      have h₂ := (ih hi').trans
        (increasing.monotone (show 3*f ⟨i,hi'⟩ ≤ 3*(f ⟨i+1,hi⟩-1) by omega))
      rw [Nat.succ_mul]
      exact (Nat.add_le_add_right h₂ _).trans (hc ⟨i+1,hi⟩)
  have hx := step 7
  change 8*a m≤a (3*f 7) at hx
  have hh := (hf 7).2.2.1
  exact hb.not_ge (hx.trans (increasing.monotone (by omega)))

def Four := ∀ m : ℕ, 200≤ m → 28*a m < a (4*m)

private theorem power_start {c t : ℕ} (hn : 6*n≤c*m) (hg : t*a m ≤ a n)
    (ht : c^12≤12^12*t^5) :
    n^12*a m^5≤(2*m)^12*a n^5 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<6^12)
  calc
    _ = (6*n)^12*a m^5 := by rw [mul_pow,mul_assoc]
    _ ≤ (c*m)^12*a m^5 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn _)
    _ = (c^12*(m^12*a m^5)) := by rw [mul_pow,mul_assoc]
    _ ≤ (12^12*t^5)*(m^12*a m^5) := Nat.mul_le_mul_right _ ht
    _ = 6^12*((2*m)^12*(t*a m)^5) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg _))

theorem from_four_power (hw : Four) (hm : 600≤ m) (h₀ : m≤n) :
    n^12*a m^5 ≤ (2*m)^12*a n^5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hr : 4*m≤n
    · let k := n/4
      have hk : m≤k := by unfold k;omega
      have hk' : k<n := by unfold k;omega
      have hk₁ : 4*k≤n := by unfold k;omega
      have hs := hw k (by omega)
      have h₁ := hs.trans_le (increasing.monotone hk₁)
      have h₂ := ih k hk' hk
      have h₃ := Nat.pow_le_pow_left (show 1000*n≤4005*k by unfold k;omega) 12
      rw [mul_pow,mul_pow] at h₃
      have h₄ := Nat.mul_le_mul_right (k^12) (by decide : 4005^12 ≤ 1000^12*28^5)
      rw [mul_assoc] at h₄
      have ht : n^12≤28^5*k^12 := Nat.le_of_mul_le_mul_left (h₃.trans h₄) (by positivity)
      calc
        _ ≤ (28^5*k^12)*a m^5 := Nat.mul_le_mul_right _ ht
        _ = 28^5*(k^12*a m^5) := by rw [mul_assoc]
        _ ≤ 28^5*((2*m)^12*a k^5) := Nat.mul_le_mul_left _ h₂
        _ = (2*m)^12*(28*a k)^5 := by rw [mul_pow 28,mul_left_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h₁.le _)
    by_cases hn : 7*m≤2*n
    · exact power_start (by omega : 6*n≤24*m) (seven_halves hm hn) (by decide)
    by_cases hn' : 3*m≤n
    · exact power_start (by omega : 6*n≤21*m)
        ((A211384Global.triple (by omega : 0< m)).trans (increasing.monotone hn')) (by decide)
    by_cases h₄ : 8*m≤3*n
    · exact power_start (by omega : 6*n≤18*m) (short_three hm h₄) (by decide)
    by_cases h₅ : 2*m≤n
    · exact power_start (by omega : 6*n≤16*m)
        ((double_le (by omega : 0< m)).trans (increasing.monotone h₅)) (by decide)
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_left (increasing.monotone h₀) _)

theorem from_four_interval (hw : Four) (hy : 0<y) (ho : y≤x)
    (hs : 600≤y ∨ 16000≤x) :
    x^12*a y^5 ≤ (2*y)^12*a x^5 := by
  by_cases h : 600≤y
  · exact from_four_power hw h ho
  have hb := initial_range hy (by omega)
  have hc := from_four_power hw (by decide : 600≤16000) (by omega : 16000≤x)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<16000^12)
  calc
    _ = x^12*(16000^12*a y^5) := by rw [mul_left_comm]
    _ ≤ x^12*(y^12*a 16000^5) := Nat.mul_le_mul_left _ hb
    _ = y^12*(x^12*a 16000^5) := by rw [mul_left_comm]
    _ ≤ y^12*((2*16000)^12*a x^5) := Nat.mul_le_mul_left _ hc
    _ = _ := by rw [mul_pow,mul_pow 2 y];ring

theorem from_four_bound (hw : Four) (_hx : 0<x) (hy : 0<y) (ho : y≤x)
    (hs : 600≤y ∨ 16000≤x)
    (hxy : p*x=q*y) (h : u*a x=v*a y) :
    q^12*u^5 ≤ (2*p)^12*v^5 := by
  have h₀ := from_four_interval hw hy ho hs
  have h₁ := Nat.mul_le_mul_left (p^12*u^5) h₀
  have h₂ : (q^12*u^5)*(y^12*a y^5) ≤ ((2*p)^12*v^5)*(y^12*a y^5) := by
    calc
      _ = (q*y)^12*(u*a y)^5 := by ring
      _ = (p^12*u^5)*(x^12*a y^5) := by rw [←hxy];ring
      _ ≤ _ := h₁
      _ = (2*p)^12*y^12*(u*a x)^5 := by ring
      _ = _ := by rw [h];ring
  exact Nat.le_of_mul_le_mul_right h₂ (Nat.mul_pos (pow_pos hy 12) (pow_pos (pos _ hy) 5))

theorem from_four_double (hw : Four) (hx : 0<x) (hy : 0<y) (ho : y≤x)
    (hs : 300≤y ∨ 8000≤x)
    (hxy : p*x=q*y) (h : u*a x=v*a y) :
    q^12*(u*mult 2 y)^5 ≤ (2*p)^12*(v*mult 2 x)^5 := by
  apply from_four_bound hw (x:=2*x) (y:=2*y) (by omega) (by omega)
    (by omega) (by omega)
  · rw [mul_left_comm p,mul_left_comm q,hxy]
  rw [mult_eq 2 x,mult_eq 2 y]
  calc
    _ = mult 2 x * mult 2 y * (u*a x) := by ring
    _ = _ := by rw [h];ring

end A211384Bit19
#print axioms A211384Bit19.from_four_power
#print axioms A211384Bit19.from_four_double
