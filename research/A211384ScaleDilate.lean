import A211384ScaleProngGrowth
import A211384BoxColorGrowth
import A211384TightProduct

/-!
# Quantitative growth uniformly in both indices

Write L=⌊log₂ d⌋ and t=⌊√⌊L/2⌋⌋. Start at x=2^⌊t²/2⌋ b.
After t successive dilations by 2^(t+1), the index still fits below
db/8. Each step gains a factor with 262144th power at least t^t,
by the prime-count product bound and the coloring growth estimate.
-/

namespace A211384Scale
open Filter Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Box
set_option maxHeartbeats 2100000
set_option exponentiation.threshold 3000000

private theorem supply :
    ∀ᶠ x : ℕ in atTop, x≤(16* #(primes (1/2) (3/4) (2*x)))^2 := by
  have h := A211384Transverse.interval (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2<3/4) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with x hx hx'
  let s := primes (1/2) (3/4) (2*x)
  let z := (↑(2*x:ℕ) : ℝ)
  have hz : 0<z := by unfold z;positivity
  have h₁ := hN (2*x) (by omega)
  change (3/4-1/2)/2*z < (#s:ℝ)*Real.log z at h₁
  have h₂ : Real.log z ≤ 2*Real.sqrt z := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hz)
    rw [Real.log_sqrt hz.le] at this
    linarith
  have h₃ : Real.sqrt z ≤ 16*(#s:ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hz)
    rw [Real.mul_self_sqrt hz.le]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (#s))]
  have h₄ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₃ 2
  rw [Real.sq_sqrt hz.le] at h₄
  unfold z at h₄
  have h₅ : 2*x≤(16* #s)^2 := by exact_mod_cast h₄
  exact (show x≤2*x by omega).trans h₅

private theorem cost {x t : ℕ} (ht : 8≤t) (hx : 2^(t^2/2)≤x)
    {m : ℕ} (hm : x≤(16*m)^2) : t^t ≤ m^262144 := by
  have h₀ : 2^(t^2/2-8) ≤ m^2 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0<(2:ℕ)^8)
    rw [←pow_add,Nat.add_sub_of_le (show 8≤t^2/2 by
      have := Nat.pow_le_pow_left ht 2;omega),show (2:ℕ)^8=16^2 by norm_num,←mul_pow]
    exact hx.trans hm
  have hm' : 0<m := by
    by_contra! h
    have h₁ := (pow_pos (by decide : 0<(2:ℕ)) _).trans_le h₀
    rw [show m=0 by omega] at h₁
    simp at h₁
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=t)).le t).trans
  rw [←pow_mul,←sq]
  have h₁ : t^2 ≤ (t^2/2-8)*4 := by
    have := Nat.pow_le_pow_left ht 2
    omega
  apply (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h₁).trans
  rw [pow_mul]
  apply (Nat.pow_le_pow_left h₀ 4).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right hm' (by decide)

private theorem step :
    ∀ᶠ t : ℕ in atTop, ∀ x : ℕ, 2^(t^2/2)≤x →
      t^t * a x^262144 ≤ a (2^(t+1)*x)^262144 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp supply
  obtain ⟨M,hM⟩ := eventually_atTop.mp A211384Color.growth
  filter_upwards [eventually_ge_atTop 8,eventually_ge_atTop N,eventually_ge_atTop M]
    with t ht hn hm x hx
  have hy : t≤x := by
    have h₀ := Nat.mul_le_mul_left t (show 2≤t by omega)
    have h₁ : t≤t^2/2 := by rw [sq];omega
    exact h₁.trans ((Nat.lt_two_pow_self (n:=t^2/2)).le.trans hx)
  let s := primes (1/2) (3/4) (2*x)
  have h₁ : t^t ≤ (#s)^262144 := cost ht hx (hN x (by omega))
  have h₂ := hM (2^t) (hm.trans (Nat.lt_two_pow_self (n:=t)).le)
  rw [Nat.log_pow (by decide)] at h₂
  have h₃ := A211384Product.bound (pow_pos (by decide : 0<(2:ℕ)) t)
    (by omega : 2≤x) (by omega : x≤2*x) (S:=s) (by
      intro i hi
      obtain ⟨hpr,hl,hu⟩ := prime_mem (by norm_num) hi
      norm_num at hl hu
      exact ⟨hpr,by exact_mod_cast (show (x:ℝ) < i by linarith),
        by exact_mod_cast (show (i:ℝ)≤2*x by linarith)⟩)
  have h₄ : t^t ≤ (min (a (2^t)) (#s+2^t))^262144 := by
    rcases le_total (a (2^t)) (#s+2^t) with h|h
    · rw [min_eq_left h];exact h₂
    rw [min_eq_right h]
    exact h₁.trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
  rw [pow_succ 2 t,mul_assoc]
  exact (Nat.mul_le_mul_right _ h₄).trans (by rw [←mul_pow];exact Nat.pow_le_pow_left h₃ _)


private theorem boost :
    ∀ᶠ t : ℕ in atTop, ∀ m b : ℕ, 0<b →
      t^(t*m) * a b^262144 ≤ a (2^((t+1)*m+t^2/2)*b)^262144 := by
  filter_upwards [step] with t hg m b hb
  induction m with
  | zero =>
    simp only [mul_zero,pow_zero,one_mul,zero_add]
    exact Nat.pow_le_pow_left (increasing.monotone (Nat.le_mul_of_pos_left b (by positivity))) _
  | succ m ih =>
    let x := 2^((t+1)*m+t^2/2)*b
    have hx : 2^(t^2/2)≤x := by
      unfold x
      rw [pow_add]
      exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hb)
    have h := (Nat.mul_le_mul_left (t^t) ih).trans (hg x hx)
    rw [←mul_assoc,←pow_add,show t+t*m=t*(m+1) by ring] at h
    unfold x at h
    rw [←mul_assoc,←pow_add,show t+1+((t+1)*m+t^2/2)=(t+1)*(m+1)+t^2/2 by ring] at h
    exact h

def lowerCost (d : ℕ) := (Nat.log 2 d)^(Nat.log 2 d)

private theorem convert_cost {L t : ℕ} (ht : 8≤t) (hL : t=(L/2).sqrt) :
    L^L ≤ (t^(t*t))^9 := by
  have h₀ : L/2 < (t+1)^2 := by rw [hL];exact Nat.lt_succ_sqrt' _
  have h₁ : L≤3*(t*t) := by
    have h := Nat.mul_le_mul_left t ht
    rw [add_sq] at h₀
    rw [←sq] at h ⊢
    omega
  have h₂ : L≤t^3 := by nlinarith
  apply (Nat.pow_le_pow_left h₂ L).trans
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_le_pow_right (by omega : 0<t) (by omega)

theorem dilation (C : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ b n : ℕ, 0<b → d*b≤C*n →
      lowerCost d*a b^2359296 < a n^2359296 := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp boost
  filter_upwards [eventually_ge_atTop (2^(2*((T+C+8)*(T+C+8))))] with d hd b n hb hn
  let L := Nat.log 2 d
  let t := (L/2).sqrt
  have hd₀ := (pow_pos (by decide : 0<(2:ℕ)) _).trans_le hd
  have ht : T+C+8≤t := Nat.le_sqrt.mpr (by
    have := (Nat.le_log_iff_pow_le (by decide : 1<2) hd₀.ne').mpr hd
    unfold L
    omega)
  have hc : 0<C := Nat.pos_of_mul_pos_right ((Nat.mul_pos hd₀ hb).trans_le hn)
  have hL : 2*(t*t)≤L := by
    have : t*t≤L/2 := Nat.sqrt_le _
    omega
  have h₁ : (t+1)*t+t^2/2+t ≤ L := by
    have := Nat.mul_le_mul_left t (show 8≤t by omega)
    rw [add_mul,one_mul,sq]
    omega
  have h₂ : 2^((t+1)*t+t^2/2)*b < n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=C)
    apply lt_of_lt_of_le _ hn
    rw [←mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ hb
    apply lt_of_lt_of_le _ (Nat.pow_log_le_self 2 hd₀.ne')
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h₁)
    rw [pow_add 2 _ t,mul_comm C]
    exact Nat.mul_lt_mul_of_pos_left ((show C≤t by omega).trans_lt Nat.lt_two_pow_self)
      (by positivity)
  have h₃ := hT t (by omega) t b hb
  change L^L*a b^2359296 < a n^2359296
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (convert_cost (t:=t) (by omega) rfl))
  rw [show 2359296=262144*9 by decide,pow_mul (a b),pow_mul (a n),←mul_pow]
  exact Nat.pow_lt_pow_left (h₃.trans_lt
    (Nat.pow_lt_pow_left (increasing h₂) (by decide : 262144 ≠ 0))) (by decide : 9 ≠ 0)

end A211384Scale
#print axioms A211384Scale.dilation
