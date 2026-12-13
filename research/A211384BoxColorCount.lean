import A211384BoxColorCross
import A211384BoxTransverse

/-!
# Many prime indices force a polynomial gain on squaring

For p=2^k and d=floor(k/20000), if a(p) ≤ d^d, then
a(p²) > 2^d a(p/2)². We take Q=2^(10d) in the shifted
interval bound. Of the retained primes, all but the first
floor(p/Q)+1 incur a cost of at least a(p/2)².
-/

namespace A211384Color
open Filter Finset SuperGrowth OMA.S_oeis_a211384 A211384Box
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 50000

theorem count :
    ∀ᶠ p : ℕ in atTop, ∀ Q L d : ℕ, ∀ S : Finset ℕ, 4≤Q → Q^1601 ≤ p → L≤p →
      1<d → a p≤d^d → a (p^2) ≤ L * a (p/2)^2 →
      (∀ i ∈ S, p < 2*i ∧ i < p ∧ i.Prime) → #S ≤ 2^(4*d)*(p/Q+1+L) := by
  filter_upwards [cost,eventually_ge_atTop 10]
    with p h hp Q L d S hq hq' hl hd ha hA hs
  have hi (i : ℕ) (hi : i ∈ S) : 3 ≤ i ∧ i.Prime ∧ a i≤d^d := by
    obtain ⟨h₁,h₂,h₃⟩ := hs i hi
    exact ⟨by omega,h₃,((increasing h₂).le.trans ha)⟩
  obtain ⟨T,ht,ht',hc⟩ := select hd hi
  apply ht'.trans
  apply Nat.mul_le_mul_left
  rcases T.eq_empty_or_nonempty with he|he
  · simp [he]
  let i := T.min' he
  have him : i ∈ T := min'_mem T he
  obtain ⟨hi,hpi,hi'⟩ := hs i (ht him)
  have hdiv : 0≤p/Q := Nat.zero_le _
  let U := T.filter fun j => i+p/Q < j
  have hu : #U ≤ L := by
    have h₀ : 0<a (p/2) := (Nat.zero_le _).trans_lt (increasing (by omega : 0<p/2))
    apply Nat.le_of_mul_le_mul_right _ (pow_pos h₀ 2)
    apply le_trans _ hA
    apply sum_cost hi hpi
    intro j hj
    obtain ⟨hj,hij⟩ := mem_filter.mp hj
    obtain ⟨_,hjp,hj'⟩ := hs j (ht hj)
    have h₁ : p ≤ 2*Q*(j-i) := by
      have h₂ := Nat.lt_mul_div_succ p (by omega : 0<Q)
      exact h₂.le.trans (Nat.mul_le_mul (by omega) (by omega))
    exact ⟨by omega,hjp,h Q L i j hq hq' hl hi hjp (by omega) h₁ hi' hj'
      (hc i him j hj) (hc j hj i him) hA⟩
  have hsub : T ⊆ Icc i (i+p/Q) ∪ U := by
    intro j hj
    by_cases h : i+p/Q < j
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hj,h⟩))
    exact mem_union.mpr (.inl (mem_Icc.mpr ⟨min'_le T j hj,le_of_not_gt h⟩))
  apply (card_le_card hsub).trans
  apply (card_union_le ..).trans
  rw [Nat.card_Icc]
  omega

theorem many :
    ∀ᶠ k : ℕ in atTop,
      let d := k/20000
      let p := 2^k
      let Q := 2^(10*d)
      2^(4*d)*(p/Q+1+2^d) < #(primes (1/2) (3/4) p) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [ht.eventually (A211384Transverse.interval (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2 < 3/4) (by norm_num)),eventually_ge_atTop 80000]
    with k hi hk
  let d := k/20000
  let p := (2:ℕ)^k
  let Q := (2:ℕ)^(10*d)
  let s := primes (1/2) (3/4) p
  have hp : 0<p := by unfold p;positivity
  have hd : 3≤d := by unfold d;omega
  have h₁ : p < 8 * #s*k := by
    change ((3:ℝ)/4-1/2)/2*p < (#s:ℝ)*Real.log p at hi
    have he : Real.log p = k*Real.log 2 := by unfold p;rw [Nat.cast_pow,Real.log_pow];norm_num
    have h₂ : Real.log p ≤ k := by
      rw [he]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])
    have h₃ : (p:ℝ) < 8 * #s*k := by
      linarith only [hi,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (#s))]
    exact_mod_cast h₃
  have h₂ : 1+2^d ≤ 2^(k-10*d) := by
    have h₂' : d+1 ≤ k-10*d := by unfold d;omega
    have h₂'' := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h₂'
    rw [pow_succ] at h₂''
    have : 0 < (2:ℕ)^d := by positivity
    omega
  have h₃ : 2^(k-10*d)*Q=p := by
    unfold Q p
    rw [←pow_add,Nat.sub_add_cancel (by unfold d;omega)]
  have h₄ : p/Q=2^(k-10*d) := by
    rw [←h₃,Nat.mul_div_cancel _ (by unfold Q;positivity)]
  have h₅ : 16*k ≤ 2^(6*d) := by
    have h₅' : k≤20000*2^d := by
      have h := Nat.lt_two_pow_self (n:=d)
      have h₆ : k≤20000*(d+1) := by unfold d;omega
      exact h₆.trans (Nat.mul_le_mul_left _ h)
    have h₆ : 16*20000 ≤ 2^(5*d) := by
      exact (by norm_num : 16*20000≤(2:ℕ)^20).trans
        (Nat.pow_le_pow_right (by decide) (by unfold d;omega))
    calc
      _ ≤ 16*(20000*2^d) := Nat.mul_le_mul_left _ h₅'
      _ = 16*20000*2^d := by ring
      _ ≤ 2^(5*d)*2^d := Nat.mul_le_mul_right _ h₆
      _ = _ := by rw [←pow_add,show 5*d+d=6*d by omega]
  change 2^(4*d)*(p/Q+1+2^d) < #s
  apply Nat.lt_of_mul_lt_mul_left (a:=8*k)
  rw [show 8*k* #s=8 * #s*k by ring]
  apply lt_of_le_of_lt _ h₁
  calc
    _ ≤ 8*k*(2^(4*d)*(2*2^(k-10*d))) := by
      rw [h₄];gcongr;omega
    _ = 16*k*(2^(4*d)*2^(k-10*d)) := by ring
    _ ≤ 2^(6*d)*(2^(4*d)*2^(k-10*d)) := Nat.mul_le_mul_right _ h₅
    _ = p := by rw [←mul_assoc,←pow_add,show 6*d+4*d=10*d by omega,mul_comm];exact h₃

theorem gain :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, d=k/20000 →
      d^d < a (2^k) ∨ 2^d * a (2^k/2)^2 < a ((2^k)^2) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [ht.eventually count,many,eventually_ge_atTop 80000]
    with k hc hm hk d hd
  by_contra! hn
  have hq : 4 ≤ (2:ℕ)^(10*d) := (le_refl ((2:ℕ)^2)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hq' : ((2:ℕ)^(10*d))^1601 ≤ 2^k := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hs : ∀ i ∈ primes (1/2) (3/4) (2^k), 2^k < 2*i ∧ i < 2^k ∧ i.Prime := by
    intro i hi
    obtain ⟨hpr,hl,hu⟩ := prime_mem (by norm_num) hi
    have hp : 0 < (((2^k:ℕ)):ℝ) := by positivity
    have h₁ : ((2^k:ℕ):ℝ) < 2*i := by linarith
    have h₂ : (i:ℝ) < ((2^k:ℕ):ℝ) := by linarith
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂,hpr⟩
  subst d
  exact hm.not_ge (hc _ _ _ _ hq hq' (Nat.pow_le_pow_right (by decide) (by omega))
    (by omega) hn.1 hn.2 hs)

end A211384Color
