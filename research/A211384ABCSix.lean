import A211384ABCOutside

/-!
# Low multiplicity outside the earlier pair

If all primes outside XY had multiplicity at least seven, their product
N would satisfy N⁶ rad(UV) ≤ UV. Keeping the radical on this side of the
inequality allows a second application of abc to U+H=V.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

set_option maxHeartbeats 1400000

theorem repeated {T S : ℕ} (ht : 0 < T) (hs : 0 < S)
    (h : ∀ r : ℕ, r.Prime → ¬ r ∣ S → 0 < (S*T).factorization r →
      7 ≤ (S*T).factorization r) :
    (∏ r ∈ outside (S*T) S, r)^6 * radical T ≤ T := by
  let J := outside (S*T) S
  have hj : J ⊆ T.primeFactors := by
    intro r hr
    obtain ⟨hr,hne⟩ := mem_sdiff.mp hr
    rw [Nat.primeFactors_mul hs.ne' ht.ne'] at hr
    exact (mem_union.mp hr).resolve_left hne
  have he : ∏ r ∈ T.primeFactors, r^(T.factorization r) = T :=
    Nat.prod_factorization_pow_eq_self ht.ne'
  let f := fun r : ℕ => r^(T.factorization r)
  have hin : (∏ r ∈ J, r)^6 * (∏ r ∈ J, r) ≤ ∏ r ∈ J, f r := by
    rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply prod_le_prod
    intro r hr
    have hp := Nat.prime_of_mem_primeFactors (hj hr)
    have hne : ¬ r ∣ S := fun hd =>
      (mem_sdiff.mp hr).2 (Nat.mem_primeFactors.mpr ⟨hp,hd,hs.ne'⟩)
    have ho := h r hp hne (hp.factorization_pos_of_dvd (Nat.mul_pos hs ht).ne'
      (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hr).1))
    rw [Nat.factorization_mul hs.ne' ht.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hne,zero_add] at ho
    rw [← pow_succ]
    exact Nat.pow_le_pow_right hp.pos ho
  have hout : (∏ r ∈ T.primeFactors \ J, r) ≤ ∏ r ∈ T.primeFactors \ J, f r := by
    apply prod_le_prod
    intro r hr
    have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1
    exact Nat.le_self_pow (hp.factorization_pos_of_dvd ht.ne'
      (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hr).1)).ne' _
  have hm := Nat.mul_le_mul hout hin
  rw [mul_left_comm _ ((∏ r ∈ J, r)^6),Finset.prod_sdiff hj,Finset.prod_sdiff hj] at hm
  exact hm.trans he.le

theorem six {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/100) : ℝ) ≤ L X) (hl : 110*L 2 ≤ L X) :
    ∃ r : ℕ, r.Prime ∧ ¬ r ∣ X*Y ∧ 0 < (A*B).factorization r ∧
      (A*B).factorization r ≤ 6 := by
  let U := Y*H+1
  let V := X*H+1
  have hU : U = Y*H+1 := rfl
  have hV : V = X*H+1 := rfl
  have hu : 0 < U := by omega
  have hv : 0 < V := by omega
  have hX : 0 < X := by omega
  have hH : 0 < H := by omega
  have hB : 0 < B := by rw [hb]; positivity
  have hA : X ≤ A := by rw [ha]; exact Nat.le_mul_of_pos_right _ hu
  have hXV : X ≤ V := (Nat.le_mul_of_pos_right _ hH).trans (Nat.le_succ _)
  have hxA := lmono hX hA
  have h₁ := log_radical_bound (1/100) (by norm_num) (by norm_num) B 1 A
    hB (by decide) (by rw [ha,hb,hx]; ring) (by simp) (ht.trans hxA)
  rw [mul_one,mul_comm B A] at h₁
  change (1-1/100)*L A < L (radical (A*B)) at h₁
  have h₂ := log_radical_bound (1/100) (by norm_num) (by norm_num) U H V
    hu hH (by rw [hU,hV,hx]; ring)
    (by rw [hU,Nat.coprime_mul_right_add_left]; exact Nat.coprime_one_left _)
    (ht.trans (lmono hX hXV))
  rw [mul_right_comm U H V] at h₂
  change (1-1/100)*L V < L (radical (U*V*H)) at h₂
  have h₃ : (1-1/100)*L A < gain A B X Y + 2*L X := by
    have hm := rad_le (Nat.mul_pos hX hy)
    rw [lmul hX hy] at hm
    unfold gain
    linarith only [h₁,hm,lmono hy (show Y ≤ X by omega)]
  have hab : A*B = X*Y*(U*V) := by rw [ha,hb,hU,hV]; ring
  have huv := Nat.mul_pos hu hv
  have hxy := Nat.mul_pos hX hy
  have hA' : 0 < A*B := by rw [hab]; exact Nat.mul_pos hxy huv
  have hn := new_primes hx hy hh ha hb ht hl
  have h₄ : L A ≤ L X + L V := (geometry hx hy hh hU hV ha).1
  have h₅ := (geometry hx hy hh hU hV ha).2
  have h₆ : L V ≤ L A := by
    apply lmono hv
    rw [ha,hV]
    have hm := Nat.mul_le_mul_left H (show 1 ≤ Y from hy)
    rw [mul_one] at hm
    exact (Nat.add_le_add (Nat.mul_le_mul_left X (show H ≤ Y*H by rwa [mul_comm Y])) hX).trans
      (by rw [mul_add,mul_one])
  have h₇ := rad_mul huv hH
  have h₈ := rad_le hH
  have h₉ := compare_radicals hx hy hh hU hV ha hb
  have h₁₀ : L (U*V) = L A - L X + L V := by
    rw [lmul hu hv,ha,← hU,lmul hX hu]
    ring
  by_contra! he
  rw [hab] at he
  have hrep := repeated huv hxy he
  let N := ∏ r ∈ outside (A*B) (X*Y), r
  have hN : 0 < N := prod_pos (fun _ hr => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1).pos)
  have hlow : N^6 * radical (U*V) ≤ U*V := by unfold N; rw [hab]; exact hrep
  have hbound := lmono (Nat.mul_pos (pow_pos hN 6) (rad_pos huv)) hlow
  rw [lmul (pow_pos hN 6) (rad_pos huv),lpow,
    ← gain_eq hA' (show X*Y ∣ A*B by rw [hab]; exact dvd_mul_right ..)] at hbound
  norm_num at hbound
  linarith only [hn,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₂,hbound,hxA,hl,lpos (by decide : 1 < (2 : ℕ))]

open Filter in
theorem eventually_six :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      (a p % 54 = 1 ∧ a (p^2) = (a p)^2) ∨
      ∃ r : ℕ, r.Prime ∧ ¬ r ∣ a p*a (p-1) ∧
        0 < (a (p^2)*a (p^2-1)).factorization r ∧
        (a (p^2)*a (p^2-1)).factorization r ≤ 6 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/100) : ℝ)),
    h.eventually (eventually_ge_atTop (110*L 2)),eventually_ge_atTop 5] with p ht hl hp5 hp hu
  have hp3 : 3 ≤ p := by omega
  obtain ⟨H,hH,ha,hb⟩ := split_square hp hp3 hu
  have hx := OMA.A211384.prime_increment _ hp3 hp
  by_cases hh : H = 1
  · have hr := (residues hp hp5 hb).1
    left
    exact ⟨by omega,by rw [ha,hh,mul_one,← hx,sq]⟩
  have h₀ := lmono hp.pos (increasing.id_le p)
  exact Or.inr (six hx (pos _ (by omega)) (by omega : 1 < H) ha hb
    (le_trans ht h₀) (le_trans hl h₀))

end A211384ABC
