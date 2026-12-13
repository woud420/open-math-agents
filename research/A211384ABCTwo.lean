import A211384ABCMass

/-!
# Primes of multiplicity one or two

For any large consecutive pair A,B and any divisor S of AB, use abc
and the available size of AB/S to control the primes outside S.
At a square index the case of small H uses U+H=V as well. At H=1,
X occurs twice, leaving only B available to primes outside X.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

set_option maxHeartbeats 1600000

theorem mass_mono {T S D : ℕ} (hs : 0 < S) (hd : D ∣ S) (k : ℕ) :
    mass T S k ≤ mass T D k := by
  have h : light T S k ⊆ light T D k := by
    intro r hr
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
    obtain ⟨ht,hne⟩ := mem_sdiff.mp h₁
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ht, fun hb =>
      hne (Nat.primeFactors_mono hd hs.ne' hb)⟩,h₂⟩
  have he : (∏ r ∈ light T D k \ light T S k, r)*mass T S k = mass T D k :=
    Finset.prod_sdiff (f:=id) h
  rw [← he]
  exact Nat.le_mul_of_pos_left _ (prod_pos fun _ hr =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hr).1).1).1).pos)

theorem mass_budget {A B S : ℕ} (hb : 0 < B) (ha : A = B+1) (hd : S ∣ A*B)
    (ht : (heightThreshold (1/100) : ℝ) ≤ L A) :
    (97:ℝ)/100 * L A < 2 * L S + 2 * L (mass (A*B) S 2) := by
  have hp : 0 < A := by omega
  have hab := Nat.mul_pos hp hb
  have hs := Nat.pos_of_dvd_of_pos hd hab
  obtain ⟨T,he⟩ := hd
  have ht' := Nat.pos_of_mul_pos_left (show 0 < S*T by rwa [← he])
  have hm := mass_estimate (X:=S) (Y:=1) ht' (by simpa) (show A*B=S*1*T by simpa using he) 2
  unfold gain at hm
  rw [mul_one] at hm
  norm_num at hm
  have h₁ := log_radical_bound (1/100) (by norm_num) (by norm_num)
    B 1 A hb (by decide) ha.symm (by simp) ht
  rw [mul_one,mul_comm B A] at h₁
  change (1-1/100)*L A < L (radical (A*B)) at h₁
  have h₂ := rad_mul hs ht'
  rw [← he] at h₂
  have h₃ := congrArg L he
  rw [lmul hp hb,lmul hs ht'] at h₃
  linarith only [hm,h₁,h₂,h₃,rad_le hs,lmono hb (show B ≤ A by omega)]

theorem mass_exact {A B X : ℕ} (hb : 0 < B) (ha : A = B+1) (he : A = X^2)
    (ht : (heightThreshold (1/100) : ℝ) ≤ L A) :
    A < mass (A*B) X 2 ^ 5 := by
  have hp : 0 < A := by omega
  have hx : 0 < X := Nat.pos_of_ne_zero fun h => by rw [he,h] at hp; simp at hp
  have hm := mass_estimate (X:=X) (Y:=X) hb (Nat.mul_pos hx hx)
    (show A*B=X*X*B by rw [he,sq]) 2
  unfold gain at hm
  have hrad : radical (X*X) = radical X := by rw [← sq, rad_pow _ (by decide)]
  rw [hrad] at hm
  norm_num at hm
  have h₁ := log_radical_bound (1/100) (by norm_num) (by norm_num)
    B 1 A hb (by decide) ha.symm (by simp) ht
  rw [mul_one,mul_comm B A] at h₁
  change (1-1/100)*L A < L (radical (A*B)) at h₁
  have h₂ := rad_mul hp hb
  have h₃ : L A = 2*L X := by rw [he,lpow]; norm_num
  rw [show radical A = radical X by rw [he,rad_pow _ (by decide)]] at h₂
  by_contra! h
  have hlow := lmono (pow_pos (mass_pos ..) 5) h
  rw [lpow] at hlow
  norm_num at hlow
  have hle := lmono (mass_pos (A*B) (X*X) 2) (mass_mono (Nat.mul_pos hx hx) (dvd_mul_right ..) 2)
  linarith only [hm,h₁,h₂,h₃,rad_le hx,lmono hb (show B ≤ A by omega),hlow,hle,
    lpos (show 1 < A by omega)]

theorem mass_two {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/100) : ℝ) ≤ L X) (hl : 110*L 2 ≤ L X) :
    A < mass (A*B) X 2 ^ 100 := by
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
  have hbudget := mass_budget hB (show A=B+1 by rw [ha,hb,hx]; ring)
    (show X ∣ A*B by rw [ha,mul_assoc]; exact dvd_mul_right ..) (ht.trans hxA)
  have hle := lmono (mass_pos (A*B) (X*Y) 2) (mass_mono hxy (dvd_mul_right ..) 2)
  have hbound := mass_estimate huv hxy hab 2
  norm_num at hbound
  by_contra! he
  have hlower := lmono (pow_pos (mass_pos ..) 100) he
  rw [lpow] at hlower
  norm_num at hlower
  linarith only [hlower,hbudget,hle,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₂,hbound,hxA,hl,lpos (by decide : 1 < (2 : ℕ))]

open Filter in
theorem eventually_two :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2) = a (p^2-1)+1 →
      a (p^2) < mass (a (p^2)*a (p^2-1)) (a p) 2 ^ 100 := by
  have h := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (eventually_ge_atTop (heightThreshold (1/100) : ℝ)),
    h.eventually (eventually_ge_atTop (110*L 2)),eventually_ge_atTop 3] with p ht hl hp3 hp hu
  obtain ⟨H,hH,ha,hb⟩ := split_square hp hp3 hu
  have hx := OMA.A211384.prime_increment _ hp3 hp
  have h₀ := lmono hp.pos (increasing.id_le p)
  by_cases hh : H = 1
  · have he : a (p^2) = (a p)^2 := by rw [ha,hh,mul_one,← hx,sq]
    have hxA := lmono (pos _ hp.pos) (increasing.monotone (show p ≤ p^2 by nlinarith))
    exact (mass_exact (pos _ (Nat.sub_pos_of_lt (show 1 < p^2 by nlinarith))) hu he
      ((le_trans ht h₀).trans hxA)).trans_le (Nat.pow_le_pow_right (mass_pos ..) (by decide))
  exact mass_two hx (pos _ (by omega)) (by omega : 1 < H) ha hb
    (le_trans ht h₀) (le_trans hl h₀)

end A211384ABC
