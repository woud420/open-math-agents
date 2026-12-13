import A211384ShiftFejer

/-!
# Four prime witnesses for every large endpoint

Use the same four normalized rectangles as in A211384BoxVariable.
The term n²−M is now incorporated in the phase.
-/

namespace A211384Shift
open Filter Topology A211384Box SuperGrowth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1700000

structure Quad (M p k t u v w : ℕ) : Prop where
  pt : t.Prime
  pu : u.Prime
  pv : v.Prime
  pw : w.Prime
  tl : k*p < t
  th : 10*t ≤ 11*(k*p)
  trl : 4*p ≤ 100*(k*(M%t))
  trh : 100*(k*(M%t)) ≤ 9*p
  ul : 22*(k*p) ≤ 10*u
  uh : 10*u ≤ 23*(k*p)
  url : 70*p ≤ 100*(k*(M%u))
  urh : 100*(k*(M%u)) ≤ 75*p
  vl : 22*(k*p) ≤ 10*v
  vh : 10*v ≤ 23*(k*p)
  vrl : 33*p ≤ 100*(k*(M%v))
  vrh : 100*(k*(M%v)) ≤ 40*p
  wl : 22*(k*p) ≤ 10*w
  wh : 10*w ≤ 23*(k*p)
  wrl : p ≤ 100*(k*(M%w))
  wrh : 100*(k*(M%w)) ≤ 3*p

theorem m_box {b c l u : ℝ}
    (hb : 0 < b) (hc : b < c) (hl : 0 < l) (hu : l < u) (hu' : u < 1) :
    ∀ᶠ p : ℕ in atTop, ∀ M : ℕ, M ≤ p^2 → p^2 ≤ M+2*p → ∃ t : ℕ, t.Prime ∧ b * (x p*p : ℕ) < t ∧ (t:ℝ) ≤ c * (x p*p : ℕ) ∧
      (b*l)*p < (x p*(M % t) : ℕ) ∧ ((x p*(M % t) : ℕ) : ℝ) < (c*u)*p := by
  filter_upwards [x_pos,hit_translated hb hc hl hu hu'] with p hk hp M hM hM'
  obtain ⟨t,ht,hr,hs⟩ := hp M hM hM'
  have hk' : (0:ℝ) < x p := by positivity
  obtain ⟨htp,hb',hc'⟩ := prime_mem (mul_pos hb hk') ht
  have ht0 : (0:ℝ) < t := by exact_mod_cast htp.pos
  have hl' : 0 < l/(x p:ℝ)^2 := by positivity
  have hu' : 0 < u/(x p:ℝ)^2 := div_pos (hl.trans hu) (by positivity)
  refine ⟨t,htp,?_,?_,?_,?_⟩
  · rwa [Nat.cast_mul, ← mul_assoc]
  · rwa [Nat.cast_mul, ← mul_assoc]
  · have h := (mul_lt_mul_of_pos_left hb' hl').trans ((lt_div_iff₀ ht0).mp hr)
    rw [Nat.cast_mul]
    apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left h hk')
    field_simp
  · have h := ((div_lt_iff₀ ht0).mp hs).trans_le (mul_le_mul_of_nonneg_left hc' hu'.le)
    rw [Nat.cast_mul]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left h hk')
    field_simp

theorem m_row (B C L U : ℕ) (l u : ℝ)
    (hb : 0 < B) (hc : B < C) (hl : 0 < l) (hu : l < u) (hu' : u < 1)
    (hL : (L:ℝ) ≤ 10 * B * l) (hU : 10 * C * u ≤ (U:ℝ)) :
    ∀ᶠ p : ℕ in atTop, ∀ M : ℕ, M ≤ p^2 → p^2 ≤ M+2*p → ∃ t : ℕ, t.Prime ∧ B*(x p*p) < 10*t ∧ 10*t ≤ C*(x p*p) ∧
      L*p ≤ 100*(x p*(M % t)) ∧ 100*(x p*(M % t)) ≤ U*p := by
  have h := m_box (show 0 < (B:ℝ)/10 by positivity)
    (show (B:ℝ)/10 < (C:ℝ)/10 by gcongr) hl hu hu'
  filter_upwards [h] with p hp M hM hM'
  obtain ⟨t,ht,h₁,h₂,h₃,h₄⟩ := hp M hM hM'
  have h₅ := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) p)
  have h₆ := mul_le_mul_of_nonneg_right hU (Nat.cast_nonneg (α:=ℝ) p)
  refine ⟨t,ht,?_,?_,?_,?_⟩
  · exact_mod_cast (show (B:ℝ)*(x p*p : ℕ) < 10*t by linarith)
  · exact_mod_cast (show 10*(t:ℝ) ≤ (C:ℝ)*(x p*p : ℕ) by linarith)
  · exact_mod_cast (show (L:ℝ)*p ≤ 100*((x p*(M%t) : ℕ):ℝ) by linarith)
  · exact_mod_cast (show 100*((x p*(M%t) : ℕ):ℝ) ≤ (U:ℝ)*p by linarith)

theorem m_four :
    ∀ᶠ p : ℕ in atTop, ∀ M : ℕ, M ≤ p^2 → p^2 ≤ M+2*p → ∃ t u v w : ℕ, Quad M p (x p) t u v w := by
  have ht := m_row 10 11 4 9 (5/100) (8/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu := m_row 22 23 70 75 (32/100) (325/1000) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv := m_row 22 23 33 40 (15/100) (17/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw := m_row 22 23 1 3 (5/1000) (1/100) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [ht,hu,hv,hw] with p ht hu hv hw M hM hM'
  obtain ⟨t,pt,ht₁,ht₂,ht₃,ht₄⟩ := ht M hM hM'
  obtain ⟨u,pu,hu₁,hu₂,hu₃,hu₄⟩ := hu M hM hM'
  obtain ⟨v,pv,hv₁,hv₂,hv₃,hv₄⟩ := hv M hM hM'
  obtain ⟨w,pw,hw₁,hw₂,hw₃,hw₄⟩ := hw M hM hM'
  exact ⟨t,u,v,w,pt,pu,pv,pw,by omega,ht₂,ht₃,ht₄,hu₁.le,hu₂,hu₃,hu₄,
    hv₁.le,hv₂,hv₃,hv₄,hw₁.le,hw₂,by simpa using hw₃,hw₄⟩

theorem x_large :
    ∀ᶠ n : ℕ in atTop, 4 ≤ x n ∧ 200*x n ≤ n := by
  filter_upwards [x_atTop.eventually (eventually_ge_atTop 200)] with n hn
  have h₁ : 200*x n ≤ x n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
  have h₂ : k n ≤ n := (Nat.le_self_pow (by decide : 20 ≠ 0) _).trans
    ((k_le n).trans ((Nat.le_self_pow (by decide : 20 ≠ 0) _).trans (A211384Vaughan.scale_le n)))
  exact ⟨by omega,h₁.trans ((x_le n).trans h₂)⟩

private theorem square_quotient {p t a b c d k : ℕ} (hp : 0 < p) (ht : 0 < t)
    (hc : 0 < c) (hk : 0 < k)
    (h₁ : a*(k*p) ≤ b*t) (h₂ : c*t ≤ d*(k*p)) :
    a*(k*(p^2/t)) ≤ b*p ∧ c*p < d*(k*(p^2/t)+k) := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    calc
      a*(k*(p^2/t))*p = a*(k*p)*(p^2/t) := by ring
      _ ≤ b*t*(p^2/t) := Nat.mul_le_mul_right _ h₁
      _ ≤ b*p*p := by
        rw [mul_assoc,mul_assoc b p p,← sq]
        exact Nat.mul_le_mul_left b (Nat.mul_div_le _ _)
  · have hd : 0 < d := Nat.pos_of_mul_pos_right ((Nat.mul_pos hc ht).trans_le h₂)
    suffices c*p*t < d*(k*(p^2/t)+k)*t from Nat.lt_of_mul_lt_mul_right this
    calc
      c*p*t = c*t*p := by ring
      _ ≤ d*(k*p)*p := Nat.mul_le_mul_right p h₂
      _ = (d*k)*p^2 := by ring
      _ < (d*k)*((p^2/t+1)*t) :=
        Nat.mul_lt_mul_of_pos_left ((Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_self _)) (Nat.mul_pos hd hk)
      _ = d*(k*(p^2/t)+k)*t := by ring

private theorem quotient {p M t a b c d k : ℕ} (hp : 0 < p) (ht : t.Prime)
    (hc : 0 < c) (hk : 0 < k) (ht' : 2*p ≤ t) (hM : M ≤ p^2) (hM' : p^2 ≤ M+2*p)
    (h₁ : a*(k*p) ≤ b*t) (h₂ : c*t ≤ d*(k*p)) :
    a*(k*(M/t)) ≤ b*p ∧ c*p < d*(k*(M/t)+2*k) := by
  obtain ⟨hu,hl⟩ := square_quotient hp ht.pos hc hk h₁ h₂
  have hx : p^2/t ≤ M/t+1 := by
    have h := (Nat.div_le_div_right (hM'.trans (Nat.add_le_add_left ht' M)) : p^2/t ≤ (M+t)/t)
    rwa [Nat.add_div_right _ ht.pos] at h
  have hy := Nat.mul_le_mul_left k hx
  rw [mul_add,mul_one] at hy
  exact ⟨(Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_le_div_right hM))).trans hu,
    hl.trans_le (Nat.mul_le_mul_left _ (by omega))⟩

private theorem pair_at {M W n t : ℕ} (ht : t.Prime) (hlt : n < t)
    (h₀ : 0 < M/t) (h₁ : M%t + M/t ≤ W) :
    Pair M W n t (M-(M%t + M/t)) (M-M%t) := by
  have h := Nat.div_add_mod M t
  have h₂ := Nat.le_mul_of_pos_left (M/t) ht.pos
  have hd : M-(M%t + M/t) = (t-1)*(M/t) := by rw [Nat.sub_mul,one_mul]; omega
  have hf : M-M%t = t*(M/t) := by omega
  exact ⟨ht,hlt,by omega,by omega,by omega,
    by rw [hd]; exact dvd_mul_right ..,by rw [hf]; exact dvd_mul_right ..⟩

theorem quad_bound {k n M W t u v w : ℕ} (hk : 4 ≤ k) (hn : 200*k ≤ n)
    (hM : M ≤ n^2) (hM' : n^2 ≤ M + 2*n) (hwid : 2*n ≤ k*W)
    (h : Quad M n k t u v w) :
    a (k*n)^2 < a M ∨ a (k*n) < a M - a (M-W) := by
  obtain ⟨pt,pu,pv,pw,tl,th,trl,trh,ul,uh,url,urh,vl,vh,vrl,vrh,wl,wh,wrl,wrh⟩ := h
  have hn₀ : 0 < n := by omega
  have hk₀ : 0 < k := by omega
  have hn₂ := Nat.mul_le_mul_right n hk
  obtain ⟨ht₅,ht₆⟩ := quotient hn₀ pt (by decide : 0 < 10) hk₀
    (by omega) hM hM'
    (by omega : 1*(k*n) ≤ 1*t) th
  obtain ⟨hu₅,hu₆⟩ := quotient hn₀ pu (by decide : 0 < 10) hk₀
    (by omega) hM hM' ul uh
  obtain ⟨hv₅,hv₆⟩ := quotient hn₀ pv (by decide : 0 < 10) hk₀
    (by omega) hM hM' vl vh
  obtain ⟨hw₅,hw₆⟩ := quotient hn₀ pw (by decide : 0 < 10) hk₀
    (by omega) hM hM' wl wh
  have pos {x : ℕ} (hx : 0 < k*x) : 0 < x := Nat.pos_of_mul_pos_left hx
  have le {x y : ℕ} (hxy : k*x ≤ k*y) : x ≤ y := Nat.le_of_mul_le_mul_left hxy hk₀
  have htW : M%t + M/t ≤ W := le (by rw [mul_add]; omega)
  have huW : M%u + M/u ≤ W := le (by rw [mul_add]; omega)
  have hvW : M%v + M/v ≤ W := le (by rw [mul_add]; omega)
  have hwW : M%w + M/w ≤ W := le (by rw [mul_add]; omega)
  have h₁ : M%t + M/t ≤ M%u + M/u := le (by rw [mul_add,mul_add]; omega)
  have h₂ : M%u < M%v + M/v := Nat.lt_of_mul_lt_mul_left
    (show k*(M%u) < k*(M%v+M/v) by rw [mul_add]; omega)
  have h₃ : M%v ≤ M%w + M/w := le (by rw [mul_add]; omega)
  have h₄ : M%w ≤ M%t := le (by omega)
  have h₅ : M%v + M/v ≤ M := by
    have := Nat.div_add_mod M v
    have := Nat.le_mul_of_pos_left (M/v) pv.pos
    omega
  exact cover (by omega : 2 ≤ n)
    (pair_at pt (by omega) (pos (by omega)) htW)
    (pair_at pu (by omega) (pos (by omega)) huW)
    (pair_at pv (by omega) (pos (by omega)) hvW)
    (pair_at pw (by omega) (pos (by omega)) hwW)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (increasing.monotone (by omega))

theorem variable_window :
    ∀ᶠ n : ℕ in atTop, ∀ M W : ℕ, M ≤ n^2 → n^2 ≤ M+2*n → 2*n ≤ x n*W →
      a (x n*n)^2 < a M ∨ a (x n*n) < a M - a (M-W) := by
  filter_upwards [x_large,m_four] with n hx ht M W hM hM' hw
  obtain ⟨t,u,v,w,h⟩ := ht M hM hM'
  exact quad_bound hx.1 hx.2 hM hM' hw h

end A211384Shift

#print axioms A211384Shift.variable_window
