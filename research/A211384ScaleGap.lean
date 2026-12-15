import A211384ShiftInterval

/-!
# Separation at a short product interval

Write r = max(p,b), s = min(p,b) and M = p b. If the sequence value at
M is at most a(r)² and the increase in the last b positions is at most
a(r), then s^401 < r^400 for all sufficiently large r. The proof applies
to both orders of the factors, including b composite.
-/

namespace A211384Scale
open Filter A211384Shift OMA.S_oeis_a211384 A211384ABC OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

set_option exponentiation.threshold 322000 in
private theorem cancel {s r : ℕ} (hl : (32^1600)^401 ≤ r)
    (h : (r*s)^801 < (32*r)^1600) : s^401 < r^400 := by
  rw [mul_pow, mul_pow, show 1600 = 801+799 by decide, pow_add r,
      mul_left_comm] at h
  have hs := Nat.lt_of_mul_lt_mul_left h
  have h₁ := Nat.pow_lt_pow_left hs (by decide : 401 ≠ 0)
  rw [mul_pow, ←pow_mul s, ←pow_mul r, mul_comm 801 401, pow_mul s] at h₁
  have h₂ := h₁.trans_le (Nat.mul_le_mul_right _ hl)
  rw [←pow_succ', show 799*401+1 = 400*801 by decide, pow_mul r] at h₂
  exact (Nat.pow_lt_pow_iff_left (by decide : 801 ≠ 0)).mp h₂

private theorem estimate {r s j z : ℕ} (hl : (32^1600)^401 ≤ r)
    (hm : r*s ≤ j^2) (hy : j ≤ (4*z)^800) (h : z*j < 8*r) :
    s^401 < r^400 := by
  have h₀ : j^801 < (32*r)^800 := by
    calc
      j^801 = j*j^800 := pow_succ' j 800
      _ ≤ (4*z)^800*j^800 := Nat.mul_le_mul_right _ hy
      _ = (4*(z*j))^800 := by rw [←mul_pow,mul_assoc]
      _ < (32*r)^800 := Nat.pow_lt_pow_left (by omega) (by decide)
  apply cancel hl
  apply (Nat.pow_le_pow_left hm 801).trans_lt
  rw [←pow_mul, mul_comm 2 801, pow_mul, show 1600=800*2 by decide, pow_mul (32*r)]
  exact Nat.pow_lt_pow_left h₀ (by decide)

/-- A product interval cannot be short at both scales. -/
theorem separate :
    ∀ᶠ r : ℕ in atTop, ∀ s b : ℕ, 0 < s → s ≤ b →
      a (r*s) ≤ a r ^ 2 → a (r*s) - a (r*s-b) ≤ a r → s^401 < r^400 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (variable_window.and x_bound)
  filter_upwards [eventually_gt_atTop (N^2),eventually_ge_atTop ((32^1600)^401),
    eventually_gt_atTop 0] with r hN' hl hr s b hs hb ha hw
  let M := r*s
  let j := M.sqrt+1
  have hM : 0 < M := Nat.mul_pos hr hs
  have h₀ : M < j^2 := Nat.lt_succ_sqrt' _
  have h₁ : N ≤ j := by
    by_contra! hh
    have h := Nat.pow_le_pow_left hh.le 2
    have h' : r ≤ M := Nat.le_mul_of_pos_right _ hs
    omega
  obtain ⟨hv,hy⟩ := hN j h₁
  have h₂ : j^2 ≤ M+2*j := by
    have := Nat.sqrt_le' M
    unfold j
    rw [add_sq]
    omega
  have h₃ : j^2 ≤ 4*M := by
    have h : 0 < M.sqrt := Nat.sqrt_pos.mpr hM
    apply (Nat.pow_le_pow_left (show j ≤ 2*M.sqrt by unfold j;omega) 2).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left 4 (Nat.sqrt_le' M)
  apply estimate hl h₀.le hy
  by_contra! h
  have h₄ : 2*j ≤ x j*b := by
    apply Nat.le_of_mul_le_mul_right _ (by unfold j;omega : 0<j)
    calc
      2*j*j = 2*j^2 := by ring
      _ ≤ 2*(4*M) := Nat.mul_le_mul_left _ h₃
      _ = (8*r)*s := by unfold M;ring
      _ ≤ (x j*j)*b := Nat.mul_le_mul h hb
      _ = x j*b*j := by ring
  have h₅ := increasing.monotone (by omega : r ≤ x j*j)
  rcases hv M b h₀.le h₂ h₄ with h'|h'
  · exact h'.not_ge (ha.trans (Nat.pow_le_pow_left h₅ 2))
  exact h'.not_ge (hw.trans h₅)

theorem coprime_product :
    ∀ᶠ r : ℕ in atTop, ∀ p b : ℕ, 2 ≤ p → 0 < b → max p b = r →
      (a (p-1)).Coprime (a b) → a p = a (p-1)+1 → a (p*b) ≤ a p*a b →
      min p b ^ 401 < r ^ 400 := by
  filter_upwards [separate] with r h p b hp hb hr hc hu ha
  have hd := hc.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right (p-1) b))
    (term_dvd (dvd_mul_left b (p-1)))
  have h₀ := Nat.le_of_dvd (pos _ (Nat.mul_pos (show 0 < p-1 by omega) hb)) hd
  have h₁ : r * min p b = p*b := by rw [←hr,max_mul_min]
  have hx := increasing.monotone (by omega : b ≤ r)
  apply h (min p b) b (by omega) (by omega)
  · rw [h₁,sq]
    exact ha.trans (Nat.mul_le_mul (increasing.monotone (by omega : p ≤ r)) hx)
  rw [h₁]
  rw [hu,add_mul,one_mul] at ha
  rw [Nat.sub_mul,one_mul] at h₀
  omega

end A211384Scale

#print axioms A211384Scale.separate
#print axioms A211384Scale.coprime_product
