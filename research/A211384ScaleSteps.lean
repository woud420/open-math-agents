import A211384ScaleMass

/-!
# Every short block consumes one unit of the multiplier
-/
namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2000

theorem strict_fall {s t q : ℕ} (hs : 0<s) (hst : s<t) (hq : 0<q)
    (h : a (q*t)-a (q*s)<a t-a s) : mult q t < mult q s := by
  have h₀ := increasing hst
  have h₁ := hq.trans_le (mult_lower hs q)
  by_contra! h'
  have h₂ := Nat.mul_le_mul_right (a t) h'
  have h₃ := Nat.le_mul_of_pos_left (a t-a s) h₁
  rw [Nat.mul_sub] at h₃
  rw [mult_eq q s,mult_eq q t] at h
  omega

theorem blocks {b e W q : ℕ} (h : ∀ M : ℕ, b+W≤M → M≤e →
    mult q M < mult q (M-W)) {i : ℕ} (hi : b+i*W≤e) :
    mult q (b+i*W)+i ≤ mult q b := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul,←add_assoc b (i*W) W] at hi ⊢
    have ht := h _ (by omega) hi
    rw [Nat.add_sub_cancel] at ht
    have := ih (by omega)
    omega

theorem drop_count (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q c r : ℕ, 0<r → (2*q*r)^1601≤p → p-1=q*c →
      a (p^2-1)≤a (p*(p-1))+p^D*a p →
      a (c*(p+1))≤(p^D*a p)^2 →
      mult q (c*(p+1))+r ≤ mult q (c*p) := by
  filter_upwards [A211384Shift.polynomial_interval D,eventually_ge_atTop 3]
    with p h hp q c r hr hq hc ht ha
  have h₀ : 0<q*c := by omega
  have h₁ := Nat.pos_of_mul_pos_left h₀
  have h₂ := Nat.pos_of_mul_pos_right h₀
  have h₃ : 2*q*r≤p := (Nat.le_self_pow (by decide : 1601≠0) _).trans hq
  have h₄ : q*r≤q*c := by rw [mul_assoc] at h₃;omega
  have h₅ := Nat.le_of_mul_le_mul_left h₄ h₂
  let W := c/r
  have hw : 0<W := Nat.div_pos h₅ hr
  have hw₀ : r*W≤c := Nat.mul_div_le ..
  have hw₁ : p≤2*(2*q*r)*W := by
    have h₆ := Nat.lt_mul_div_succ c hr
    change c<r*(W+1) at h₆
    have h₇ := Nat.mul_lt_mul_of_pos_left (h₆.trans_le
      (Nat.mul_le_mul_left r (show W+1≤2*W by omega))) h₂
    rw [show q*(r*(2*W))=2*q*r*W by ring] at h₇
    rw [mul_assoc 2]
    omega
  let b := c*p
  let e := c*(p+1)
  have hb : 0<b := Nat.mul_pos h₁ (by omega)
  have hb' : q*b=p*(p-1) := by unfold b;rw [←mul_assoc,←hc,mul_comm]
  have he : q*e=p^2-1 := by
    unfold e
    rw [←mul_assoc,←hc,mul_comm]
    simpa using (Nat.pow_two_sub_pow_two p 1).symm
  have he' : e<p^2 := by
    have := Nat.le_mul_of_pos_left e h₂
    have : 0<p^2 := pow_pos (by omega) _
    omega
  have hstep (M : ℕ) (hl : b+W≤M) (hu : M≤e) : mult q M < mult q (M-W) := by
    have h₆ : p^2≤2*q*r*(M+1) := by
      have h₇ : p^2≤2*(q*b) := by
        rw [hb',sq]
        exact (Nat.mul_le_mul_left p (show p≤2*(p-1) by omega)).trans_eq (by ring)
      rw [←mul_assoc] at h₇
      rw [mul_assoc (2*q)]
      exact h₇.trans (Nat.mul_le_mul_left _ (le_trans (by omega : b≤M+1)
        (Nat.le_mul_of_pos_left _ hr)))
    have h₇ := (h (2*q*r) M W (by positivity) hq h₆ (by omega) hw₁).resolve_left
      (not_lt.mpr ((increasing.monotone hu).trans ha))
    have h₈ := increasing.monotone (Nat.mul_le_mul_left q (show b≤M-W by omega))
    have h₉ := increasing.monotone (Nat.mul_le_mul_left q hu)
    rw [hb'] at h₈
    rw [he] at h₉
    exact strict_fall (by omega) (by omega) h₂ (by omega)
  have hl : b+r*W≤e := by unfold b e;rw [mul_add,mul_one];omega
  have h₆ := blocks hstep hl
  have h₇ := increasing.monotone (Nat.mul_le_mul_left q (show b≤b+r*W by omega))
  have h₈ := increasing.monotone (Nat.mul_le_mul_left q hl)
  rw [hb'] at h₇
  rw [he] at h₈
  change mult q e+r ≤ mult q b
  rcases hl.eq_or_lt with hl|hl
  · rwa [←hl]
  have h₉ := increasing hl
  have h₁₀ : a e≤(p^D*a p)^2 := ha
  by_cases hs : p^D*a p≤a e
  · by_cases heq : mult q (b+r*W)=mult q e
    · rwa [←heq]
    have := signed_change (by omega) hl h₂ (by rw [he];omega) heq
    omega
  have h₁₂ := h (2*q*r) e W (by positivity) hq (by
    have h₁₃ : q≤2*q*r := by have := Nat.le_mul_of_pos_right (2*q) hr;omega
    have h₁₄ := Nat.mul_le_mul_right (e+1) h₁₃
    rw [mul_add,mul_one,he] at h₁₄
    omega) he' hw₁
  change a e≤_ at ha
  omega

end A211384Scale
#print axioms A211384Scale.strict_fall
#print axioms A211384Scale.blocks
#print axioms A211384Scale.drop_count
