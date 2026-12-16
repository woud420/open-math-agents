import A211384SuperTripleRows

/-!
# Earlier decreases with all multipliers at most seven at 10r and 14r

At 10r use d = ⌈5r/6⌉ and compare at bases d, 2d, r, 3r.
At 14r use d = ⌈7r/8⌉ and compare at d, 2d, 4d, r, and ⌈7r/3⌉.
Failure would keep a(5d)/a(2r) or a(5r)/a(2r) bounded.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

private theorem cancel_pair {A U V W Z T : ℕ} (hU : 0<U) (hV : 0<V)
    (h : A*U ≤ B*V*Z) (h' : V*W ≤ B*T*U) :
    A*W ≤ B^2*T*Z := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hU hV)
  calc
    _ = A*U*(V*W) := by ring
    _ ≤ B*V*Z*(B*T*U) := Nat.mul_le_mul h h'
    _ = _ := by ring

private theorem square_side {s : ℕ} (hr : 0<r) (hp : 0<p)
    (h : a (4*(p*r))*a r ≤ C*(a (2*r)*a (p*r)))
    (h₀ : p*r ≤ 3*s) (h₁ : 9*s ≤ 4*(p*r))
    (h₂ : Q 3 s ≤ B*Q 3 (3*s)) :
    a (p*r)*a r ≤ B*C*a (2*r)*a s := by
  have hh := increasing.monotone h₀
  have h₃ := row_comparison (x:=3) (y:=3) (d:=s) h₂
  apply Nat.le_of_mul_le_mul_right _ (apos (Nat.mul_pos hp hr))
  calc
    _ = a (p*r)*a (p*r)*a r := by ring
    _ ≤ B*a (3*3*s)*a s*a r := Nat.mul_le_mul_right _ ((Nat.mul_le_mul hh hh).trans h₃)
    _ ≤ B*a (4*(p*r))*a s*a r := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone (by omega))))
    _ = B*(a (4*(p*r))*a r)*a s := by ring
    _ ≤ B*(C*(a (2*r)*a (p*r)))*a s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = _ := by ring

theorem ten_tiny_bound (hr : 30≤r) (hd : 5*r ≤ 6*d) (hd' : 6*d≤5*r+5)
    (h : a (4*(5*r))*a r ≤ C*(a (2*r)*a (5*r)))
    (h₀ : Q 2 d ≤ B*Q 2 (5*d)) (h₁ : Q 2 r ≤ B*Q 2 (3*r))
    (h₂ : Q 3 (2*d) ≤ B*Q 3 (3*(2*d))) (h₃ : Q 2 (3*r) ≤ B*Q 2 (3*(3*r))) :
    a (5*d) ≤ B^4*C^2*a (2*r) := by
  have hs := square_side (by omega) (by omega) h (s:=2*d) (by omega) (by omega) h₂
  have h₄ := row_comparison (x:=2) (y:=3) (d:=r) h₁
  have h₅ := row_comparison (x:=2) (y:=3) (d:=3*r) h₃
  rw [mul_assoc 2 3 r] at h₄
  have h₆ := cancel_pair (apos (by omega)) (apos (by omega)) h₄ h₅
  have h₇ : a (10*d) ≤ B^2*C*a (5*r) := by
    apply Nat.le_of_mul_le_mul_left _ (apos (by omega : 0<2*r))
    calc
      _ ≤ a (2*r)*a (3*(3*r)) := Nat.mul_le_mul_left _ (increasing.monotone (by omega))
      _ ≤ _ := h₆
      _ ≤ B^2*a (4*(5*r))*a r := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (increasing.monotone (by omega)))
      _ = B^2*(a (4*(5*r))*a r) := by ring
      _ ≤ B^2*(C*(a (2*r)*a (5*r))) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  have h₈ := row_comparison (x:=2) (y:=5) (d:=d) h₀
  apply Nat.le_of_mul_le_mul_left _ (apos (by omega : 0<2*d))
  calc
    _ ≤ _ := h₈
    _ ≤ B*(B^2*C*a (5*r))*a r := Nat.mul_le_mul (Nat.mul_le_mul_left _ h₇)
      (increasing.monotone (by omega))
    _ = B^3*C*(a (5*r)*a r) := by ring
    _ ≤ B^3*C*(B*C*a (2*r)*a (2*d)) := Nat.mul_le_mul_left _ hs
    _ = _ := by ring

theorem fourteen_tiny_bound {s : ℕ}
    (hr : 30≤r) (hd : 7*r ≤ 8*d) (hd' : 8*d≤7*r+7) (hs : 7*r ≤ 3*s) (hs' : 3*s≤7*r+2)
    (h : a (4*(7*r))*a r ≤ C*(a (2*r)*a (7*r)))
    (h₀ : Q 2 d ≤ B*Q 2 (7*d)) (h₁ : Q 2 (2*d) ≤ B*Q 2 (7*(2*d)))
    (h₂ : Q 2 (4*d) ≤ B*Q 2 (3*(4*d))) (h₃ : Q 2 r ≤ B*Q 2 (5*r))
    (h₄ : Q 2 r ≤ B*Q 2 (3*r)) (h₅ : Q 3 s ≤ B*Q 3 (3*s)) :
    a (5*r) ≤ B^6*C^3*a (2*r) := by
  have ha := square_side (by omega) (by omega) h hs (by omega) h₅
  have hb := row_comparison (x:=2) (y:=7) (d:=d) h₀
  have hc := row_comparison (x:=2) (y:=7) (d:=2*d) h₁
  rw [mul_comm (a (2*d)),show 2*7*d=7*(2*d) by omega] at hb
  rw [mul_comm (a (2*(2*d)))] at hc
  have hh := cancel_pair (apos (by omega)) (apos (by omega)) hb hc
  rw [show 2*(2*d)=4*d by omega] at hh
  have hi := row_comparison (x:=2) (y:=3) (d:=4*d) h₂
  have hj := row_comparison (x:=2) (y:=5) (d:=r) h₃
  have hk := row_comparison (x:=2) (y:=3) (d:=r) h₄
  have hm : a (7*r)*a (10*r)*a (6*r) ≤ B^3*a (4*(7*r))^2*a r := by
    apply Nat.le_of_mul_le_mul_right _ (apos (by omega : 0<4*d))
    calc
      _ = a (7*r)*a (10*r)*(a (6*r)*a (4*d)) := by ring
      _ ≤ B*a (2*3*(4*d))*a (4*d)*(B^2*a (2*7*(2*d))*a d) := by
        apply Nat.mul_le_mul
        · exact (Nat.mul_le_mul (increasing.monotone (by omega : 7*r≤2*(4*d)))
            (increasing.monotone (by omega : 10*r≤3*(4*d)))).trans hi
        · exact (Nat.mul_le_mul_right _ (increasing.monotone (by omega : 6*r≤7*d))).trans hh
      _ ≤ B*a (4*(7*r))*a (4*d)*(B^2*a (4*(7*r))*a r) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (increasing.monotone (by omega)))
        · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (increasing.monotone (by omega)))
            (increasing.monotone (by omega))
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (pow_pos
    (apos (by omega : 0<2*r)) 2) (apos (by omega : 0<7*r))) (apos (by omega : 0<3*r)))
  calc
    _ = a (7*r)*((a (2*r)*a (5*r))*(a (2*r)*a (3*r))) := by ring
    _ ≤ a (7*r)*((B*a (10*r)*a r)*(B*a (6*r)*a r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hj hk)
    _ = B^2*(a (7*r)*a (10*r)*a (6*r))*a r^2 := by ring
    _ ≤ B^2*(B^3*a (4*(7*r))^2*a r)*a r^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
    _ = B^5*(a (4*(7*r))*a r)^2*a r := by ring
    _ ≤ B^5*(C*(a (2*r)*a (7*r)))^2*a r :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    _ = B^5*C^2*a (2*r)^2*a (7*r)*(a (7*r)*a r) := by ring
    _ ≤ B^5*C^2*a (2*r)^2*a (7*r)*(B*C*a (2*r)*a (3*r)) := Nat.mul_le_mul_left _
      (ha.trans (Nat.mul_le_mul_left _ (increasing.monotone (by omega))))
    _ = _ := by ring

theorem tiny_even (hp : p=5 ∨ p=7) (_hb : 0<B) (G : ℕ) :
    ∀ᶠ r : ℕ in atTop, r.Prime → a (2*(2*p*r)) ≤ G*M (2*p*r) →
      ∃ x y d, x.Prime ∧ y.Prime ∧ (x≠2 ∨ y≠2) ∧ x≤7 ∧ y≤7 ∧
        r≤3*d ∧ x*y*d<2*(2*p*r) ∧ B*Q x (y*d)<Q x d := by
  let C := G*a (2*p)
  have hp' : p.Prime := by rcases hp with rfl|rfl <;> decide
  obtain ⟨m,hm⟩ := eventually_atTop.mp (above_two (B^4*C^2) 25 12 (by decide) (by decide))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (above_two (B^6*C^3) 5 2 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop k,eventually_ge_atTop 30]
      with r hg hg' hr hq ha
  have hc : a (4*(p*r))*a r ≤ C*(a (2*r)*a (p*r)) := by
    rw [show 4*(p*r)=2*(2*p*r) by ring]
    exact cost Nat.prime_two hp' hq ha
  by_contra! he
  rcases hp with rfl|rfl
  · let d := (5*r+5)/6
    have hd : 5*r≤6*d ∧ 6*d≤5*r+5 := by unfold d;omega
    have hg₀ : B^4*C^2*a (2*r) < a (5*d) := by
      exact hm (2*r) (by omega) (5*d) (by omega)
    exact hg₀.not_ge (ten_tiny_bound hr hd.1 hd.2 hc
      (he 2 5 d (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he 2 3 r (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he 3 3 (2*d) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he 2 3 (3*r) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)))
  · let d := (7*r+7)/8
    let s := (7*r+2)/3
    have hd : 7*r≤8*d ∧ 8*d≤7*r+7 := by unfold d;omega
    have hs : 7*r≤3*s ∧ 3*s≤7*r+2 := by unfold s;omega
    have hg₀ : B^6*C^3*a (2*r) < a (5*r) := by
      exact hk (2*r) (by omega) (5*r) (by omega)
    exact hg₀.not_ge (fourteen_tiny_bound hr hd.1 hd.2 hs.1 hs.2 hc
      (he 2 7 d (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he 2 7 (2*d) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he 2 3 (4*d) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he 2 5 r (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he 2 3 r (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
      (he 3 3 s (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)))

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.tiny_even
#print axioms SuperGrowth.Triple.fourteen_tiny_bound
#print axioms SuperGrowth.Triple.ten_tiny_bound
