import A211384Track22ActualShiftRepeat

/-!
# A third of the interval, a half of the interval, or one large fall
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem binary_routes (h : Peak 2 q z) (hp : z.Prime) (hz : 313 ≤ z)
    (hq : 13 ≤ q) (hd : Q 2 (q*z) < c) (hc : c ≤ Q 2 z) :
    repeatJump 2 z c ((q*z-1)/3) ∨
    (3 ∣ q*z-2 ∧ c ≤ Q 2 (q*z-2) ∧ Q 2 (q*z-1) < c ∧
    Q 2 (q*z-1) ≤ Q 2 (q*z) ∧
    (c-Q 2 (q*z-1))*a (q*z-1) < c*(a (q*z-1)-a (q*z-2))) := by
  have hb := h.before
  rw [Nat.mul_assoc] at hb
  have he := explicit_endpoint_two h hp hz (by omega)
  have hy := Nat.mul_le_mul_right z hq
  have ho : ¬3 ∣ q*z := by
    intro hl
    rcases Nat.prime_three.dvd_mul.mp hl with h' | h'
    · rcases h.pair.right.factors 3 h' with h'|h' <;> omega
    rcases (prime_iff.mpr hp).factors 3 h' with h'|h' <;> omega
  let x := (q*z-1)/3
  have hx : (2+2)*z ≤ x := by unfold x;omega
  have hx' : 3*x = q*z-1 ∨ 3*x = q*z-2 := by unfold x;omega
  have hi : 3*x < q*z := by omega
  have hs := hb.scale h.pair.left (by omega : 1 < x) (by decide : 0 < 3)
    (.inr (by decide)) (Nat.mul_lt_mul_of_pos_left hi (by decide))
  by_cases hh : Q 2 x < c
  · exact .inl (replay_jump hb h.pair.left h.base hc hx (by omega) hh)
  have hk : c ≤ Q 2 (3*x) := (Nat.le_of_not_gt hh).trans hs
  rcases hx' with h'|h'
  · rw [h'] at hk
    omega
  rw [h'] at hk
  have hh' := drop_relative (by decide : 0 < 2) (by omega : 3 ≤ q*z-1)
    (by rwa [show q*z-1-1=q*z-2 by omega]) (he.trans_lt hd)
  rw [show q*z-1-1=q*z-2 by omega] at hh'
  exact .inr ⟨by omega,hk,he.trans_lt hd,he,hh'⟩

theorem binary_middle_or_even (h : Peak 2 q z) (hp : z.Prime) (hz : 313 ≤ z)
    (hq : 13 ≤ q) (hd : Q 2 (q*z) < c) (hc : c ≤ Q 2 z)
    (hw : ¬repeatJump 2 z c ((q*z-1)/2)) :
    ∃ s, q*z=2*s+1 ∧ 4*z ≤ s ∧ 3 ∣ 2*s-1 ∧
      c ≤ Q 2 s ∧ c ≤ Q 2 (s-1) ∧ c ≤ Q 2 (2*s-1) ∧
      Q 2 (2*s) ≤ Q 2 (q*z) ∧ Q 2 (2*s) < c ∧
      (∀ v x : ℕ, 1 < v → ¬2 ∣ v → v*x=2*s → x < 4*z) := by
  have hb := h.before
  rw [Nat.mul_assoc] at hb
  have hi := explicit_endpoint_two h hp hz (by omega)
  have hh := Nat.mul_le_mul_right z hq
  let s := (q*z-1)/2
  have hv := ((prime_iff.mp h.pair.right).eq_two_or_odd).resolve_left (by omega)
  have hx := hp.eq_two_or_odd.resolve_left (by omega)
  have hy : q*z=2*s+1 := by
    have ho := Nat.mul_mod q z 2
    rw [hv,hx] at ho
    unfold s
    omega
  have high (x : ℕ) (hl : 4*z ≤ x) (hu : x ≤ s) : c ≤ Q 2 x := by
    by_contra! he
    obtain ⟨j,hj,hk,hp',hf⟩ := replay_jump hb h.pair.left h.base hc hl (by omega) he
    exact hw ⟨j,hj,hk.trans hu,hp',hf⟩
  rcases binary_routes h hp hz hq hd hc with ⟨j,hj,hk,hp',hf⟩|⟨ha,hj,hd',he,_⟩
  · exact False.elim (hw ⟨j,hj,by omega,hp',hf⟩)
  rw [show q*z-1=2*s by omega] at hd' he
  rw [show q*z-2=2*s-1 by omega] at ha hj
  refine ⟨s,hy,by omega,ha,high s (by omega) le_rfl,high _ (by omega) (by omega),hj,he,hd',?_⟩
  intro v x hl ho hk
  by_contra! hx'
  have hg := hb.scale h.pair.left (by omega : 1 < x) (by omega : 0 < v) (.inr ho)
    (Nat.mul_lt_mul_of_pos_left (by omega : v*x < q*z) (by decide))
  rw [hk] at hg
  have ht : x ≤ s := by
    have := Nat.mul_le_mul_right x (show 2 ≤ v by omega)
    omega
  exact hd'.not_ge ((high x hx' ht).trans hg)

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.binary_routes
#print axioms A211384Rounding.LastFall.binary_middle_or_even
