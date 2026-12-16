import A211384SuperTripleCost

/-!
# Triple drops force slow logarithmic growth

All estimates use powers of natural numbers. The inequality `Slow E x y` says
that the logarithm of the last term is at most (1 + 1/E) times the logarithm
of the first, when E is positive.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


def Slow (E x y : ℕ) : Prop := a y ^ E ≤ a x ^ (E + 1)

theorem inside (hs : Slow E x y) (hl : x ≤ m) (hr : n ≤ y) : Slow E m n :=
  (Nat.pow_le_pow_left (increasing.monotone hr) E).trans
    (hs.trans (Nat.pow_le_pow_left (increasing.monotone hl) (E + 1)))

theorem total (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : q ≤ r) (hg : G ≤ a r) (hv : a (2*(p*q*r)) ≤ G*M (p*q*r)) :
    a (2*(p*q*r)) ≤ a (p*r)^2 * a (q*r) := by
  apply Nat.le_of_mul_le_mul_right _ (apos hr.pos)
  refine (cost hp hq hr hv).trans ?_
  have h₁ := Nat.mul_le_mul hg (increasing.monotone (Nat.mul_le_mul_left p hl))
  exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)

theorem split (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : q ≤ r) (hg : G ≤ a r) (hv : a (2*(p*q*r)) ≤ G*M (p*q*r)) :
    Slow E (q*r) (2*(p*q*r)) ∨ a (2*(p*q*r)) < a (p*r)^(2*(E+1)) := by
  by_cases hh : Slow E (q*r) (2*(p*q*r))
  · exact .inl hh
  right
  have h₀ : a (q*r)^(E + 1) < a (2*(p*q*r))^E := lt_of_not_ge hh
  have h₁ := Nat.pow_le_pow_left (total hp hq hr hl hg hv) (E+1)
  rw [mul_pow, ←pow_mul, pow_succ' (a (2*(p*q*r)))] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left h₀
    (pow_pos (apos (Nat.mul_pos hp.pos hr.pos)) (2*(E+1)))
  exact Nat.lt_of_mul_lt_mul_right (h₁.trans_lt h₂)

theorem telescope (hh : 1 ≤ h)
    (ht : ∀ i < m, ¬ Slow E (h^i*x) (h^(i+1)*x)) :
    a x ^ (E + m) ≤ a (h^m*x) ^ E := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih fun i hi => ht i (Nat.lt_succ_of_lt hi)
    have h₂ : a (h^m*x)^(E+1) < a (h^(m+1)*x)^E := lt_of_not_ge (ht m (by omega))
    have hx : a x ≤ a (h^m*x) := increasing.monotone
      (Nat.le_mul_of_pos_left _ (pow_pos hh m))
    apply le_trans _ h₂.le
    rw [← add_assoc, pow_succ, pow_succ _ E]
    exact Nat.mul_le_mul h₁ hx

theorem choose (hh : 1 ≤ h) (hx : 0 < x) (hy : h^(E*k)*x ≤ y)
    (hb : a y < a x ^ k) (he : 0 < E) :
    ∃ i < E*k, Slow E (h^i*x) (h^(i+1)*x) := by
  by_contra! hall
  have h₁ := (telescope hh hall).trans (Nat.pow_le_pow_left (increasing.monotone hy) E)
  have h₂ := Nat.pow_lt_pow_left hb he.ne'
  rw [←pow_mul, mul_comm k E] at h₂
  exact (not_lt_of_ge (Nat.pow_le_pow_right (apos hx) (Nat.le_add_left _ _))) (h₁.trans_lt h₂)

theorem windows (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hl : q ≤ r) (hg : G ≤ a r) (hv : a (2*(p*q*r)) ≤ G*M (p*q*r)) (he : 0 < E) :
    Slow E (q*r) (2*(p*q*r)) ∨
    ∀ x h, p*r ≤ x → 1 ≤ h → h^(E*(2*(E+1)))*x ≤ 2*(p*q*r) →
      ∃ i < E*(2*(E+1)), Slow E (h^i*x) (h^(i+1)*x) := by
  rcases split (E := E) hp hq hr hl hg hv with hs|hs
  · exact .inl hs
  right
  intro x h hx hh hy
  exact choose hh ((Nat.mul_pos hp.pos hr.pos).trans_le hx) hy
    (hs.trans_le (Nat.pow_le_pow_left (increasing.monotone hx) _)) he

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.windows
