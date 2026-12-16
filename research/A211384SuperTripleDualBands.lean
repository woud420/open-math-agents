import A211384SuperTriplePairDeletions

/-!
# Prime deletions and losses at two fixed scales

Use the whole intervals 0.354q to 0.355q and 0.510q to 0.511q.
If the p-quotient does not fall at l times the base d, test all
dilations x in [1.5p,1.875p] at the fixed scale three or two.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open PairWindow
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r d x y u v l k N B C : ℕ}

theorem price (hp : 0 < p) (hd : 0 < d) (hl : 0 < l) (hy : 0 < y)
    (hv : Q p d ≤ B*Q p (l*d)) (hx : Q y (l*d) ≤ B*Q y (x*(l*d)))
    (h₁ : x*y*l*d ≤ N) (h₂ : q ≤ y*l)
    (h : a N*a d ≤ C*(a (p*d)*a (q*d))) :
    a (x*l*d) ≤ B*C*B*a (p*l*d) := by
  have hm := row_comparison hv
  have ht := row_comparison hx
  rw [←mul_assoc y l,←mul_assoc x l,←mul_assoc (y*x),mul_comm y x] at ht
  have hu := Nat.mul_le_mul_right (a (l*d)) (Nat.mul_le_mul_left B (increasing.monotone h₁))
  have hq := increasing.monotone (Nat.mul_le_mul_right d h₂)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (apos (Nat.mul_pos hp hd))
    (Nat.mul_pos (apos (Nat.mul_pos (Nat.mul_pos hy hl) hd)) (apos hd)))
  calc
    _ = a (y*l*d)*a (x*l*d)*(a (p*d)*a d) := by ring
    _ ≤ B*a N*a (l*d)*(a (p*d)*a d) := Nat.mul_le_mul_right _ (ht.trans hu)
    _ = B*(a N*a d)*(a (p*d)*a (l*d)) := by ring
    _ ≤ B*(C*(a (p*d)*a (q*d)))*(B*a (p*l*d)*a d) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h) hm
    _ ≤ B*(C*(a (p*d)*a (y*l*d)))*(B*a (p*l*d)*a d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)))
    _ = _ := by ring

def Shift (p x : ℕ) : Prop := 3*p ≤ 2*x ∧ 8*x ≤ 15*p

def Window (q y l : ℕ) : Prop :=
  (y = 3 ∧ 354*q ≤ 1000*l ∧ 1000*l ≤ 355*q) ∨
  (y = 2 ∧ 510*q ≤ 1000*l ∧ 1000*l ≤ 511*q)

theorem position (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hx : Shift p x) (hl : Window q y l) :
    0 < l ∧ 0 < y ∧ l < q ∧ q ≤ y*l ∧
      3*(p*q*d) ≤ 2*(x*y*l*d) ∧ x*y*l*d < 2*(p*q*d) := by
  obtain ⟨ha,hb⟩ := hx
  have h : 0 < l ∧ 0 < y ∧ l < q ∧ q ≤ y*l ∧ 200*(y*l) ≤ 213*q := by
    rcases hl with ⟨rfl,hh⟩|⟨rfl,hh⟩ <;> omega
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_,?_⟩
  · rw [←mul_assoc 3 _ d, ←mul_assoc 2 _ d, ←mul_assoc 3, mul_assoc x y, ←mul_assoc 2]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ha h.2.2.2.1)
  rw [←mul_assoc 2 _ d, mul_assoc x y]
  apply Nat.mul_lt_mul_of_pos_right _ hd
  nlinarith only [Nat.mul_le_mul hb h.2.2.2.2,Nat.mul_pos hp hq]

def Band (p q d y B : ℕ) : Prop :=
  ∀ l : ℕ, Window q y l →
    Loss p l B d ∨ ∀ x : ℕ, Shift p x → Loss y x B (l*d)

private theorem uncovered (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (h : a (2*(p*q*d))*a d ≤ C*(a (p*d)*a (q*d))) (he : ¬Band p q d y B) :
    ∃ l x : ℕ, Window q y l ∧ Shift p x ∧ a (x*l*d) ≤ B*C*B*a (p*l*d) := by
  unfold Band Loss at he
  push Not at he
  obtain ⟨l,hl,hv,x,hx,hs⟩ := he
  obtain ⟨hl₀,hy,_,hu,_,ht⟩ := position hp hq hd hx hl
  exact ⟨l,x,hl,hx,price hp hd hl₀ hy hv hs ht.le hu h⟩

theorem bands (B C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p d : ℕ, 0 < p → 0 < d →
      a (2*(p*q*d))*a d ≤ C*(a (p*d)*a (q*d)) →
      Band p q d 3 B ∨ Band p q d 2 B := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (above_two ((B*C*B)^2) 21 10 (by decide) (by decide))
  filter_upwards [eventually_gt_atTop (4*T)] with q hq p d hp hd h
  by_contra! he
  obtain ⟨u,x,hu,hx,ha⟩ := uncovered hp (by omega) hd h he.1
  obtain ⟨v,y,hv,hy,hb⟩ := uncovered hp (by omega) hd h he.2
  simp [Window] at hu hv
  have hc : p*v ≤ x*u := by
    nlinarith only [Nat.mul_le_mul_left p (show 2*v ≤ 3*u by omega),
      Nat.mul_le_mul_right u hx.1]
  have hh : 21*(p*u) ≤ 10*(y*v) := by
    nlinarith only [Nat.mul_le_mul hy.1 (show 7*u ≤ 5*v by omega)]
  have ht : T ≤ p*u*d := (show T ≤ u by omega).trans
    ((Nat.le_mul_of_pos_left _ hp).trans (Nat.le_mul_of_pos_right _ hd))
  have hk := hT _ ht (y*v*d) (by rw [←mul_assoc 21,←mul_assoc 10];exact Nat.mul_le_mul_right _ hh)
  rw [sq,mul_assoc (B*C*B)] at hk
  exact hk.not_ge (hb.trans (Nat.mul_le_mul_left _
    ((increasing.monotone (Nat.mul_le_mul_right d hc)).trans ha)))

theorem two_prime_cost (hp : p.Prime) (hq : q.Prime) (hd : 0 < d)
    (hs : ∀ t, Nat.Prime t → t ∣ p*q*d → t=p ∨ t=q)
    (hv : Q 2 (p*q*d) = 2) (hw : 2 < Q 2 (p*q*d-1)) :
    a (2*(p*q*d))*a d ≤ 4*(a (p*d)*a (q*d)) := by
  have hn : 3 ≤ p*q*d := by have := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hd;omega
  have h₀ : (row (p*q*d) p).gcd (row (p*q*d) q) = 1 := by
    apply all_divide hn
    intro t ht he
    rcases hs t ht he with rfl|rfl
    · exact Nat.gcd_dvd_left ..
    exact Nat.gcd_dvd_right ..
  have ht : top p q d ≤ 2*common p q d := by
    rw [ratio hp hq hd,h₀,mul_one]
    have hu := apos (Nat.mul_pos hp.pos hd)
    rw [←mul_Q] at hu
    have hc : 0 < common p q d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_mul_pos_right hu)
    exact (small_height hn hv hw).trans (Nat.le_mul_of_pos_right _ hc)
  exact smaller hp.pos hq.pos hd hv ht

theorem two_prime_bands (B : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ p d : ℕ, p.Prime → q.Prime → 0 < d →
      (∀ t, Nat.Prime t → t ∣ p*q*d → t=p ∨ t=q) →
      Q 2 (p*q*d) = 2 → 2 < Q 2 (p*q*d-1) →
      Band p q d 3 B ∨ Band p q d 2 B := by
  filter_upwards [bands B 4] with q h p d hp hq hd hs hv hw
  exact h p d hp.pos hd (two_prime_cost hp hq hd hs hv hw)

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.bands
#print axioms SuperGrowth.Triple.Dual.two_prime_bands
