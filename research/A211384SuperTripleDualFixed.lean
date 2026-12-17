import A211384SuperTripleDualBands

/-!
# Testing a prescribed family of bases

In a fixed interval [m,3m/2], at most one integer l avoids both kinds
of decrease. In the second alternative the lower base is exactly l*d,
and the same interval for x works at every l.
-/
namespace SuperGrowth.Triple.Dual
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q m d x y u v l B C : ℕ}

def Left (m p x : ℕ) : Prop :=
  8*m*p ≤ 4*m*x+2*p ∧ 4*m*x+p ≤ 8*m*p

def Right (m q l y : ℕ) : Prop :=
  q ≤ y*l ∧ 8*m*(y*l) ≤ (8*m+1)*q

def BaseDecrease (m p q d B l : ℕ) : Prop :=
  Loss p l B d ∨ ∀ x y : ℕ, Left m p x → Right m q l y → Loss y x B (l*d)

theorem left_bound (hm : 1 ≤ m) (hx : Left m p x) : 3*p ≤ 2*x := by
  by_contra! h
  have := Nat.mul_lt_mul_of_pos_left h (show 0<m by omega)
  nlinarith only [hx.1,this,Nat.le_mul_of_pos_left p hm]

theorem fixed_position (hm : 1 ≤ m) (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hx : Left m p x) (hy : Right m q l y) :
    3*(p*q*d) ≤ 2*(x*y*l*d) ∧ x*y*l*d < 2*(p*q*d) := by
  constructor
  · rw [←mul_assoc 3 _ d, ←mul_assoc 2 _ d, ←mul_assoc 3, mul_assoc x y, ←mul_assoc 2]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul (left_bound hm hx) hy.1)
  rw [←mul_assoc 2 _ d,mul_assoc x y]
  apply Nat.mul_lt_mul_of_pos_right _ hd
  have ha := Nat.mul_le_mul_right ((8*m+1)*q) hx.2
  have hb := Nat.mul_le_mul_left (4*m*x) hy.2
  by_contra! hc
  have ht := Nat.mul_le_mul_left (4*m*(8*m)) hc
  nlinarith only [ha,hb,ht,Nat.mul_pos hp hq]

theorem fixed_price (hm : 1 ≤ m) (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (h : a (2*(p*q*d))*a d ≤ C*(a (p*d)*a (q*d))) (he : ¬BaseDecrease m p q d B l) :
    ∃ x, Left m p x ∧ a (x*l*d) ≤ B*C*B*a (p*l*d) := by
  unfold BaseDecrease Loss at he
  push Not at he
  obtain ⟨hv,x,y,hx,hy,hs⟩ := he
  have hl := hq.trans_le hy.1
  exact ⟨x,hx,price hp hd (Nat.pos_of_mul_pos_left hl) (Nat.pos_of_mul_pos_right hl)
    hv hs (fixed_position hm hp hq hd hx hy).2.le hy.1 h⟩

theorem merge (hm : 1 ≤ m) (hu : m ≤ u) (hv : 2*v ≤ 3*m) (ho : u<v)
    (hx : Left m p x) (hy : Left m p y) :
    p*v ≤ x*u ∧ (8*m+1)*(p*u) ≤ 4*m*(y*v) := by
  constructor
  · nlinarith only [Nat.mul_le_mul_left p (show 2*v ≤ 3*u by omega),
      Nat.mul_le_mul_right u (left_bound hm hx)]
  have hh : (8*m+1)*u+2*v ≤ 8*m*v := by
    nlinarith only [Nat.mul_le_mul_left (8*m) (show u+1 ≤ v by omega),hv,
      (show u ≤ v by omega),hm]
  nlinarith only [Nat.mul_le_mul_left p hh,Nat.mul_le_mul_right v hy.1]

theorem fixed (hm : 1 ≤ m) (B C : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q d : ℕ, 0 < q → 0 < d →
      a (2*(p*q*d))*a d ≤ C*(a (p*d)*a (q*d)) →
      ∀ u v : ℕ, m ≤ u → u < v → 2*v ≤ 3*m → BaseDecrease m p q d B u ∨ BaseDecrease m p q d B v := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (above_two ((B*C*B)^2)
    (8*m+1) (4*m) (by omega) (by omega))
  filter_upwards [eventually_gt_atTop T] with p hp q d hq hd h u v hu ho hv
  by_contra! he
  obtain ⟨x,hx,ha⟩ := fixed_price hm (by omega) hq hd h he.1
  obtain ⟨y,hy,hb⟩ := fixed_price hm (by omega) hq hd h he.2
  obtain ⟨hc,hh⟩ := merge hm hu hv ho hx hy
  have ht : T ≤ p*u*d := hp.le.trans
    ((Nat.le_mul_of_pos_right _ (hm.trans hu)).trans (Nat.le_mul_of_pos_right _ hd))
  have hk := hT _ ht (y*v*d)
    (by rw [←mul_assoc (8*m+1),←mul_assoc (4*m)];exact Nat.mul_le_mul_right _ hh)
  rw [sq,mul_assoc (B*C*B)] at hk
  exact hk.not_ge (hb.trans (Nat.mul_le_mul_left _
    ((increasing.monotone (Nat.mul_le_mul_right d hc)).trans ha)))

end SuperGrowth.Triple.Dual
#print axioms SuperGrowth.Triple.Dual.fixed
