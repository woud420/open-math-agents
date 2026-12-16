import A211384SuperTripleCells

/-!
# An entire interval of earlier quotient decreases at a fixed pair of prime scales

For every sufficiently large odd prime p and every fixed bound B,
a drop at 2pr for large prime r gives a pair of prime scales x,y
for which the decreases hold at all integers of an interval of
length at least r/100. The first scale x is 2, 3 or 5.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

def CellLoss (S : ℕ → Prop) (p r B : ℕ) : Prop :=
  ∃ x y i, x.Prime ∧ S y ∧ x≤5 ∧ 3≤y ∧ y≤3*p ∧ 67*r ≤ i ∧
    (∀ d, i ≤ 100*d → 100*d ≤ i+r →
      x*y*d<4*(p*r) ∧ B*Q x (y*d)<Q x d)

def FullInterval (p r B : ℕ) : Prop :=
  ∃ x y i, x.Prime ∧ y.Prime ∧ x≤5 ∧ 3≤y ∧ 67*r ≤ i ∧
    (∀ d, i ≤ 100*d → 100*d ≤ i+r →
      x*y*d<4*(p*r) ∧ B*Q x (y*d)<Q x d)

variable {S : ℕ → Prop}

private theorem missing_point {i : ℕ} (h : ¬CellLoss S p r B)
    (hx : x.Prime) (hy : S y) (hx' : x≤5) (hy' : 3≤y ∧ y≤3*p) (hi : 67*r ≤ i)
    (ht : ∀ d, i ≤ 100*d → 100*d ≤ i+r → x*y*d<4*(p*r)) :
    ∃ d, (i ≤ 100*d ∧ 100*d ≤ i+r) ∧ Q x d ≤ B*Q x (y*d) := by
  by_contra! hn
  exact h ⟨x,y,i,hx,hy,hx',hy'.1,hy'.2,hi,fun d hl hu => ⟨ht d hl hu,hn d ⟨hl,hu⟩⟩⟩

private theorem absent_square (hS : S 3) (hp : 10≤p) (hr : 0<r) (h : ¬CellLoss S p r B) :
    ∃ m, (34*(p*r) ≤ 100*m ∧ 100*m ≤ 35*(p*r)) ∧ Q 3 m ≤ B*Q 3 (3*m) := by
  have hpr := Nat.mul_le_mul_right r hp
  obtain ⟨m,hm,hh⟩ := missing_point (i:=34*(p*r)) h Nat.prime_three hS
    (by decide) (by omega) (by omega) (by intro d hl hu;omega)
  exact ⟨m,by omega,hh⟩

private theorem absent_low (h : ¬CellLoss S p r B)
    {i : ℕ} (hi : 67 ≤ i) (hx : x.Prime) (hy : S y) (hx' : x≤5) (hy' : 3≤y ∧ y≤3*p)
    (ht : ∀ d, i*r ≤ 100*d ∧ 100*d ≤ (i+1)*r → x*y*d<4*(p*r)) :
    ∃ d, (i*r ≤ 100*d ∧ 100*d ≤ (i+1)*r) ∧ Q x d ≤ B*Q x (y*d) := by
  rw [add_mul,one_mul] at ht ⊢
  exact missing_point h hx hy hx' hy' (Nat.mul_le_mul_right r hi) fun d hl hu => ht d ⟨hl,hu⟩

theorem cell_forces (hS : S 3) {u v j k l : ℕ} (hp : 10≤p) (hr : 0<r)
    (hc : a (4*(p*r))*a r ≤ C*(a (2*r)*a (p*r)))
    (hg : ∀ s, 9*(2*r) ≤ 4*s → B^3*(B^3*C^2)^3*a (2*r)<a s)
    (hu : S u ∧ 39*p ≤ 100*u ∧ 100*u ≤ 40*p)
    (hv : S v ∧ 27*p ≤ 100*v ∧ 100*v ≤ 28*p)
    (hj : S j ∧ 210*p ≤ 100*j ∧ 100*j ≤ 211*p)
    (hk : S k ∧ 111*p ≤ 100*k ∧ 100*k ≤ 112*p)
    (hl : S l ∧ 60*p ≤ 100*l ∧ 100*l ≤ 61*p) :
    CellLoss S p r B := by
  have hpr := Nat.mul_le_mul_right r hp
  have h₀ := Nat.mul_pos (by omega : 0<p) hr
  by_contra h
  obtain ⟨m,hm,hm'⟩ := absent_square hS hp hr h
  obtain ⟨a₀,ha₀,ha₀'⟩ := absent_low h (i:=67) (by decide) Nat.prime_three
    hS (by decide) (by omega) (by intro d hd;omega)
  obtain ⟨b₀,hb₀,hb₀'⟩ := absent_low h (i:=67) (by decide) Nat.prime_two
    hS (by decide) (by omega) (by intro d hd;omega)
  obtain ⟨s,hs,hs'⟩ := absent_low h (i:=90) (by decide) (by decide : Nat.Prime 5)
    hu.1 (by decide) (by omega) (by
      intro d hd
      have h₁ := fifth_cell (s:=d) (u:=u) (.inl ⟨hd.1,hd.2,hu.2⟩)
      rw [mul_assoc]
      omega)
  obtain ⟨w,hw,hw'⟩ := absent_low h (i:=130) (by decide) (by decide : Nat.Prime 5)
    hv.1 (by decide) (by omega) (by
      intro d hd
      have h₁ := fifth_cell (s:=d) (u:=v) (.inr ⟨hd.1,hd.2,hv.2⟩)
      rw [mul_assoc]
      omega)
  obtain ⟨e,he,he'⟩ := absent_low h (i:=90) (by decide) Nat.prime_two hj.1
    (by decide) (by omega) (by
      intro d hd
      have h₁ := double_cell (t:=d) (v:=j) (.inl ⟨hd.1,hd.2,hj.2⟩)
      rw [mul_assoc]
      omega)
  obtain ⟨f,hf,hf'⟩ := absent_low h (i:=170) (by decide) Nat.prime_two hk.1
    (by decide) (by omega) (by
      intro d hd
      have h₁ := double_cell (t:=d) (v:=k) (.inr (.inl ⟨hd.1,hd.2,hk.2⟩))
      rw [mul_assoc]
      omega)
  obtain ⟨g,hg₀,hg₀'⟩ := absent_low h (i:=320) (by decide) Nat.prime_two hl.1
    (by decide) (by omega) (by
      intro d hd
      have h₁ := double_cell (t:=d) (v:=l) (.inr (.inr ⟨hd.1,hd.2,hl.2⟩))
      rw [mul_assoc]
      omega)
  have hs₁ := fifth_cell (s:=s) (u:=u) (.inl ⟨hs.1,hs.2,hu.2⟩)
  have hw₁ := fifth_cell (s:=w) (u:=v) (.inr ⟨hw.1,hw.2,hv.2⟩)
  have he₁ := double_cell (t:=e) (v:=j) (.inl ⟨he.1,he.2,hj.2⟩)
  have hf₁ := double_cell (t:=f) (v:=k) (.inr (.inl ⟨hf.1,hf.2,hk.2⟩))
  have hg₁ := double_cell (t:=g) (v:=l) (.inr (.inr ⟨hg₀.1,hg₀.2,hl.2⟩))
  apply (hg (5*s) (by omega)).not_ge
  exact pair_gap hr hs he hf hw hg₀ ha₀ hb₀
    (link_cells (by omega) hr hc hm hs₁ he₁ hm' hs' he')
    (link_cells (by omega) hr hc hm hs₁ hf₁ hm' hs' hf')
    (link_cells (by omega) hr hc hm hw₁ hg₁ hm' hw' hg₀') ha₀' hb₀'

theorem interval_forces {u v j k l : ℕ} (hp : 10≤p) (hr : 0<r)
    (hc : a (4*(p*r))*a r ≤ C*(a (2*r)*a (p*r)))
    (hg : ∀ s, 9*(2*r) ≤ 4*s → B^3*(B^3*C^2)^3*a (2*r)<a s)
    (hu : u.Prime ∧ 39*p ≤ 100*u ∧ 100*u ≤ 40*p)
    (hv : v.Prime ∧ 27*p ≤ 100*v ∧ 100*v ≤ 28*p)
    (hj : j.Prime ∧ 210*p ≤ 100*j ∧ 100*j ≤ 211*p)
    (hk : k.Prime ∧ 111*p ≤ 100*k ∧ 100*k ≤ 112*p)
    (hl : l.Prime ∧ 60*p ≤ 100*l ∧ 100*l ≤ 61*p) :
    FullInterval p r B := by
  obtain ⟨x,y,i,hx,hy,hx',hy',_,hi,h⟩ :=
    cell_forces Nat.prime_three hp hr hc hg hu hv hj hk hl
  exact ⟨x,y,i,hx,hy,hx',hy',hi,h⟩

theorem even_continuous :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ B G : ℕ, ∀ᶠ r : ℕ in atTop, r.Prime →
      a (2*(2*p*r)) ≤ G*M (2*p*r) → FullInterval p r B := by
  filter_upwards [eventually_ge_atTop 10,hundredth_prime (by decide : 0<39),
    hundredth_prime (by decide : 0<27),hundredth_prime (by decide : 0<210),
    hundredth_prime (by decide : 0<111),hundredth_prime (by decide : 0<60)] with
      p hp hu hv hj hk hl hq B G
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  obtain ⟨j,hj⟩ := hj
  obtain ⟨k,hk⟩ := hk
  obtain ⟨l,hl⟩ := hl
  let C := G*a (2*p)
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (above_two (B^3*(B^3*C^2)^3) 9 4 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop m] with r h hr ha
  have hc := cost Nat.prime_two hq hr ha
  rw [show 2*(2*p*r)=4*(p*r) by ring] at hc
  exact interval_forces hp hr.pos hc (hm (2*r) (by omega)) hu hv hj hk hl

theorem even_continuous_drop :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ B : ℕ, ∀ᶠ r : ℕ in atTop, r.Prime →
      Q 2 (2*p*r)=2 → 2 < Q 2 (2*p*r-1) → FullInterval p r B := by
  filter_upwards [even_continuous] with p h hp B
  filter_upwards [h hp B 4] with r h' hr hv hw
  have hn := Nat.mul_le_mul (Nat.mul_le_mul Nat.prime_two.two_le hp.two_le) hr.two_le
  exact h' hr (two_m (by omega) hv hw)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.even_continuous
#print axioms SuperGrowth.Triple.even_continuous_drop
#print axioms SuperGrowth.Triple.interval_forces
