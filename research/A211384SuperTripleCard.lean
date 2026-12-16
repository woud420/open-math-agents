import A211384SuperTripleScale

/-!
# Checking and applying finite certificates of overlapping intervals
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

structure Card where
  lo : ℕ
  hi : ℕ
  A : ℕ
  i : ℕ
  j : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ

abbrev Good (b e : ℕ) (c : Card) :=
  supported c.A ∧ supported c.i ∧ supported c.j ∧ supported c.x ∧
  supported c.y ∧ supported c.u ∧ supported c.v ∧
  (¬2∣c.A ∨ ¬2∣c.i) ∧ (¬2∣c.A ∨ ¬2∣c.j) ∧
  (¬2∣c.x ∨ ¬2∣c.y) ∧ (¬2∣c.u ∨ ¬2∣c.v) ∧
  e≤c.A ∧ c.hi≤c.y*c.i ∧ c.hi≤c.v*c.j ∧
  c.A*c.i<2*b*c.lo ∧ c.A*c.j<2*b*c.lo ∧
  c.x*c.y*c.i<2*b*c.lo ∧ c.u*c.v*c.j<2*b*c.lo ∧
  c.A*c.j≤c.x*c.i ∧ 2*(c.A*c.i)<c.u*c.j

variable {b e : ℕ} {c : Card} {cs : List Card}

theorem Good.fit (h : Good b e c) (hl : b≤p) (hr : p≤e) (hq : c.lo≤q) (hu : q≤c.hi) :
    Fit p q c.A c.i c.j c.x c.y c.u c.v := by
  obtain ⟨ha,hi,hj,hx,hy,hv,hw,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩ := h
  have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hl) hq
  exact ⟨smooth ha,smooth hi,smooth hj,smooth hx,smooth hy,smooth hv,smooth hw,
    h₁,h₂,h₃,h₄,hr.trans h₅,hu.trans h₆,hu.trans h₇,h₈.trans_le hm,h₉.trans_le hm,
    h₁₀.trans_le hm,h₁₁.trans_le hm,h₁₂,h₁₃⟩

def Cover (b e : ℕ) : ℕ → ℕ → List Card → Bool
  | z, w, [] => decide (w≤z)
  | z, w, c::cs => decide (Good b e c ∧ c.lo≤z) && Cover b e c.hi w cs

theorem covered {k m : ℕ} (h : Cover b e k m cs) (hl : b≤p) (hr : p≤e)
    (hq : k≤q) (hu : q<m) : Strict p q := by
  induction cs generalizing k with
  | nil => simp [Cover] at h;omega
  | cons c cs ih =>
    simp only [Cover,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hc,h₀⟩,h₁⟩ := h
    by_cases hh : q<c.hi
    · exact ⟨_,_,_,_,_,_,_,hc.fit hl hr (h₀.trans hq) hh.le,
        hh.trans_le hc.2.2.2.2.2.2.2.2.2.2.2.2.1,hh.trans_le hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    exact ih h₁ (not_lt.mp hh)

abbrev Special (p q : ℕ) := Listed p q ∨ (p=2 ∧ (q=5 ∨ q=7))

def hits (b e q : ℕ) (cs : List Card) :=
  cs.any fun c => decide (c.lo≤q ∧ q≤c.hi ∧ Good b e c)

def tested (b e k : ℕ) (cs : List Card) :=
  (List.range k).all fun q =>
    decide (q≤b) || !(decide q.Prime) || (decide (b=e ∧ Special b q)) || hits b e q cs

def valid (b e k : ℕ) (lower upper : List Card) : Bool :=
  decide (0<k) && tested b e k lower && Cover b e k (3*k) upper

theorem use_cards {k : ℕ} {upper : List Card}
    (hv : valid b e k cs upper) (hl : b≤p) (hr : p≤e) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hk,h₀⟩,h₁⟩ := hv
  by_cases he : k≤q
  · exact Or.inl (scale hk he (fun _ => covered h₁ hl hr))
  have hh := List.all_eq_true.mp h₀ q (List.mem_range.mpr (by omega))
  have hh' := hl.trans_lt ho
  simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    hits,List.any_eq_true] at hh
  rcases hh with ((h|h)|⟨h,h'⟩)|⟨c,_,hm,hn,hg⟩
  · omega
  · exact False.elim (h hq)
  · exact Or.inr ((show b=p by omega) ▸ h')
  exact Or.inl ⟨_,_,_,_,_,_,_,hg.fit hl hr hm hn⟩

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.covered
#print axioms SuperGrowth.Triple.Seven.use_cards
