import A211384SuperTriplePlateauExponent

/-!
# A single prime array with power-sized decreases on a whole interval
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


variable {N K b D : ℕ}
open PairWindow

def PowerLoss (x y p q d k : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ y < p ∧ x < q*d ∧ x*y < p*q*d ∧ 20*(p*q*d) < 21*(x*y) ∧
  a y * top p q d ^ (2*k) < common p q d ^ (2*k) ∧
  a y * Q p (q*d) ^ (2*k) < Q p d ^ (2*k)

theorem at_base
    (hy : 0 < y) (hd : 0 < D) (hb : 100 ≤ b)
    (hl : b*D ≤ x) (hu : x < (b+1)*D)
    (hp : p.Prime) (hp₀ : y < p) (hp₁ : 100*p ≤ 101*y)
    (hq : q.Prime) (hq₀ : b < q) (hq₁ : 100*q ≤ 101*b)
    (hN : 21*(x*y) ≤ 20*N) (hh : a N^k*a y ≤ (a x * a y)^k)
    (hd₀ : D ≤ d) (hd₁ : 100*d ≤ 101*D) (ht : a d^(2*k) < a y) :
    PowerLoss x y p q d k := by
  have hx : x < q*d := hu.trans_le (Nat.mul_le_mul hq₀ hd₀)
  have h₀ : x*y < p*q*d := by
    rw [show p*q*d=q*d*p by ring]
    exact (Nat.mul_lt_mul_of_pos_right hx hy).trans_le (Nat.mul_le_mul_left _ hp₀.le)
  have h₁ : 20*(p*q*d) < 21*(x*y) := by
    have ht' := Nat.mul_le_mul (Nat.mul_le_mul hp₁ hq₁) hd₁
    have hb₀ : 0 < b*D*y := Nat.mul_pos (Nat.mul_pos (by omega) hd) hy
    nlinarith only [ht',hb₀,Nat.mul_le_mul_right y hl]
  have hd' := hd.trans_le hd₀
  exact ⟨hp,hq,hp₀,hx,h₀,h₁,deficient hp.pos hq.pos hd'
    (hp₀.le.trans (Nat.le_mul_of_pos_right _ hd')) hx.le (by omega) ht hh⟩

theorem power_block (hK : 0 < K) :
    ∀ᶠ D : ℕ in atTop, ∀ k : ℕ, 0 < k →
      ∀ y : ℕ, (3*D)^(4*k) ≤ y → ∀ x : ℕ, y ≤ x →
      ∀ N : ℕ, 21*(x*y) ≤ 20*N → a N^k*a y ≤ (a x * a y)^k →
      ∃ f g : Fin K ↪ ℕ, ∀ i j, ∀ d : ℕ, D ≤ d → 100*d ≤ 101*D →
        PowerLoss x y (f i) (g j) d k := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (short_primes hK)
  obtain ⟨L,hL⟩ := eventually_atTop.mp all_small
  filter_upwards [eventually_ge_atTop (M+100),eventually_ge_atTop L] with D hD hD'
  intro k hk y hy x hx N hN hh
  have hd : 0 < D := by omega
  have h₀ : D*D ≤ y := by
    rw [←sq]
    exact ((Nat.pow_le_pow_left (by omega : D ≤ 3*D) 2).trans
      (Nat.pow_le_pow_right (by omega) (by omega))).trans hy
  have h₁ : D ≤ y := (Nat.le_mul_of_pos_right _ hd).trans h₀
  have hb := (Nat.le_div_iff_mul_le hd).mpr (h₀.trans hx)
  obtain ⟨f,hf⟩ := hM y (by omega)
  obtain ⟨g,hg⟩ := hM (x/D) (by omega)
  refine ⟨f,g,?_⟩
  intro i j d hd₀ hd₁
  obtain ⟨hp,hp₀,hp₁⟩ := hf i
  obtain ⟨hq,hq₀,hq₁⟩ := hg j
  have ht := hL d (hD'.trans hd₀) (2*k) (by omega) y (by
    rw [show 2*(2*k) = 4*k by ring]
    exact (Nat.pow_le_pow_left (by omega) _).trans hy)
  exact at_base (hd.trans_le h₁) hd (by omega : 100 ≤ x/D) (Nat.div_mul_le_self ..)
    (by rw [mul_comm];exact Nat.lt_mul_div_succ x hd) hp hp₀ hp₁ hq hq₀ hq₁ hN hh hd₀ hd₁ ht

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.power_block
