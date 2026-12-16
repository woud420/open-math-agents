import A211384SuperTriplePlateauSpread

/-!
# Interior tests of a recovered row

Sample the variable prime above 17p/10, and the second prime just
above x/D with x=n/p. Each pair tests all d in [D, 21D/20]. For
large p and x/D all upper indices stay strictly between n and 2n.
-/
namespace SuperGrowth.Triple.Plateau
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


variable {s K b B D v T : ℕ}
open PairWindow

def RowGrid (n p K B D : ℕ) : Prop :=
  ∃ f g : Fin K ↪ ℕ, ∀ i j, (f i).Prime ∧ (g j).Prime ∧
    17*p < 10*f i ∧ 5*f i ≤ 9*p ∧
    ∀ d : ℕ, D ≤ d → 20*d ≤ 21*D →
      17*n < 10*(f i*g j*d) ∧ 100*(f i*g j*d) < 191*n ∧
      Q (f i) (g j*d) ≤ 4*row n p ∧ Loss (f i) (g j) B d

theorem row_values (hn : 3 ≤ n) (hp : p.Prime) (hd : p ∣ n)
    (hv : Q 2 n = 2) (hw : 2 < Q 2 (n-1))
    (hx : n/p ≤ q*d) (hl : s*q*d ≤ 2*n) :
    Q s (q*d) ≤ 4*row n p := by
  have hx₀ := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  have hu := two_m hn hv hw
  rw [←(PairWindow.split hn hp hd).1,←mul_assoc] at hu
  apply Nat.le_of_mul_le_mul_right _ (apos (hx₀.trans_le hx))
  rw [mul_Q,←mul_assoc s]
  exact (increasing.monotone hl).trans (hu.trans
    (Nat.mul_le_mul_left _ (increasing.monotone hx)))

theorem grid_bounds (hp : 0 < p) (hd : 0 < D) (hb : 0 < b)
    (hl : b*D ≤ x) (hu : x < (b+1)*D)
    (hs₀ : 17*p < 10*s) (hs₁ : 5*s ≤ 9*p)
    (hq₀ : b < q) (hq₁ : 100*q ≤ 101*b)
    (hd₀ : D ≤ d) (hd₁ : 20*d ≤ 21*D) :
    x < q*d ∧ 17*(p*x) < 10*(s*q*d) ∧ 100*(s*q*d) < 191*(p*x) := by
  have hx := hu.trans_le (Nat.mul_le_mul hq₀ hd₀)
  have hx₀ : 0 < x := (Nat.mul_pos hb hd).trans_le hl
  have hb₀ := Nat.mul_pos (Nat.mul_pos hp hb) hd
  have ht := Nat.mul_le_mul (Nat.mul_le_mul hs₁ hq₁) hd₁
  refine ⟨hx,?_,?_⟩
  · nlinarith only [Nat.mul_lt_mul_of_pos_right hs₀ hx₀,Nat.mul_le_mul_left s hx.le]
  nlinarith only [ht,hb₀,Nat.mul_le_mul_left p hl]

theorem grid_cut (hK : 0 < K) :
    ∃ R : ℕ, 0 < R ∧ ∀ᶠ p : ℕ in atTop, ∀ n : ℕ, p.Prime → p ∣ n → 3 ≤ n →
      Q 2 n = 2 → 2 < Q 2 (n-1) →
      ∀ D B v T : ℕ, 0 < D → R*D ≤ n/p → 21*D ≤ 20*v → 10*T ≤ 17*p*D →
      4*B*row n p*a v ≤ a T → RowGrid n p K B D := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (short_primes hK)
  refine ⟨M+1,by omega,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop 0] with p hm hp₀
  intro n hp hd hn hv hw D B v T hD hx h₁ h₂ hh
  have hb := (Nat.le_div_iff_mul_le hD).mpr hx
  obtain ⟨f,hf⟩ := hM (17*p/10) (by omega)
  obtain ⟨g,hg⟩ := hM (n/p/D) (by omega)
  refine ⟨f,g,?_⟩
  intro i j
  obtain ⟨hs,hs₀,hs₁⟩ := hf i
  obtain ⟨hq,hq₀,hq₁⟩ := hg j
  refine ⟨hs,hq,by omega,by omega,?_⟩
  intro d hd₀ hd₁
  obtain ⟨h₃,h₄,h₅⟩ := grid_bounds hp₀ hD (by omega : 0<n/p/D)
    (Nat.div_mul_le_self (n/p) D) (by rw [mul_comm];exact Nat.lt_mul_div_succ _ hD)
    (by omega : 17*p < 10*f i) (by omega) hq₀ hq₁ hd₀ hd₁
  rw [Nat.mul_div_cancel' hd] at h₄ h₅
  have hu := row_values hn hp hd hv hw h₃.le (by omega : f i*g j*d ≤ 2*n)
  refine ⟨h₄,h₅,hu,?_⟩
  have ht : T < f i*d := by
    have h₀ := Nat.mul_lt_mul_of_pos_right (by omega : 17*p < 10*f i) hD
    nlinarith only [h₂,h₀,Nat.mul_le_mul_left (f i) hd₀]
  unfold Loss
  apply Nat.lt_of_mul_lt_mul_right (a := a d)
  rw [mul_Q]
  calc
    _ ≤ B*(4*row n p)*a v :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) (increasing.monotone (by omega))
    _ = 4*B*row n p*a v := by ring
    _ < _ := hh.trans_lt (increasing ht)

end SuperGrowth.Triple.Plateau
#print axioms SuperGrowth.Triple.Plateau.grid_cut
