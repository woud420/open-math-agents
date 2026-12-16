import A211384SuperTriplePlateauMoreHarmonic

/-!
# A shifted prime with a divisor of polynomial size
-/
namespace SuperGrowth.Triple.Plateau.Shift
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open Finset PrimeSieve A211384Strong
open scoped Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


theorem force (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ F G : ℕ → Prop, ∀ [DecidablePred F] [DecidablePred G], Cross false F G →
      ∀ N : ℕ, (#(PrimeSieve.E G N):ℝ) * Real.exp (PrimeSieve.harmonic (PrimeSieve.E F N))
        ≤ B * #(Pr N))
    (hl : x ≤ y) (hg : 16*#(Pr x) ≤ 15*#(Pr y)) (hp : 0 < #(Pr y))
    (hm : m ≤ n) (hn : n ≤ y) (hu : 16*B < H n - H m) :
    ∃ p d : ℕ, p.Prime ∧ x < p ∧ p ≤ y ∧ d.Prime ∧ m < d ∧ d ≤ n ∧ d ∣ p-1 := by
  classical
  by_contra! h
  let F := fun d : ℕ => d.Prime ∧ m < d ∧ d ≤ n
  let G := fun p : ℕ => p.Prime ∧ x < p ∧ p ≤ y
  have hc : Cross false F G := by
    refine ⟨fun hd => hd.1,by simp,fun hp => hp.1,?_⟩
    intro d p hd hq he
    have hd' : p % d = 1 := he.resolve_right (by simp)
    exact h p d hq.1 hq.2.1 hq.2.2 hd.1 hd.2.1 hd.2.2
      ((Nat.modEq_iff_dvd' hq.1.one_lt.le).mp (show 1 ≡ p [MOD d] by
        change 1 % d = p % d
        rw [hd', Nat.mod_eq_of_lt hd.1.one_lt]))
  have ht := hb F G hc y
  have hf : PrimeSieve.E F y = Pr n \ Pr m := by
    ext d
    simp only [PrimeSieve.E, F, Pr, mem_filter, mem_Ioc]
    grind
  have hg' : PrimeSieve.E G y = Pr y \ Pr x := by
    ext p
    simp only [PrimeSieve.E, G, Pr, mem_filter, mem_Ioc]
    grind
  have hmn : Pr m ⊆ Pr n := filter_subset_filter _ (Ioc_subset_Ioc_right hm)
  have hxy : Pr x ⊆ Pr y := filter_subset_filter _ (Ioc_subset_Ioc_right hl)
  have hw : (#(Pr y):ℝ) ≤ 16*#(Pr y \ Pr x) := by
    have := card_sdiff_add_card_eq_card hxy
    exact_mod_cast (show #(Pr y) ≤ 16*#(Pr y \ Pr x) by omega)
  have hs : 0 < (#(Pr y \ Pr x):ℝ) := by
    have : (0:ℝ) < #(Pr y) := by exact_mod_cast hp
    linarith
  have he : 16*B < Real.exp (H n - H m) := by
    linarith [Real.add_one_le_exp (H n-H m)]
  rw [hf,hg', PrimeSieve.harmonic, sum_sdiff_eq_sub hmn] at ht
  change (#(Pr y \ Pr x):ℝ) * Real.exp (H n - H m) ≤ _ at ht
  linarith [mul_le_mul_of_nonneg_left hw hB, mul_lt_mul_of_pos_left he hs]

theorem shift_above {R : ℕ} (hR : 0 < R) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ x : ℕ in atTop, ∀ b : ℕ, x ≤ b → ∃ p d : ℕ, p.Prime ∧ b < p ∧
      5*p ≤ 6*b+5 ∧ d.Prime ∧ x ≤ d^D ∧ d^R ≤ x ∧ d ∣ p-1 := by
  obtain ⟨B,hB,hb⟩ := cross_count
  obtain ⟨j,hj⟩ := exists_nat_gt (64*(16*B))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (blocks j)
  let D : ℕ := R*2^j
  have hd : 0 < D := by unfold D; positivity
  refine ⟨2*D, by omega,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp fraction
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (2^(D*(N+1))),eventually_gt_atTop 5]
    with x hf hx hx₀
  intro b hb₀
  let y := 6*b/5+1
  obtain ⟨hg,hp,_⟩ := hM b (hf.trans hb₀) y (by unfold y; omega) (by unfold y; omega)
  let i := Nat.log 2 x / D
  have hi : N+1 ≤ i := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm]
    exact Nat.le_log_of_pow_le (by decide) hx.le)
  have h₁ : (2^(2^j*i):ℕ)^R ≤ x := by
    rw [←pow_mul,show 2^j*i*R=D*i by unfold D;ring]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have h₂ : x ≤ (2^i)^(2*D) := by
    rw [←pow_mul]
    apply le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
    have ht : Nat.log 2 x < D*(i+1) := Nat.lt_mul_div_succ _ hd
    have hh := Nat.mul_le_mul_left D (by omega : i+1 ≤ 2*i)
    apply Nat.pow_le_pow_right (by decide)
    rw [show i*(2*D)=D*(2*i) by ring]
    exact ht.trans_le hh
  have hs : 2^(2^j*i) ≤ y := (Nat.le_self_pow hR.ne' _).trans
    (h₁.trans (by unfold y; omega))
  obtain ⟨p,d,ht,hx,hy,hd,hm,hn,hu⟩ := force B hB
    (by simpa [weight] using hb false) (by unfold y; omega) hg hp
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left i (by positivity : 0 < 2^j)))
    hs (by linarith [hN i (by omega)])
  exact ⟨p,d,ht,hx,by unfold y at hy; omega,hd,
    h₂.trans (Nat.pow_le_pow_left hm.le _),(Nat.pow_le_pow_left hn _).trans h₁,hu⟩

theorem shift_scale {R : ℕ} (hR : 0 < R) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ x : ℕ in atTop, ∃ p d : ℕ, p.Prime ∧ x < p ∧
      5*p ≤ 6*x+5 ∧ d.Prime ∧ x ≤ d^D ∧ d^R ≤ x ∧ d ∣ p-1 := by
  obtain ⟨D,hD,h⟩ := shift_above hR
  refine ⟨D,hD,?_⟩
  filter_upwards [h] with x hx
  exact hx x le_rfl

theorem choose_shift :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ x : ℕ in atTop, ∃ p d : ℕ, p.Prime ∧ x < p ∧
      5*p ≤ 6*x+5 ∧ d.Prime ∧ x ≤ d^D ∧ d^4 ≤ x ∧ d ∣ p-1 :=
  shift_scale (by decide)

end SuperGrowth.Triple.Plateau.Shift
#print axioms SuperGrowth.Triple.Plateau.Shift.shift_above
#print axioms SuperGrowth.Triple.Plateau.Shift.shift_scale
#print axioms SuperGrowth.Triple.Plateau.Shift.choose_shift
