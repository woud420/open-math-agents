import A211384SuperTriplePlateauMoreShift

/-!
# Uniform prime count estimates on proportional intervals
-/
namespace SuperGrowth.Triple.Plateau.Shift.Close
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
open Finset PrimeSieve A211384Strong
open scoped Topology
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r m n d x y h j t E G C i k : ℕ}


theorem narrow :
    ∀ᶠ x : ℕ in atTop,
      (997:ℝ)*x ≤ 1000*#(Pr x)*Real.log x ∧
      1000*(#(Pr x):ℝ)*Real.log x ≤ 1003*x ∧
      1000*Real.log 2 ≤ 3*Real.log x := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [A211384Strong.pnt.eventually
      (lt_mem_nhds (by norm_num : (997:ℝ)/1000 < 1)),
    A211384Strong.pnt.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 1003/1000)),
    hl.eventually (eventually_ge_atTop (1000*Real.log 2)),eventually_gt_atTop 1]
    with x hx hy hh hx₀
  have ht : (0:ℝ) < x := by positivity
  have hg := Real.log_pos (by exact_mod_cast hx₀ : (1:ℝ) < x)
  unfold scale at hx hy
  have h₁ := (lt_div_iff₀ ht).mp hx
  have h₂ := (div_lt_iff₀ ht).mp hy
  exact ⟨by linarith,by linarith,by linarith⟩

theorem fraction :
    ∀ᶠ x : ℕ in atTop, ∀ y : ℕ, 51*x ≤ 50*y → y ≤ 2*x →
      128*#(Pr x) ≤ 127*#(Pr y) ∧ 0 < #(Pr y) ∧
      (y:ℝ) ≤ 2*#(Pr y)*Real.log y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp narrow
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1] with x hx ht
  intro y h₁ h₂
  obtain ⟨_,hh,hl⟩ := hN x hx
  obtain ⟨hg,_,_⟩ := hN y (by omega)
  have hy₀ : 0 < y := by omega
  have hy := Real.log_pos (by exact_mod_cast (show 1 < y by omega) : (1:ℝ) < y)
  have hc : Real.log (y:ℝ) ≤ Real.log 2 + Real.log x := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h₂)
  have hv : 1000*Real.log (y:ℝ) ≤ 1003*Real.log x := by linarith
  have hu := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) #(Pr x))
  have hw : (0:ℝ) < y := by positivity
  have h₃ : 51*(x:ℝ) ≤ 50*y := by exact_mod_cast h₁
  refine ⟨?_,?_,by linarith⟩
  · have : (128:ℝ)*#(Pr x) ≤ 127*#(Pr y) := by
      apply le_of_mul_le_mul_right _ hy
      linarith
    exact_mod_cast this
  by_contra! h
  rw [show #(Pr y) = 0 by omega] at hg
  norm_num at hg
  linarith

theorem force (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ F G : ℕ → Prop, ∀ [DecidablePred F] [DecidablePred G], Cross false F G →
      ∀ N : ℕ, (#(PrimeSieve.E G N):ℝ) * Real.exp (PrimeSieve.harmonic (PrimeSieve.E F N))
        ≤ B * #(Pr N))
    (hl : x ≤ y) (hg : 128*#(Pr x) ≤ 127*#(Pr y)) (hp : 0 < #(Pr y))
    (hm : m ≤ n) (hn : n ≤ y) (hu : 128*B < H n - H m) :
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
  have hw : (#(Pr y):ℝ) ≤ 128*#(Pr y \ Pr x) := by
    have := card_sdiff_add_card_eq_card hxy
    exact_mod_cast (show #(Pr y) ≤ 128*#(Pr y \ Pr x) by omega)
  have hs : 0 < (#(Pr y \ Pr x):ℝ) := by
    have : (0:ℝ) < #(Pr y) := by exact_mod_cast hp
    linarith
  have he : 128*B < Real.exp (H n - H m) := by
    linarith [Real.add_one_le_exp (H n-H m)]
  rw [hf,hg', PrimeSieve.harmonic, sum_sdiff_eq_sub hmn] at ht
  change (#(Pr y \ Pr x):ℝ) * Real.exp (H n - H m) ≤ _ at ht
  linarith [mul_le_mul_of_nonneg_left hw hB, mul_lt_mul_of_pos_left he hs]

theorem shift_above {R : ℕ} (hR : 0 < R) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ x : ℕ in atTop, ∀ b : ℕ, x ≤ b → ∃ p d : ℕ, p.Prime ∧ b < p ∧
      50*p ≤ 51*b+50 ∧ d.Prime ∧ x ≤ d^D ∧ d^R ≤ x ∧ d ∣ p-1 := by
  obtain ⟨B,hB,hb⟩ := cross_count
  obtain ⟨j,hj⟩ := exists_nat_gt (64*(128*B))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (blocks j)
  let D : ℕ := R*2^j
  have hd : 0 < D := by unfold D; positivity
  refine ⟨2*D, by omega,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp fraction
  filter_upwards [eventually_ge_atTop M,eventually_gt_atTop (2^(D*(N+1))),eventually_gt_atTop 5]
    with x hf hx hx₀
  intro b hb₀
  let y := 51*b/50+1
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


end SuperGrowth.Triple.Plateau.Shift.Close
#print axioms SuperGrowth.Triple.Plateau.Shift.Close.shift_above
