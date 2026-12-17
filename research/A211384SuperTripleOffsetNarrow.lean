import A211384SuperTripleOffsetSelect

/-!
# A shifted prime as close as desired above a variable base
-/
namespace SuperGrowth.Triple.Offset
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 4000000
variable {p q x y d m n k u v C A D t : ℕ}

open Finset PrimeSieve A211384Strong Plateau.Shift
variable {h j r z : ℕ}

theorem narrow_shift (hk : 0<k) {R : ℕ} (hR : 0<R) :
    ∃ D : ℕ, 0 < D ∧ ∀ᶠ x : ℕ in atTop, ∀ b : ℕ, x ≤ b → ∃ p d : ℕ, p.Prime ∧ b < p ∧
      k*p ≤ (k+2)*b ∧ d.Prime ∧ x ≤ d^D ∧ d^R ≤ x ∧ d ∣ p-1 := by
  obtain ⟨B,hB,hb⟩ := cross_count
  obtain ⟨j,hj⟩ := exists_nat_gt (64*((↑(2*k+2:ℕ):ℝ)*B))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (blocks j)
  let D : ℕ := R*2^j
  have hd : 0 < D := by unfold D; positivity
  refine ⟨2*D, by omega,?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (cells hk)
  filter_upwards [eventually_ge_atTop (M*k),eventually_gt_atTop (2^(D*(N+1))),
    eventually_ge_atTop (k*(k+1))] with x hf hx hx₀
  intro b hb₀
  let z := b/k+1
  have hmz : M≤z := le_trans ((Nat.le_div_iff_mul_le hk).mpr (hf.trans hb₀)) (by unfold z;omega)
  have hh := Nat.lt_mul_div_succ b hk
  have h₀ : k*z≤(k+1)*z := Nat.mul_le_mul_right _ (by omega)
  have h₁₀ : k*((k+1)*z)≤(k+2)*b := by
    rw [mul_left_comm,show k*z=k*(b/k)+k by unfold z;ring]
    nlinarith only [hx₀,hb₀,Nat.mul_le_mul_left (k+1) (Nat.mul_div_le b k)]
  obtain ⟨hg,hp⟩ := hM z hmz
  let y := (k+1)*z
  have hby : b < y := hh.trans_le h₀
  let i := Nat.log 2 x / D
  have hi : N+1 ≤ i := (Nat.le_div_iff_mul_le hd).mpr (by
    rw [mul_comm]
    exact Nat.le_log_of_pow_le (by decide) hx.le)
  have h₁ : (2^(2^j*i):ℕ)^R ≤ x := by
    rw [←pow_mul,show 2^j*i*R=D*i by unfold D;ring]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)).trans
      (Nat.pow_log_le_self 2 (Nat.zero_lt_of_lt hx).ne')
  have h₂ : x ≤ (2^i)^(2*D) := by
    rw [←pow_mul]
    apply le_trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
    have ht : Nat.log 2 x < D*(i+1) := Nat.lt_mul_div_succ _ hd
    have hh := Nat.mul_le_mul_left D (by omega : i+1 ≤ 2*i)
    apply Nat.pow_le_pow_right (by decide)
    rw [show i*(2*D)=D*(2*i) by ring]
    exact ht.trans_le hh
  have hs : 2^(2^j*i) ≤ y := (Nat.le_self_pow hR.ne' _).trans
    (h₁.trans (hb₀.trans hby.le))
  obtain ⟨p,d,ht,hx,hy,hd,hm,hn,hu⟩ := select (J:=2*k+2) (by omega) B hB
    (by simpa [weight] using hb false) h₀ (by simpa using hg) hp
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left i (by positivity : 0 < 2^j)))
    hs (by linarith [hN i (by omega)])
  exact ⟨p,d,ht,hh.trans hx, (Nat.mul_le_mul_left k hy).trans h₁₀,hd,
    h₂.trans (Nat.pow_le_pow_left hm.le _),(Nat.pow_le_pow_left hn _).trans h₁,hu⟩

end SuperGrowth.Triple.Offset
#print axioms SuperGrowth.Triple.Offset.narrow_shift
