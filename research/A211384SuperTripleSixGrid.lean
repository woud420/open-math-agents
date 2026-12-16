import A211384SuperTripleGrid

/-!
# A loss from a comparison at six times the product of two nearby primes

The reduced denominator uses only terms through 3xy. The greedy
multiplier at 6xy appears as a further factor in the lower bound.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
namespace Six
variable {i K L X Y U V : ℕ}

def base (x y : ℕ) := 2*(x*y)
def level (x y : ℕ) := 3*base x y
def advance (x y : ℕ) := M (level x y)/a (base x y)
def greedy (x y : ℕ) := a (level x y)/M (level x y)
def reduced (x y : ℕ) := denom (Q 6 x*Q 6 y) (advance x y)
def common (x y : ℕ) := (Q 6 x).gcd (Q (2*y) x)
def rest (x y : ℕ) := Q 6 x / common x y
def center (x y : ℕ) := (rest x y).gcd (rest y x)

theorem advance_mul (hx : 0<x) (hy : 0<y) :
    advance x y * a (base x y) = M (level x y) := by
  apply Nat.div_mul_cancel
  apply Finset.dvd_lcm (f:=a)
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by
    unfold level base
    have := Nat.mul_pos hx hy
    omega⟩

theorem greedy_mul (x y : ℕ) :
    greedy x y * M (level x y) = a (level x y) := by
  apply Nat.div_mul_cancel
  apply Finset.lcm_dvd
  exact fun _ hd => term_dvd (Nat.mem_properDivisors.mp hd).1

theorem advance_pos (hx : 0<x) (hy : 0<y) : 0<advance x y := by
  have h := apos (show 0<level x y by unfold level base;positivity)
  rw [←greedy_mul,←advance_mul hx hy] at h
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left h)

theorem rest_mul (x y : ℕ) : common x y * rest x y = Q 6 x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)

theorem rest_pos (hx : 0<x) : 0<rest x y :=
  Nat.pos_of_mul_pos_left ((rest_mul x y).trans_gt (qpos (by decide) hx))

theorem rest_dvd (hx : 0<x) (hy : 1<y) : rest x y ∣ advance x y := by
  have hy₀ : 0<y := by omega
  have h : Q 6 x ∣ advance x y*Q (2*y) x := by
    apply Nat.dvd_of_mul_dvd_mul_right (apos hx)
    rw [mul_Q,mul_assoc,mul_Q,show 2*y*x=base x y by unfold base;ring,advance_mul hx hy₀]
    apply Finset.dvd_lcm (f:=a)
    rw [show level x y=6*x*y by unfold level base;ring]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by
      simpa using Nat.mul_lt_mul_of_pos_left hy (show 0<6*x by omega)⟩
  have hg : 0<(Q 6 x).gcd (Q (2*y) x) :=
    Nat.gcd_pos_of_pos_left _ (qpos (by decide) hx)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  exact h

theorem reduced_dvd (hx : 1<x) (hy : 1<y) :
    reduced x y ∣ common x y*common y x*center x y := by
  let J := (rest x y).lcm (rest y x)
  have hj : J ∣ advance x y := by
    apply Nat.lcm_dvd (rest_dvd (by omega) hy)
    rw [show advance x y=advance y x by unfold advance level base;rw [mul_comm x y]]
    exact rest_dvd (by omega) hx
  have h : common x y*common y x*center x y*J = Q 6 x*Q 6 y := by
    rw [mul_assoc (common x y*_),center,show J=(rest x y).lcm (rest y x) by rfl,
      Nat.gcd_mul_lcm,mul_mul_mul_comm,rest_mul,rest_mul]
  have h₀ : J ∣ Q 6 x*Q 6 y := ⟨_,by rw [←h,mul_comm J]⟩
  have hm := Nat.div_dvd_div_left (Nat.gcd_dvd_left ..) (Nat.dvd_gcd h₀ hj)
  apply hm.trans
  have hp : 0<J := Nat.lcm_pos (rest_pos (by omega)) (rest_pos (by omega))
  rw [←h,Nat.mul_div_cancel _ hp]

theorem sizes (ho : q≤r) (hx : Nearby 72 q x) (hy : Nearby 75 r y) :
    x<y ∧ q*r<base x y ∧ 3*(x*y)<2*(q*r) ∧ level x y<4*(q*r) := by
  unfold level base
  have hx' := hx.upper
  have hy' := hy.lower
  have hx₀ := hx.gt
  have hy₀ := hy.gt
  have h₁ := Nat.mul_le_mul hx.lower hy.lower
  have h₂ := Nat.mul_le_mul hx.upper hy.upper
  have hq : 0<q := by omega
  have hr : 0<r := by omega
  have h₃ := Nat.mul_pos hq hr
  exact ⟨by omega,by nlinarith only [h₁,h₃],by nlinarith only [h₂,h₃],by nlinarith only [h₂,h₃]⟩

theorem previous (ho : q≤r) (hx : Nearby 72 q x) (hy : Nearby 75 r y)
    (hd : d ∈ (level x y).properDivisors) : d<2*(q*r) := by
  obtain ⟨⟨w,hw⟩,hlt⟩ := Nat.mem_properDivisors.mp hd
  have h₂ : 2≤w := by
    by_contra! h
    interval_cases w <;> simp_all
  have hi := (sizes ho hx hy).2.2.2
  have hh := Nat.mul_le_mul_left d h₂
  omega

theorem local_growth (C : ℕ) :
    ∀ᶠ q : ℕ in atTop, ∀ i x, Nearby i q x → C*Q 2 q < Q 6 x := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (above_two C 21 10 (by decide) (by decide))
  filter_upwards [eventually_ge_atTop m] with q hq i x hx
  obtain ⟨hp,hh,hi,hl,hu⟩ := hx
  have h₁ : C*a (2*q) < a (6*x) :=
    hm _ (by omega) _ (by rcases hi with rfl|rfl <;> omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=a x)
  rw [mul_Q]
  have h₂ := increasing.monotone (show x≤q by rcases hi with rfl|rfl <;> omega)
  rw [←mul_Q 2 q,←mul_assoc] at h₁
  exact (Nat.mul_le_mul_left _ h₂).trans_lt h₁

end Six
end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.Six.reduced_dvd
#print axioms SuperGrowth.Triple.Uniform.Sampling.Six.previous
#print axioms SuperGrowth.Triple.Uniform.Sampling.Six.local_growth
