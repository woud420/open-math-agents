import A211384SuperTripleGrid

/-!
# Reduced overlaps without the compulsory doubling quotients

The auxiliary base is either xy or 2xy and the scale is always three.
The numerator terms use only Q₃ at odd primes.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Uniform
namespace Sampling
namespace Third
variable {i K L k X Y U V : ℕ}

def base (k x y : ℕ) := k*(x*y)
def level (k x y : ℕ) := 3*base k x y
def advance (k x y : ℕ) := M (level k x y)/a (base k x y)
def greedy (k x y : ℕ) := a (level k x y)/M (level k x y)
def reduced (k x y : ℕ) := denom (Q 3 x*Q 3 y) (advance k x y)
def common (k x y : ℕ) := (Q 3 x).gcd (Q (k*y) x)
def rest (k x y : ℕ) := Q 3 x / common k x y
def center (k x y : ℕ) := (rest k x y).gcd (rest k y x)

theorem advance_mul (hk : 0<k) (hx : 0<x) (hy : 0<y) :
    advance k x y * a (base k x y) = M (level k x y) := by
  apply Nat.div_mul_cancel
  apply Finset.dvd_lcm (f:=a)
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left ..,by
    unfold level base
    have := Nat.mul_pos hk (Nat.mul_pos hx hy)
    omega⟩

theorem greedy_mul (k x y : ℕ) :
    greedy k x y * M (level k x y) = a (level k x y) := by
  apply Nat.div_mul_cancel
  apply Finset.lcm_dvd
  exact fun _ hd => term_dvd (Nat.mem_properDivisors.mp hd).1

theorem advance_pos (hk : 0<k) (hx : 0<x) (hy : 0<y) : 0<advance k x y := by
  have h := apos (show 0<level k x y by unfold level base;positivity)
  rw [←greedy_mul,←advance_mul hk hx hy] at h
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left h)

theorem rest_mul (k x y : ℕ) : common k x y * rest k x y = Q 3 x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)

theorem rest_pos (hx : 0<x) : 0<rest k x y :=
  Nat.pos_of_mul_pos_left ((rest_mul k x y).trans_gt (qpos (by decide) hx))

theorem rest_dvd (hk : 0<k) (hx : 0<x) (hy : 1<y) : rest k x y ∣ advance k x y := by
  have hy₀ : 0<y := by omega
  have h : Q 3 x ∣ advance k x y*Q (k*y) x := by
    apply Nat.dvd_of_mul_dvd_mul_right (apos hx)
    rw [mul_Q,mul_assoc,mul_Q,show k*y*x=base k x y by unfold base;ring,advance_mul hk hx hy₀]
    apply Finset.dvd_lcm (f:=a)
    rw [show level k x y=3*x*(k*y) by unfold level base;ring]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right ..,by
      simpa using Nat.mul_lt_mul_of_pos_left (hy.trans_le (Nat.le_mul_of_pos_left y hk))
        (show 0<3*x by omega)⟩
  have hg : 0<(Q 3 x).gcd (Q (k*y) x) :=
    Nat.gcd_pos_of_pos_left _ (qpos (by decide) hx)
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..),mul_assoc,
    Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]
  exact h

theorem reduced_dvd (hk : 0<k) (hx : 1<x) (hy : 1<y) :
    reduced k x y ∣ common k x y*common k y x*center k x y := by
  let J := (rest k x y).lcm (rest k y x)
  have hj : J ∣ advance k x y := by
    apply Nat.lcm_dvd (rest_dvd hk (by omega) hy)
    rw [show advance k x y=advance k y x by unfold advance level base;rw [mul_comm x y]]
    exact rest_dvd hk (by omega) hx
  have h : common k x y*common k y x*center k x y*J = Q 3 x*Q 3 y := by
    rw [mul_assoc (common k x y*_),center,show J=(rest k x y).lcm (rest k y x) by rfl,
      Nat.gcd_mul_lcm,mul_mul_mul_comm,rest_mul,rest_mul]
  have h₀ : J ∣ Q 3 x*Q 3 y := ⟨_,by rw [←h,mul_comm J]⟩
  have hm := Nat.div_dvd_div_left (Nat.gcd_dvd_left ..) (Nat.dvd_gcd h₀ hj)
  apply hm.trans
  have hp : 0<J := Nat.lcm_pos (rest_pos (by omega)) (rest_pos (by omega))
  rw [←h,Nat.mul_div_cancel _ hp]

theorem greedy_pos (hk : 0<k) (hx : 0<x) (hy : 0<y) : 0<greedy k x y := by
  have h := apos (show 0<level k x y by unfold level base;positivity)
  rw [←greedy_mul] at h
  exact Nat.pos_of_mul_pos_right h

def side (c : Fin 4) (k x y : ℕ) :=
  if c=0 then common k x y else if c=1 then common k y x else center k x y

def kept (c : Fin 4) (k x y : ℕ) := (reduced k x y).gcd (side c k x y)

theorem some_side (hk : 0<k) (hx : 1<x) (hy : 1<y) (h : 0<reduced k x y) :
    ∃ c, reduced k x y ≤ kept c k x y ^ 3 := by
  let X := kept 0 k x y
  let Y := kept 1 k x y
  let Z := kept 2 k x y
  have hm : reduced k x y ∣ X*Y*Z := by
    simpa [X,Y,Z,kept,side] using distribute_three (reduced_dvd hk hx hy)
  have hp : reduced k x y ≤ X*Y*Z := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ h)
      (Nat.gcd_pos_of_pos_left _ h)) (Nat.gcd_pos_of_pos_left _ h)) hm
  let A := max (max X Y) Z
  have hx' : X ≤ A := (le_max_left ..).trans (le_max_left ..)
  have hy' : Y ≤ A := (le_max_right ..).trans (le_max_left ..)
  have hz' : Z ≤ A := le_max_right ..
  have ht : reduced k x y ≤ A^3 := hp.trans
    ((Nat.mul_le_mul (Nat.mul_le_mul hx' hy') hz').trans_eq (by ring))
  unfold A at ht
  rcases max_choice (max X Y) Z with h₁|h₁
  · rw [h₁] at ht
    rcases max_choice X Y with h₂|h₂
    · rw [h₂] at ht
      exact ⟨0,ht⟩
    rw [h₂] at ht
    exact ⟨1,ht⟩
  rw [h₁] at ht
  exact ⟨2,ht⟩

theorem product_bound (hk : 0<k) (hx : 0<x) (hy : 0<y)
    (h₁ : q*r≤base k x y) (h₂ : level k x y<4*(q*r))
    (h : reduced k x y ≤ B*greedy k x y) :
    Q 3 x*Q 3 y*a (q*r) < B*a (4*(q*r)) := by
  have hg := advance_pos hk hx hy
  have hf : Q 3 x*Q 3 y ≤ reduced k x y * advance k x y := by
    have h₀ : Q 3 x*Q 3 y =
        reduced k x y * (Q 3 x*Q 3 y).gcd (advance k x y) :=
      (Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm
    exact h₀.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd hg (Nat.gcd_dvd_right ..)))
  have hu := (Nat.mul_le_mul (hf.trans (Nat.mul_le_mul_right _ h)) (increasing.monotone h₁))
  rw [mul_assoc (B*_),advance_mul hk hx hy,mul_assoc B,greedy_mul] at hu
  have hb : 0<B := by
    have hv := Nat.mul_pos (qpos (by decide : 0<3) hx) (qpos (by decide : 0<3) hy)
    exact Nat.pos_of_mul_pos_right ((Nat.pos_of_mul_pos_right (hv.trans_le hf)).trans_le h)
  exact hu.trans_lt (Nat.mul_lt_mul_of_pos_left (increasing h₂) hb)

end Third
end Sampling
end Uniform
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.reduced_dvd
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.product_bound
#print axioms SuperGrowth.Triple.Uniform.Sampling.Third.some_side
