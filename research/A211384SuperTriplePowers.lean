import A211384SuperTripleContinuous

/-!
# An odd smooth multiple in each of the five cells

The ratio between 3^230 and 5^157 lies between 1+1/1200 and
1+1/300. Moving along a finite geometric progression thus
covers a factor of three with sufficient precision.
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}
namespace Narrow

def factors (y : ℕ) : Prop := ∃ i j : ℕ, y=3^i*5^j

theorem three : factors 3 := ⟨1,0,by decide⟩

theorem factors.pos (h : factors y) : 0<y := by
  obtain ⟨i,j,rfl⟩ := h
  positivity

private theorem cover_aux {A D : ℕ} (hd : 1201*A ≤ 1200*D) (n : ℕ) :
    (1200+n)*A^n ≤ 1200*D^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      _ = ((1200+(n+1))*A)*A^n := by ring
      _ ≤ ((1200+n)*D)*A^n := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (1200+n)*A^n*D := by ring
      _ ≤ 1200*D^n*D := Nat.mul_le_mul_right _ ih
      _ = _ := by ring

private theorem cover {A D K m : ℕ} (hd : 1201*A ≤ 1200*D)
    (hd' : 300*D ≤ 301*A) (hl : K*A^2400 ≤ m) (hu : m ≤ 3*(K*A^2400)) :
    ∃ j : ℕ, j ≤ 2400 ∧ m ≤ K*A^(2400-j)*D^j ∧
      300*(K*A^(2400-j)*D^j) ≤ 301*m := by
  let P (j : ℕ) := m ≤ K*A^(2400-j)*D^j
  have hs : P 2400 := by
    have h₀ : 3*A^2400 ≤ D^2400 := by have := cover_aux hd 2400;omega
    unfold P
    rw [Nat.sub_self,pow_zero,mul_one]
    nlinarith
  have h : ∃ j : ℕ, P j := ⟨_,hs⟩
  let j := Nat.find h
  have hj : j ≤ 2400 := Nat.find_min' h hs
  have hj' : P j := Nat.find_spec h
  refine ⟨j,hj,hj',?_⟩
  by_cases h₀ : j=0
  · simp only [h₀,Nat.sub_zero,pow_zero,mul_one]
    omega
  have hh : K*A^(2400-(j-1))*D^(j-1) < m :=
    lt_of_not_ge (Nat.find_min h (m:=j-1) (by change j-1 < j;omega))
  rw [show 2400-(j-1)=2400-j+1 by omega,pow_succ] at hh
  calc
    _ = K*A^(2400-j)*D^(j-1)*(300*D) := by
      conv_lhs => rw [←show j-1+1=j by omega, pow_succ]
      rw [show j-1+1=j by omega]; ring
    _ ≤ K*A^(2400-j)*D^(j-1)*(301*A) := Nat.mul_le_mul_left _ hd'
    _ = 301*(K*(A^(2400-j)*A)*D^(j-1)) := by ring
    _ ≤ 301*m := Nat.mul_le_mul_left _ hh.le

private theorem ratio_lo : 1201*3^230 ≤ (1200:ℕ)*5^157 := by decide +kernel
private theorem ratio_hi : 300*5^157 ≤ (301:ℕ)*3^230 := by decide +kernel

theorem smooth_cell {i : ℕ} (hi : 1≤ i) (hi' : i≤300) :
    ∀ᶠ p : ℕ in atTop, ∃ u, factors u ∧ i*p≤100*u ∧ 100*u≤(i+1)*p := by
  let A := (3:ℕ)^230
  let D := (5:ℕ)^157
  let L := 100*A^2400
  have hL : 0<L := by unfold L A;positivity
  filter_upwards [eventually_ge_atTop L] with p hp
  let m := i*p
  have hm : L ≤ m := hp.trans (Nat.le_mul_of_pos_left _ hi)
  let k := Nat.log 3 (m/L)
  have hk : 3^k≤m/L := Nat.pow_log_le_self 3 (Nat.div_pos hm hL).ne'
  have hk' : m/L<3^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl := (Nat.le_div_iff_mul_le hL).mp hk
  have hu := (Nat.div_lt_iff_lt_mul hL).mp hk'
  let K := 100*3^k
  have he : K*A^2400=3^k*L := by unfold K L;rw [mul_comm 100 (3^k),mul_assoc]
  rw [pow_succ] at hu
  obtain ⟨j,_,hj,hj'⟩ := cover (K:=K) (m:=m) (A:=A) (D:=D) ratio_lo ratio_hi
    (by rw [he];exact hl) (by rw [he];nlinarith)
  let u := 3^k*A^(2400-j)*D^j
  have he' : K*A^(2400-j)*D^j=100*u := by unfold K u;ring
  rw [he'] at hj hj'
  refine ⟨u,⟨k+230*(2400-j),157*j,?_⟩,hj,?_⟩
  · unfold u A D
    rw [pow_add,pow_mul,pow_mul]
  unfold m at hj'
  nlinarith

end Narrow
#print axioms SuperGrowth.Triple.Narrow.smooth_cell
end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Narrow.factors.pos
