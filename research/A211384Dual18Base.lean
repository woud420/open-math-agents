import A211384Jump17Double
import A211384DropSplit

/-!
# A common factor at the two doubled deletions

For two rows with original values B,C and quotients U,V define the
gain to be gcd(UB,VC)/gcd(B,C). We measure the part of U that the
second row can supply after cancelling the multiplier at the jump.
-/
namespace A211384Dual18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 A211384Drop
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {d p q x y b c u v g t : ℕ}

/-- Growth of the common part on doubling both indices. -/
def gain (x y : ℕ) := (a (2*x)).gcd (a (2*y)) / (a x).gcd (a y)

theorem gain_eq (x y : ℕ) :
    (a x).gcd (a y) * gain x y = (a (2*x)).gcd (a (2*y)) :=
  Nat.mul_div_cancel' (Nat.dvd_gcd
    ((Nat.gcd_dvd_left ..).trans (term_dvd (dvd_mul_left ..)))
    ((Nat.gcd_dvd_right ..).trans (term_dvd (dvd_mul_left ..))))

theorem gain_pos (hx : 0<x) (y : ℕ) : 0<gain x y := by
  apply Nat.pos_of_mul_pos_left (a:=(a x).gcd (a y))
  rw [gain_eq]
  exact Nat.gcd_pos_of_pos_left _ (pos _ (by omega))

theorem gain_symm (x y : ℕ) : gain x y = gain y x := by
  rw [gain,Nat.gcd_comm,Nat.gcd_comm (a x),gain]

theorem gain_dvd (hx : 0<x) (y : ℕ) (hg : g∣mult 2 x) (hd : g∣missing (a y) (a x)) :
    g∣gain x y := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left (a y) (pos x hx))
  rw [gain_eq]
  apply Nat.dvd_gcd
  · rw [mult_eq 2 x,mul_comm]
    exact Nat.mul_dvd_mul hg (Nat.gcd_dvd_left ..)
  have h : (a x).gcd (a y) * missing (a y) (a x) = a y := by
    rw [Nat.gcd_comm]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  exact (Nat.mul_dvd_mul_left _ hd).trans
    (by rw [h];exact term_dvd (dvd_mul_left y 2))

/-- The quotient of the two lcms complements the gain exactly. -/
theorem gain_balance (hx : 0<x) (y : ℕ) :
    gain x y * (a (2*x)).lcm (a (2*y)) = mult 2 x * mult 2 y * (a x).lcm (a y) := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (a y) (pos x hx))
  rw [←mul_assoc,gain_eq,Nat.gcd_mul_lcm,mul_left_comm _ (mult 2 x * mult 2 y),
    Nat.gcd_mul_lcm,mult_eq 2 x,mult_eq 2 y]
  ring

theorem gain_cover (hx : 0<x) (hy : 0<y) (h : (a (2*x)).lcm (a (2*y))∣t*(a x).lcm (a y)) :
    mult 2 x * mult 2 y ∣ t * gain x y := by
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.lcm_pos (pos _ hx) (pos _ hy))
  rw [←gain_balance hx,mul_comm t,mul_assoc]
  exact Nat.mul_dvd_mul_left _ h

theorem missing_coprime (hb : 0<b) (c : ℕ) : (missing b c).Coprime (missing c b) := by
  unfold missing
  rw [Nat.gcd_comm c b]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hb)

/-- The prime powers in Q₂(x) that remain to be supplied when the
doubled row must divide t times the original lcm. -/
def need (t x : ℕ) := missing (mult 2 x) t

theorem need_pos (hx : 0<x) (t : ℕ) : 0<need t x :=
  missing_pos _ (lt_of_lt_of_le (by decide : 0<2) (mult_lower hx 2))

theorem need_large (ht : 0<t) (hu : t < mult 2 x) : 1<need t x := by
  have h : (mult 2 x).gcd t * need t x = mult 2 x :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  by_contra! he
  have := Nat.mul_le_mul (Nat.le_of_dvd ht (Nat.gcd_dvd_right (mult 2 x) t)) he
  omega

/-- The portion of a row's demand supplied by a second row. -/
def share (t x y : ℕ) := (need t x).gcd (missing (a y) (a x))

theorem share_dvd (hx : 0<x) (t y : ℕ) : share t x y ∣ gain x y :=
  gain_dvd hx y ((Nat.gcd_dvd_left ..).trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
    (Nat.gcd_dvd_right ..)

theorem share_coprime (hy : 0<y) (t x : ℕ) : (share t x y).Coprime (share t y x) :=
  Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right ..)
    (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right ..) (missing_coprime (pos _ hy) _))

theorem both_dvd (hx : 0<x) (hy : 0<y) (t : ℕ) :
    share t x y * share t y x ∣ gain x y :=
  (share_coprime hy ..).mul_dvd_of_dvd_of_dvd (share_dvd hx ..)
    (by rw [gain_symm];exact share_dvd hy ..)

end A211384Dual18
#print axioms A211384Dual18.gain_cover
#print axioms A211384Dual18.both_dvd
