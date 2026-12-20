import A211384Track22OriginCornerRiseCost
import A211384Track22FiniteCornerNumFour

/-!
# Counting common prime factors and cancellation among earlier increases
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def riseLCM (p q : Nat) (l : Finset Nat) := l.lcm (riseNum p q)
def risePaid (p q z : Nat) (l : Finset Nat) := l.lcm (riseSideCost p q z)
def debtLCM (p q : Nat) (l : Finset Nat) := l.lcm (lossDiv p q)
def riseRepeat (p q : Nat) (l : Finset Nat) :=
  (∏ i∈l, riseNum p q i) / riseLCM p q l

variable {l : Finset Nat}

theorem rise_rows_dvd (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : ∀ i∈l, CornerIndex z i) :
    riseLCM p q l ∣ cornerNum p q z * risePaid p q z l := by
  apply Finset.lcm_dvd
  intro i hi
  exact Nat.dvd_trans (rise_cost_lower hp hq hz (hl i hi))
    (Nat.mul_dvd_mul_left _ (Finset.dvd_lcm hi))

theorem rise_repeat_mul (p q : Nat) (l : Finset Nat) :
    riseRepeat p q l*riseLCM p q l=∏ i∈l, riseNum p q i := by
  apply Nat.div_mul_cancel
  apply Finset.lcm_dvd
  exact fun i hi=>Finset.dvd_prod_of_mem _ hi

theorem Peak.rise_rows (h : Peak p q z) (hl : ∀ i∈l, CornerIndex z i ∧ 1< i) :
    debtLCM p q l≤riseRepeat p q l*(cornerNum p q z*risePaid p q z l) := by
  have hp := Nat.zero_lt_of_lt h.pair.left.large
  have hq := Nat.zero_lt_of_lt h.pair.right.large
  have hz := Nat.zero_lt_of_lt h.base
  have hv : 0<∏ i∈l, lossDiv p q i := Finset.prod_pos fun i hi=>loss_pos hp (hl i hi).1.1
  have hh : debtLCM p q l∣∏ i∈l, lossDiv p q i :=
    Finset.lcm_dvd fun i hi=>Finset.dvd_prod_of_mem _ hi
  have hb : 0<∏ i∈l, riseSideCost p q z i :=
    Finset.prod_pos fun i hi=>rise_cost_positive hp hq (hl i hi).1.1
  have hd : 0<risePaid p q z l := Nat.pos_of_dvd_of_pos
    (Finset.lcm_dvd fun i hi=>Finset.dvd_prod_of_mem _ hi) hb
  refine Nat.le_trans (Nat.le_of_dvd hv hh) (le_trans (b:=∏ i∈l, riseNum p q i) ?_ ?_)
  · exact Finset.prod_le_prod' fun i hi=>h.rise_earlier (hl i hi).2 (hl i hi).1.2.1
  rw [←rise_repeat_mul]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.mul_pos (corner_num_pos hz) hd)
    (rise_rows_dvd hp hq hz fun i hi=>(hl i hi).1))

end A211384Rounding
#print axioms A211384Rounding.rise_rows_dvd
#print axioms A211384Rounding.rise_repeat_mul
#print axioms A211384Rounding.Peak.rise_rows
