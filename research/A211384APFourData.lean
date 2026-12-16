import A211384APMany

/-!
# The character modulo four and weights for an interval of ratio six fifths
-/
noncomputable section
namespace A211384AP
open Finset Real Chebyshev A211384Cheb A211384Short
open ArithmeticFunction hiding log
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000

namespace Four

def part (i : ℕ) : ℕ := if i%4=1 ∨ i%4=2 then 1 else 0
def value (i : ℕ) : ℝ := if i%4=1 then 1 else if i%4=3 then -1 else 0

def twist : Twist where
  value := value
  part := part
  zero := by decide
  small := by intro i; unfold part; split <;> decide
  step := by
    intro i
    unfold part value
    have h := Nat.mod_lt i (by decide : 0 < 4)
    rw [Nat.add_mod]
    interval_cases i%4 <;> norm_num
  mul := by
    intro i j
    unfold value
    rw [Nat.mul_mod]
    have hi := Nat.mod_lt i (by decide : 0 < 4)
    have hj := Nat.mod_lt j (by decide : 0 < 4)
    interval_cases i%4 <;> interval_cases j%4 <;> norm_num

theorem norm (i : ℕ) : |twist.value i|≤1 := by
  change |value i|≤1
  unfold value
  split_ifs <;> norm_num

theorem prime_residue {i : ℕ} (hi : 3 ≤ i) (hp : i.Prime) (hv : twist.value i≠1) :
    i%4=3 := by
  have h₁ := hp.eq_two_or_odd
  have h₂ : i%4≠1 := fun he => hv (if_pos he)
  omega

def plus : Rows :=
  [(5,50000),(30,50000),(42,36390),(45,13609),(50,15962),(54,7687),(66,33296),(75,28633),
   (78,43836),(100,6240),(102,24946),(126,21146),(150,28253),(156,6057),(180,9389),(186,6660),
   (225,43804),(230,33258),(240,1746),(246,22153),(250,70067),(252,3418),(255,13714),(285,7135),
   (288,3629),(310,3010),(312,35936)]

def minus : Rows :=
  [(6,50000),(35,61077),(36,38924),(55,23651),(65,50000),(72,33848),(80,5941),(85,22929),
   (95,43049),(110,2296),(115,14351),(130,12165),(132,657),(135,13610),(140,11785),(144,2526),
   (145,29259),(190,17274),(198,748),(200,20140),(204,31274),(210,67330),(216,8657),(234,22403),
   (275,10945),(276,39733),(300,40887),(330,63355),(336,1357),(342,11127),(348,26556),(360,5076),
   (372,36169),(378,76387)]

def up : Rows :=
  [(6,50000),(18,50000),(25,50000),(42,63609),(65,50000),(66,33296),(72,16152),(75,28633),
   (80,1746),(85,13221),(110,2295),(114,9141),(115,5209),(126,36499),(130,18128),(132,656),
   (145,29783),(175,24339),(195,82548),(216,51289),(252,16607),(372,36168),(378,3238)]

def down : Rows :=
  [(5,50000),(15,50000),(30,50000),(35,38923),(36,11077),(45,13609),(50,26350),(55,23650),
   (90,50000),(95,43049),(100,33816),(102,4868),(105,37887),(108,4616),(140,4836),(150,42039),
   (165,23650),(186,8288),(190,17274),(204,1413),(210,24732),(230,17265),(234,36413),(270,903),
   (285,14573),(290,7443),(300,5550),(324,10382),(330,23920)]

theorem data : Budget 29602728343188000 463 5400 100000 plus minus up down := by
  constructor <;> decide +kernel

def passes (n : ℕ) : Bool := decide (
  dots n plus + terms part n up ≤ dots n minus + terms part n down ∧
  dots n plus + terms part n down ≤ dots n minus + terms part n up +
    (if 5 ≤ n ∧ n < 6 then 100000 else 0))

end Four

end A211384AP
#print axioms A211384AP.Four.data
#print axioms A211384AP.Four.norm
#print axioms A211384AP.Four.prime_residue
