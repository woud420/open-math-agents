import A211384SuperTripleMain

/-!
# The first decrease above a fixed threshold
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

/-- The ratio Q_x(d)/Q_x(yd) exceeds B. -/
def Loss (x y B d : ℕ) : Prop := B*Q x (y*d) < Q x d

theorem loss_iff (hd : 0<d) (hy : 0<y) :
    Loss x y B d ↔ B*a (x*y*d)*a d < a (x*d)*a (y*d) := by
  unfold Loss
  rw [←mul_lt_mul_iff_left₀ (apos hd),←mul_lt_mul_iff_left₀
    (apos (Nat.mul_pos hy hd)),mul_Q, mul_right_comm (B*_),mul_assoc B,mul_Q,←mul_assoc x y]

theorem loss_symm (hd : 0<d) (hx : 0<x) (hy : 0<y) :
    Loss x y B d ↔ Loss y x B d := by
  rw [loss_iff hd hy,loss_iff hd hx,mul_comm x y,mul_comm (a (x*d))]

structure FirstLoss (x y B d : ℕ) : Prop where
  pos : 0 < d
  loss : Loss x y B d
  before : ∀ m, 0 < m → m < d → ¬Loss x y B m

theorem first_loss (hd : 0<d) (h : Loss x y B d) :
    ∃ m, m ≤ d ∧ FirstLoss x y B m := by
  classical
  have hs : ∃ m, 0 < m ∧ Loss x y B m := ⟨d,hd,h⟩
  exact ⟨Nat.find hs,Nat.find_min' hs ⟨hd,h⟩,(Nat.find_spec hs).1,(Nat.find_spec hs).2,
    fun _ hl hm he => Nat.find_min hs hm ⟨hl,he⟩⟩

theorem FirstLoss.rise (h : FirstLoss x y B d) (hy : 0<y)
    (hm : 0<t) (hl : t<d) :
    a (x*t)*a (y*t)*a d < a (x*d)*a (y*d)*a t := by
  have h₁ := (loss_iff h.pos hy).mp h.loss
  have h₂ := not_lt.mp (mt (loss_iff hm hy).mpr (h.before t hm hl))
  have h₃ := increasing.monotone (Nat.mul_le_mul_left (x*y) hl.le)
  calc
    _ ≤ B*a (x*y*t)*a t*a d := Nat.mul_le_mul_right _ h₂
    _ ≤ B*a (x*y*d)*a t*a d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ h₃))
    _ = B*a (x*y*d)*a d*a t := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h₁ (apos hm)

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.first_loss
#print axioms SuperGrowth.Triple.FirstLoss.rise
