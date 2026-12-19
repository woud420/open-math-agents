import A211384Track22JointFamily

/-!
# Doubling quotients at every divisor of the first bad binary product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def JointLow (b y : Nat) := ∀ d, 1<d → d∣y → Q 2 d≤b

theorem Peak.joint_all (h : Peak 2 q z) (ho : ¬2∣z) (hb : Q 2 z≤b) :
    JointLow b (q*z) := by
  have hz := h.base
  have hq := h.pair.right.large
  intro d hd he
  by_cases hm : q∣d
  · obtain ⟨x,hx⟩ := hm
    subst d
    have hx := Nat.pos_of_mul_pos_left (by omega : 0<q*x)
    obtain ⟨r,hr⟩ := he
    rw [Nat.mul_assoc] at hr
    have hp := Nat.mul_left_cancel (by omega : 0<q) hr
    have hr' := Nat.pos_of_mul_pos_left (by omega : 0<x*r)
    have hn : ¬2∣r := fun hh => ho (Nat.dvd_trans hh (by rw [hp];exact Nat.dvd_mul_left ..))
    by_cases hs : r=1
    · rw [hs,Nat.mul_one] at hp
      subst z
      exact Nat.le_trans (Nat.le_of_lt h.loss) hb
    exact Nat.le_trans (h.joint_low (by omega) hn (hp.trans (Nat.mul_comm ..))).2 hb
  have hh := (h.pair.right.coprime_of_not_dvd hm).symm.dvd_of_dvd_mul_left he
  have hv := Nat.mul_lt_mul_of_pos_left (lt_index hq (by omega : 0<z)) (by decide : 0<2)
  rw [←Nat.mul_assoc] at hv
  exact Nat.le_trans (h.before.odd_divisor hd ho hh hv) hb

theorem JointLow.part (h : JointLow b x) (hd : d∣x) : JointLow b d :=
  fun _ he hh => h _ he (Nat.dvd_trans hh hd)

theorem JointLow.three (h : JointLow b (3*x)) (hd : d∣x) (hl : d<x) (ho : ¬2∣x)
    (hp : Prior (2*(3*x))) : LowThree (2*(3*x)) b d := by
  have hh : ¬2∣d := fun he => ho (Nat.dvd_trans he hd)
  exact ⟨hp,hh,by omega,h _ (by omega) (Nat.mul_dvd_mul_left 3 hd)⟩

theorem JointLow.five (h : JointLow b (5*x)) (hd : d∣x) (hl : d<x) (ho : ¬2∣x)
    (ht : ¬3∣x) (hp : Prior (2*(5*x))) : LowFive (2*(5*x)) b d := by
  have hh : ¬2∣d := fun he => ho (Nat.dvd_trans he hd)
  exact ⟨hp,hh,fun he => ht (Nat.dvd_trans he hd),by omega,h _ (by omega)
    (Nat.mul_dvd_mul_left 5 hd)⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.joint_all
#print axioms A211384Rounding.JointLow.part
#print axioms A211384Rounding.JointLow.three
#print axioms A211384Rounding.JointLow.five
