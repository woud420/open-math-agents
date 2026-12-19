import A211384Track22JointFixedPlan29

/-!
# Fractional powers from two different placements of the final quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_pack_23 (h : Prior n) (ht : 10000≤t) (hn : 82*t<n) :
    Q 2 ((t+1)/2)^3*Q 3 ((t+2)/3)^2*a t≤a (82*t) ∧
    Q 2 ((t+1)/2)*Q 3 ((t+2)/3)^3*a t≤a (82*t) := by
  let d := (t+1)/2
  let u := (t+2)/3
  have hd : t≤2*d ∧ 2*d≤t+1 := by unfold d;omega
  have hu : t≤3*u ∧ 3*u≤t+2 := by unfold u;omega
  have ha := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=2) (by change 9*(3*u)<n;omega)
  have hb := h.tri_repeat (by decide : 0<3) (by decide) (by omega : 1<u)
    (by decide : 0<3) (m:=3) (by change 27*(3*u)<n;omega)
  have hc := h.repeat_odd (by omega : 1<d) (by decide : 0<19) (by decide) (m:=3)
    (by change 8*(20*d)≤82*t+d;omega) hn
  have he := h.repeat_odd (by omega : 1<d) (by decide : 0<55) (by decide) (m:=1)
    (by change 2*(56*d)≤82*t+d;omega) hn
  rw [Nat.pow_one] at he
  rw [Nat.mul_assoc,Nat.mul_assoc _ (Q 3 _ ^3)]
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono hu.1)) (Nat.le_trans ha
      (term_mono (by change 9*(3*u)≤19*d;omega))))) hc,
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.mul_le_mul_left _ (term_mono hu.1)) (Nat.le_trans hb
      (term_mono (by change 27*(3*u)≤55*d;omega))))) he⟩

theorem Prior.fixed_pack_7 (h : Prior n) (ht : 10000≤t) (hn : 82*t<n) :
    (Q 2 ((t+1)/2)*Q 3 ((t+2)/3))^7*a t^3≤a (82*t)^3 := by
  obtain ⟨ha,hb⟩ := h.fixed_pack_23 ht hn
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) hb
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_succ,show 3*2=6 by decide,show 2*2=4 by decide] at hh
  rw [Nat.mul_pow]
  apply Nat.le_trans _ hh
  rw [Nat.pow_succ (Q 2 _) 6,show 7=4+3 by decide,Nat.pow_add,Nat.pow_succ (a t) 2]
  rw [Nat.mul_mul_mul_comm _ _ (Q 3 _ ^4),Nat.mul_mul_mul_comm _ _ (a t^2)]

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_pack_23
#print axioms A211384Rounding.Prior.fixed_pack_7
