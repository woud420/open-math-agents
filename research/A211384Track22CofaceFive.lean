import A211384Track22CofaceLastJump
import A211384Track22StepPair
import A211384Track22Spacing

/-!
# Two candidate indices at the five side and a forbidden residue
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.tall_five (h : Prior n) (hx : 1<x)
    (hn : 5*(2*x)≤n) (ha : TallJump 5 (2*x)) (hm : 2≤multiplier (5*x))
    (hb : 56*K 5 (2*x)≤a (5*x)) :
    x%3≠2 ∧ ∃ d, (d+1=5*x ∨ (d+2=5*x ∧ 3∣x)) ∧ ¬3∣d ∧ ¬5∣d ∧
      2*a (d-1)<a d ∧ a d=modulus d ∧ a (5*x)≤4*a d ∧
      (ThreeDistinct d ∨ TwoSpans d) := by
  obtain ⟨d,hl,he,hk,hr,_,hd,ho⟩ :=
    h.tall_last_jump fivePrime (by decide) hx hn ha hm hb
  have hu := (back_room (by decide : 5≤5) hx).2.2.2
  have hh := ho 3 (by decide) (by decide) (by decide) (by decide) (by omega)
  have ht : ¬3∣5*x-1 := by
    intro hv
    have hh' := h.tall_front_limit fivePrime hx hn ha hm (by decide : 0<3)
      (by decide) (by decide) (by decide) hv
    omega
  have hh' := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5*x-d≤2)
  have ha' : x%3≠2 := by omega
  have hz' : d+1=5*x ∨ (d+2=5*x ∧ 3∣x) := by
    by_cases hz : x%3=0
    · exact Or.imp_right (fun he=>⟨he,Nat.dvd_of_mod_eq_zero hz⟩) (by omega)
    have hx' : x%3=1 := by omega
    have hg : ¬d+2=5*x := by intro he;apply hh;omega
    exact .inl (by omega)
  refine ⟨ha',d,hz',hh,by omega,hk,hr,
    Nat.le_trans hd (Nat.mul_le_mul_right _ hh'),?_⟩
  exact Classical.or_iff_not_imp_left.mpr (h.step_pair (by omega) (by omega) hk)

end A211384Rounding
#print axioms A211384Rounding.Prior.tall_five
