import A211384Track22OrbitArcTriple

/-!
# Endpoint equality passes to every odd subfactor of the scale
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_inherit (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) (ht : d=r*t) (hr : 1<r) (hro : ¬2∣r) :
    Q r (p*(t*x))=Q r ((p+1)*(t*x)) ∧
    Q r (p*(t*x))=Q r (t*x) ∧ a ((p+1)*(t*x))=a (p*(t*x))+a (t*x) := by
  have hn := lt_index hd (by omega : 0<x)
  have ho := odd_prime_not_even hp (by omega)
  have h₀ : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<r*t)
  have h₁ : r*(t*x)=p-1 := by rw [←Nat.mul_assoc,←ht,he]
  have h₂ := Nat.le_mul_of_pos_left x h₀
  have h₃ := (h.orbit_arc_row hp hd hx he hs hw hu).2.2
  have h₄ : p*(r*(t*x))<p*p := by
    rw [h₁];exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h₅ := h.row (by omega : 0<p) (by omega : 0<r) (by omega : 1<t*x) (.inl ho) h₄
  have h₆ := h.row (by omega : 0<p) h₀ hx (.inl ho)
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_index hr (by omega : 0<t*x))
      (by omega : 0<p)) (Nat.le_of_lt h₄))
  rw [h₁,h₃] at h₅
  have h₇ : Q p (t*x)=Q p x := by omega
  have hb : Q r (p*(t*x))=Q r (t*x) := by
    apply Nat.eq_of_mul_eq_mul_right (positive (Nat.mul_pos (by omega : 0<p) (by omega : 0<t*x)))
    rw [quot,Nat.mul_left_comm r p,h₁,←quot p (p-1),h₃,←h₇,
      ←quot p (t*x),Nat.mul_left_comm (Q r _),quot r (t*x),h₁]
  have hp₁ : (p+1)*(r*(t*x))<p*p := by
    rw [h₁,Nat.mul_sub,Nat.mul_one,Nat.succ_mul]
    have := lt_index hp.large (by omega : 0<p)
    omega
  have hc := (orbit_arc_factor hp hr (by omega) h₁ hs hw).2.1
  have hg := h.row (by omega : 0<r) (by omega : 0<p+1) (by omega : 1<t*x) (.inl hro)
    (by rw [Nat.mul_left_comm];exact hp₁)
  have hh := Nat.le_antisymm hc (Nat.le_trans (Nat.le_of_eq hb) hg)
  exact ⟨hh.symm,hb,(h.orbit_arc_row hp hr (by omega) h₁ hs hw hh.symm).2.1⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_inherit
