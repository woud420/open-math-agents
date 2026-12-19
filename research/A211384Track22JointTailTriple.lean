import A211384Track22JointTailSorted

/-!
# Threefold transfer at the largest prime, including near coincidences
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tail_three_pair (h : Prior n) (hd : 1<d) (hg : b^4<Q 2 d)
    (hb : 3≤b) (ho : ¬2∣t) (hc : JointLow b (3*t))
    (hx : Removed 3 t x) (hy : Removed 3 t y) (hl : x<y) (hu : 120*d≤y)
    (hs : 5≤x) (hn : 2*(3*t)≤n) : Q 3 x*Q 3 x≤b^7*Q 3 y := by
  have ht : 0<t := by omega
  have hi := hy.lt ht
  have h₁ := hc x (by omega) (Nat.dvd_mul_left_of_dvd hx.dvd _)
  have h₂ := hc y (by omega) (Nat.dvd_mul_left_of_dvd hy.dvd _)
  have h₃ := hc (3*x) (by omega) (Nat.mul_dvd_mul_left _ hx.dvd)
  have h₄ := hc (3*y) (by omega) (Nat.mul_dvd_mul_left _ hy.dvd)
  by_cases he : 6*x≤y
  · obtain ⟨u,v,k,m,hu,hv,hk,hm,ho,ho',hl,hl',hy,hy',ha,ha',ha''⟩ :=
      windows_wide hs (.inl he)
    exact Nat.le_trans (h.tail_transfer (by omega) (by omega) h₁ h₄ hu hv hk hm ho ho'
      hl hl' hy hy' ha ha' ha'' (by omega))
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))
  have h₀ : 20*d≤x := by omega
  have hx' : ¬2∣x := fun hv => ho (Nat.dvd_trans hv hx.dvd)
  have hy' : ¬2∣y := fun hv => ho (Nat.dvd_trans hv hy.dvd)
  have hv : 2*x<y := Nat.lt_of_not_ge fun hu' => by
    have := h.tail_near hd hg h₃ h₄ (by omega) (by omega) (by omega)
    omega
  have hj := h.tail_near hd hg h₃ h₂ (by omega) (by omega) (by omega)
  have hk := h.tail_near hd hg h₂ h₃ (by omega) (by omega) (by omega)
  rcases hx.separation hy ht ho hl with ⟨hp,hq⟩|hh|hh
  · exact h.tail_three_near hd hg hb hp hq h₀ hl (by omega) h₁ h₂ h₃ h₄ (by omega)
  · omega
  omega

theorem Prior.tail_three_bridge (h : Prior (2*(3*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣3*(q*w)) (hw : 5≤w) (hc : JointLow b (3*(q*w)))
    (hd : 1<d) (hg : b^4<Q 2 d) (hb : 3≤b) (hs : 120*d≤q) :
    TailBridge 3 q w (b^7) := by
  intro x hx hl
  have ho' : ¬2∣q*w := fun hh => ho (Nat.dvd_mul_left_of_dvd hh _)
  have hw' : Removed 3 (q*w) w := ⟨q,hq,by omega,rfl⟩
  rcases hx with hx|hx
  · have hi := Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos hx.dvd (by omega : 0<w))
    exact h.tail_three_pair hd hg hb ho' hc hw' (hx.grow q) hl (by omega) hw (Nat.le_refl _)
  subst x
  exact Nat.le_trans (h.joint_three hw ho' hw' hc)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))

theorem Prior.tail_on_three (h : Prior (2*(3*(q*w)))) (hq : IsPrime q)
    (ho : ¬2∣3*(q*w)) (hw : 0<w) (hc : JointLow b (3*(q*w)))
    (hd : 1<d) (hg : b^4<Q 2 d) (hb : 3≤b) (hs : 120*d≤q) :
    TailLinks 3 q w (b^7) := by
  intro x y hx hy hl
  have ho' : ¬2∣q*w := fun hh => ho (Nat.dvd_mul_left_of_dvd hh _)
  have ht := Nat.le_mul_of_pos_right q (Nat.pos_of_dvd_of_pos hx.dvd hw)
  have hv := Nat.mul_lt_mul_of_pos_left hl (by have := hq.large;omega : 0<q)
  rcases hy with hy|hy
  · exact h.tail_three_pair hd hg hb ho' hc (hx.grow q) (hy.grow q) hv
      (by omega) (by omega) (Nat.le_refl _)
  subst y
  exact Nat.le_trans (h.joint_three (by omega) ho' (hx.grow q) hc)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide)))

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_three_pair
#print axioms A211384Rounding.Prior.tail_three_bridge
#print axioms A211384Rounding.Prior.tail_on_three
