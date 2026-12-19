import A211384Track22JointTailHead

/-!
# The gap needed at the largest prime divisor rather than the full base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def WideTail (p q w : Nat) :=
  ∀ r, IsPrime r → r≠p → r∣w → (2*p)*r≤q

theorem WideTail.gap (ha : WideTail p q w) (hd : Removed p w d) : 2*p*w≤q*d := by
  obtain ⟨r,hr,hn,he⟩ := hd
  rw [he,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right d (ha r hr hn ⟨_,he⟩)

theorem Prior.tail_top_three (h : Prior (2*(3*(q*w)))) (hq : IsPrime q) (hs : 20≤q)
    (ho : ¬2∣3*(q*w)) (hw : 5≤w) (hc : JointLow b (3*(q*w)))
    (ha : WideTail 3 q w) : TailTop 3 q w (b^3) := by
  intro x hx
  have h₁ := hc w (by omega) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _)
  rcases hx with hx|hx
  · have hi : 6*w≤q*x := ha.gap hx
    have he := Nat.mul_lt_mul_of_pos_left (hx.lt (by omega)) (by omega : 0<q)
    have h₂ := hc (3*(q*x)) (by omega) (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left q hx.dvd))
    obtain ⟨u,v,k,m,hu,hv,hk,hm,ho,ho',hl,hl',hy,hy',ha',ha'',ha'''⟩ :=
      windows_wide hw (.inl hi)
    exact h.tail_transfer (by omega) (by omega) h₁ h₂ hu hv hk hm ho ho'
      hl hl' hy hy' ha' ha'' ha''' (by omega)
  subst x
  have hi := Nat.le_mul_of_pos_right q (by omega : 0<w)
  have h₂ := hc (3*(q*w)) (by omega) (Nat.dvd_refl _)
  have hv : ¬2∣q*w := fun hh => ho (Nat.dvd_mul_left_of_dvd hh _)
  obtain ⟨u,v,k,m,hu,hv,hk,hm,ho,ho',hl,hl',hy,hy',ha',ha'',ha'''⟩ :=
    joint_windows hw hv (show Removed 3 (q*w) w from ⟨q,hq,by omega,rfl⟩)
  exact h.tail_transfer (by omega) (by omega) h₁ h₂ hu hv hk hm ho ho'
    hl hl' hy hy' ha' ha'' (by omega) (by omega)

theorem Prior.tail_top_five (h : Prior (2*(5*(q*w)))) (hq : IsPrime q) (hs : 20≤q)
    (ht : ¬3∣q*w) (hw : 8≤w) (hc : JointLow b (5*(q*w)))
    (ha : WideTail 5 q w) : TailTop 5 q w (b^3) := by
  intro x hx
  rcases hx with hx|hx
  · have hi : 10*w≤q*x := ha.gap hx
    have he := Nat.mul_lt_mul_of_pos_left (hx.lt (by omega)) (by omega : 0<q)
    have h₁ := hc w (by omega) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left ..) _)
    have h₂ := hc (5*(q*x)) (by omega) (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left q hx.dvd))
    exact h.five_transfer (by omega) (by omega) (by omega) h₁ h₂ (tail_fits_big hw hi)
  subst x
  exact h.joint_five_transfer (by omega) ht hc ⟨q,hq,by omega,rfl⟩
    (tail_fits_big hw (Nat.mul_le_mul_right _ (by omega)))

end A211384Rounding
#print axioms A211384Rounding.WideTail.gap
#print axioms A211384Rounding.Prior.tail_top_three
#print axioms A211384Rounding.Prior.tail_top_five
