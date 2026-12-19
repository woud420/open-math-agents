import A211384Track22JointTailUniform

/-!
# Lifting the step bound to every divisor of a fixed odd part
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem TailLinks.every {D : Nat} (hw : 0<w)
    (hh : ∀ t, t∣w → TailLinks p q t D) : TailSteps p q w D := by
  intro r d hr he hd
  have hv := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd hw)
  exact hh _ hd _ _ ⟨r,hr,he,rfl⟩ (.inr rfl) (lt_index hr.large hv)

theorem Prior.tail_part (h : Prior (2*(p*(q*w)))) (hw : 0<w)
    (hd : t∣w) : Prior (2*(p*(q*t))) := by
  intro i j k hi hj hk
  exact h i j k hi hj (Nat.lt_of_lt_of_le hk (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hw hd)))))

theorem JointSparse.part (h : JointSparse w) (hd : t∣w) : JointSparse t :=
  fun _ _ hi hj => h _ _ (Nat.dvd_trans hi hd) (Nat.dvd_trans hj hd)

theorem Prior.tail_three_step (h : Prior (2*(3*(q*w)))) (hq : 5≤q)
    (ho : ¬2∣3*(q*w)) (hs : JointSparse (3*w)) (hc : JointLow b (3*(q*w))) :
    TailSteps 3 q w (b^3) := by
  have hw : 0<w := by
    apply Nat.lt_of_not_ge
    intro he
    exact ho (by rw [show w=0 by omega];simp)
  apply TailLinks.every hw
  intro t hd
  have he := Nat.mul_dvd_mul_left 3 (Nat.mul_dvd_mul_left q hd)
  exact (h.tail_part hw hd).tail_three hq (fun hv => ho (Nat.dvd_trans hv he))
    (hs.part (Nat.mul_dvd_mul_left 3 hd)) (hc.part he)

theorem Prior.tail_five_step (h : Prior (2*(5*(q*w)))) (hq : 20≤q)
    (ho : ¬2∣5*w) (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w))) :
    TailSteps 5 q w (b^3) := by
  intro r d hr hn hd
  have hw : 0<w := by omega
  have hv := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd hw)
  have he := Nat.mul_dvd_mul_left q hd
  have hl := Nat.le_mul_of_pos_right q hv
  have hs : 7≤r := tail_seven (by omega) (fun hh => ht (Nat.dvd_mul_left_of_dvd hh _))
    hr hn (Nat.dvd_trans (Nat.dvd_mul_right ..) hd)
  apply (h.tail_part hw hd).joint_five_transfer (by omega)
    (fun hh => ht (Nat.dvd_trans hh he)) (hc.part (Nat.mul_dvd_mul_left _ he))
    ((show Removed 5 (r*d) d from ⟨r,hr,hn,rfl⟩).grow q)
  rw [Nat.mul_left_comm q r]
  exact fits_product (by omega) hs

theorem Prior.tail_fixed (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (he : q≠p) (hi : 3≤p) (hw : 0<w)
    (hc : TailLinks p q w (b^3)) (hs : TailSteps p q w (b^3))
    (hd : 1<d) (hh : 4*d≤q) (hb : 0<b)
    (hm : a (p*(q*w))≤c*modulus (p*(q*w))) :
    Q 2 d<b^6 ∨ Q 2 d≤c*Q p w*b^3 := by
  have hj : p*q<n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ hw)) hn
  have ht := h.tail_witness hi (by omega) hj hd hh
  by_cases hl : Q 2 d<b^6
  · exact .inl hl
  have hu := Nat.le_trans (Nat.le_of_not_gt hl) ht
  rw [show 6=3+3 by decide,Nat.pow_add] at hu
  exact .inr (Nat.le_trans ht (h.tail_uniform hn hp hq he (by omega)
    hw (Nat.pow_pos hb) hc hs hu hm))

end A211384Rounding
#print axioms A211384Rounding.TailLinks.every
#print axioms A211384Rounding.Prior.tail_part
#print axioms A211384Rounding.JointSparse.part
#print axioms A211384Rounding.Prior.tail_three_step
#print axioms A211384Rounding.Prior.tail_five_step
#print axioms A211384Rounding.Prior.tail_fixed
