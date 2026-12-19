import A211384Track22FourBoundOneSoloBound

/-!
# A transfer using both doubling and tripling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def thirdQ (x : Nat) := Q 3 ((x+2)/3)

theorem Prior.off_junction_slot (h : Prior n) (hx : 100≤x) (hn : 2*y<n)
    (hc : Q 2 x≤b) (hf : Q 2 y≤b) (hi : 0< i) (hj : 0<j) (ho : ¬2∣i)
    (hr : ¬2∣j) (hl : (y+2)/3≤ i*((x+1)/2))
    (hm : i*((x+1)/2)≤j*x)
    (hh : j*((3*(3*((x+2)/3))+1)/2)≤y) (hv : 2*(i*((x+1)/2))+j≤y) :
    thirdQ x*halfQ x ≤ b^2*thirdQ y := by
  let e := (x+1)/2
  let u := (x+2)/3
  have he : x≤2*e ∧ 2*e≤x+1 := by unfold e;omega
  have hu : x≤3*u ∧ 3*u≤x+2 := by unfold u;omega
  change (y+2)/3≤ i*e at hl
  change i*e≤j*x at hm
  change j*((3*(3*u)+1)/2)≤y at hh
  change 2*(i*e)+j≤y at hv
  have ha := Nat.le_mul_of_pos_left (3*u) hj
  have hb := Nat.le_mul_of_pos_left ((3*(3*u)+1)/2) hj
  have hu' := h.scale threePrime (by omega : 1<u) (by decide : 0<3) (.inl (by decide))
    (by omega)
  have he' := h.scale twoPrime (by omega : 1<e) hi (.inr ho) (by omega)
  obtain ⟨r,_,h₁,h₂⟩ := ceil_mul hj (by have := Nat.le_mul_of_pos_left e hi;omega : 0<2*(i*e))
  rw [Nat.mul_comm r] at h₁ h₂
  have hr' : r≤2*x := by
    apply Nat.le_of_not_lt
    intro h'
    have := Nat.mul_le_mul_left j (show 2*x+1≤r by omega)
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at this
    omega
  let d := max r ((3*(3*u)+1)/2)
  have hd : d≤2*x ∧ 3*(3*u)≤2*d ∧ 2*(i*e)≤j*d ∧ j*d≤y := by
    unfold d
    rcases Nat.le_total r ((3*(3*u)+1)/2) with hv'|hv'
    · rw [Nat.max_eq_right hv']
      have := Nat.mul_le_mul_left j hv'
      omega
    rw [Nat.max_eq_left hv']
    omega
  have h₃ := h.scale twoPrime (by omega : 1<d) hj (.inr hr) (by omega)
  have h₄ : thirdQ x≤b*Q 2 (j*d) := by
    apply Nat.le_trans hu'
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<3*u))
    rw [quot,Nat.mul_assoc]
    have h₅ := Nat.mul_le_mul_right (a x) hc
    rw [quot] at h₅
    have h₆ := Nat.mul_le_mul h₃ (Nat.le_trans (term_mono hd.1)
      (Nat.le_trans h₅ (Nat.mul_le_mul_left _ (term_mono hu.1))))
    rw [quot,Nat.mul_left_comm (Q 2 (j*d))] at h₆
    exact Nat.le_trans (term_mono hd.2.1) h₆
  apply Nat.le_trans (Nat.mul_le_mul h₄ he')
  rw [Nat.mul_assoc]
  have h₅ := Nat.mul_le_mul_right (a y) hf
  rw [quot] at h₅
  have h₆ := Nat.mul_le_mul_left (Q 2 (j*d)) (Nat.le_trans
    (Nat.mul_le_mul_left (Q 2 (i*e)) (term_mono hl))
    (Nat.le_trans (Nat.le_of_eq (quot ..)) (term_mono hd.2.2.1)))
  rw [quot,←Nat.mul_assoc] at h₆
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<(y+2)/3))
  unfold thirdQ
  rw [Nat.mul_assoc,Nat.mul_assoc (b^2),quot,Nat.pow_two,Nat.mul_assoc b b]
  exact Nat.mul_le_mul_left _ (Nat.le_trans h₆ (Nat.le_trans
    (term_mono (by omega : 2*(j*d)≤2*y))
    (Nat.le_trans h₅ (Nat.mul_le_mul_left _ (term_mono (by omega : y≤3*((y+2)/3)))))))

end A211384Rounding
#print axioms A211384Rounding.Prior.off_junction_slot
