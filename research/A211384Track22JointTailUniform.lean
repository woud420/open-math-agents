import A211384Track22JointTailOdd

/-!
# A bound independent of the number of prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat} {D : Nat}

def TailSteps (p q w D : Nat) := ∀ r d, IsPrime r → r≠p → r*d∣w →
  Q p (q*d)*Q p (q*d)≤D*Q p (q*(r*d))

theorem Prior.tail_min (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (hi : p≠2) (hw : 0<w) (hd : d∣w) :
    Q p q≤Q p (q*d) := by
  have hh := Nat.mul_le_mul_left p (Nat.mul_le_mul_left q (Nat.le_of_dvd hw hd))
  rw [Nat.mul_comm q d] at hh ⊢
  exact h.scale hp hq.large (Nat.pos_of_dvd_of_pos hd hw) (.inl hi) (Nat.lt_of_le_of_lt hh hn)

theorem Prior.tail_steps (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (hi : p≠2) (hw : 0<w) (hD : 0<D) (hs : TailSteps p q w D)
    (hg : D*D≤Q p q) (ho : l.Pairwise (· < ·)) (hh : Supports p w d l) (hd : d∣w) :
    Q p q*D^l.length≤Q p (q*d) := by
  induction l generalizing d with
  | nil =>
    rw [List.length_nil,Nat.pow_zero,Nat.mul_one]
    exact h.tail_min hn hp hq hi hw hd
  | cons i l ih =>
    obtain ⟨r,e,hr,he,hf,_,_,ht⟩ := hh.peel ho (Nat.pos_of_dvd_of_pos hd hw)
    subst d
    have hv := Nat.dvd_trans (Nat.dvd_mul_left e r) hd
    have hs' := Nat.le_trans hg (h.tail_min hn hp hq hi hw hv)
    have ha := Nat.le_trans (Nat.mul_le_mul_left _ hs') (hs r e hr he hd)
    rw [←Nat.mul_assoc,Nat.mul_comm _ D] at ha
    rw [List.length_cons,Nat.pow_succ,←Nat.mul_assoc]
    have hb := ih (List.pairwise_cons.mp ho).2 ht hv
    apply Nat.le_trans (Nat.mul_le_mul_right _ hb)
    apply Nat.le_of_mul_le_mul_left _ hD
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ha

theorem Prior.tail_uniform (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (he : q≠p) (hi : p≠2) (hw : 0<w) (hD : 0<D)
    (hc : TailLinks p q w D) (hs : TailSteps p q w D) (hg : D*D≤Q p q)
    (hm : a (p*(q*w))≤c*modulus (p*(q*w))) : Q p q≤c*Q p w*D := by
  obtain ⟨l,ho,hl⟩ := removals (p:=p) hw
  have ha := hq.large
  have hj := Nat.mul_pos (by omega : 0<q) hw
  have hb := deletion_bound hp hj (tail_removals hq he hl) hm
  rw [fee_cons,←Nat.mul_assoc] at hb
  cases l with
  | nil =>
    rw [List.map_nil,fee_nil,Nat.mul_one] at hb
    exact Nat.le_trans (h.tail_min hn hp hq hi hw (Nat.dvd_refl _))
      (Nat.le_trans hb (Nat.le_mul_of_pos_right _ hD))
  | cons d l =>
    have hh := fun y hy => (hl y).mp hy
    have hd := (hh d (by simp)).dvd
    have hu := h.tail_steps hn hp hq hi hw hD hs hg (List.pairwise_cons.mp ho).2
      (supports_tail hw ho hh) hd
    have ht := tail_chain hc hw ho hh
    have hf : 0<fee p ((d::l).map (q*·)) := by
      apply fee_pos (by have := hp.large;omega) hj
      intro v hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact (hh y hy).grow q
    have hv : Q p (q*d)≤D^(l.length+1)*(c*Q p w) := by
      apply Nat.le_of_mul_le_mul_right _ hf
      rw [Nat.mul_assoc]
      exact Nat.le_trans ht (Nat.mul_le_mul_left _ hb)
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hD (n:=l.length))
    rw [Nat.pow_succ] at hv
    exact Nat.le_trans hu (Nat.le_trans hv (Nat.le_of_eq (by ac_rfl)))

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_min
#print axioms A211384Rounding.Prior.tail_steps
#print axioms A211384Rounding.Prior.tail_uniform
