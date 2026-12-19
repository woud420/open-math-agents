import A211384Track22JointTailDirect

/-!
# A comparison with the first prime deletion suffices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l : List Nat} {D : Nat}

def TailTop (p q w D : Nat) := ∀x, (Removed p w x ∨ x=w) →
  Q p w*Q p w≤D*Q p (q*x)

theorem Prior.tail_steps_squared (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (hi : p≠2) (hw : 0<w) (hD : 0<D) (hs : TailSteps p q w D)
    (hg : D^3≤Q p q) (ho : l.Pairwise (· < ·)) (hh : Supports p w d l) (hd : d∣w) :
    Q p q*(D^l.length*D^l.length)≤Q p (q*d) := by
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
    rw [Nat.pow_succ,Nat.pow_two] at ha
    have hb := ih (List.pairwise_cons.mp ho).2 ht hv
    rw [List.length_cons,Nat.pow_succ,Nat.mul_mul_mul_comm,←Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ hb)
    apply Nat.le_of_mul_le_mul_left _ hD
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) ha

theorem tail_head (hx : 0<x)
    (hl : q*(y*y)≤x) (hu : x≤y*D*(b*w)) (ht : w*w≤D*x) :
    q≤b*b*D^3 := by
  have hs := Nat.mul_le_mul hu hu
  rw [Nat.mul_mul_mul_comm (y*D),Nat.mul_mul_mul_comm y D,Nat.mul_mul_mul_comm b] at hs
  have hh := Nat.le_trans hs (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht))
  have he : x≤b*b*D^3*(y*y) := by
    apply Nat.le_of_mul_le_mul_right _ hx
    rw [Nat.pow_succ,Nat.pow_two]
    exact Nat.le_trans hh (Nat.le_of_eq (by ac_rfl))
  have hy : 0<y := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right
    (Nat.lt_of_lt_of_le hx hu))
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans hl he) (Nat.mul_pos hy hy)

theorem Prior.tail_any (h : Prior n) (hn : p*(q*w)<n) (hp : IsPrime p)
    (hq : IsPrime q) (he : q≠p) (hi : p≠2) (hw : 0<w) (hD : 0<D)
    (hc : TailLinks p q w D) (hs : TailSteps p q w D) (hg : D^3≤Q p q)
    (ht : TailTop p q w D) (hm : a (p*(q*w))≤b*modulus (p*(q*w))) :
    Q p q≤b*b*D^3 := by
  obtain ⟨l,ho,hl⟩ := removals (p:=p) hw
  have ha := hq.large
  have hp' := hp.large
  have hj := Nat.mul_pos (by omega : 0<q) hw
  have hb := deletion_bound hp hj (tail_removals hq he hl) hm
  rw [fee_cons,←Nat.mul_assoc] at hb
  cases l with
  | nil =>
    rw [List.map_nil,fee_nil,Nat.mul_one] at hb
    have hu : Q p q*(1*1)≤Q p (q*w) := by
      rw [Nat.mul_one]
      exact h.tail_min hn hp hq hi hw (Nat.dvd_refl _)
    exact tail_head (q_pos (by omega) hj) hu
      (Nat.le_trans hb (Nat.le_mul_of_pos_left _ (by omega : 0<1*D))) (ht _ (.inr rfl))
  | cons d l =>
    have hh := fun y hy => (hl y).mp hy
    have hd := hh d (by simp)
    have hu := h.tail_steps_squared hn hp hq hi hw hD hs hg (List.pairwise_cons.mp ho).2
      (supports_tail hw ho hh) hd.dvd
    have hf : 0<fee p ((d::l).map (q*·)) := by
      apply fee_pos (by omega) hj
      intro v hv
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
      exact (hh y hy).grow q
    have hv : Q p (q*d)≤D^l.length*D*(b*Q p w) := by
      apply Nat.le_of_mul_le_mul_right _ hf
      rw [Nat.mul_assoc (D^l.length*D),←Nat.pow_succ]
      exact Nat.le_trans (tail_chain hc hw ho hh) (Nat.mul_le_mul_left _ hb)
    exact tail_head (q_pos (by omega) (Nat.mul_pos (by omega)
      (Nat.pos_of_dvd_of_pos hd.dvd hw))) hu hv (ht d (.inl hd))

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_steps_squared
#print axioms A211384Rounding.tail_head
#print axioms A211384Rounding.Prior.tail_any
