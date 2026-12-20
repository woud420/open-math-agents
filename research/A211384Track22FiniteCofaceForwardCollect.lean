import A211384Track22FiniteCofaceForwardWeights

/-!
# Paying for up to six deletions with the growth before the base
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

theorem Prior.forward_collect (h : Prior n) (hw : w<n) (ht : TieLeast p (p*x))
    (hs : SmallFour (p*x)) (hx : 0<x) (hp : 3≤p)
    (hd : 3*(p*x)≤4*w) (hl : ∀ i∈l, Removed p x i) :
    fee p l^2*(l.map a).prod≤forwardWeights p x l*a w^l.length := by
  induction l with
  | nil => simp [fee_nil,forwardWeights]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    have hv := Nat.mul_le_mul (h.forward_odd_weight hw ht hs hx hp hd hi) (ih hl)
    rw [fee_cons,Nat.mul_pow,List.map_cons,List.prod_cons,List.length_cons,show a w^(l.length+1)=a w*a w^l.length from Nat.pow_succ']
    rw [forwardWeights,List.map_cons,List.prod_cons]
    unfold forwardWeights at hv
    exact le_trans (le_of_eq (by ac_rfl)) (le_trans hv (le_of_eq (by ac_rfl)))

theorem Prior.forward_pay (h : Prior n) (hw : w<n) (ht : TieLeast p (p*x))
    (hx : 1<x) (hp : 3≤p) (hd : 3*(p*x)≤4*w)
    (hl : ∀ i∈l, Removed p x i) (ho : l.Pairwise (· > ·)) (hc : l.length≤6) :
    forwardWeights p x l*a x^2≤a w^2 := by
  have hv := Nat.mul_le_mul_right x hp
  have hh : a x≤a w := term_mono (by omega)
  by_cases hs : p≤19
  · have hu := forward_weights_small ht hp (by omega) hs hl ho
    rw [Nat.pow_two,Nat.pow_two,←Nat.mul_assoc]
    apply Nat.mul_le_mul _ hh
    exact le_trans (Nat.mul_le_mul_right _ hu) (by rw [quot];exact term_mono (by omega))
  have he := Nat.mul_le_mul_right x (by omega : 20≤p)
  have hu := h.repeat_odd hx (by decide : 0<1) (by decide)
    (m:=3) (by norm_num;omega) hw
  rw [Nat.one_mul] at hu
  have ha := (forward_weights_bound l (by omega : 0<x) p).trans
    (Nat.pow_le_pow_right (q_pos (by decide) (by omega)) hc)
  have hb := Nat.pow_le_pow_left hu 2
  rw [Nat.mul_pow,←Nat.pow_mul] at hb
  exact le_trans (Nat.mul_le_mul_right _ ha) hb

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_collect
#print axioms A211384Rounding.Prior.forward_pay
