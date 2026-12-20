import A211384Track22CofaceSlowFit

/-!
# The decrease bounds a doubling quotient close to the top
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.slow_doubling (h : Peak p q (w+1)) (hp : 60≤p) (hq : 60≤q)
    (hw : 24≤w) (hk : 0<k) (hd : Q p (w+1)*k<b*Q p w) :
    ∃ x, 1<x ∧ p*q*(w+1)≤3*x ∧ 5*x≤2*(p*q*(w+1)) ∧
      k*Q 2 x*a w<b*a (3*w) := by
  obtain ⟨u,v,hu,hv,ho,ha,hb,hc⟩ := slow_fit hp hq hw
  let x := u*(v*(3*w))
  have hn : 0<p*q*(w+1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hx := Nat.le_mul_of_pos_left (v*(3*w)) hu
  have hv' := Nat.le_mul_of_pos_left (3*w) hv
  have he : p*q*(w+1)≤3*x := by
    have ht := Nat.mul_le_mul ha hb
    rw [Nat.mul_mul_mul_comm p w,show (p*q)*(w*(w+1))=p*q*(w+1)*w by ac_rfl,
      show u*(3*w)*(v*(3*w))=3*x*w by unfold x;ac_rfl] at ht
    exact Nat.le_of_mul_le_mul_right ht (by omega)
  refine ⟨x,by unfold x;omega,he,hc,?_⟩
  have hg := h.before.product hu hv (by omega : 1<3*w) (.inl ho) (by omega)
  have hi := Nat.le_trans (Nat.mul_le_mul (term_mono ha) (term_mono hb)) hg
  have ht := Nat.mul_le_mul_left (Q 2 x) hi
  change _≤Q 2 x*(a x*a (3*w)) at ht
  rw [←Nat.mul_assoc _ (a x),quot,←quot p w] at ht
  have h₀ := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h.loss (show 0<k from hk))
    (Nat.le_of_lt hd)
  have h₁ := Nat.mul_lt_mul_of_pos_right h₀ (positive
    (Nat.mul_pos (show 0<q by omega) (show 0<w+1 by omega)))
  rw [Nat.mul_right_comm (Q ..),quot,←Nat.mul_assoc p] at h₁
  have h₂ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k
    (term_mono (show 2*x≤p*q*(w+1) by unfold x;omega))) h₁
  have h₃ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right k ht)
    (by rw [Nat.mul_right_comm (a (2*x))];exact Nat.mul_lt_mul_of_pos_right h₂ (positive (by omega : 0<3*w)) :
      a (2*x)*a (3*w)*k<b*Q p w*a (q*(w+1))*a (3*w))
  apply Nat.lt_of_mul_lt_mul_right (a:=Q p w*a (q*(w+1)))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl :
    k*Q 2 x*a w*(Q p w*a (q*(w+1)))=Q 2 x*(Q p w*a w*a (q*(w+1)))*k))
    (Nat.lt_of_lt_of_eq h₃ (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.Peak.slow_doubling
