import A211384Track22WeakChoice

/-!
# Comparison at the endpoint of the first nonincrease
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem WeakPeak.deleted (h : WeakPeak p q z) (hr : IsPrime r) (ho : p≠2 ∨ r≠2)
    (hy : 1<y) (he : q*z=r*y) : Q p y≤Q p z := by
  have h₁ : p*r*y=p*q*z := by rw [Nat.mul_assoc,Nat.mul_assoc p q,he]
  have h₂ := h.best p r y ⟨h.pair.left,hr,ho⟩ hy h₁
  rw [value,value,←he] at h₂
  have hz := h.base
  have hq := h.pair.right.large
  exact Nat.le_of_mul_le_mul_right h₂ (positive (Nat.mul_pos (by omega) (by omega)))

theorem WeakPeak.thin_top (h : WeakPeak 2 q z) (hb : Q 2 z<b) :
    thin (q*z) (uniform b) := by
  intro r y hr ho he
  apply Nat.lt_of_not_ge
  intro hw
  have hi : 4≤uniform b := by unfold uniform; have := binary_large b;omega
  have hs := h.deleted hr (.inr ho) (by omega) he
  have hh := lt_index hr.large (by omega : 0<y)
  have ht := h.before.uniform_bound twoPrime b y hw
    (by rw [Nat.mul_assoc,he];omega)
  omega

theorem StrictBefore.endpoint (h : StrictBefore (2*x)) (hb : 0<b)
    (hx : uniform b+threshold (price (uniform b) b)*2+4≤x)
    (ht : A211384Rounding.thin x (uniform b)) (hc : Q 2 x<b) : False := by
  have hh := h.uniform_bound twoPrime b (x-1) (by omega) (by omega)
  have hg := priced_step (by omega : 3≤x) (by omega : Q 2 x≤b-1)
    (by omega : b-1<Q 2 (x-1))
  have hm := ht.le (by omega)
  have hv := Nat.lt_of_lt_of_le hg (Nat.mul_le_mul_left _ hm)
  have hv := Nat.lt_of_lt_of_le hv (Nat.mul_le_mul_right _ (by omega : b-1+1≤b+1))
  have hi := Nat.mul_lt_mul_of_pos_left hv hb
  have hu := Nat.mul_le_mul_right (a x) (Nat.le_of_lt hc)
  rw [quot] at hu
  have ha := term_mono (by omega : 3*(x/2)≤2*x)
  have hw := h.three (by omega : threshold (price (uniform b) b)≤x/2) (by omega)
  rw [price,Nat.mul_assoc,Nat.mul_assoc] at hw
  omega

end A211384Rounding
#print axioms A211384Rounding.WeakPeak.deleted
#print axioms A211384Rounding.WeakPeak.thin_top
#print axioms A211384Rounding.StrictBefore.endpoint
