import A211384Track22FiniteEqualSix

/-!
# Pairing the final two deletions for an odd least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def SixCover (b p r s t u x : Nat) :=
  ∀ j, IsPrime j → j≠b → j∣x → j=p ∨ j=r ∨ j=s ∨ j=t ∨ j=u

theorem SixCover.cost (h : SixCover b p r s t u x) {i j : Nat}
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 1<u) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hb : IsPrime b) :
    K b x≤Q b i*Q b j*Q b k*Q b m*Q b v := by
  have h₁ := Nat.pos_of_mul_pos_left (hi ▸ hx : 0<p*i)
  have h₂ := Nat.pos_of_mul_pos_left (hj ▸ hx : 0<r*j)
  have h₃ := Nat.pos_of_mul_pos_left (hk ▸ hx : 0<s*k)
  have h₄ := Nat.pos_of_mul_pos_left (hm ▸ hx : 0<t*m)
  have h₅ := Nat.pos_of_mul_pos_left (hv ▸ hx : 0<u*v)
  have hb' := hb.large
  apply Nat.le_of_dvd (by repeat' first | apply Nat.mul_pos | apply q_pos | omega)
  apply Classical.byContradiction
  intro hh
  obtain ⟨d,y,hd,ho,hz,hn⟩ := factor_missing hb hx hh
  apply hn
  refine Nat.dvd_trans (residual_dvd ..) ?_
  rcases h d hd ho ⟨y,hz⟩ with rfl|rfl|rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hi.symm.trans hz)]
    exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)))
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hj.symm.trans hz)]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_trans (Nat.dvd_mul_right ..)
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)))
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hk.symm.trans hz)]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..)
      (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hm.symm.trans hz)]
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)
  rw [←Nat.mul_left_cancel (by omega : 0<d) (hv.symm.trans hz)]
  exact Nat.dvd_mul_left ..

theorem SixCover.modulus_bound (h : SixCover b p r s t u x)
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 1<u) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v)
    (hb : IsPrime b) :
    modulus (b*x)≤Q b i*Q b j*Q b k*Q b m*Q b v*a x := by
  rw [←pitch hb.large hx]
  exact Nat.mul_le_mul_right _ (h.cost hp hr hs ht hu hx hi hj hk hm hv hb)

theorem Prior.six_odd_pair (h : Prior n) (hp : ¬2∣p) (hl : 3≤p) (hu : p<u)
    (hv : u<v) (hx : 0<x) (hn : p*(u*(v*x))≤n) :
    Q p (v*x)*Q p (u*x)*a (u*x)≤a (p*(u*(v*x))-1) := by
  have hx' := Nat.le_mul_of_pos_right v hx
  have hi := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hu
    (by omega : 0<v*x)) (by omega : 0<p)
  have ht := h.product (by omega : 0<p) (by omega : 0<p) (by omega : 1<v*x)
    (.inl hp) (by omega)
  rw [Nat.mul_assoc,quot]
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<v*x))
  rw [Nat.mul_right_comm,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.le_of_lt hv))))) (Nat.le_trans ht
    (Nat.mul_le_mul_right _ (term_mono (by omega))))

end A211384Rounding
#print axioms A211384Rounding.SixCover.cost
#print axioms A211384Rounding.SixCover.modulus_bound
#print axioms A211384Rounding.Prior.six_odd_pair
