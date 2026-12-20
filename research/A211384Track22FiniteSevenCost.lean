import A211384Track22OriginTriple
import A211384Track22FiniteSevenMinimum

/-!
# A product bound for the six remaining prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def SevenCover (b p r s t u w x : Nat) :=
  ∀ j, IsPrime j → j≠b → j∣x → j=p ∨ j=r ∨ j=s ∨ j=t ∨ j=u ∨ j=w

theorem SevenCover.cost (h : SevenCover b p r s t u w x) {i j : Nat}
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 1<u) (hw : 1<w) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v) (hy : x=w*y)
    (hb : IsPrime b) :
    K b x≤Q b i*Q b j*Q b k*Q b m*Q b v*Q b y := by
  have h₁ := Nat.pos_of_mul_pos_left (hi ▸ hx : 0<p*i)
  have h₂ := Nat.pos_of_mul_pos_left (hj ▸ hx : 0<r*j)
  have h₃ := Nat.pos_of_mul_pos_left (hk ▸ hx : 0<s*k)
  have h₄ := Nat.pos_of_mul_pos_left (hm ▸ hx : 0<t*m)
  have h₅ := Nat.pos_of_mul_pos_left (hv ▸ hx : 0<u*v)
  have h₆ := Nat.pos_of_mul_pos_left (hy ▸ hx : 0<w*y)
  have hb' := hb.large
  apply Nat.le_of_dvd (by repeat' first | apply Nat.mul_pos | apply q_pos | omega)
  apply Classical.byContradiction
  intro hh
  obtain ⟨d,y,hd,ho,hz,hn⟩ := factor_missing hb hx hh
  apply hn
  refine Nat.dvd_trans (residual_dvd ..) ?_
  rcases h d hd ho ⟨y,hz⟩ with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hi.symm.trans hz)]
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    exact Nat.dvd_mul_right ..
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hj.symm.trans hz)]
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    exact Nat.dvd_mul_left ..
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hk.symm.trans hz)]
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    exact Nat.dvd_mul_left ..
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hm.symm.trans hz)]
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    exact Nat.dvd_mul_left ..
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hv.symm.trans hz)]
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    exact Nat.dvd_mul_left ..
  · rw [←Nat.mul_left_cancel (by omega : 0<d) (hy.symm.trans hz)]
    exact Nat.dvd_mul_left ..

theorem SevenCover.modulus_bound (h : SevenCover b p r s t u w x)
    (hp : 1<p) (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 1<u) (hw : 1<w) (hx : 0<x)
    (hi : x=p*i) (hj : x=r*j) (hk : x=s*k) (hm : x=t*m) (hv : x=u*v) (hy : x=w*y)
    (hb : IsPrime b) :
    modulus (b*x)≤Q b i*Q b j*Q b k*Q b m*Q b v*Q b y*a x := by
  rw [←pitch hb.large hx]
  exact Nat.mul_le_mul_right _ (h.cost hp hr hs ht hu hw hx hi hj hk hm hv hy hb)

end A211384Rounding
#print axioms A211384Rounding.SevenCover.cost
#print axioms A211384Rounding.SevenCover.modulus_bound
