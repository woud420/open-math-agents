import A211384Track22FiniteSquareIntervals

/-!
# The first changed ratio forces a new binary subdivision
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

private theorem window_ratio_aux {A B X Y : Nat} (ht : y<x)
    (hu : Y≤X) (hv : x≤r) (hx : X*x=A) (hb : Y*y=B) :
    B≤r*(A-B) := by
  have ha := Nat.mul_le_mul hu (show y+1≤x from ht)
  rw [Nat.mul_succ,hx,hb] at ha
  have hw := Nat.mul_le_mul (by omega : Y≤A-B) (by omega : y≤r)
  rw [hb,Nat.mul_comm _ r] at hw
  exact hw

def windowTag (z d k i x : Nat) :=
  stationaryBits (meshCharge z d) (Q (k/i) (i*x))

theorem Peak.window_diff (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z<q)
    (hx : MeshWindow q z k x) (hy : MeshWindow q z k y) (hl : x≤y)
    (hi : 0 < i) (hd : i≤d) (hm : i∣k) (hu : 2*i≤k) (hv : Q i x≠Q i y) :
    ∃ j, 0<j ∧ j≤d ∧ j∣k ∧
      Q (k/j) (j*y)≤meshCharge z d*(Q (k/j) (j*x)-Q (k/j) (j*y)) := by
  have h₁ := h.pair.right.large
  have h₂ := hx.1
  have h₃ := h.window_order hz hb hs hf he hx hy hl hi hm
  have h₄ : Q k y≤Q k x := h.pack_reverse hz hb hs hf he hx.2.1 hy.2.2 hl hy.1
  have h₅ : Q (k/i) (i*x)*Q i x=Q k x := by
    rw [←q_mul hi (by omega : 0<x),Nat.div_mul_cancel hm]
  have h₆ : Q (k/i) (i*y)*Q i y=Q k y := by
    rw [←q_mul hi (by omega : 0<y),Nat.div_mul_cancel hm]
  rcases Nat.lt_or_gt_of_ne hv with h₇|h₇
  · refine ⟨i,hi,hd,hm,?_⟩
    have h₈ := Nat.mul_le_mul_left (Q (k/i) (i*y)) (show Q i x+1≤Q i y from h₇)
    rw [Nat.mul_succ,h₆] at h₈
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (h.window_cost hz hb hs hf hq hx hi hd hm hu))
    rw [Nat.mul_comm (Q i x),Nat.sub_mul,h₅]
    omega
  refine ⟨1,by decide,by omega,Nat.one_dvd _,?_⟩
  rw [Nat.div_one,Nat.one_mul,Nat.one_mul]
  exact window_ratio_aux h₇ h₃
    (h.window_cost hz hb hs hf hq hx hi hd hm hu) h₅ h₆

theorem Peak.window_distinct (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hx : MeshWindow q z k x) (hy : MeshWindow q z k y)
    (hu : MeshWindow q z k u) (hv : MeshWindow q z k v) (hl : u≤x) (hr : y≤v)
    (hi : 0 < i) (hm : i∣k)
    (ht : Q (k/i) (i*y)≤meshCharge z d*(Q (k/i) (i*x)-Q (k/i) (i*y))) :
    windowTag z d k i u≠windowTag z d k i v := by
  have h₁ := h.window_order hz hb hs hf he hu hx hl hi hm
  have h₂ := h.window_order hz hb hs hf he hy hv hr hi hm
  exact stationary_bits_ne (h.window_top hv hi hm).1 (Nat.le_trans h₂ (
    Nat.le_trans ht (Nat.mul_le_mul_left _ (by omega))))

end A211384Rounding
#print axioms A211384Rounding.Peak.window_diff
#print axioms A211384Rounding.Peak.window_distinct
