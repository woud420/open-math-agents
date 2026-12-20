import A211384Track22FiniteReturnSmallSheet
import A211384Track22FiniteReturnSixfold

/-!
# Every multiplier from three to 37 gains from small bases to a sufficiently large index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.return_control (h : Prior n) (hy : 11≤y) (hn : 3*y≤n)
    (hd : 0<d) (hh : 4*d≤y+2) : Q 2 d≤Q 3 y := by
  have hl := quotient_spacing (by omega : 0<y) (by decide : 0<1) (by decide : 1≤3)
  have := q_pos (by decide : 0<1) (by omega : 0<y)
  exact (h.return_cap hy hn (by omega : 3≤Q 3 y) (Nat.le_refl _)).two d hd hh

theorem Prior.return_repeat (h : Prior n) (hu : 0<u) (ho : ¬2∣u)
    (hd : 1<d) (hy : 0<y) (hl : u^m*(y+d)≤p*y) (hn : p*y≤n) :
    Q u d^m≤Q p y := by
  obtain ⟨i,hi,ha,hb⟩ := ceil_mul (by omega : 0<d) hy
  have ht := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos hu)) hl
  apply Nat.le_of_mul_le_mul_right _ (positive hy)
  rw [quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono ha)) (Nat.le_trans
    (h.tri_repeat hu ho hd hi (Nat.lt_of_lt_of_le ht hn)) (term_mono ht.le))


private theorem return_chain (hx : 0<x) (hp : 0<p) (hv : p≤t) (hb : Q t x≤b)
    (hd : b≤Q u d) (hl : Q u d≤Q p y) : Q p x≤Q p y :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
    (quotient_spacing hx hp hv)) (Nat.le_trans hb (Nat.le_trans hd hl))


private theorem return_limit1 (hy : 2280≤y) : 3^1*(y+924)≤5*y := by
  rw [Nat.pow_one,Nat.mul_add,show 3*924=2772 by decide];omega
private theorem return_limit2 (hy : 2280≤y) : 5^1*(y+573)≤7*y := by
  rw [Nat.pow_one,Nat.mul_add,show 5*573=2865 by decide];omega
private theorem return_limit3 (hy : 2280≤y) : 3^2*(y+924)≤13*y := by
  rw [show 3^2=9 by decide,Nat.mul_add,show 9*924=8316 by decide];omega
private theorem return_limit4 (hy : 2280≤y) : 4*570≤y+2 := by
  rw [show 4*570=2280 by decide];omega

private theorem return_caseA (h : Prior n) (hy : 2280≤y) (hp : 3≤p) (hv : p≤4)
    (hn : p*y≤n) (hx : 0<x) (hl : x<70) : Q p x≤Q p y := by
  have hy₁ : 11≤y := Nat.le_trans (by decide : 11≤2280) hy
  have hh := h.return_control hy₁ (Nat.le_trans (Nat.mul_le_mul_right y hp) hn)
    (by decide : 0<570) (return_limit4 hy)
  exact return_chain hx (by omega) hv (return_small hx hl).2.1 return_points.1
    (Nat.le_trans hh (Nat.le_trans (Nat.le_add_right _ _)
      (quotient_spacing (by omega : 0<y) (by decide : 0<3) hp)))


private theorem return_early (h : Prior n) (hu : 0<u) (ho : ¬2∣u)
    (hd : 1<d) (hy : 0<y) (hl : u^m*(y+d)≤p*y) (hn : p*y≤n)
    (hx : 0<x) (hp : 0<p) (hv : p≤t) (hb : Q t x≤b^m)
    (hh : b≤Q u d) : Q p x≤Q p y :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
    (quotient_spacing hx hp hv)) (Nat.le_trans hb
      (Nat.le_trans (Nat.pow_le_pow_left hh m) (h.return_repeat hu ho hd hy hl hn)))

private theorem return_caseB (h : Prior n) (hy : 2280≤y) (hp : 5≤p) (hv : p≤6)
    (hn : p*y≤n) (hx : 0<x) (hl : x<70) : Q p x≤Q p y := by
  have hp₁ : 0<p := by omega
  refine return_early h (by decide : 0<3) (by decide)
    (by decide : 1<924) (by omega : 0<y) (m:=1)
    (Nat.le_trans (return_limit1 hy) (Nat.mul_le_mul_right y hp)) hn hx hp₁ hv ?_ return_points.2.2.1
  exact Nat.le_trans (return_small hx hl).2.2.1 (by decide)

private theorem return_caseC (h : Prior n) (hy : 2280≤y) (hp : 7≤p) (hv : p≤12)
    (hn : p*y≤n) (hx : 0<x) (hl : x<70) : Q p x≤Q p y := by
  have hp₁ : 0<p := by omega
  refine return_early h (by decide : 0<5) (by decide)
    (by decide : 1<573) (by omega : 0<y) (m:=1)
    (Nat.le_trans (return_limit2 hy) (Nat.mul_le_mul_right y hp)) hn hx hp₁ hv ?_ return_points.2.2.2
  exact Nat.le_trans (return_small hx hl).2.2.2.2.1 (by decide)

private theorem return_caseD (h : Prior n) (hy : 2280≤y) (hp : 13≤p) (hs : p≤37)
    (hn : p*y≤n) (hx : 0<x) (hl : x<70) : Q p x≤Q p y := by
  have hp₁ : 0<p := by omega
  refine return_early h (by decide : 0<3) (by decide)
    (by decide : 1<924) (by omega : 0<y) (m:=2)
    (Nat.le_trans (return_limit3 hy) (Nat.mul_le_mul_right y hp)) hn hx hp₁ hs (return_small hx hl).2.2.2.2.2 return_points.2.2.1

theorem Prior.return_near (h : Prior n) (hy : 2280≤y) (hp : 3≤p) (hs : p≤37)
    (hn : p*y≤n) (hx : 0<x) (hl : x<70) : Q p x≤Q p y := by
  by_cases hv : p≤4
  · exact return_caseA h hy hp hv hn hx hl
  by_cases hw : p≤6
  · exact return_caseB h hy (by omega) hw hn hx hl
  by_cases hw' : p≤12
  · exact return_caseC h hy (by omega) hw' hn hx hl
  exact return_caseD h hy (by omega) hs hn hx hl

end A211384Rounding
#print axioms A211384Rounding.Prior.return_control
#print axioms A211384Rounding.Prior.return_repeat
#print axioms A211384Rounding.Prior.return_near
