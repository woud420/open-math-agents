import A211384MidShare

/-!
# Four intervals covering a ninefold dilation at triples with first prime three
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private theorem triple_slots (hq : 4074≤q) :
    ∃ u v w, 0<u ∧ q≤14*u ∧ 70*u<6*q ∧ q≤9*v ∧ 45*v<6*q ∧
      q≤5*w ∧ 25*w<6*q ∧ 3*v≤5*u ∧ 3*w≤5*v ∧
      9*(300*3*u+q)<300*(2*q-1) := by
  refine ⟨(728*q)/10000,(1208*q)/10000,(2005*q)/10000,?_⟩
  omega

private theorem link (hq : 4074≤q) (hr : 1<r)
    (he : ¬Decrease (2*(3*q*r))) (hb : Bound (2*(3*q*r)) 3 q r G C)
    (hy : 0<y) (hl : q≤y*x) (hu : 5*y*x<6*q) :
    G*a (5*x*r) ≤ C*a (3*x*r) := by
  have hx := Nat.pos_of_mul_pos_left ((show 0<q by omega).trans_le hl)
  apply interval he hb (by decide) hr hx (by decide) hy (.inl (by decide)) (.inl (by decide)) _ _ hl
  · have h : x≤y*x := Nat.le_mul_of_pos_left _ hy
    rw [mul_assoc 5] at hu
    rw [←mul_assoc 2,←mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rw [←mul_assoc 2,←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right hu (by omega)

private theorem four_links (hq : 4074≤q) (hr : 1<r)
    (he : ¬Decrease (2*(3*q*r))) (hb : Bound (2*(3*q*r)) 3 q r G C) :
    ∃ u, 0<u ∧ 9*(300*u+q*r)<300*((2*q-1)*r) ∧
      G^4*a ((2*q-1)*r) ≤ C^4*a u := by
  obtain ⟨u,v,w,hu,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := triple_slots hq
  have hr' : 0<r := by omega
  have ha := link hq hr he hb (by decide : 0<14) h₁ h₂
  have hc := link hq hr he hb (by decide : 0<9) h₃ h₄
  have hd := link hq hr he hb (by decide : 0<5) h₅ h₆
  have hf := single he hb.symm (by omega) (by decide) hr (x:=2*q-1) (by omega)
    (.inl (by omega)) (by
      rw [←mul_assoc 2,←mul_assoc 2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hr')
  have hx := (Nat.mul_le_mul_left G (increasing.monotone (Nat.mul_le_mul_right r h₅))).trans hd
  have hy := (Nat.mul_le_mul_left G (increasing.monotone (Nat.mul_le_mul_right r h₈))).trans hc
  have hz := (Nat.mul_le_mul_left G (increasing.monotone (Nat.mul_le_mul_right r h₇))).trans ha
  refine ⟨3*u*r,by positivity,?_,?_⟩
  · convert Nat.mul_lt_mul_of_pos_right h₉ hr' using 1 <;> ring
  calc
    _ = G*(G*(G*(G*a ((2*q-1)*r)))) := by ring
    _ ≤ G*(G*(G*(C*a (q*r)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf))
    _ = C*(G*(G*(G*a (q*r)))) := by ring
    _ ≤ C*(G*(G*(C*a (3*w*r)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hx))
    _ = C*(C*(G*(G*a (3*w*r)))) := by ring
    _ ≤ C*(C*(G*(C*a (3*v*r)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy))
    _ = C*(C*(C*(G*a (3*v*r)))) := by ring
    _ ≤ C*(C*(C*(C*a (3*u*r)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz))
    _ = _ := by ring

theorem nine_bound (hq : 4074≤q) (hr : 1<r)
    (he : ¬Decrease (2*(3*q*r))) (hb : Bound (2*(3*q*r)) 3 q r G C)
    (hg : 0<G) (hx : 1<x) (hs : 300*x≤q*r) :
    G^4 * mult 9 x < C^4 := by
  obtain ⟨u,hu,h₁,h₂⟩ := four_links hq hr he hb
  let z := u/x+1
  have hz : 0<z := Nat.succ_pos _
  have h₃ : u≤z*x ∧ z*x≤u+x := by
    have hl := Nat.mul_div_le u x
    have ht := Nat.lt_mul_div_succ u (show 0<x by omega)
    rw [mul_add,mul_one] at ht
    rw [show z*x=x*(u/x)+x by unfold z;ring]
    omega
  have h₄ : 9*(z*x)<(2*q-1)*r := by
    apply Nat.lt_of_mul_lt_mul_left (a:=300)
    rw [mul_left_comm 300]
    omega
  have h₅ : (2*q-1)*r<2*(3*q*r) := by
    rw [←mul_assoc 2,←mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h₆ := mono_product he (by decide : 0<9) hx hz (.inl (by decide))
    (by rw [mul_assoc];exact h₄.trans h₅)
  have h₇ := Nat.mul_le_mul h₆ (increasing.monotone h₃.1)
  rw [←mult_eq] at h₇
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (h₇.trans_lt (increasing h₄)) (pow_pos hg _)).trans_le h₂

end A211384Short.Mid
#print axioms A211384Short.Mid.nine_bound
