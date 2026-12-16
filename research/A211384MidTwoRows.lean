import A211384MidLongRows

/-!
# Two earlier doubling quotients at every even triple
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private theorem odd_slots (hq : 164≤q) :
    ∃ u v, 0<u ∧ ¬2∣u ∧ ¬2∣v ∧ 5*u≥q ∧ 15*u<4*q ∧ 3*v≥q ∧ 9*v<4*q ∧
      2*v≤3*u ∧ 100*u≤24*q := by
  refine ⟨2*((2*q+17)/18)+1,2*((q+2)/6)+1,?_⟩
  omega

private theorem two_links (hq : 164≤q) (hr : 1<r)
    (he : ¬Decrease (2*(2*q*r))) (hb : Bound (2*(2*q*r)) 2 q r G C) :
    ∃ u, 0<u ∧ 25*u ≤ 12*(q*r) ∧ G^3*a ((2*q-1)*r) ≤ C^3*a u := by
  obtain ⟨u,v,hu,ho,ho',h₁,h₂,h₃,h₄,h₅,h₆⟩ := odd_slots hq
  have hr' : 0<r := by omega
  have hh (y z : ℕ) (hy : 0<y) (ho : ¬2∣z) (hl : q≤y*z) (ht : 3*y*z<4*q) :
      G*a (3*z*r) ≤ C*a (2*z*r) := by
    have hz := Nat.pos_of_mul_pos_left ((show 0<q by omega).trans_le hl)
    apply interval he hb (by decide) hr hz (by decide) hy (.inr ho) (.inl (by decide)) _ _ hl
    · have h : z ≤ y*z := Nat.le_mul_of_pos_left z hy
      rw [mul_assoc 3] at ht
      rw [←mul_assoc 2,←mul_assoc 2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hr'
    rw [←mul_assoc 2,←mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right ht hr'
  have ha := hh 5 u (by decide) ho h₁ h₂
  have hc := hh 3 v (by decide) ho' h₃ h₄
  have hd := single he hb.symm (by omega) (by decide) hr (x:=2*q-1) (by omega)
    (.inl (by omega)) (by
      rw [←mul_assoc 2,←mul_assoc 2]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hr')
  have h₇ := (Nat.mul_le_mul_left G (increasing.monotone (Nat.mul_le_mul_right r h₃))).trans hc
  have h₈ := (Nat.mul_le_mul_left G (increasing.monotone (Nat.mul_le_mul_right r h₅))).trans ha
  refine ⟨2*u*r,by positivity,?_,?_⟩
  · rw [←mul_assoc 25,←mul_assoc 12]
    exact Nat.mul_le_mul_right _ (by omega)
  calc
    _ = G*(G*(G*a ((2*q-1)*r))) := by ring
    _ ≤ G*(G*(C*a (q*r))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd)
    _ = C*(G*(G*a (q*r))) := by ring
    _ ≤ C*(G*(C*a (2*v*r))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₇)
    _ = C*(C*(G*a (2*v*r))) := by ring
    _ ≤ C*(C*(C*a (2*u*r))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₈)
    _ = _ := by ring

private theorem bridge_double
    (hx : 1<x) (he : ¬Decrease (2*n)) (hs : u+2*x≤v) (ht : 2*v<2*n) :
    mult 2 x*a u ≤ a (2*v) := by
  let z := 2*((u+x)/(2*x))+1
  have hb : u≤z*x ∧ z*x≤u+2*x := by
    have hl := Nat.mul_div_le (u+x) (2*x)
    have hu' := Nat.lt_mul_div_succ (u+x) (show 0<2*x by omega)
    rw [mul_add,mul_one] at hu'
    rw [show z*x=2*x*((u+x)/(2*x))+x by unfold z;ring]
    omega
  have h₁ := mono_product he (by decide : 0<2) hx (show 0<z by unfold z;omega)
    (.inr (by unfold z;omega)) (by rw [mul_assoc];omega)
  exact (Nat.mul_le_mul h₁ (increasing.monotone hb.1)).trans
    (by rw [←mult_eq];exact increasing.monotone (by omega))


theorem two_rows (hq : 164≤q) (hr : 1<r)
    (he : ¬Decrease (2*(2*q*r))) (hb : Bound (2*(2*q*r)) 2 q r G C)
    (hg : 0<G) (hx : 1<x) (hy : 1<y)
    (hw : 110*x+55*y≤q*r) :
    G^3 * (mult 2 x*mult 2 y) < C^3 := by
  obtain ⟨u,hu,h₁,h₂⟩ := two_links hq hr he hb
  have h₃ := Nat.mul_le_mul_right r hq
  rw [mul_assoc 2] at he
  have h₄ : 2*(2*(u+2*x)+2*y)<(2*q-1)*r := by
    rw [Nat.sub_mul,mul_assoc 2,one_mul]
    omega
  have h₅ := bridge_double hx he (show u+2*x≤u+2*x from le_rfl) (by omega)
  have h₆ := bridge_double hy he (show 2*(u+2*x)+2*y≤2*(u+2*x)+2*y from le_rfl) (by omega)
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_assoc (G^3),mul_comm (mult 2 x),mul_assoc (mult 2 y)]
  exact (Nat.mul_lt_mul_of_pos_left (((Nat.mul_le_mul_left _ h₅).trans h₆).trans_lt
    (increasing h₄)) (pow_pos hg _)).trans_le h₂

theorem even_rows (hq : q.Prime) (hr : r.Prime)
    (hq₀ : 164≤q) (he : ¬Decrease (2*(2*q*r))) (hv : mult 2 (2*q*r)=2)
    (hx : 1<x) (hy : 1<y) (hw : 110*x+55*y≤q*r) :
    common 2 q r^3 * (mult 2 x*mult 2 y) < (2*cost 2 q r)^3 := by
  have hn := low_double ((show 7≤8 by decide).trans (eight Nat.prime_two hq hr)) hv
  exact two_rows hq₀ hr.one_lt he (charge Nat.prime_two hq hr he (by omega) hv)
    (common_pos (by decide) _ hr.pos) hx hy hw

end A211384Short.Mid
#print axioms A211384Short.Mid.two_rows
#print axioms A211384Short.Mid.even_rows
