import A211384MidShare

/-!
# A chain of intervals from a variable denominator to three
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private def denom (k : ℕ) := 2*(2^k)+1

private def count (q d : ℕ) := (q+d-1)/d

private def stretch (p d : ℕ) := 2*p-2*d-1

private theorem count_ok {d : ℕ} (hd : 0<d) (hq : 0<q) :
    0<count q d ∧ q ≤ d * count q d ∧ d * count q d < q+d := by
  have ha := Nat.mul_div_le (q+d-1) d
  have hb := Nat.lt_mul_div_succ (q+d-1) hd
  rw [Nat.mul_add,mul_one] at hb
  have hc : q≤d*count q d := by unfold count; omega
  exact ⟨Nat.pos_of_mul_pos_left (hq.trans_le hc),hc,by unfold count; omega⟩

private theorem cap {d : ℕ} (hd : 0<d) (hp : 4*d^2≤p) (hq : p≤q) :
    stretch p d * d * count q d < 2*p*q := by
  have hp' : d<p := by nlinarith only [hd,hp]
  have he : stretch p d+2*d+1=2*p := by unfold stretch;omega
  have hc := (count_ok hd (by omega : 0<q)).2.2
  have ha := Nat.mul_le_mul_left (stretch p d) hc.le
  have hb := Nat.mul_le_mul_right d (show stretch p d ≤ 2*q by omega)
  rw [mul_add] at ha
  rw [mul_assoc,←he,add_mul,add_mul]
  nlinarith only [ha,hb,hd,hq,he]

private theorem step {d e : ℕ} (hd : 0<d) (hm : 2*d=e+1)
    (hp : 4*e^2≤p) (hq : p≤q) :
    p*count q d ≤ stretch p e * count q e := by
  have he : 0<e := by omega
  have hp' : e<p := by nlinarith only [he,hp]
  have hx : stretch p e+2*e+1=2*p := by unfold stretch; omega
  have ha := (count_ok hd (by omega : 0<q)).2.2
  have hb := (count_ok he (by omega : 0<q)).2.1
  have hc : e*d + (2*e+1)*d ≤ p := by nlinarith only [he,hm,hp]
  have hf : p*(e*d) + ((2*e+1)*d)*q ≤ p*q := by
    have hi := Nat.mul_le_mul_right q hc
    rw [add_mul] at hi
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_right (e*d) hq) _)
      (by rw [mul_comm q];exact hi)
  have hg : p*e*(q+d) ≤ stretch p e * d*q := by
    have hi : stretch p e * d + (2*e+1)*d = p*e+p := by
      rw [←add_mul,←add_assoc,hx,mul_comm 2 p,mul_assoc,hm,mul_add,mul_one]
    have hj := congrArg (·*q) hi
    rw [add_mul,add_mul (p*e) p q] at hj
    rw [mul_add,mul_assoc p e d]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hd he)
  calc
    _ = p*e*(d*count q d) := by ring
    _ ≤ p*e*(q+d) := Nat.mul_le_mul_left _ ha.le
    _ ≤ stretch p e*d*q := hg
    _ ≤ stretch p e*d*(e*count q e) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

private theorem special {d : ℕ} (hd : 0<d) (hp : 4*d^2≤p)
    (hq : p≤q) (ho : ¬2∣p) (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) :
    G*a (stretch p d*count q d*r) ≤ C*a (p*count q d*r) := by
  have hh := cap hd hp hq
  have hp' : d<p := by nlinarith only [hd,hp]
  have ha : 0<stretch p d := by unfold stretch;omega
  have hc := (count_ok hd (by omega : 0<q))
  have hx : ¬2∣stretch p d := by
    unfold stretch
    omega
  have hm : p*count q d < 2*p*q := by
    have hi : count q d < 2*q :=
      (Nat.le_mul_of_pos_left _ hd).trans_lt (hc.2.2.trans_le (by omega))
    rw [mul_comm 2 p,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hi (by omega)
  apply interval he hb (by omega) hr hc.1 ha hd (.inl ho) (.inl hx) _ _ hc.2.1
  · rw [←mul_assoc 2,←mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hm (by omega)
  rw [←mul_assoc 2,←mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right hh (by omega)

private theorem chain (hp : 4*(denom k)^2≤p)
    (hq : p≤q) (ho : ¬2∣p) (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) :
    G^(k+1)*a (stretch p 3*count q 3*r) ≤ C^(k+1)*a (p*count q (denom k)*r) := by
  induction k with
  | zero =>
    rw [zero_add,pow_one,pow_one]
    exact special (by decide : 0<3) hp hq ho hr he hb
  | succ k ih =>
    have hd : 0<denom k := by unfold denom;omega
    have hm : 2*denom k=denom (k+1)+1 := by unfold denom;rw [pow_succ];omega
    have hi := ih ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show denom k≤denom (k+1) by omega) 2)).trans hp)
    have hs := special (by omega : 0<denom (k+1)) hp hq ho hr he hb
    have hj := (Nat.mul_le_mul_left G (increasing.monotone
      (Nat.mul_le_mul_right r (step hd hm hp hq)))).trans hs
    rw [pow_succ',pow_succ C (k+1),mul_assoc,mul_assoc (C^(k+1))]
    apply (Nat.mul_le_mul_left G hi).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hj


theorem ceiling (hp : 4*(2*2^k+1)^2≤p)
    (hq : p≤q) (ho : ¬2∣p) (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) :
    ∃ u v, 0<u ∧ 2*2^k*u<p*q*r ∧ 3*(p*q*r)<5*v ∧ v<2*(p*q*r) ∧
      G^(k+1)*a v ≤ C^(k+1)*a u := by
  have hk : 0<(2:ℕ)^k := pow_pos (by decide) _
  have hd : 0<denom k := by unfold denom;omega
  have hp' : 36≤p := by nlinarith only [hk,hp]
  have hdq : 2*2^k*denom k ≤ q := by unfold denom;nlinarith only [hp,hq]
  have hq' : 0<q := by omega
  have hr' : 0<r := by omega
  have hc := count_ok hd hq'
  have ht := count_ok (show 0<3 by decide) hq'
  refine ⟨p*count q (denom k)*r,stretch p 3*count q 3*r,
    Nat.mul_pos (Nat.mul_pos (by omega) hc.1) hr',?_,?_,?_,chain hp hq ho hr he hb⟩
  · have hi : 2*2^k*count q (denom k) < q := by
      apply Nat.lt_of_mul_lt_mul_left (a:=denom k)
      rw [mul_left_comm]
      have hj := Nat.mul_lt_mul_of_pos_left hc.2.2 (show 0<2*2^k by omega)
      rw [mul_add] at hj
      apply hj.trans_le
      rw [show denom k*q=2*2^k*q+q by unfold denom;ring]
      exact Nat.add_le_add_left hdq _
    rw [←mul_assoc (2*2^k),mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hi (by omega)) hr'
  · have hi : 9*p < 5*stretch p 3 := by unfold stretch;omega
    have hj := (Nat.mul_le_mul_left (3*p) ht.2.1).trans_lt
      (show 3*p*(3*count q 3)<5*stretch p 3*count q 3 by
        rw [←mul_assoc,show 3*p*3=9*p by ring]
        exact Nat.mul_lt_mul_of_pos_right hi ht.1)
    convert Nat.mul_lt_mul_of_pos_right hj hr' using 1 <;> ring
  have hi := cap (show 0<3 by decide) hp' hq
  rw [←mul_assoc 2,←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (show 0<3 by decide))).trans_lt hi) hr'

end A211384Short.Mid
#print axioms A211384Short.Mid.ceiling
