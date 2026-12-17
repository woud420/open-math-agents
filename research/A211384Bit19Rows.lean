import A211384Bit19Quadratic

/-!
# Strict quadratic growth at every drop to two
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem dilate (h : Four) (hs : Six) (hm : 0< m) (hd : 2500000<p*m) (hp : p.Prime) :
    4*p^2 < mult 2 (p*m)*mult p m := by
  by_cases hl : 22≤p
  · exact big_factor h hm (by omega) hl
  have he := Nat.mul_le_mul_right m (show p≤21 by omega)
  have ht := small_prime h hs (by omega : 600≤ m) hp (by omega)
  rw [mult_eq 2 (p*m), mult_eq p m, ←mul_assoc] at ht
  exact lt_of_mul_lt_mul_right ht (Nat.zero_le _)

theorem strict_row (h : Four) (hs : Six) (hd : 7≤d) (hv : mult 2 d=2)
    (hp : p∈d.primeFactors) : 2*p^2 < mult p (d/p) := by
  have hm := row_pos hp
  have he := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have hh := dilate (p:=p) h hs hm (by rw [he]; exact low_double hd hv) (Nat.prime_of_mem_primeFactors hp)
  rw [he,hv] at hh
  omega

theorem drop_M (h : Four) (hs : Six) (hd : 7≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) : p^2*a (d/p) < M d := by
  have hg := low_double hd hv
  have hh := Nat.mul_lt_mul_of_pos_right (strict_row h hs hd hv hp) (pos _ (row_pos hp))
  rw [←mult_eq,Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp),mul_assoc] at hh
  rcases (sharp_drop (by omega) hv hw).2 with he | ⟨he,_⟩ <;> omega

theorem recovered (h : Four) (hs : Six) (hd : 7≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) (ha : a d=B*M d) (j : ℕ) :
    p^2 < AnyJump.lowerTerms p (d/p) 2 2 B j := by
  have ht := strict_row h hs hd hv hp
  have hg := low_double hd hv
  have hb : B≤2 := by
    have hh := pos d (by omega)
    have hm : 0<M d := Nat.pos_of_mul_pos_left (by rwa [←ha] : 0<B*M d)
    apply Nat.le_of_mul_le_mul_right _ hm
    rcases (sharp_drop (by omega) hv hw).2 with he | ⟨he,_⟩ <;> omega
  rw [row_exact hd hp (by decide : 0<2) ha hv j] at ht
  exact lt_of_mul_lt_mul_left (ht.trans_le (Nat.mul_le_mul_right _ hb)) (Nat.zero_le _)

end A211384Bit19
#print axioms A211384Bit19.dilate
#print axioms A211384Bit19.strict_row
#print axioms A211384Bit19.drop_M
#print axioms A211384Bit19.recovered
