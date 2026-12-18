import A211384Track20ShortSplit

/-!
# Controlling a strict drop when the exponent quotient is two
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {G h L W Y e : ℕ}

theorem strict_gap_bound (hr : r.Prime) (hG : G=r^k) (hH : 1<H)
    (hB : 3≤B) (hy : 0<Y) (hh : 0<h) (hw : H=G*W)
    (he : L*Y=G+1+h*((H-1)*B+Y)) (hl : L*B=G*(H+1)) :
    2*Y≤B → W*B<Y^2 ∧ B^2<G*Y ∧
      (B.gcd G)*W< B/(B.gcd G) ∧ B/(B.gcd G)<Y := by
  intro hb
  obtain ⟨D,C,hD,hC,hc,h₁,h₂,h₃⟩ := gap_residue hH hb hy hB hh hw he hl
  have hw₀ : 0<W := Nat.pos_of_mul_pos_left (by omega : 0<G*W)
  obtain ⟨_,_,h₄,h₅⟩ := gap_split hr hG (by omega) hw₀ hD hC hc hb hh h₁ h₂ h₃
  refine ⟨?_,((gap_bound hH hB hy hh hw he hl).2 hb).2,h₄,h₅⟩
  let A := B.gcd G
  calc
    W*B = A*W*(B/A) := by rw [mul_comm A,mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
    _ ≤ (B/A)^2 := by rw [sq];exact Nat.mul_le_mul_right _ h₄.le
    _ < Y^2 := Nat.pow_lt_pow_left h₅ (by decide)

theorem short_control (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e) (ht : k/e=2)
    (hv : mult 2 d< mult 2 (d-1)) :
    let Y := a d-a (d-1)
    let B := a (d-1)/a (p-1)
    let j := k%e
    B<2*Y^2 ∧ (2*Y≤B → r^(e-j)*B<Y^2 ∧ B^2<r^j*Y ∧
      B.gcd (r^j)*r^(e-j)< B/(B.gcd (r^j)) ∧ B/(B.gcd (r^j))<Y) := by
  intro Y B j
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ : 3≤p := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show p≤2 by omega) 2
    omega
  obtain ⟨he,_,_,_,_⟩ := common_test hu hp hi hr hs ha (one_dvd _) (one_dvd _)
  have hH := one_lt_pow₀ hr.one_lt he.ne'
  have hw : r^e=r^j*r^(e-j) := by rw [←pow_add,Nat.add_sub_of_le (Nat.mod_lt k he).le]
  have ht' := increasing (show d-1<d by omega)
  have hy : 0<Y := Nat.sub_pos_of_lt ht'
  obtain ⟨b,h,hB,hz,hl,hb⟩ := block_data hu hp hi hr hs ha (j:=j) rfl
  have hh : 0<h := by
    by_contra! h₀
    rw [show h=0 by omega,zero_mul,add_zero] at hl
    have h₁ := A211384Direct22.exact_rise (by omega) hu (half_control (by omega) hr hs)
      (by rw [hl];have h₂ := Nat.pow_lt_pow_right hr.one_lt (Nat.mod_lt k he)
          have h₃ : p<d := by nlinarith [Nat.sub_le (2*d) 1]
          have := increasing h₃
          unfold j;omega)
    exact hv.ne h₁.1.symm
  have h₀ : B=b := by
    unfold B
    rw [hz,show a (p-1)=r^e-1 by rw [←ha,OMA.A211384.prime_increment p hp₀ hp,
      Nat.add_sub_cancel],Nat.mul_div_cancel_left _ (by omega)]
  have hx : a d=(r^e-1)*b+Y := by rw [←hz];unfold Y;omega
  change mult 2 (d-1)*Y=r^j+1+h*a d at hl
  rw [hx] at hl
  rw [ht,show series (r^e) 2=r^e+1 by simp [series,sum_range_succ,add_comm]] at hb
  rw [h₀]
  exact ⟨(gap_bound hH hB hy hh hw hl hb).1,strict_gap_bound hr rfl hH hB hy hh hw hl hb⟩

end A211384Track20
#print axioms A211384Track20.strict_gap_bound
#print axioms A211384Track20.short_control
