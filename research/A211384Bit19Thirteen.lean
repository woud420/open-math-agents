import A211384Edge18Verified
import A211384Edge18Least

/-!
# Two successive applications of the short prime interval
-/
namespace A211384Bit19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

theorem twenty (hm : 600≤ m) (hn : 18*m≤5*n) : 20*a m < a n := by
  have ha := pos m (by omega)
  rcases le_total m (2^128) with ht|ht
  · have := A211384Universal.Budget.effective (m:=m) (z:=n) hm ht (by omega)
    omega
  by_contra! hb
  have h₀ := special_bound ht (by omega) hb
  obtain ⟨f,hf⟩ := short_primes (m:=m) (by norm_num at ht ⊢;omega) (k:=21) (by decide)
  let g : Fin 21 → ↥(special m n) := fun j =>
    ⟨f j,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hf j).2.1,by have := (hf j).2.2.1;omega⟩,
      (hf j).1,(hf j).2.2.2,by have := (hf j).2.2.1;omega⟩⟩
  have h₁ := Fintype.card_le_of_injective g (fun _ _ e => f.injective (congrArg Subtype.val e))
  rw [Fintype.card_fin,Fintype.card_coe] at h₁
  have h₂ := Nat.mul_le_mul_right (a m) h₁
  omega

theorem over400 (hm : 600≤ m) (hn : 13*m≤n) : 400*a m < a n := by
  have ha := twenty hm (by omega : 18*m≤5*((18*m+4)/5))
  have hb := twenty (by omega : 600≤(18*m+4)/5) (by omega : 18*((18*m+4)/5)≤5*n)
  omega

open A211384Universal.Budget

theorem no49 (hq : q.Prime) (hv : mult 2 (49*q)=2) (hw : 2< mult 2 (49*q-1)) : False := by
  have := hq.two_le
  have hd := low_double (by omega) hv
  have ht : TwoBases 7 q 7 := by simpa using raised (by decide : Nat.Prime 7) hq 1
  have hy := top_eq ht
  have hx := A211384Universal.Budget.top_dvd 7 q 7
  have hg : mult 7 7=100 := by
    unfold mult
    rw [←table_eq (7*7) (by decide) (by decide),←table_eq 7 (by decide) (by decide)]
    decide +kernel
  rw [hg] at hx
  rw [show 7*q*7=49*q by omega,show q*7=7*q by omega] at hy
  have hu := Nat.mul_le_mul_right (a (7*q)) (Nat.le_of_dvd (by decide : 0<100) hx)
  have hl := over400 (by omega : 600≤7*q) (by omega : 13*(7*q)≤2*(49*q))
  rw [mult_eq 2 (49*q),hv] at hl
  rcases (sharp_drop (by omega) hv hw).2 with ha|⟨ha,_⟩ <;> omega

end A211384Bit19
#print axioms A211384Bit19.twenty
#print axioms A211384Bit19.over400
#print axioms A211384Bit19.no49
