import A211384Track20BlockData

/-!
# A unit step at the half index requires at least three full exponent blocks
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
variable {e : ℕ}

theorem three_blocks (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e)
    (hx : a d=a (d-1)+1) : 3*e<k := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have hp₀ : 3≤p := by
    by_contra! hh
    have := Nat.pow_le_pow_left (show p≤2 by omega) 2
    omega
  have hs' : a (p^2)=r^k := by rwa [←hi]
  obtain ⟨_,_,f,i,hf,ho,h₀,ha',_,_,_,_⟩ :=
    before_square hp hp₀ hi hr hs' hu.2.2.2.2
  have hef : e=f := (pow_right_strictMono₀ hr.one_lt).injective (ha.symm.trans ha')
  subst f
  by_contra! hh
  have hk := (even_shape (by omega) (dvd_mul_right ..) hu.2.2.2.2 hr hs).2.1
  have ht : k/e=2 := by
    apply Nat.div_eq_of_lt_le <;> omega
  obtain ⟨B,h,hB,hz,hl,hb⟩ := block_data hu hp hi hr hs ha (j:=k%e) rfl
  have hg : a d-a (d-1)=1 := by omega
  rw [hg,mul_one] at hl
  rw [ht,show series (r^e) 2=r^e+1 by simp [series,sum_range_succ,add_comm]] at hb
  by_cases hh₀ : h=0
  · have h₁ : mult 2 (d-1)*(a d-a (d-1))≤a d := by
      rw [hg,mul_one,hl,hh₀,zero_mul,add_zero]
      have h₂ := Nat.pow_lt_pow_right hr.one_lt (Nat.mod_lt k hf)
      have h₃ : p<d := by nlinarith [Nat.sub_le (2*d) 1]
      have := increasing h₃
      omega
    obtain ⟨g,j,_,_,_,ha'',_,_,_,_,_,hv,_⟩ :=
      flat_test hp hp₀ hi hr hs' hu h₁ (by omega)
    have heg : e=g := (pow_right_strictMono₀ hr.one_lt).injective (ha.symm.trans ha'')
    subst g
    rw [hg,one_mul,ht] at hv
    have := Nat.le_of_dvd (by decide) hv
    have := hr.two_le
    omega
  exact short_block (one_lt_pow₀ hr.one_lt hf.ne')
    (pow_dvd_pow _ (Nat.mod_lt k hf).le) hB (by omega : 0<h)
    (hx.trans (congrArg (·+1) hz)) hl hb

theorem short_composite (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (2*d-1)=r^k) (ha : a p=r^e) (ht : k≤3*e) :
    ¬d.Prime ∧ 2≤a d-a (d-1) := by
  have hd : 26≤d := by by_contra! hh;exact bounded _ (by omega) hu
  have h₀ : a d≠a (d-1)+1 := fun h => ht.not_gt (three_blocks hu hp hi hr hs ha h)
  have := increasing (by omega : d-1<d)
  exact ⟨fun h => h₀ (OMA.A211384.prime_increment d (by omega) h),by omega⟩

end A211384Track20
#print axioms A211384Track20.three_blocks
#print axioms A211384Track20.short_composite
