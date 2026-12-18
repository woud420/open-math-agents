import A211384Track20Five

/-!
# A jump divisible by 64 eliminates a prime power total rise after a prime square
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
open A211384Greedy hiding rise
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Direct22
variable {e : ℕ}

theorem jump64 (hd : 26≤d) (hu : Bad (2*d)) (hp : p.Prime) (hi : 2*d-1=p^2)
    (hs : a (2*d-1)=2^k) :
    120∣2*(d-1) ∧ 64∣a (2*d-1)-a (2*(d-1)) ∧ 65≤rise d := by
  have hp' : 7≤p := by
    by_contra! h
    have := Nat.pow_le_pow_left (show p≤6 by omega) 2
    omega
  have h₀ := hu.2.2.2.2
  rw [hi] at hs h₀
  rw [show 2*d=p^2+1 by omega] at h₀
  have h₁ : 120∣2*(d-1) := by
    rw [show 2*(d-1)=p^2-1 by omega]
    exact square_index hp hp' h₀ hs
  have h₂ : 64∣a (2*(d-1)) := (show 64∣a 120 by
    rw [←table_eq _ (by decide) (by decide)]
    decide +kernel).trans (term_dvd h₁)
  have hk : 6≤k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<2) (show k≤5 by omega)
    have h₆ : p^2≤a (p^2) := increasing.id_le _
    rw [hs] at h₆
    omega
  have h₃ : 64∣a (2*d-1) := by rw [hi,hs];exact pow_dvd_pow 2 hk
  have h₄ := Nat.dvd_sub h₃ h₂
  have h₅ := increasing (show 2*(d-1)<2*d-1 by omega)
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h₅) h₄
  unfold rise
  exact ⟨h₁,h₄,by omega⟩

theorem no_three_power (hd : 26≤d) (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hr : r.Prime) (hs : a (2*d-1)=r^k) :
    rise d≠3^e := by
  intro ht
  obtain ⟨rfl,h,_⟩ := A211384Direct25.square hd hu hp hi hr hs ht
  have := (jump64 hd hu hp hi hs).2.2
  omega

theorem power_earlier (hd : 26≤d) (hn : ¬d.Prime) (hu : Bad (2*d)) (hp : p.Prime)
    (hi : 2*d-1=p^2) (hr : r.Prime) (hs : a (2*d-1)=r^k)
    (ht : rise d=mult 2 (d-1)) (hl : mult 2 (d-1)=q^e) (hq : q.Prime) :
    Earlier (2*d) := by
  by_contra he
  have hh := (A211384Direct25.power hd hn hu he ht hq hl).1
  exact no_three_power hd hu hp hi hr hs (e:=e) (by rw [ht,hl,hh])

end A211384Track20
#print axioms A211384Track20.jump64
#print axioms A211384Track20.no_three_power
#print axioms A211384Track20.power_earlier
