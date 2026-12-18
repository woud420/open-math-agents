import A211384Track20Remainder

/-!
# A prime-power value at the prime square just before a unit step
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
variable {e j : ℕ}

theorem square_jump (hp : p.Prime) (hp₀ : 3≤p)
    (hr : r.Prime) (hs : a (p^2)=r^k) (hk : k%2=1)
    (he : 0<e) (he' : 2∣e) (ha : a p=r^e) :
    a (p^2)=a (p^2-1)+r^(k%e) := by
  have h₀ : 3≤p^2 := by nlinarith
  have h₁ := greedy _ h₀
  rw [square_modulus hp,ha,hs] at h₁
  have h₂ := increasing (show p^2-1<p^2 by omega)
  rw [hs] at h₂ ⊢
  apply residue_power hr he hk he' _ h₂ h₁
  rw [←ha,OMA.A211384.prime_increment p hp₀ hp,Nat.add_sub_cancel]
  exact term_dvd (by simpa using Nat.sub_dvd_pow_sub_pow p 1 2)

theorem before_square (hp : p.Prime) (hp₀ : 3≤p) (hx : 2*d-1=p^2)
    (hr : r.Prime) (hs : a (p^2)=r^k) (hu : a (2*d)=a (2*d-1)+1) :
    r%3=2 ∧ k%2=1 ∧
    ∃ e j, 0<e ∧ 2∣e ∧ 2*e<k ∧ a p=r^e ∧ j=k%e ∧ j%2=1 ∧
      a (p^2)=a (p^2-1)+r^j ∧ a (2*d)=a (2*(d-1))+(r^j+1) := by
  have hd : 5≤2*d := by nlinarith [Nat.sub_le (2*d) 1]
  have hp₁ : p∣2*d-1 := by rw [hx];exact dvd_pow_self _ (by decide)
  have hs' : a (2*d-1)=r^k := by rw [hx,hs]
  obtain ⟨hb,hk,_,_,h⟩ := even_shape (by omega) (dvd_mul_right ..) hu hr hs'
  obtain ⟨i,hi,_,ha⟩ := h _ hp hp₁
  have hm := (stronger hd hu hr hs' hp hp₁ (hx.trans (sq p)) |>.2.2 hp).1
  have hh := Nat.mul_le_mul_right (a p) hm
  rw [←mult_eq,←sq,hs,ha,←pow_succ',←pow_add] at hh
  have ht := (Nat.pow_le_pow_iff_right hr.one_lt).mp hh
  have hj := square_jump hp hp₀ hr hs hk (by omega : 0<2*i) (dvd_mul_right ..) ha
  refine ⟨hb,hk,2*i,k%(2*i),by omega,dvd_mul_right ..,by omega,ha,rfl,
    (Nat.mod_mod_of_dvd k (dvd_mul_right 2 i)).trans hk,hj,?_⟩
  rw [hu,hx,hj,show 2*(d-1)=p^2-1 by omega,add_assoc]

theorem shifted_half (hp : p.Prime) (hp₀ : 3≤p) (hx : 2*d-1=p^2) :
    p-1∣d-1 ∧ p+1∣d-1 := by
  have h := hp.eq_two_or_odd
  obtain ⟨i,hi⟩ := (show 2∣p-1 by omega)
  obtain ⟨j,hj⟩ := (show 2∣p+1 by omega)
  have h₀ : p-1+1=p := by omega
  have h₁ : (p-1)*(p+1)+1=p^2 := by nlinarith
  have h₂ : (p-1)*(p+1)=2*(d-1) := by omega
  constructor
  · rw [hj,mul_left_comm] at h₂
    exact ⟨j,by omega⟩
  rw [mul_comm,hi,mul_left_comm] at h₂
  exact ⟨i,by omega⟩

end A211384Track20
#print axioms A211384Track20.square_jump
#print axioms A211384Track20.before_square
#print axioms A211384Track20.shifted_half
