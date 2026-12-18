import A211384Track20Before

/-!
# The last divisor with excess, and simultaneous divisibility at all larger divisors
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
variable {c : ℕ}

theorem last_excess (hp : p.Prime) (hp₀ : 3≤p) (hd : d∣p-1)
    (hc : a (p*(p-1))=a (p-1)*(a p*c))
    (hh : a p*c< mult p d) :
    ∃ z k, d∣z ∧ z∣p-1 ∧ z<p-1 ∧ c<k ∧ mult p z=a p*k ∧
      ∀ q, 1<q → q*z∣p-1 → ∃ i, 0< i ∧ i≤ c ∧
        mult p (q*z)=a p*i ∧ k*mult q (p*z)=i*mult q z := by
  let S := (p-1).divisors.filter (fun x => d∣x ∧ a p*c< mult p x)
  have hd' : d∈S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,by omega⟩,dvd_refl _,hh⟩
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image id ⟨d,hd'⟩
  obtain ⟨hz₀,hz₁,hz₂⟩ := mem_filter.mp hz
  have hz' := (Nat.mem_divisors.mp hz₀).1
  have hl := Nat.le_of_dvd (by omega : 0<p-1) hz'
  have hz₃ := Nat.pos_of_dvd_of_pos hz' (show 0<p-1 by omega)
  obtain ⟨k,hk⟩ := multiple hp hp₀ hz'
  refine ⟨z,k,hz₁,hz',lt_of_le_of_ne hl ?_,Nat.lt_of_mul_lt_mul_left (hz₂.trans_eq hk),hk,?_⟩
  · intro h
    rw [h,endpoint hp hp₀ hc] at hz₂
    omega
  intro q hq h
  obtain ⟨i,hi⟩ := multiple hp hp₀ h
  have h₁ := mult_lower (by nlinarith : 0<q*z) p
  refine ⟨i,?_,?_,hi,?_⟩
  · by_contra! h'
    rw [hi,show i=0 by omega,mul_zero] at h₁
    omega
  · by_contra! h'
    have h₂ : q*z∈S := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,by omega⟩,
      hz₁.trans (dvd_mul_left ..),by rw [hi]; exact Nat.mul_lt_mul_of_pos_left h' (pos _ hp.pos)⟩
    have h₃ : q*z≤z := hmax _ h₂
    nlinarith
  apply Nat.eq_of_mul_eq_mul_left (pos p hp.pos)
  apply Nat.eq_of_mul_eq_mul_right (pos z hz₃)
  rw [←mul_assoc,←mul_assoc (a p),←hk,←hi,mul_right_comm,←mult_eq p z,
      mul_comm _ (mult q (p*z)),←mult_eq,mul_assoc,←mult_eq,←mult_eq,mul_left_comm q]

theorem simultaneous (hp : p.Prime) (hp₀ : 3≤p) (hd : d∣p-1)
    (ha : a (p^2)=a p^2) (hh : a p< mult p d) :
    ∃ z k, d∣z ∧ z∣p-1 ∧ z<p-1 ∧ 1<k ∧ mult p z=a p*k ∧
      ∀ q, 1<q → q*z∣p-1 → mult p (q*z)=a p ∧ k*mult q (p*z)=mult q z := by
  obtain ⟨z,k,hz,h,h',hk,ht,hs⟩ := last_excess (c:=1) hp hp₀ hd
    (by rw [mul_one,exact_start hp hp₀ ha]) (by rwa [mul_one])
  refine ⟨z,k,hz,h,h',hk,ht,fun q hq h₀ => ?_⟩
  obtain ⟨i,hi,hi',h₁,h₂⟩ := hs q hq h₀
  rw [show i=1 by omega,mul_one] at h₁
  rw [show i=1 by omega,one_mul] at h₂
  exact ⟨h₁,h₂⟩

end A211384Track20
#print axioms A211384Track20.last_excess
#print axioms A211384Track20.simultaneous
