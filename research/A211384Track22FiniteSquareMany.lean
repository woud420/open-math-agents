import A211384Track22FiniteSquareBinomial

/-!
# Many simultaneous equalities at interior primes

Choose the upper half of the final q-block so that the preceding
multiple still lies in the block for every selected prime. We may
require all multipliers to be divisible by a prescribed integer d.
-/
namespace A211384Rounding

open Finset

variable {x y z i j d b c k m p q u v t r n w s : Nat}

private theorem choose_wide (hd : 0<d) (hq : 6*d≤q) (hz : 2^(24*d+1)≤z) :
    2^(8*q)≤((q*z-1)/d).choose (q/(2*d)) := by
  let k := q/(2*d)
  let n := (q*z-1)/d
  have h₀ : k*(2*d)≤q := Nat.div_mul_le_self ..
  have h₁ : q<(k+1)*(2*d) := by rw [Nat.mul_comm];exact Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.succ_mul] at h₁
  have h₂ : (2^(24*d)*k+k)*d≤q*z := by
    rw [Nat.add_mul,Nat.mul_assoc]
    rw [Nat.pow_succ] at hz
    have hi := Nat.mul_le_mul_right q hz
    rw [Nat.mul_comm z, Nat.mul_assoc] at hi
    have ht := Nat.le_mul_of_pos_left (k*d) (Nat.pow_pos (by decide : 0<2) (n:=24*d))
    rw [←Nat.mul_assoc k,Nat.mul_comm k 2,Nat.mul_assoc] at h₀
    have hh := Nat.mul_le_mul_left (2^(24*d)) (by omega : k*d+k*d≤2*q)
    rw [Nat.mul_add] at hh
    omega
  have h₃ : 2^(24*d)*k+k≤n+1 := by
    have hi : q*z-1<(n+1)*d := by rw [Nat.mul_comm (n+1)];exact Nat.lt_mul_div_succ _ hd
    exact Nat.le_of_mul_le_mul_right (by omega) hd
  have ha := Nat.pow_le_pow_left (by omega : 2^(24*d)*k≤n+1-k) k
  rw [Nat.mul_pow,←Nat.pow_mul] at ha
  have hh := Nat.pow_sub_le_descFactorial n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  have ht := Nat.mul_le_mul_right (n.choose k) (Nat.factorial_le_pow k)
  have hl := Nat.le_trans ha (Nat.le_trans hh ht)
  rw [Nat.mul_comm] at hl
  have hv : 0<k := by
    apply Nat.div_pos <;> omega
  have hw := Nat.le_of_mul_le_mul_left hl (Nat.pow_pos hv)
  apply Nat.le_trans _ hw
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc,Nat.mul_comm d k]
  rw [←Nat.mul_assoc k,Nat.mul_comm k 2,Nat.mul_assoc] at h₁
  omega

private theorem choose_inside (hd : 0<d) (hq : 6*d≤q) (hz : z≤q) (hl : 1<z)
    (hp : p∈(((q*z-1)/d).choose (q/(2*d))).primeFactors) (he : 2*q<p) :
    ∃ k, d∣k ∧ 0<k ∧ 2*k<z ∧ q*(z-1)≤k*(p-1) ∧ k*p<q*z := by
  obtain ⟨ht,hd',_⟩ := Nat.mem_primeFactors.mp hp
  have hw := Nat.dvd_mul_left_of_dvd hd' (q/(2*d)).factorial
  rw [←Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range] at hw
  obtain ⟨i,hi,⟨k,hk⟩⟩ := ((Nat.prime_iff.mp ht).dvd_finsetProd_iff _).mp hw
  rw [mem_range] at hi
  have hu := Nat.le_mul_of_pos_right q (by omega : 0<z)
  have h₁ := Nat.mul_le_mul_right (2*d) hi
  have h₂ := Nat.le_trans h₁ (Nat.div_mul_le_self ..)
  rw [Nat.mul_left_comm,Nat.succ_mul i] at h₂
  have h₃ := Nat.div_mul_le_self (q*z-1) d
  have h₄ := Nat.lt_mul_div_succ (q*z-1) hd
  rw [Nat.mul_succ,Nat.mul_comm d] at h₄
  have h₅ := congrArg (· * d) hk
  rw [Nat.sub_mul,show p*k*d=k*d*p by ac_rfl] at h₅
  have hv : 0<k*d := Nat.pos_of_mul_pos_right (by omega : 0<k*d*p)
  have hh := Nat.mul_lt_mul_of_pos_left he hv
  rw [Nat.mul_left_comm] at hh
  have hy : 2*(k*d)<z := by
    apply Nat.lt_of_mul_lt_mul_left (a:=q)
    rw [Nat.mul_comm q,Nat.mul_assoc]
    omega
  exact ⟨k*d,Nat.dvd_mul_left ..,hv,hy,
    by rw [Nat.mul_sub,Nat.mul_one,Nat.mul_sub,Nat.mul_one];omega,by omega⟩

def stationaryPrimes (q z d : Nat) :=
  (((q*z-1)/d).choose (q/(2*d))).primeFactors.filter (fun p=>2*q<p)

theorem Peak.pack_stationary_many (h : Peak 2 q z) (hd : 0<d) (hz : 2^(24*d+1)≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (he : Q 2 (z-1)≤Q 2 z) (hq : z^7≤q) :
    q≤(Nat.log 2 q+1)*(stationaryPrimes q z d).card ∧
    ∀ p∈stationaryPrimes q z d, IsPrime p ∧ 2*q<p ∧
      ∃ k, d∣k ∧ 0<k ∧ 2*k<z ∧ q*(z-1)≤k*(p-1) ∧ k*p<q*z ∧
        Q k (p-1)=Q k p ∧ a (k*(p-1))+Q k p=a (k*p) ∧ a k∣Q k p := by
  have hr := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 25≤24*d+1)) hz
  have hl := Nat.le_trans (Nat.pow_le_pow_right (by omega : 0<z) (by decide : 2≤7)) hq
  have hm := Nat.le_trans (Nat.pow_le_pow_left hr 2) hl
  rw [Nat.pow_two] at hl
  have hu := Nat.le_mul_of_pos_right z (by omega : 0<z)
  have hv := Nat.le_mul_of_pos_right q (by omega : 0<z)
  have hh := Nat.lt_two_pow_self (n:=24*d+1)
  have h₀ : 0<q/(2*d) := Nat.div_pos (by omega) (by omega)
  have h₁ : q/(2*d)≤(q*z-1)/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    have h₂ := Nat.div_mul_le_self q (2*d)
    rw [Nat.mul_left_comm] at h₂
    omega
  have h₂ := Nat.div_le_self (q*z-1) d
  refine ⟨choose_many (by omega : 0<(q*z-1)/d) h₁ (by omega) hl
    (by omega) (choose_wide hd (by omega) hz),?_⟩
  intro p hp
  obtain ⟨ht,hd'⟩ := mem_filter.mp hp
  have hi := prime_iff.mpr (Nat.mem_primeFactors.mp ht).1
  obtain ⟨k,hk',hk,hr,hx,hy⟩ := choose_inside hd (by omega) (by omega : z≤q) (by omega) ht hd'
  exact ⟨hi,hd',k,hk',hk,hr,hx,hy,h.pack_prime_stationary (by omega) hb hs hf he hq hi (by omega) hx hy⟩

end A211384Rounding
#print axioms A211384Rounding.Peak.pack_stationary_many
