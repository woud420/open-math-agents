import A211384ExactQuarter
import A211384ExactDouble

/-!
# Dropping the doubling multiplier at p

For p=2q−1 write F=a(q−1), X=a(p), k=a(2p)/X and l=a(2p−2)/(X−1).
In both prime-term cases, X+1=(cF+1)(cF+2), for c=1,3 respectively.
Under the small-increase alternative at the half indices, k divides cF.
Consequently, writing cF=kZ and d=k−l>0 gives

    l ∣ (dZ+1)(dZ+2).

If the increment at 2p−1 does not exceed X then d≤2 and
k³ ≤ 14 (cF)². The multiplier at the earlier index q is of order F.
-/

namespace A211384ExactFall
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 2000000

private theorem divide {p q c k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 3 ≤ q) (hk : a (2*p)=k*a p)
    (hu : a ((q-1)*p) = c*a (q-1)*a p) :
    k ∣ c*a (q-1) := by
  have htwo : 2 ∣ q-1 := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega); omega
  have hd := term_dvd (Nat.mul_dvd_mul htwo (dvd_refl p))
  rw [hk,hu] at hd
  exact Nat.dvd_of_mul_dvd_mul_right (positive _ hp.pos) hd

theorem earlier {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 32 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hpr : (a q).Prime) (hk : a (2*p)=k*a p)
    (hsmall : a (q*(p-1)) ≤ a ((q-1)*p)+a (q-1)*a p) :
    ∃ c : ℕ, (c=1 ∨ c=3) ∧ k ∣ c*a (q-1) ∧
      a p+1 = (c*a (q-1)+1)*(c*a (q-1)+2) := by
  have hq' := OMA.A211384.prime_increment q (by omega) hq
  have hp' := OMA.A211384.prime_increment p (by omega) hp
  have hE := hq₀.trans (increasing.id_le q)
  have hodd : ¬2 ∣ a q := fun hd => by
    rcases (Nat.dvd_prime hpr).mp hd with h|h <;> omega
  rcases A211384OrderPair.square_pair hp hq hq₀ h hpr he with ⟨hl,hplus⟩|⟨hl,hplus⟩
  · rw [show a q-1=a (q-1) by omega] at hl
    have hu := (A211384ExactQuarter.first hp hq (by omega) h he hplus hodd hl hsmall).1
    refine ⟨1,Or.inl rfl,divide hp hq (by omega) hk (by simpa using hu),?_⟩
    rw [hp',hl,hq']; ring
  rw [show a q-1=a (q-1) by omega] at hl
  have hu := (A211384ExactQuarter.second hp hq (by omega) h he hplus hodd hl hsmall).1
  refine ⟨3,Or.inr rfl,divide hp hq (by omega) hk hu,?_⟩
  rw [hp',hl,hq']; ring

private theorem residue {k l Z : ℕ} (h : l < k)
    (hd : l ∣ (k*Z+1)*(k*Z+2)) :
    l ∣ ((k-l)*Z+1)*((k-l)*Z+2) := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  have h₀ := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at h₀
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h.le,
    ZMod.natCast_self,sub_zero,Nat.cast_ofNat]
  exact h₀

private theorem cubic {k l Z : ℕ} (h : l < k) (hZ : 0 < Z) (h₁ : k ≤ l+2)
    (hd : l ∣ (k*Z+1)*(k*Z+2)) :
    k^3 ≤ 14*(k*Z)^2 := by
  have h₂ := Nat.le_of_dvd (by positivity : 0 < ((k-l)*Z+1)*((k-l)*Z+2)) (residue h hd)
  have h₃ := Nat.mul_le_mul_right Z (show k-l ≤ 2 by omega)
  have h₄ := h₂.trans (Nat.mul_le_mul (show (k-l)*Z+1 ≤ 3*Z by omega)
    (show (k-l)*Z+2 ≤ 4*Z by omega))
  have h₅ := Nat.one_le_pow 2 Z hZ
  have h₆ : k ≤ 14*Z^2 := by nlinarith only [h₁,h₄,h₅]
  calc k^3 = k*k^2 := by ring
       _ ≤ 14*Z^2*k^2 := Nat.mul_le_mul_right _ h₆
       _ = _ := by ring

theorem fall {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq₀ : 32 ≤ q) (h : p+1=2*q) (he : a (p^2) = (a p)^2)
    (hpr : (a q).Prime) (hk : a (2*p)=k*a p)
    (hsmall : a (q*(p-1)) ≤ a ((q-1)*p)+a (q-1)*a p)
    (hj : A211384Jump.jump p ≤ a p) :
    k^3 ≤ 126*(a (q-1))^2 := by
  obtain ⟨c,hc,⟨Z,hZ⟩,hX⟩ := earlier hp hq hq₀ h he hpr hk hsmall
  obtain ⟨l,hl⟩ := term_dvd (dvd_mul_left (p-1) 2)
  rw [mul_comm _ l] at hl
  obtain ⟨_,_,_,hlt,_,hd,hw⟩ := A211384ExactDouble.pair hp (by omega) he hk hl
  rw [hX,hZ] at hd
  have h₀ := Nat.pos_of_mul_pos_left (show 0 < k*Z by
    rw [← hZ]
    exact Nat.mul_pos (by omega) (positive _ (by omega)))
  have h₁ := cubic hlt h₀ (by have := hw hj; omega) hd
  rw [← hZ] at h₁
  apply h₁.trans
  calc
    _ ≤ 14*(3*a (q-1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (show c ≤ 3 by omega)) _)
    _ = _ := by ring

end A211384ExactFall
