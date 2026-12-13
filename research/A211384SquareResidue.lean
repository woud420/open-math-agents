import A211384SquareBound

/-! # Odd prime powers forced by divisors of the predecessor index -/

namespace A211384SquareBound
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

theorem odd_lift {p m q j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1)
    (hq : q.Prime) (ho : q ≠ 2) (hd : q ∣ a (p-1)) (hj : q^j ∣ a (p^2-1)) :
    q^j ∣ a (p-1)*m := by
  have : Fact q.Prime := ⟨hq⟩
  have hx : 1 < a p := hp.one_lt.trans_le (increasing.id_le p)
  have hy : 0 < a (p-1) := positive _ (by omega)
  have hm : m ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at he
    have hh := increasing (show p < p^2 by nlinarith)
    omega
  have hs : a p-1 = a (p-1) := by rw [OMA.A211384.prime_increment p hp3 hp,Nat.add_sub_cancel]
  have hn : ¬ q ∣ a p := by
    rw [OMA.A211384.prime_increment p hp3 hp,Nat.dvd_add_right hd]
    exact hq.not_dvd_one
  have hv : padicValNat q ((a p)^m-1) = padicValNat q (a p-1) + padicValNat q m := by
    simpa using padicValNat.pow_sub_pow (hq.odd_of_ne_two ho) hx (hs.symm ▸ hd : q ∣ a p-1) hn hm
  rw [← he,hu,Nat.add_sub_cancel,hs] at hv
  rw [padicValNat_dvd_iff_le (Nat.mul_ne_zero hy.ne' hm),padicValNat.mul hy.ne' hm,← hv]
  have h0 : 0 < a (p^2-1) := positive _ (by nlinarith [Nat.sub_add_cancel (show 1 ≤ p^2 by nlinarith)])
  exact (padicValNat_dvd_iff_le h0.ne').mp hj

theorem twenty_seven {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a (p^2) = (a p)^m) (hu : a (p^2) = a (p^2-1)+1) :
    27 ∣ a (p-1)*m := by
  have h2 : ¬ 2 ∣ p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have h3 : ¬ 3 ∣ p := by
    intro hh
    rcases (Nat.dvd_prime hp).mp hh with h|h <;> omega
  have h24 : 24 ∣ p^2-1 := by
    have table : ∀ i : Fin 24, ¬ 2 ∣ i.val → ¬ 3 ∣ i.val → i.val^2 % 24 = 1 := by decide
    have ht' : p^2 % 24 = 1 := by
      rw [Nat.pow_mod]
      exact table ⟨p%24, by omega⟩ (by change ¬ 2 ∣ p%24; omega)
        (by change ¬ 3 ∣ p%24; omega)
    omega
  have hd : 3 ∣ a (p-1) := (show 3 ∣ a 2 by decide).trans
    (term_dvd (show 2 ∣ p-1 by omega))
  exact odd_lift (j:=3) hp (by omega) he hu Nat.prime_three (by decide) hd
    ((show 3^3 ∣ a 24 by decide +kernel).trans (term_dvd h24))

theorem square_residue {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a (p^2) = (a p)^2) : a p % 54 = 1 := by
  have hu := A211384GapDescent.equality hp (by omega) he
  have hd := twenty_seven hp hp5 he hu
  have h2 : 2 ∣ a (p^2-1) := (show 2 ∣ a 4 by decide).trans (term_dvd (by
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
    refine ⟨u^2+u,?_⟩
    rw [hu,show (2*u+1)^2=4*(u^2+u)+1 by ring,Nat.add_sub_cancel]))
  have hodd : ¬2 ∣ a p := by
    intro h
    have := h.trans (dvd_pow_self (a p) (by decide : 2 ≠ 0))
    omega
  have := OMA.A211384.prime_increment p (by omega) hp
  omega

end A211384SquareBound
