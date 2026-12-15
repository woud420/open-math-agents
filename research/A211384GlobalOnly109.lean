import A211384GlobalEvenBound

/-!
# If the even neighbour contains 109 its cofactor is forced
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem guard109 : (allPrimes113.all fun p =>
    p==107 || p==109 || (0<654*p && 654*p≤2500000 && (table5 (654*p)).gcd 1547 != 1))=true :=
  by decide +kernel

private theorem sole109 {e : ℕ} (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a e).Coprime 1547) (ht : ¬107∣e) (hd : 6∣e) (hw : 109∣e) :
    ∃ j : ℕ, e=6*109^j := by
  have hv : 6*109∣e := (show Nat.Coprime 6 109 by decide).mul_dvd_of_dvd_of_dvd hd hw
  obtain ⟨r,hr⟩ := hv
  have hr' : 0<r := by omega
  obtain ⟨j,hj⟩ := forced_power (p:=109) hr' (by
    intro q hq hh
    have h₁ := hh.trans (show r∣e by rw [hr]; exact dvd_mul_left ..)
    have h₂ := allPrime113 ⟨q,Nat.lt_succ_of_le (hs q hq h₁)⟩ hq
    have h₃ := List.all_eq_true.mp guard109 q h₂
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h₃
    rcases h₃ with (rfl|h₃)|⟨⟨hl,hu⟩,hg⟩
    · exact False.elim (ht h₁)
    · exact h₃
    rw [table_eq _ hl hu] at hg
    have h₄ : 654*q∣e := by rw [hr];exact Nat.mul_dvd_mul_left _ hh
    exact False.elim (hg (ha.of_dvd_left (term_dvd h₄)).gcd_eq_one))
  exact ⟨j+1,by rw [hr,hj,pow_succ',mul_assoc]⟩

theorem exclude109 {e : ℕ} (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a e).Coprime 1547) (ht : ¬107∣e) (hd : 6∣e)
    (hv : e%5=2 ∨ e%5=3) : ¬109∣e := by
  intro hw
  obtain ⟨j,hj⟩ := sole109 he hs ha ht hd hw
  have h₁ := ((show 109^2 ≡ 1 [MOD 5] by decide).pow (j/2)).mul_left (109^(j%2))
  rw [one_pow,mul_one,←pow_mul,←pow_add,Nat.mod_add_div] at h₁
  have h₂ := h₁.mul_left 6
  rw [←hj] at h₂
  change e%5=6*109^(j%2)%5 at h₂
  rcases (by omega : j%2=0 ∨ j%2=1) with h|h <;> rw [h] at h₂ <;> norm_num at h₂ <;> omega

#print axioms exclude109
end A211384GreedyTable.Fifth
