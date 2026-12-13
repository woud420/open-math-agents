import A211384BoxColor
import A211384ShiftInterval

/-!
# Disjoint intervals from retained primes

Fix the least retained prime i above n, and vary the retained prime
j>i below 2n. The intervals [(i−1)j,i(j−1)] are pairwise disjoint.
If a(4n²)≤L a(n)², the shifted square bound makes the width exceed
L a(2n) for every j a sufficient distance above i. A change of the
integral product multiplier then costs more than a(n)².
-/

namespace A211384Color
open Filter Finset SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1200000
set_option exponentiation.threshold 2000

private theorem change_multiplier {X Y A B C D F L : ℕ} (hx : 0<X) (hy : X≤Y)
    (hu : F ≤ X*Y) (ha : A=X*(Y+1)*C) (hb : B=(X+1)*Y*D)
    (hf : B≤L*F) (hlarge : L*Y < B-A) :
    F ≤ B-A := by
  have hy₀ : 0<Y := hx.trans_le hy
  have hd : D ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos X) hy₀)
    rw [←hb,mul_comm _ L]
    exact hf.trans (Nat.mul_le_mul_left _
      (hu.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))))
  have hcd : C < D := by
    by_contra! hn
    have h₀ := (Nat.mul_le_mul_left (X*(Y+1)) hn).trans ha.symm.le
    have he : B≤A+L*Y := by
      have he : B+X*D=X*(Y+1)*D+D*Y := by rw [hb];ring
      have h₁ := Nat.mul_le_mul_right Y hd
      omega
    omega
  have h₁ := Nat.mul_le_mul_left (X*(Y+1)) (show C+1≤D by omega)
  rw [Nat.mul_succ,←ha] at h₁
  have h₂ : X*(Y+1) ≤ (X+1)*Y := by rw [Nat.mul_succ,Nat.succ_mul];omega
  have h₃ := Nat.mul_le_mul_right D h₂
  have h₅ : X*Y ≤ X*(Y+1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  omega

theorem width {p i j L : ℕ} (_hp : 3 ≤ p) (hi : p<2*i) (hj : j < p) (hij : i < j)
    (hi' : i.Prime) (hj' : j.Prime) (h₃ : 3 ≤ i)
    (h₁ : (a (i-1)).Coprime (a j)) (h₂ : (a (j-1)).Coprime (a i))
    (hA : a (p^2) ≤ L * a (p/2)^2)
    (hw : L*a p < a (i*(j-1))-a ((i-1)*j)) :
    a (p/2)^2 ≤ a (i*(j-1))-a ((i-1)*j) := by
  obtain ⟨C,hC⟩ := h₁.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right (i-1) j))
    (term_dvd (dvd_mul_left ..))
  obtain ⟨D,hD⟩ := h₂.symm.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right i (j-1)))
    (term_dvd (dvd_mul_left ..))
  rw [OMA.A211384.prime_increment _ (by omega) hj'] at hC
  rw [OMA.A211384.prime_increment _ h₃ hi'] at hD
  have hx : 0 < a (i-1) := (Nat.zero_le _).trans_lt (increasing (by omega : 0 < i-1))
  have hxy := increasing.monotone (show i-1≤j-1 by omega)
  have hu : a (p/2)^2 ≤ a (i-1)*a (j-1) := by
    rw [sq]
    exact Nat.mul_le_mul (increasing.monotone (by omega)) (increasing.monotone (by omega))
  apply change_multiplier hx hxy hu hC hD
  · exact (increasing.monotone (by rw [sq];exact Nat.mul_le_mul (by omega) (by omega))).trans hA
  exact (Nat.mul_le_mul_left L (increasing.monotone (by omega : j-1≤p))).trans_lt hw

theorem cost :
    ∀ᶠ p : ℕ in atTop, ∀ Q L i j : ℕ, 4≤Q → Q^1601 ≤ p → L ≤ p →
      p<2*i → j < p → i < j → p ≤ 2*Q*(j-i) → i.Prime → j.Prime →
      (a (i-1)).Coprime (a j) → (a (j-1)).Coprime (a i) →
      a (p^2) ≤ L * a (p/2)^2 →
      a (p/2)^2 ≤ a (i*(j-1))-a ((i-1)*j) := by
  filter_upwards [A211384Shift.polynomial_interval 1,eventually_ge_atTop 10]
    with p h hp Q L i j hq hq' hl hi hj hij hsize hi' hj' h₁ h₂ ha
  have hs : p^2 ≤ Q*(i*(j-1)+1) := by
    exact (show p^2 ≤ (2*i)*(2*(j-1)) by
      rw [sq];exact Nat.mul_le_mul (by omega) (by omega)).trans
      (by rw [show (2*i)*(2*(j-1))=4*(i*(j-1)) by ring]
          exact Nat.mul_le_mul hq (Nat.le_succ _))
  have ht : i*(j-1) < p^2 := by rw [sq];exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hg := h Q _ _ (by omega) hq' hs ht hsize
  rw [pow_one,show i*(j-1)-(j-i)=(i-1)*j by
    rw [Nat.mul_sub,Nat.sub_mul,one_mul,mul_one]
    have := Nat.le_mul_of_pos_left j (by omega : 0 < i)
    omega] at hg
  have hd : a (i*(j-1)) ≤ (p*a p)^2 := by
    rw [mul_pow]
    exact ((increasing ht).le.trans ha).trans (Nat.mul_le_mul
      (hl.trans (Nat.le_self_pow (by decide) _))
      (Nat.pow_le_pow_left (increasing.monotone (by omega)) _))
  exact width (by omega) hi hj hij hi' hj' (by omega) h₁ h₂ ha
    ((Nat.mul_le_mul_right _ hl).trans_lt (hg.resolve_left hd.not_gt))

theorem sum_cost {p B i : ℕ} (hp : p<2*i) (hip : i < p) {T : Finset ℕ}
    (hs : ∀ j ∈ T, i < j ∧ j < p ∧ B ≤ a (i*(j-1))-a ((i-1)*j)) :
    #T * B ≤ a (p^2) := by
  suffices ∀ r : ℕ, i ≤ r → (∀ j ∈ T, j≤r) → #T * B ≤ a (i*(r-1)) by
    exact (this p (by omega) (fun j hj => (hs j hj).2.1.le)).trans
      (increasing.monotone (by rw [sq];exact Nat.mul_le_mul (by omega) (by omega)))
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro r hr hr'
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,zero_mul];exact Nat.zero_le _
    let j := T.max' h
    have hj : j ∈ T := max'_mem T h
    obtain ⟨hij,hjp,hcost⟩ := hs j hj
    have h₁ := ih (T.erase j) (erase_ssubset hj)
      (fun t ht => hs t (mem_erase.mp ht).2) (j-1) (by omega) (by
        intro t ht
        obtain ⟨hne,ht⟩ := mem_erase.mp ht
        have := le_max' T t ht
        change t ≤ j at this
        omega)
    have h₂ : i*(j-1-1) ≤ (i-1)*j := by
      rw [Nat.sub_mul,one_mul,show j-1-1=j-2 by omega,Nat.mul_sub]
      omega
    have h₃ := h₁.trans (increasing.monotone h₂)
    have h₄ := increasing.monotone (Nat.mul_le_mul_left i
      (by have := hr' j hj;omega : j-1 ≤ r-1))
    have h₅ : (i-1)*j ≤ i*(j-1) := by rw [Nat.sub_mul,Nat.mul_sub,mul_one,one_mul];omega
    have h₆ := increasing.monotone h₅
    rw [←card_erase_add_one hj,Nat.succ_mul]
    omega

end A211384Color
