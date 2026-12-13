import A211384ABCSlack

/-!
# Sixth powers up to a small factor

Remove the sixth power of the product of the large-multiplicity primes
and one copy of each common prime. The remaining part of UV times
the remaining part of H²−1 has small height.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Finset

set_option maxHeartbeats 2000000

theorem high_part {T S : ℕ} (ht : 0 < T) (hs : 0 < S) :
    let P := ∏ r ∈ outside (S*T) S \ light (S*T) S 5, r
    radical (S.gcd T) * P^6 ∣ T := by
  intro P
  let J := outside (S*T) S \ light (S*T) S 5
  have hJ (r : ℕ) (hr : r ∈ J) : r.Prime ∧ ¬r ∣ S ∧ 6 ≤ T.factorization r := by
    obtain ⟨hr',hne⟩ := mem_sdiff.mp (mem_sdiff.mp hr).1
    have hp := Nat.prime_of_mem_primeFactors hr'
    have hne' : ¬r ∣ S := fun h => hne (Nat.mem_primeFactors.mpr ⟨hp,h,hs.ne'⟩)
    have hh : 6 ≤ (S*T).factorization r := Nat.lt_of_not_ge fun h =>
      (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,h⟩)
    rw [Nat.factorization_mul hs.ne' ht.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hne',zero_add] at hh
    exact ⟨hp,hne',hh⟩
  have hc : P.Coprime S := Nat.Coprime.prod_left (fun r hr =>
    (hJ r hr).1.coprime_iff_not_dvd.mpr (hJ r hr).2.1)
  have hg := rad_dvd (S.gcd T)
  apply ((hc.pow_left 6).symm.of_dvd_left (hg.trans (Nat.gcd_dvd_left ..))).mul_dvd_of_dvd_of_dvd
    (hg.trans (Nat.gcd_dvd_right ..))
  unfold P
  rw [← Finset.prod_pow]
  suffices h : ∀ s : Finset ℕ, s ⊆ J → (∏ r ∈ s, r^6) ∣ T from h J (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro hs'
    have hp := hJ a (hs' (mem_insert_self ..))
    have hi : s ⊆ J := (subset_insert ..).trans hs'
    have hc' : a.Coprime (∏ r ∈ s, r^6) :=
      Nat.Coprime.prod_right fun r hr =>
        ((Nat.coprime_primes hp.1 (hJ r (hi hr)).1).mpr
          (show a ≠ r from fun he => ha (he.symm ▸ hr))).pow_right 6
    rw [prod_insert ha]
    exact (hc'.pow_left 6).mul_dvd_of_dvd_of_dvd
      (Nat.pow_dvd_of_le_of_pow_dvd hp.2.2 (Nat.ordProj_dvd ..)) (ih hi)

theorem residual {A B X Y H : ℕ} (hx : X = Y+1) (hy : 0 < Y)
    (hh : 1 < H) (ha : A = X*(Y*H+1)) (hb : B = Y*(X*H+1))
    (ht : (heightThreshold (1/1000) : ℝ) ≤ L X) (hl : 5000*L 2 ≤ L X)
    (hm : ¬ A < mass (A*B) (X*Y) 5 ^ 1000) :
    let T := (Y*H+1)*(X*H+1)
    let G := radical (Nat.gcd (X*Y) T)
    ∃ P R D : ℕ, 0 < P ∧ 0 < R ∧ 0 < D ∧
      T = G * P^6 * R ∧ H^2 - 1 = G*D ∧ (R*D)^10 < H := by
  intro T G
  let S := X*Y
  let P := ∏ r ∈ outside (S*T) S \ light (S*T) S 5, r
  have ht' : 0 < T := by unfold T; positivity
  have hs : 0 < S := Nat.mul_pos (by omega) hy
  obtain ⟨R,hR⟩ := high_part ht' hs
  change T = G * P^6 * R at hR
  obtain ⟨D,hD⟩ := (rad_dvd _).trans (shared (H:=H) hx)
  change H^2-1 = G*D at hD
  have hh' : 0 < H^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ hh (by decide))
  have hg : 0 < G := rad_pos (Nat.gcd_pos_of_pos_left _ hs)
  have hd := Nat.pos_of_mul_pos_left (show 0 < G*D by omega)
  have h₀ : 0 < G*P^6*R := by omega
  have hr := Nat.pos_of_mul_pos_left h₀
  have hp : 0 < P := by
    by_contra! hn
    rw [show P=0 by omega] at h₀
    simp at h₀
  refine ⟨P,R,D,hp,hr,hd,hR,hD,?_⟩
  have h := slack hx hy hh ha hb ht hl hm
  dsimp only at h
  rw [show A*B=S*T by unfold S T; rw [ha,hb]; ring] at h
  change 10 * (L T + 2*L H - 2*L G - 6*L P) < L H at h
  have h₁ := lmono (Nat.mul_pos hg hd) (show G*D ≤ H^2 by omega)
  rw [lmul hg hd,lpow] at h₁
  rw [hR,lmul (Nat.mul_pos hg (pow_pos hp 6)) hr,lmul hg (pow_pos hp 6),lpow] at h
  by_contra! he
  have h₂ := lmono (by omega : 0 < H) he
  rw [lpow,lmul hr hd] at h₂
  norm_num at h h₁ h₂
  linarith only [h,h₁,h₂]

end A211384ABC
