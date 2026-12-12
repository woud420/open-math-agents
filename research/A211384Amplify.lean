import A211384Propagation
import A211384Powers


/-!
# Amplification at small multiples of an exceptional prime

If q>7 is prime and a(q)=A, the simultaneous equalities
a(2q)=3A, a(3q)=4A, a(6q)=12A are impossible. Otherwise
a(3q−3)=4(A−1) and a(3q−1)=4A−1. The multiples at the two even
indices 6q−4 and 6q−2 would then occur in the wrong order.
-/

namespace A211384Amplify
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

open A211384Table (lookup)

set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

theorem impossible {q : ℕ} (hq : q.Prime) (hq' : 7 < q)
    (h2 : a (2*q) = 3*a q) (h3 : a (3*q) = 4*a q) (h6 : a (6*q) ≤ 12*a q) : False := by
  have hq0 : q ≤ a q := increasing.id_le q
  have hq1 := OMA.A211384.prime_increment q (by omega) hq
  have hodd : q%2=1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have h3a : a (3*q-3)=4*(a q-1) := by
    have hleft := increasing (show 2*q < 3*q-3 by omega)
    have hright := increasing (show 3*q-3 < 3*q by omega)
    obtain ⟨k,hk⟩ := term_dvd (show q-1 ∣ 3*q-3 from ⟨3,by omega⟩)
    have he : k=4 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h|h
      · have hh := Nat.mul_le_mul_left (a (q-1)) (show k ≤ 3 by omega)
        omega
      have hh := Nat.mul_le_mul_left (a (q-1)) (show 5 ≤ k by omega)
      omega
    rw [hk,he]
    omega
  have h32 := increasing (show 3*q-3 < 3*q-2 by omega)
  have h31 := increasing (show 3*q-2 < 3*q-1 by omega)
  have h30 := increasing (show 3*q-1 < 3*q by omega)
  have hdiv := (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ 3*q-1 by omega))
  have hdiv' := (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ q-1 by omega))
  have h3b : a (3*q-1)+1=4*a q := by omega
  have h3c : ¬ 3 ∣ a (3*q-2) := by omega
  have hc := Nat.prime_three.coprime_iff_not_dvd.mpr h3c
  have h6a : 3*a (3*q-2) ∣ a (6*q-4) := hc.mul_dvd_of_dvd_of_dvd
    ((show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ 6*q-4 by omega)))
    (term_dvd (show 3*q-2 ∣ 6*q-4 from ⟨2,by omega⟩))
  have h6b : 2*a (3*q-1) ∣ a (6*q-2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ a (3*q-1) by omega)).mul_dvd_of_dvd_of_dvd
      ((show 2 ∣ a 4 by decide).trans (term_dvd (show 4 ∣ 6*q-2 by omega)))
      (term_dvd (show 3*q-1 ∣ 6*q-2 from ⟨2,by omega⟩))
  have hlo := Nat.le_of_dvd (positive _ (by omega)) h6a
  have hhi := increasing (show 6*q-2 < 6*q by omega)
  have hmid := increasing (show 6*q-4 < 6*q-2 by omega)
  obtain ⟨k,hk⟩ := h6b
  rcases Nat.lt_or_ge k 2 with hl|hl
  · have hh := Nat.mul_le_mul_left (2*a (3*q-1)) (show k ≤ 1 by omega)
    omega
  have hh := Nat.mul_le_mul_left (2*a (3*q-1)) hl
  omega

private theorem backward {q k : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hcop : (a k).Coprime (a q)) (he : a ((k+1)*q) = a (k+1)*a q)
    (hstep : a (k+1) ≤ 2*a k) : a (k*q) = a k*a q := by
  have h1 := increasing (Nat.mul_lt_mul_of_pos_right (show k < k+1 by omega) hq)
  rw [he] at h1
  obtain ⟨s,hs⟩ := hcop.mul_dvd_of_dvd_of_dvd
    (term_dvd (dvd_mul_right k q)) (term_dvd (dvd_mul_left q k))
  have hv := positive (k*q) (Nat.mul_pos hk hq)
  have hs1 := Nat.pos_of_mul_pos_left (show 0 < a k*a q*s by omega)
  have hh : s=1 := by
    by_contra hne
    have hl := Nat.mul_le_mul_left (a k*a q) (show 2 ≤ s by omega)
    have hu := Nat.mul_le_mul_right (a q) hstep
    rw [mul_assoc] at hu
    omega
  rwa [hh,mul_one] at hs

theorem bound {p q t : ℕ} (hp : 6 < p) (hq : q.Prime) (hq' : 7 < q)
    (hr : (a p).Prime) (ha : a q = (a p)^t)
    (hs : ∀ i : ℕ, 2 ≤ i → i < p → a (i+1) ≤ 2*a i) :
    2*a p*a q ≤ a (p*q) ∨ ¬ (a p ∣ a (p*q) / a q) := by
  have hpos := positive q hq.pos
  have hd := term_dvd (dvd_mul_left q p)
  by_cases hdiv : a p ∣ a (p*q) / a q
  · left
    have hh := (Nat.dvd_div_iff_mul_dvd hd).mp hdiv
    obtain ⟨s,he⟩ := hh
    have h0 := positive (p*q) (Nat.mul_pos (by omega) hq.pos)
    have h1 := Nat.pos_of_mul_pos_left (show 0 < a q*a p*s by omega)
    by_cases hone : s=1
    · rw [hone,mul_one,mul_comm (a q)] at he
      have hh (k : ℕ) (hk : 2 ≤ k) (hkp : k ≤ p) : a (k*q) = a k*a q := by
        induction hkp using Nat.decreasingInduction with
        | self => exact he
        | of_succ k hkp ih =>
          have hlt := increasing (show k < p by omega)
          have hcop := hr.coprime_pow_of_not_dvd
            (m:=t) (show ¬ a p ∣ a k from fun h =>
              hlt.not_ge (Nat.le_of_dvd (positive k (by omega)) h))
          rw [← ha] at hcop
          exact backward (by omega) hq.pos hcop (ih (by omega)) (hs k hk hkp)
      have h2 := hh 2 (by decide) (by omega)
      have h3 := hh 3 (by decide) (by omega)
      have h6 := hh 6 (by decide) (by omega)
      rw [show a 2 = 3 by decide] at h2
      rw [show a 3 = 4 by decide] at h3
      rw [show a 6 = 12 by decide] at h6
      exact False.elim (impossible hq hq' h2 h3 h6.le)
    rw [he,mul_comm (a q),mul_assoc 2, mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  exact Or.inr hdiv

private def test : ℕ → Bool
  | 0 => true
  | i+1 => decide (lookup (i+3) ≤ 2 * lookup (i+2)) && test i

private theorem sound {i m : ℕ} (ht : test m = true) (hi : 2 ≤ i) (hu : i < m+2) :
    lookup (i+1) ≤ 2 * lookup i := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
    rcases eq_or_ne i (m+2) with rfl | h
    · exact ht.1
    exact ih ht.2 (by omega)

private theorem no_jump (i : ℕ) (hi : 2 ≤ i) (hu : i < 1139) :
    a (i+1) ≤ 2 * a i := by
  have h : test 1137 = true := by decide +kernel
  rw [← (A211384Pairs.prefix_exact _ (by omega : 0 < i+1) (by omega)).1,
      ← (A211384Pairs.prefix_exact _ (by omega : 0 < i) (by omega)).1]
  exact sound h hi hu


private theorem small {p : ℕ} (hp : p.Prime) (hlo : 40 < p) (hu : p ≤ 97) :
    (a p).Prime ∨ ∃ x y : ℕ, x.Prime ∧ y.Prime ∧ x ≠ y ∧ x ∣ a p ∧ y ∣ a p := by
  have hh : p=41 ∨ p=43 ∨ p=47 ∨ p=53 ∨ p=59 ∨ p=61 ∨ p=67 ∨ p=71 ∨ p=73 ∨
      p=79 ∨ p=83 ∨ p=89 ∨ p=97 := by
    have h : ∀ i : Fin 98, 40 < i.val → i.val.Prime →
        i.val=41 ∨ i.val=43 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=61 ∨ i.val=67 ∨
        i.val=71 ∨ i.val=73 ∨ i.val=79 ∨ i.val=83 ∨ i.val=89 ∨ i.val=97 := by decide +kernel
    exact h ⟨p,by omega⟩ hlo hp
  rw [← (A211384Pairs.prefix_exact _ hp.pos (by omega)).1]
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show lookup 41 = 883 by decide +kernel]; left; norm_num
  · rw [show lookup 43 = 937 by decide +kernel]; left; norm_num
  · exact Or.inr ⟨5,239,by norm_num,by norm_num,by decide,by decide +kernel⟩
  · rw [show lookup 53 = 1801 by decide +kernel]; left; norm_num
  · exact Or.inr ⟨13,17,by norm_num,by norm_num,by decide,by decide +kernel⟩
  · exact Or.inr ⟨37,109,by norm_num,by norm_num,by decide,by decide +kernel⟩
  · exact Or.inr ⟨19,271,by norm_num,by norm_num,by decide,by decide +kernel⟩
  · exact Or.inr ⟨2,3413,by norm_num,by norm_num,by decide,by decide +kernel⟩
  · rw [show lookup 73 = 8641 by decide +kernel]; left; norm_num
  · rw [show lookup 79 = 14401 by decide +kernel]; left; norm_num
  · exact Or.inr ⟨2,19,by norm_num,by norm_num,by decide,by decide +kernel⟩
  · exact Or.inr ⟨17,1223,by norm_num,by norm_num,by decide,by decide +kernel⟩
  · exact Or.inr ⟨7,23,by norm_num,by norm_num,by decide,by decide +kernel⟩

theorem strict {n p q : ℕ} (hn : IsPrimePow (a n)) (hp : p.Prime) (hq : q.Prime)
    (hpd : p ∣ n) (hqd : q ∣ n) (hpq : p < q) (hp5 : 5 ≤ p) (hp1139 : p ≤ 1139) :
    a p * a q < a (p*q) := by
  rcases le_or_gt p 40 with hu|hu
  · exact A211384Propagation.strict hn hp hq hpd hqd hpq hp5 hu
  obtain ⟨r,k,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hn
  obtain ⟨u,_,hu'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a p ∣ r^k by rw [he]; exact term_dvd hpd)
  obtain ⟨v,_,hv'⟩ := (Nat.dvd_prime_pow hr).mp
    (show a q ∣ r^k by rw [he]; exact term_dvd hqd)
  have ho : a p = r := by
    have hu0 : 0 < u := by
      have : p ≤ a p := increasing.id_le p
      by_contra! h
      rw [show u = 0 by omega,pow_zero] at hu'
      omega
    rcases le_or_gt p 97 with hlo|hlo
    · rcases small hp hu hlo with h | ⟨x,y,hx,hy,hne,hx',hy'⟩
      · exact (Nat.prime_dvd_prime_iff_eq hr h).mp (by rw [hu']; exact dvd_pow_self r hu0.ne') |>.symm
      rw [hu'] at hx' hy'
      exact False.elim (hne (((Nat.prime_dvd_prime_iff_eq hx hr).mp (hx.dvd_of_dvd_pow hx')).trans
        ((Nat.prime_dvd_prime_iff_eq hy hr).mp (hy.dvd_of_dvd_pow hy')).symm))
    have hu1 : u = 1 := by
      by_contra h
      exact A211384Powers.no_power hp hlo (by omega) hr.one_lt (by omega) hu'
    rw [hu',hu1,pow_one]
  have hv : v ≠ 0 := by
    have : q ≤ a q := increasing.id_le q
    intro h
    rw [h,pow_zero] at hv'
    omega
  have hd : a p ∣ a q := by rw [ho,hv']; exact dvd_pow_self r hv
  refine lt_of_le_of_ne (A211384Strict.product hp.one_lt hq (by omega) hd).1 ?_
  intro heq
  rcases bound (p:=p) (q:=q) (t:=v) (by omega) hq (by omega)
      (ho.symm ▸ hr) (by rwa [ho]) (fun i hi hi' => no_jump i hi (by omega)) with h | h
  · rw [← heq,mul_assoc] at h
    have : 0 < a p * a q := Nat.mul_pos (positive p hp.pos) (positive q hq.pos)
    omega
  exact h (by rw [← heq,Nat.mul_div_cancel _ (positive q hq.pos)])

end A211384Amplify
