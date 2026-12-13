import A211384ResidueFourth

/-!
# A descent for terms dividing the fifth power of a(p)

Set x = a(p) and u = a(p²)/x = (x−1)(h+1)+1. At a unit step
outside x ≡ 1 modulo 54, both x and h are 1 modulo 3. If u divides
x⁴ then u also divides h⁴. Replacing the larger coordinate by the
other solution replaces u by x⁴/u or h⁴/u, preserving these residues.
Except on x=h this descent terminates at x=1 and u=1. Consequently
u is itself a fourth power, with no assumption on its prime factors.
-/

namespace A211384ResidueFifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1200000

private theorem companion {x h t s : ℕ} (ht : 0 < t)
    (hu : t^4+h=x*(h+1)) (hx : x = t*s) :
    ∃ r : ℕ, h=t*r ∧ (t.Coprime s ↔ t.Coprime r) := by
  have hd : t ∣ t^4+h := by rw [hu,hx]; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  obtain ⟨r,hr⟩ := (Nat.dvd_add_right (dvd_pow_self t (by decide : 4 ≠ 0))).mp hd
  have he : t^3+r = t*(s*r)+s := by
    apply Nat.eq_of_mul_eq_mul_left ht
    rw [hx,hr] at hu
    linear_combination hu
  have hres : r ≡ s [MOD t] := by
    have h₁ : t^3+r ≡ r [MOD t] := by
      simp
    rw [he] at h₁
    exact h₁.symm.trans Nat.ModEq.modulus_mul_add
  exact ⟨r,hr,by rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
    Nat.gcd_comm t s,Nat.gcd_comm t r,hres.gcd_eq]⟩

private theorem complementary {a u v t s : ℕ} (ha : 0 < a) (he : a^4 = u*v)
    (hv : v=t^4) (ht : a=t*s) : u=s^4 := by
  have h₁ : 0 < t := Nat.pos_of_mul_pos_right (ht ▸ ha : 0 < t*s)
  apply Nat.eq_of_mul_eq_mul_right (pow_pos h₁ 4)
  rw [← hv,← he,hv,ht,mul_pow,mul_comm]

private theorem short {a u v : ℕ} (ha : 0 < a)
    (hu : a^2 < u) (he : a^4 = u*v) : v < a^2 := by
  apply Nat.lt_of_mul_lt_mul_left
  have hl := Nat.mul_lt_mul_of_pos_right hu (pow_pos ha 2)
  rw [show a^2*a^2 = a^4 by ring,he] at hl
  exact hl

private theorem left {x h u v : ℕ} (hx : x%3=1) (hh : h%3=1)
    (hlt : h < x) (hu : u+h = x*(h+1)) (he : h^4 = u*v) :
    ∃ z : ℕ, z%3=1 ∧ z < h ∧ v+h = z*(h+1) := by
  have hu' : u ≡ 1 [MOD h+1] := by
    apply Nat.ModEq.add_right_cancel' h
    rw [hu,add_comm 1 h]
    exact (dvd_mul_left (h+1) x).modEq_zero_nat.trans (dvd_refl (h+1)).modEq_zero_nat.symm
  have hm : h^4 ≡ 1 [MOD h+1] := by
    have hh' : (h : ZMod (h+1)) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      simp
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,hh',Nat.cast_one]
    norm_num
  rw [he] at hm
  have hv : v ≡ 1 [MOD h+1] := by
    simpa only [one_mul] using (hu'.mul_right v).symm.trans hm
  have hd : h+1 ∣ v+h := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.trans (hv.add_right _)
    rw [add_comm]
    exact (dvd_refl _).modEq_zero_nat
  obtain ⟨z,hz⟩ := hd
  rw [mul_comm] at hz
  have hu0 : h^2 < u := by nlinarith only [hu,Nat.mul_le_mul_right (h+1) hlt]
  have hv0 := short (by omega) hu0 he
  refine ⟨z,?_,?_,hz⟩
  · have h3 : u%3=1 := by
      have hm := congrArg (fun n : ℕ => n%3) hu
      rw [Nat.add_mod,Nat.mul_mod,Nat.add_mod,hx,hh] at hm
      omega
    have hv3 := congrArg (fun n : ℕ => n%3) he
    rw [Nat.pow_mod,Nat.mul_mod,h3,hh] at hv3
    have hz3 := congrArg (fun n : ℕ => n%3) hz
    rw [Nat.add_mod,Nat.mul_mod,show (h+1)%3 = 2 by omega,hh] at hz3
    omega
  · apply Nat.lt_of_mul_lt_mul_right
    have he' : z*(h+1) < h*(h+1) := by
      rw [← hz,mul_add,mul_one,← sq]
      omega
    exact he'

private theorem right {x h u v : ℕ} (hx : x%3=1) (hh : h%3=1)
    (hlt : x < h) (hx1 : 1 < x) (hu : u+h = x*(h+1)) (he : x^4 = u*v) :
    ∃ z : ℕ, z%3=1 ∧ z < x ∧ v+z = x*(z+1) := by
  let y := x-1
  have hy : x = y+1 := by unfold y; omega
  have hy0 : 0 < y := by omega
  have hu' : u = y*(h+1)+1 := by
    rw [hy,add_mul,one_mul] at hu
    omega
  have hm : x^4 ≡ 1 [MOD y] := by
    have hm' : x ≡ 1 [MOD y] := by rw [hy,Nat.modulus_add_modEq_iff]
    simpa using hm'.pow 4
  rw [he] at hm
  have hu1 : u ≡ 1 [MOD y] := by rw [hu']; exact Nat.ModEq.modulus_mul_add
  have hv : 1 ≡ v [MOD y] := by
    simpa only [one_mul] using hm.symm.trans (hu1.mul_right v)
  have hv1 : 1 ≤ v := Nat.pos_of_mul_pos_left (he ▸ pow_pos (by omega : 0 < x) 4 : 0 < u*v)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_exists_eq_add hv1).mp hv
  have hsum : 4+6*y+4*y^2+y^3 = (h+1)+t+y*((h+1)*t) := by
    apply Nat.eq_of_mul_eq_mul_left hy0
    apply Nat.add_left_cancel (n:=1)
    rw [show 1+y*(4+6*y+4*y^2+y^3)=(y+1)^4 by ring,← hy,he,hu',ht]
    ring
  have ht3 : t%3 = 2 := by
    have hh' := congrArg (fun n : ℕ => n%3) hsum
    have hy3 : y%3 = 0 := by omega
    have hy2 : y^2%3=0 := by rw [Nat.pow_mod,hy3]
    have hy4 : y^3%3=0 := by rw [Nat.pow_mod,hy3]
    have hy5 : y*( (h+1)*t ) % 3=0 := by rw [Nat.mul_mod,hy3,zero_mul]; decide
    omega
  obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  have hu0 : x^2 < u := by
    have hlt' := Nat.mul_le_mul_left y hlt
    rw [hu',hy]
    rw [hy] at hlt'
    nlinarith only [hlt',hy0]
  have hv0 := short (by omega) hu0 he
  refine ⟨z,by omega,?_,?_⟩
  · apply Nat.lt_of_mul_lt_mul_left
    have he' : y*z < y*x := by
      rw [hy] at hv0 ⊢
      rw [ht,hz,Nat.succ_eq_add_one] at hv0
      nlinarith only [hv0,hy0]
    exact he'
  · rw [ht,hz,hy,Nat.succ_eq_add_one]
    ring

private theorem shift {x h u : ℕ} (hx : 0 < x) (hu : u+h = x*(h+1)) :
    u ∣ x^4 ↔ u ∣ h^4 := by
  have hu' : u = (x-1)*(h+1)+1 := by
    rw [Nat.sub_mul,one_mul,← hu]
    have hu1 : 1 ≤ u := by
      have hf := Nat.le_mul_of_pos_left (h+1) hx
      omega
    omega
  rw [hu']
  simpa using A211384ResidueRigid.shift (m:=4) (Y:=x-1)
    (show x = x-1+1 by omega) (by omega : 0 < h+1)

theorem primitive {x h u : ℕ} (hx : x%3=1) (hh : h%3=1)
    (hu : u+h = x*(h+1)) (hd : u ∣ x^4) (hne : h ≠ x) :
    ∃ t s : ℕ, u = t^4 ∧ x=t*s ∧ t.Coprime s := by
  induction n : x+h using Nat.strong_induction_on generalizing x h u with
  | h n ih =>
    by_cases h₁ : x = 1
    · rw [h₁,one_mul] at hu
      exact ⟨1,1,by rw [one_pow]; omega,by omega,by decide⟩
    rcases lt_or_gt_of_ne hne with hl|hl
    · obtain ⟨v,he⟩ := (shift (by omega) hu).mp hd
      obtain ⟨z,hz,hlt,hv⟩ := left hx hh hl hu he
      have hdz := (shift (by omega) hv).mpr (show v ∣ h^4 from ⟨u,by rw [he,mul_comm]⟩)
      obtain ⟨t,s,ht,hs,hg⟩ := ih (z+h) (by omega) hz hh hv hdz (by omega) rfl
      rw [ht] at hv
      obtain ⟨r,hr,hgr⟩ := companion (Nat.pos_of_mul_pos_right
        (hs ▸ (by omega : 0 < z) : 0 < t*s)) hv hs
      have hur := complementary (by omega) he ht hr
      have hd' : r ∣ x := (Nat.pow_dvd_pow_iff (by decide : 4 ≠ 0)).mp (hur ▸ hd)
      obtain ⟨w,hw⟩ := hd'
      rw [hur] at hu
      obtain ⟨r',hr',hg'⟩ := companion (Nat.pos_of_mul_pos_right
        (hw ▸ (by omega : 0 < x) : 0 < r*w)) hu hw
      have heq : r' = t := Nat.eq_of_mul_eq_mul_left
        (Nat.pos_of_mul_pos_right (hw ▸ (by omega : 0 < x) : 0 < r*w)) (by rw [← hr',hr,mul_comm])
      rw [heq] at hg'
      exact ⟨r,w,hur,hw,hg'.mpr (hgr.mp hg).symm⟩
    obtain ⟨v,he⟩ := hd
    obtain ⟨z,hz,hlt,hv⟩ := right hx hh hl (by omega) hu he
    have hdv : v ∣ x^4 := ⟨u,by rw [he,mul_comm]⟩
    obtain ⟨t,s,ht,hs,hg⟩ := ih (x+z) (by omega) hx hz hv hdv (by omega) rfl
    exact ⟨s,t,complementary (by omega) he ht hs,by rw [hs,mul_comm],hg.symm⟩

theorem rigid {x h u : ℕ} (hx : x%3=1) (hh : h%3=1)
    (hu : u+h = x*(h+1)) (hd : u ∣ x^4) (hne : h ≠ x) :
    ∃ t : ℕ, u = t^4 := by
  obtain ⟨t,_,ht,_⟩ := primitive hx hh hu hd hne
  exact ⟨t,ht⟩

theorem primitive_fifth {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^5) :
    a p%54 = 1 ∨ a (p^2) = (a p)^3 ∨
      ∃ t s : ℕ, a p=t*s ∧ t.Coprime s ∧ a (p^2) = a p*t^4 := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨L,r,hL,_,hb,_,ha⟩ := A211384SquareInterval.decomposition hp hp3 hu
  rcases (A211384FreeResidue.split hp hp5 hb).1 with h|h
  · exact Or.inl h
  have h6 := (A211384FreeResidue.forced hp hp5 hb).1
  have hx := OMA.A211384.prime_increment p hp3 hp
  let u := a (p-1)*(L+r)+1
  let k := L+r-1
  have hk : L+r = k+1 := by unfold k; omega
  have hk3 : k%3=1 := by omega
  have he : u+k = a p*(k+1) := by
    unfold u
    rw [hk,hx]
    ring
  rw [ha,show (a p)^5 = a p*(a p)^4 by ring,Nat.mul_dvd_mul_iff_left (positive _ hp.pos)] at hd
  right
  by_cases hne : k = a p
  · left
    have hu2 : u = (a p)^2 := by rw [hne,mul_add,mul_one,← sq] at he; omega
    rw [ha,show a (p-1)*(L+r)+1 = (a p)^2 from hu2]
    ring
  obtain ⟨t,s,ht,hs,hg⟩ := primitive (by omega : a p%3=1) hk3 he hd hne
  exact Or.inr ⟨t,s,hs,hg,by rw [← ht]; exact ha⟩

theorem fifth {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (hd : a (p^2) ∣ (a p)^5) :
    a p%54 = 1 ∨ a (p^2) = (a p)^3 ∨
      ∃ t : ℕ, t ∣ a p ∧ a (p^2) = a p*t^4 := by
  rcases primitive_fifth hp hp5 hu hd with h|h|⟨t,s,hs,_,ht⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  exact Or.inr (Or.inr ⟨t,⟨s,hs⟩,ht⟩)

theorem excess {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hu : a (p^2) = a (p^2-1)+1) (h9 : ¬9 ∣ a (p-1)) :
    (∃ t : ℕ, t ∣ a p ∧ a (p^2) = a p*t^4) ∨
      (∃ r : ℕ, r.Prime ∧ 5*(a p).factorization r < (a (p^2)).factorization r) := by
  by_cases hd : a (p^2) ∣ (a p)^5
  · left
    rcases fifth hp hp5 hu hd with h|h|h
    · have := OMA.A211384.prime_increment p (by omega) hp
      omega
    · apply False.elim
      apply h9 (A211384ResidueFourth.nine hp hp5 hu _)
      rw [h]
      exact pow_dvd_pow _ (by decide)
    exact h
  right
  by_contra! h
  apply hd
  rw [← Nat.factorization_le_iff_dvd (positive _ (pow_pos hp.pos 2)).ne'
    (pow_pos (positive _ hp.pos) 5).ne',Nat.factorization_pow]
  intro r
  rw [Finsupp.smul_apply,smul_eq_mul]
  by_cases hr : r.Prime
  · exact h r hr
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
    exact Nat.zero_le _

end A211384ResidueFifth
