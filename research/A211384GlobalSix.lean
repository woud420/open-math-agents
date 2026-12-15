import A211384GlobalShort

/-!
# Comparison at primes sharing a predecessor divisor larger than four

Assume h>4 divides p−1 and q−1 for two odd primes on opposite sides
of a bad step. We may suppose h even. Then k−l and U−V are congruent
to the same sign ±1 modulo h and a(h), respectively. For h<15 the
scales at 8, 9, 10, 12, 15, 16, 20 settle the short differences.
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 5500000
set_option maxRecDepth 48000

private theorem combine {r s B C : ℕ} (hr : Scale r B) (hs : Scale s C)
    (h : 0<s) : Scale (r*s) (B*C) := by
  intro x hx
  rw [mul_assoc,mul_assoc]
  exact (Nat.mul_le_mul_left _ (hs _ hx)).trans (hr _ (Nat.mul_pos h hx))

def Short (k l U V : ℕ) :=
  ∀ s C, 0<s → s≤20 → 2*s<k-l → Scale s C → V+C≤U

theorem forward_short {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : k-l≤49) :
    Short k l U V := by
  intro s C hs hs' h hC
  have := hu.1
  have := hu.2.2.2.2
  exact short_gap hp hpq hu (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hs hs' h hd hC

theorem reverse_short {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (hd : k-l≤49) :
    Short k l U V := by
  intro s C hs hs' h hC
  have := hu.1
  have := hu.2.2.2.2
  exact short_gap hp hpq hu (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hs hs' h hd hC

theorem forward_forty_one {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : 41≤k-l) :
    V+(k-l)<U := by
  by_cases h : 50≤k-l
  · exact fifty (by omega) hpq hu ha hb hn hn' h
  have := forward_short hp hpq hu ha hb hn hn' (by omega) 20 66 (by decide) le_rfl (by omega) twenty
  omega

theorem reverse_forty_one {p q k l n U V : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (ha : a (n-1)=a p*U) (hb : a n=a q*V)
    (hn : n-1=k*p) (hn' : n=l*q) (hd : 41≤k-l) :
    V+(k-l)<U := by
  by_cases h : 50≤k-l
  · exact reverse_fifty hp hpq hu ha hb hn hn' h
  have := reverse_short hp hpq hu ha hb hn hn' (by omega) 20 66 (by decide) le_rfl (by omega) twenty
  omega

private theorem finish {h k l U V : ℕ} (hh : 6≤h) (hl : h≤14) (he : 2∣h)
    (hd : k-l≤40) (hU : V+2≤U) (hs : Short k l U V)
    (hr : (k ≡ l+1 [MOD h] ∧ U ≡ V+1 [MOD a h]) ∨
          (l ≡ k+1 [MOD h] ∧ V ≡ U+1 [MOD a h])) : V+(k-l)≤U := by
  have h₀ : Scale 3 4 := fun _ hx => triple hx
  have h₁ : Scale 2 2 := by
    intro x hx
    rw [mult_eq]
    exact Nat.mul_le_mul_right _ (mult_lower hx 2)
  have h₈ : 16<k-l → V+12≤U := fun h => hs 8 12 (by decide) (by decide) h
    (combine h₁ four (by decide))
  have h₉ : 18<k-l → V+16≤U := fun h => hs 9 16 (by decide) (by decide) h
    (combine h₀ h₀ (by decide))
  have h₁₀ : 20<k-l → V+21≤U := fun h => hs 10 21 (by decide) (by decide) h ten
  have h₁₂ : 24<k-l → V+24≤U := fun h => hs 12 24 (by decide) (by decide) h
    (combine h₀ four (by decide))
  have h₁₅ : 30<k-l → V+28≤U := fun h => hs 15 28 (by decide) (by decide) h
    (combine h₀ five (by decide))
  have h₁₆ : 32<k-l → V+36≤U := fun h => hs 16 36 (by decide) (by decide) h
    (combine four four (by decide))
  have h₂ : ∀ x : Fin 15, a x.val=[0,1,3,4,6,7,12,13,18,20,21,22,24,25,39][x.val]'(by
    change x.val<15
    exact x.isLt) := by decide +kernel
  have h₃ := h₂ ⟨h,by omega⟩
  unfold Nat.ModEq at hr
  have hm : h=6 ∨ h=8 ∨ h=10 ∨ h=12 ∨ h=14 := by omega
  rcases hm with rfl|rfl|rfl|rfl|rfl <;>
    norm_num at h₃ <;> rw [h₃] at hr <;> omega

private theorem even_factor {p q h : ℕ} (hp : 3≤p) (hq : 3≤q)
    (hp' : p.Prime) (hq' : q.Prime)
    (hd : h∣p-1) (he : h∣q-1) (hh : 5≤h) :
    ∃ t, 6≤t ∧ 2∣t ∧ t∣p-1 ∧ t∣q-1 := by
  obtain ⟨u,hu⟩ := hp'.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := hq'.odd_of_ne_two (by omega)
  let t := (p-1).gcd (q-1)
  have h₀ : 2∣t := Nat.dvd_gcd (by omega) (by omega)
  have h₁ : h≤t := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.dvd_gcd hd he)
  exact ⟨t,by omega,h₀,Nat.gcd_dvd_left ..,Nat.gcd_dvd_right ..⟩

private theorem one_residue {p q h k l : ℕ} (hp : 1≤p) (hq : 1≤q)
    (hd : h∣p-1) (he : h∣q-1) (hn : k*p=l*q+1) :
    k ≡ l+1 [MOD h] := by
  have h₀ := (Nat.modEq_iff_dvd' hp).mpr hd
  have h₁ := (Nat.modEq_iff_dvd' hq).mpr he
  have h₂ := h₀.mul_left k
  have h₃ := (h₁.mul_left l).add_right 1
  rw [mul_one,hn] at h₂
  rw [mul_one] at h₃
  exact h₂.trans h₃.symm

private theorem both_residues {p q n k l U V h : ℕ}
    (hp : 3≤p) (hq : 3≤q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n) (ha : a n=a p*U) (hb : a (n-1)=a q*V)
    (hn : n=k*p) (hn' : n-1=l*q) (hd : h∣p-1) (he : h∣q-1) :
    k ≡ l+1 [MOD h] ∧ U ≡ V+1 [MOD a h] := by
  have := hu.1
  have h₀ := hu.2.2.2.2
  have h₁ : 1≤a p := pos _ (by omega)
  have h₂ : 1≤a q := pos _ (by omega)
  have h₃ : a h∣a p-1 := by
    rw [OMA.A211384.prime_increment _ hp hp',Nat.add_sub_cancel]
    exact term_dvd hd
  have h₄ : a h∣a q-1 := by
    rw [OMA.A211384.prime_increment _ hq hq',Nat.add_sub_cancel]
    exact term_dvd he
  refine ⟨one_residue (by omega) (by omega) hd he (by omega),one_residue h₁ h₂ h₃ h₄ ?_⟩
  rw [mul_comm U,mul_comm V]
  omega

theorem forward_six {p q n k l U V h : ℕ} (hp : 3≤p) (hpq : p<q)
    (hp' : p.Prime) (hq' : q.Prime) (hu : Bad n)
    (ha : a n=a p*U) (hb : a (n-1)=a q*V) (hn : n=k*p) (hn' : n-1=l*q)
    (hd : h∣p-1) (he : h∣q-1) (hh : 5≤h) :
    V+(k-l)≤U := by
  obtain ⟨t,ht,h₂,hd',he'⟩ := even_factor hp (by omega) hp' hq' hd he hh
  by_cases hlarge : 15≤t
  · obtain ⟨hv,hw,hg⟩ := large_factor hd' he' hlarge
    rcases forward_primes hp hpq hp' hq' hu ha hb hn hn' hv hw (by omega) with h|⟨h,h'⟩
    · exact h.le
    omega
  by_cases hlong : 41≤k-l
  · exact (forward_forty_one (by omega) hpq hu ha hb hn hn' hlong).le
  have h₀ : V<U := quotient_gap (d:=0) (by omega) hpq hu ha hb (by simp)
  by_cases h₁ : U=V+1
  · have := any_alignment (by omega) hpq hu hn hn' ha hb h₁
    omega
  exact finish ht (by omega) h₂ (by omega) (by omega)
    (forward_short (by omega) hpq hu ha hb hn hn' (by omega))
    (.inl (both_residues hp (by omega) hp' hq' hu ha hb hn hn' hd' he'))

theorem reverse_six {p q n k l U V h : ℕ} (hp : 3≤p) (hpq : p<q)
    (hp' : p.Prime) (hq' : q.Prime) (hu : Bad n)
    (ha : a (n-1)=a p*U) (hb : a n=a q*V) (hn : n-1=k*p) (hn' : n=l*q)
    (hd : h∣p-1) (he : h∣q-1) (hh : 5≤h) :
    V+(k-l)≤U := by
  obtain ⟨t,ht,h₂,hd',he'⟩ := even_factor hp (by omega) hp' hq' hd he hh
  by_cases hlarge : 15≤t
  · obtain ⟨hv,hw,hg⟩ := large_factor hd' he' hlarge
    exact (reverse_primes hp hpq hp' hq' hu ha hb hn hn' hv hw hg).le
  by_cases hlong : 41≤k-l
  · exact (reverse_forty_one (by omega) hpq hu ha hb hn hn' hlong).le
  have h₀ := both_residues (by omega) hp hq' hp' hu hb ha hn' hn he' hd'
  have h₁ : V≤U := by
    have h₃ := Nat.pos_of_mul_pos_left (show 0<a q*V by
      rw [←hb];exact pos _ (by have := hu.1;omega))
    have := Nat.mul_lt_mul_of_pos_right (increasing hpq) h₃
    have := hu.2.2.2.2
    exact Nat.le_of_mul_le_mul_left (by omega : a p*V≤a p*U) (pos _ (by omega))
  have h₃ := (Nat.modEq_iff_dvd' (show V≤U+1 by omega)).mp h₀.2
  have h₄ := Nat.le_of_dvd (by omega : 0<U+1-V) h₃
  have h₅ : t≤a t := increasing.id_le t
  exact finish ht (by omega) h₂ (by omega) (by omega)
    (reverse_short (by omega) hpq hu ha hb hn hn' (by omega)) (.inr h₀)

#print axioms forward_forty_one
#print axioms reverse_forty_one
#print axioms forward_six
#print axioms reverse_six
end A211384Global
