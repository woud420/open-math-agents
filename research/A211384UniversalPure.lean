import A211384UniversalShape

/-!
# Prime powers beside a 190-smooth neighbour

The bound 190 retains the exclusion of primes p ≡ 1 mod 64.
We use the same exponent argument as the 137-smooth bound.
-/
namespace A211384Universal
open A211384GreedyTable.Fifth
set_option maxHeartbeats 20000000
set_option maxRecDepth 48000

set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private def test190 (x : ℕ) : Bool :=
  let y := x / x.gcd ((Nat.factorial 190)^3)
  y != 1 && y.gcd (Nat.factorial 190) == 1

private theorem test190_sound {x : ℕ} (h : test190 x=true) : ¬Smooth 190 x := by
  simp only [test190,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h.1
  intro hs
  have hu := hs p hp (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))
  have h₁ := Nat.dvd_gcd hd (Nat.dvd_factorial hp.pos hu)
  rw [h.2] at h₁
  exact hp.not_dvd_one h₁

theorem finite_sub190 {b k : ℕ} (hb : b∈[59,109,127]) (hk : 3≤k) (hl : k≤190) (hex : ¬(b=59 ∧ k=5)) :
    ¬Smooth 190 (b^k-1) := by
  have h : ([59,109,127].all fun x => (List.range 191).all fun i =>
      i < 3 || (x==59 && i==5) || test190 (x^i-1))=true := by decide +kernel
  have h₁ := List.all_eq_true.mp (List.all_eq_true.mp h b hb) k (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h₁
  exact test190_sound (h₁.resolve_left (not_or.mpr ⟨hk.not_gt,hex⟩))

private theorem check_add :
    ([59,73,109,127].all fun x => ([1,2,4,8,16].all fun d =>
      (List.range 191).all fun i => d*i < 3 || (x==59 && d*i==3) || test190 (x^(d*i)+1)))=true := by decide +kernel

theorem finite_add190 {b d i : ℕ} (hb : b∈[59,73,109,127]) (hd : d∈[1,2,4,8,16])
    (hk : 3≤d*i) (hl : i≤190) (h₀ : ¬(b=59 ∧ d*i=3)) : ¬Smooth 190 (b^(d*i)+1) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check_add b hb) d hd)
    i (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact test190_sound (h.resolve_left (not_or.mpr ⟨hk.not_gt,h₀⟩))


open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
variable {b k : ℕ}

theorem large_sub190 (hb : b∈[59,109,127]) (hk : 4≤k)
    (ha : (a (b^k)).Coprime (a (b^k-1))) : Large 190 (b^k-1) := by
  apply large_iff.mpr
  intro hs
  have hx : 1<b := by simp at hb;omega
  have hh := hs.exponent_sub hx (by omega)
  have h (p : ℕ) (hp : p.Prime) (hd : p∣k) : p=2 := by
    by_contra he
    have := hp.two_le
    have h₀ : ¬(b=59 ∧ p=5) := by
      rintro ⟨rfl,rfl⟩
      have h₁ : 3322∣59^k-1 := (show 3322∣59^5-1 by decide).trans
        (Nat.pow_sub_one_dvd_pow_sub_one _ hd)
      have h₂ : 13∣a 59 := by rw [←table_eq _ (by decide) (by decide)];decide +kernel
      have h₃ : 13∣a 3322 := by rw [←table_eq _ (by decide) (by decide)];decide +kernel
      exact absurd (Nat.eq_one_of_dvd_coprimes ha
        (h₂.trans (term_dvd (dvd_pow_self 59 (by omega))))
        (h₃.trans (term_dvd h₁))) (by decide)
    exact finite_sub190 hb (by omega : 3≤p) (hh p hp hd) h₀
      (hs.of_dvd (Nat.pow_sub_one_dvd_pow_sub_one _ hd))
  obtain ⟨j,hj⟩ := forced_power (by omega : 0<k) h
  have hj' : 2≤j := by
    by_contra! he
    interval_cases j <;> norm_num at hj <;> omega
  have hd : 4∣k := by rw [hj];exact pow_dvd_pow 2 hj'
  exact finite_sub190 hb (by decide : 3≤4) (by decide) (by omega)
    (hs.of_dvd (Nat.pow_sub_one_dvd_pow_sub_one _ hd))

theorem large_add190 (hb : b∈[59,73,109,127]) (hk : 3≤k)
    (ha : (a (b^k)).Coprime (a (b^k+1))) : Large 190 (b^k+1) := by
  apply large_iff.mpr
  intro hs
  have hx : 1<b := by simp at hb;omega
  have hx4 : b^2≡1 [MOD 4] := by
    simp at hb
    rcases hb with rfl|rfl|rfl|rfl <;> decide
  have hh := hs.exponent_add hx (by omega)
  obtain ⟨r,t,ht,he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k≠0)
  have h₀ (d : ℕ) (hd : d∣t) : b^(2^r*d)+1∣b^k+1 := by
    obtain ⟨m,hm⟩ := hd
    have h₁ : Odd m := (Nat.odd_mul.mp (hm ▸ ht)).2
    have h₂ := h₁.nat_add_dvd_pow_add_pow (b^(2^r*d)) 1
    rwa [one_pow,←pow_mul,mul_assoc,←hm,←he] at h₂
  have collision (d : ℕ) (hd : d∣t) : ¬(b=59 ∧ 2^r*d=3) := by
    rintro ⟨rfl,h⟩
    have h₁ := h₀ d hd
    rw [h] at h₁
    have h₂ : 13∣a 59 := by rw [←table_eq _ (by decide) (by decide)];decide +kernel
    have h₃ : 7∣59^k+1 := (show 7∣59^3+1 by decide).trans h₁
    exact absurd (Nat.eq_one_of_dvd_coprimes ha
      (h₂.trans (term_dvd (dvd_pow_self 59 (by omega))))
      ((show 13∣a 7 by decide).trans (term_dvd h₃))) (by decide)
  have h₁ : r≤4 := by
    by_contra! h
    have hd := h₀ 1 (one_dvd _)
    rw [mul_one] at hd
    have h₂ : (b^(2^r)+1)%4=2 := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
      have hm := hx4.pow (2^s)
      rw [←pow_mul,←pow_succ',one_pow] at hm
      exact hm.add_right 1
    have hx' : 2<b^(2^r)+1 := by
      have := Nat.pow_lt_pow_right hx (Nat.two_pow_pos r)
      rw [pow_zero] at this
      omega
    obtain ⟨p,hp,htp⟩ := Nat.exists_prime_and_dvd (by omega : (b^(2^r)+1)/2 ≠1)
    have hne : p≠2 := by rintro rfl;omega
    have hd' : p∣b^(2^r)+1 := htp.trans (Nat.div_dvd_of_dvd (by omega))
    have he' := hs p hp (hd'.trans hd)
    have hg : b^((2^r*2).gcd (p-1))≡1 [MOD p] := by
      have h₃ : (b:ℕ).Coprime p := by
        apply (hp.coprime_iff_not_dvd.mpr _).symm
        intro h'
        have h₄ := Nat.dvd_sub hd' (dvd_pow h' (Nat.two_pow_pos r).ne')
        rw [Nat.add_sub_cancel_left] at h₄
        exact hp.not_dvd_one h₄
      have h₃' := Nat.ModEq.pow_totient h₃
      rw [Nat.totient_prime hp] at h₃'
      have h₄ : p∣b^(2^r*2)-1 := by
        apply hd'.trans
        rw [pow_mul,sq]
        refine ⟨b^(2^r)-1,?_⟩
        rw [Nat.mul_sub,mul_one,add_mul,one_mul]
        omega
      have h₅ := Nat.dvd_gcd h₄
        ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0<b))).mp h₃'.symm)
      rw [Nat.pow_sub_one_gcd_pow_sub_one] at h₅
      exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega : 0<b))).mpr h₅).symm
    have h₃ : (2^r*2).gcd (p-1) ∣ 2^r := by
      rw [←pow_succ]
      obtain ⟨s,hs',hs''⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2^(r+1)) (p-1))
      rw [hs'']
      refine pow_dvd_pow _ ?_
      by_contra! hh''
      have h₄ := Nat.gcd_dvd_right (2^(r+1)) (p-1)
      rw [hs''] at h₄
      have h₅ : 64∣p-1 := (pow_dvd_pow 2 (show 6≤s by omega)).trans h₄
      have h₆ := hp.two_le
      have : p=65 ∨ p=129 := by omega
      rcases this with rfl|rfl
      · exact (by decide : ¬Nat.Prime 65) hp
      exact (by decide : ¬Nat.Prime 129) hp
    obtain ⟨u,hu⟩ := h₃
    have h₄ := hg.pow u
    rw [←pow_mul,←hu,one_pow] at h₄
    have h₅ := (h₄.add_right 1).symm.trans hd'.modEq_zero_nat
    have h₆ := hp.two_le
    have h₇ := Nat.modEq_zero_iff_dvd.mp h₅
    have := Nat.le_of_dvd (by decide) h₇
    omega
  have hr : 2^r∈[1,2,4,8,16] := by interval_cases r <;> decide
  by_cases ht' : t=1
  · rw [ht'] at he
    rw [he] at hs hk
    exact finite_add190 hb hr hk (by decide) (collision 1 (one_dvd _)) hs
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd ht'
  have h₂ : 3≤p := by
    have := hp.two_le
    have h₃ := Nat.odd_iff.mp ht
    by_contra! hh'
    have he' : p=2 := by omega
    rw [he'] at hpd
    omega
  have h₃ := hh p hp (dvd_mul_of_dvd_right (he.symm ▸ dvd_mul_of_dvd_right hpd (2^r)) 2)
  have h₄ := Nat.le_mul_of_pos_left p (Nat.two_pow_pos r)
  exact finite_add190 hb hr (h₂.trans h₄) h₃ (collision p hpd) (hs.of_dvd (h₀ p hpd))


open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem pure73_sub {k e : ℕ} (hk : 3≤k) (hi : e+1=73^k)
    (ha : (a (73^k)).Coprime (a e)) : False := by
  have h₀ : 9∣e := by
    have h : 73^k ≡ 1 [MOD 9] := by simpa using (show 73 ≡ 1 [MOD 9] by decide).pow k
    rw [←hi] at h
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 h)
  have h₁ : 5∣a (73^3) := by rw [←table_eq _ (by decide) (by decide)];decide +kernel
  have h₂ := h₁.trans (term_dvd (pow_dvd_pow _ hk))
  exact absurd (Nat.eq_one_of_dvd_coprimes ha h₂
    ((show 5∣a 9 by decide).trans (term_dvd h₀))) (by decide)

theorem pure190 {p k e : ℕ} (hp : p∈[59,73,109,127]) (hk : 3≤k)
    (ho : 5000000≤p^k) (he : Smooth 190 e) (ha : (a (p^k)).Coprime (a e))
    (hi : p^k+1=e ∨ e+1=p^k) : False := by
  rcases hi with rfl|hi
  · exact large_iff.mp (large_add190 hp hk ha) he
  by_cases h : p=73
  · subst p
    exact pure73_sub hk hi ha
  have h₀ : p∈[59,109,127] := by simp at hp ⊢; tauto
  have h₁ : 4≤k := by
    by_contra! hh
    have h₂ : p≤127 := by simp at hp;omega
    have h₃ := Nat.pow_le_pow_left h₂ k
    have h₄ := h₃.trans (Nat.pow_le_pow_right (by decide : 0<127) (by omega : k≤3))
    omega
  exact large_iff.mp (large_sub190 h₀ h₁ (by rw [←hi,Nat.add_sub_cancel]; rwa [hi])) (by rwa [←hi,Nat.add_sub_cancel])


end A211384Universal
#print axioms A211384Universal.pure190
