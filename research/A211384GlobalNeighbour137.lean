import A211384GlobalFinite137

/-!
# Large prime factors of neighbours of powers with bases 59, 73, 109 and 127
-/
namespace A211384GreedyTable.Fifth
variable {b k : ℕ}

theorem large_sub137 (hb : b∈[59,109,127]) (hk : 4≤k) : Large 137 (b^k-1) := by
  apply large_iff.mpr
  intro hs
  have hx : 1<b := by simp at hb;omega
  have hh := hs.exponent_sub hx (by omega)
  have h (p : ℕ) (hp : p.Prime) (hd : p∣k) : p=2 := by
    by_contra he
    have := hp.two_le
    exact finite_sub137 hb (by omega : 3≤p) (hh p hp hd)
      (hs.of_dvd (Nat.pow_sub_one_dvd_pow_sub_one _ hd))
  obtain ⟨j,hj⟩ := forced_power (by omega : 0<k) h
  have hj' : 2≤j := by
    by_contra! he
    interval_cases j <;> norm_num at hj <;> omega
  have hd : 4∣k := by rw [hj];exact pow_dvd_pow 2 hj'
  exact finite_sub137 hb (by decide : 3≤4) (by decide)
    (hs.of_dvd (Nat.pow_sub_one_dvd_pow_sub_one _ hd))

theorem large_add137 (hb : b∈[59,73,109,127]) (hk : 3≤k) : Large 137 (b^k+1) := by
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
    exact finite_add137 hb hr hk (by decide) hs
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
  exact finite_add137 hb hr (h₂.trans h₄) h₃ (hs.of_dvd (h₀ p hpd))

#print axioms large_sub137
#print axioms large_add137
end A211384GreedyTable.Fifth
