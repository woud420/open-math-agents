import A211384Track22ActualShiftInterval

/-!
# A fixed smaller prime excludes every balanced semiprime in the last crossing interval
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem modulus_small_products (k : ℕ) (hk : 0 < k) :
    ∃ w, ∀ n i, Prior n → i < n → w ≤ i → a (i/k) < modulus i →
      ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r*s=i → r < 16*k := by
  obtain ⟨w,hw⟩ := orbit_inset_products 1 k hk
  refine ⟨w*w,?_⟩
  intro n i h hi hi' ha r s hr hs hl he
  have hh : w ≤ s := by
    by_contra! hv
    have := Nat.mul_lt_mul_of_lt_of_lt (hl.trans_lt hv) hv
    omega
  by_contra! hg
  have hu := hw n s r h hh hg (by
    rw [Nat.mul_comm,he]
    exact hi.le.trans (Nat.le_mul_of_pos_left _ hk))
  rw [Nat.one_mul,Nat.mul_comm s r,he,Nat.mul_comm] at hu
  have ht := semi_mod (prime_iff.mpr hr) (prime_iff.mpr hs)
  rw [he] at ht
  exact (ha.trans_le ht).not_ge hu.le

theorem last_shift_factors (p : ℕ) (hp : 2 ≤ p) :
    ∃ w, ∀ q z c, Peak p q z → p < q → 5 ≤ q → w ≤ q*z →
      Q p (q*z) < c → c ≤ Q p z →
      ∃ i, z < i ∧ Exit p (q*z) c i ∧ (q-2)*z < i ∧
        a (i/stretch p) < a i-a (i-1) ∧
        ∀ r s : ℕ, r.Prime → s.Prime → r ≤ s → r*s=i → r < 16*stretch p := by
  obtain ⟨w,hw⟩ := modulus_small_products (stretch p) (by unfold stretch;split <;> omega)
  refine ⟨2*w,?_⟩
  intro q z c h hl hq hn hd hc
  obtain ⟨i,hi,g,ht,ha,hm⟩ := last_shift h hl hq hd hc
  have hr := Nat.mul_le_mul_right z (show q ≤ 2*(q-2) by omega)
  rw [Nat.mul_assoc] at hr
  have hb := g.upto
  have hs := lt_index h.pair.left.large (show 0 < q*z by omega)
  rw [← Nat.mul_assoc] at hs
  exact ⟨i,hi,g,ht,ha,hw _ i h.before (by omega) (by omega) hm⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.modulus_small_products
#print axioms A211384Rounding.LastFall.last_shift_factors
