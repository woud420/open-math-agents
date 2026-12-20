import A211384Track22FiniteRungBinary

/-!
# A growing cluster at the binary side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.rung_pack_two (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ht : ∀ r∈z.primeFactors,2^(k+1)<r) (hk : 0<k)
    (hu : a (z-1)^(m+1)<Q 2 z^k) : RungPack z 2 (k+1) (m+1) := by
  have hv := h.high_slot (by omega) hs hf hh
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hq := h.pair.right.large
  have hw : ∀ b, RungCover z (2*1) b → Q 2 z*a (1*z)∣b := by
    intro b he
    rw [Nat.mul_one] at he
    rw [Nat.one_mul,quot]
    exact he.one h.pair.left ha hb
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (by omega : 0<2) (by omega : 0<q))
  exact h.before.rung_pack_binary hz hn hv.2.1 (by decide : 0<1)
    (by simpa only [Nat.mul_one] using ht) hw hk hu

theorem Peak.rung_pack_dyadic (h : Peak 2 q z) (hz : 27≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2)) (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1))
    (ht : ∀ r∈z.primeFactors,2^(k+1)<r) (hk : 0<k) : RungPack z 2 (k+1) (k-1) := by
  have hv := slot_gcd h
  have hy := step_base_size (by omega : 26≤z)
  have hu := Nat.pow_lt_pow_left (by omega : a (z-1)<2*Q 2 z) (by omega : k≠0)
  rw [Nat.mul_pow] at hu
  obtain ⟨r,hr,hd⟩ := prime_factor h.base
  have h₂ := ht r (Nat.mem_primeFactors.mpr ⟨prime_iff.mp hr,hd,by omega⟩)
  have hm : 2^k≤a (z-1) := by
    have := Nat.le_of_dvd (by omega : 0<z) hd
    rw [Nat.pow_succ] at h₂
    omega
  have he := Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_right _ hm)
  have ha : k-1+1=k := by omega
  conv_lhs at he => rw [←ha,Nat.pow_succ']
  have hb := Nat.lt_of_mul_lt_mul_left he
  by_cases hs' : 1<k
  · have hw := h.rung_pack_two (m:=k-2) hz hs hf hh ht hk
      (by rwa [show k-2+1=k-1 by omega])
    rwa [show k-2+1=k-1 by omega] at hw
  refine ⟨{r},⟨?_,?_⟩,by simp;omega⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi]
    exact ⟨⟨hr,hd⟩,h₂⟩
  intro i hi j hj
  rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj]
  exact lt_index (Nat.one_lt_pow (by omega) (by decide)) (by have := hr.large;omega)

end A211384Rounding
#print axioms A211384Rounding.Peak.rung_pack_two
#print axioms A211384Rounding.Peak.rung_pack_dyadic
