import A211384Track22OrbitTightSwitch

/-!
# The greedy modulus must be large between consecutive tests that switch sides
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_greedy_pigeon (hq : 2 ≤ q) (hy : q ≤ y)
    (hb : a q + (y-q)*b < a y) : ∃ i, q < i ∧ i ≤ y ∧ b < modulus i := by
  induction y with
  | zero => omega
  | succ y ih =>
    by_cases ha : y+1 = q
    · rw [ha,Nat.sub_self,Nat.zero_mul,Nat.add_zero] at hb
      omega
    by_cases hh : b < modulus (y+1)
    · exact ⟨y+1,by omega,by omega,hh⟩
    have hs := step_le (by omega : 3 ≤ y+1)
    rw [Nat.add_sub_cancel] at hs
    rw [show y+1-q = (y-q).succ by omega, Nat.succ_mul] at hb
    obtain ⟨i,hi,he,hv⟩ := ih (by omega) (by omega)
    exact ⟨i,hi,by omega,hv⟩

theorem OrbitBand.spill (h : OrbitBand k n b)
    (hl : k ≤ t*(q-1)) (hr : t*q < n) (hb : b ≤ a (q-1))
    (hq : a q = a (q-1) + 1) (hp : 1 < q) (ht : 0 < t)
    (hbig : (b-1)*a (q-1)+b < a n) (hsmall : a n ≤ (b-1)*a (r-1)+b)
    (hd : (m+1)*(b-1) ≤ orbitStepWeight t q*a (q-1)) :
    ∃ i, q < i ∧ i < r ∧ m*a q < (r-1-q)*modulus i := by
  have hh := h.reset hl hr hb hq hp ht hbig hsmall hd
  rw [Nat.add_mul, Nat.one_mul] at hh
  have hg : q < r-1 := by
    apply Nat.lt_of_not_ge
    intro he
    have := term_mono he
    omega
  have he := Nat.div_mul_le_self (m*a q) (r-1-q)
  rw [Nat.mul_comm] at he
  obtain ⟨i,hi,hj,hm⟩ := orbit_greedy_pigeon hp (Nat.le_of_lt hg)
    (b := m*a q / (r-1-q)) (by omega)
  have hd' := Nat.mul_le_mul_left (r-1-q) (by omega : m*a q / (r-1-q)+1 ≤ modulus i)
  have hv := greedy_above (x:=m*a q) (by omega : 0 < r-1-q)
  rw [Nat.mul_comm _ (r-1-q)] at hv
  exact ⟨i, hi, by omega, Nat.lt_of_lt_of_le hv hd'⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_greedy_pigeon
#print axioms A211384Rounding.OrbitBand.spill
