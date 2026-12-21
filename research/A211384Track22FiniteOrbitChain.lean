import A211384Track22FiniteSquareFrom
import A211384Track22OrbitReach

/-!
# A local version of the final block estimate
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_chain_from (h : Peak 2 q z) (hz : 26≤z) (hb : 0<b)
    (hs : (test 2 q z).oneSided b) (hf : (test 2 q z).fits b)
    (hq : 2*(2^t*(m-1)+1)≤q) (hz' : 2*(2^t*(m-1)+1)≤z) (hm : 2≤m) (hy : m*y≤q*z) (hu : 2≤u)
    (ht : q*z≤2^t*(m-1)*u) : a y≤packCeiling z^t*a u := by
  have h₁ : 0<2^t*(m-1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hp : 0<packCeiling z := Nat.lt_of_lt_of_le (q_pos (by decide) (by decide))
    (h.pack_ceiling hz hb hs hf (by decide : 1<2) (by omega))
  have bound {y t : Nat} (he : y≤u) : a y≤packCeiling z^t*a u :=
    Nat.le_trans (term_mono he) (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp))
  clear h₁
  induction t generalizing m y with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at ht
    apply bound
    exact Nat.le_of_mul_le_mul_left
      (Nat.le_trans hy (Nat.le_trans ht (Nat.mul_le_mul_right _ (by omega : m-1≤m))))
      (by omega)
  | succ t ih =>
    by_cases hy' : y≤u
    · exact bound hy'
    have hr := Nat.le_mul_of_pos_left (m-1) (by exact Nat.pow_pos (by decide : 0<2) : 0<2^(t+1))
    obtain ⟨d,i,hd,ho,hd',hl,hi,hv⟩ := orbit_reach_next (by omega : 2*m≤z) (by omega) hm hy
    have hx : 1 < i := by omega
    have hw : a i≤packCeiling z^t*a u := by
      apply ih _ _ hd (Nat.le_of_lt hi)
      · rwa [hd',←Nat.mul_assoc,←Nat.pow_succ]
      · rwa [hd',←Nat.mul_assoc,←Nat.pow_succ]
      · rwa [hd',←Nat.mul_assoc,←Nat.pow_succ]
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (term_mono hv) (by
      rw [←quot 2 i]
      exact Nat.mul_le_mul (h.pack_fan_le hz hb hs hf hx ho hl hi) hw)

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_chain_from
