import A211384Track22FiniteReturnCeiling
import A211384Track22DyadicGap

/-!
# Repetition across odd multiples at the boundary absorbs the size of p
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open private pack_charge from A211384Track22FiniteSquareCharge
open private TriplingCap.iterate from A211384Track22FiniteSquareTripling
open private TriplingCap.return_extras from A211384Track22FiniteReturnCeiling

theorem Prior.return_multi (h : Prior n) (hp : 3≤p) (hx : 12≤x)
    (hn : p*x≤n) :
    ∃ m k, 0<m ∧ p≤2^(3*m) ∧ TriplingCap x k ∧ k^m≤Q p x := by
  by_cases he : p=3
  · subst p
    have hg := quotient_spacing (by omega : 0<x) (by decide : 0<1) (by decide : 1≤3)
    have ht := q_pos (by decide : 0<1) (by omega : 0<x)
    exact ⟨1,Q 3 x,by decide,by decide,
      h.return_cap (by omega) hn (by omega) le_rfl,by rw [Nat.pow_one]⟩
  let m := Nat.log 2 p-1
  have h₀ := Nat.le_log_of_pow_le (by decide : 1<2) (by omega : 2^2≤p)
  have h₁ := Nat.pow_log_le_self 2 (by omega : p≠0)
  have h₂ : p≤2^(3*m) := Nat.le_trans (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le
    (Nat.pow_le_pow_right (by decide) (by unfold m;omega))
  obtain ⟨d,hd⟩ := high_exists (by omega : 1<(x+2)/4)
  have hh := hd.large
  have hu := hd.bound
  have hv := hd.best 3 (by decide) (by omega)
  rw [show Q 2 3=3 by decide] at hv
  refine ⟨m,Q 2 d,by unfold m;omega,h₂,⟨by omega,hv,?_⟩,?_⟩
  · intro t ht hg
    by_cases ht' : t=1
    · subst t
      rw [show Q 2 1=3 by decide]
      exact hv
    exact hd.best _ (by omega) (by omega)
  obtain ⟨i,hi,ho,hl,hr⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have hi' : (i+1)*d≤2*x := by rw [Nat.succ_mul];omega
  have ht := Nat.mul_le_mul_left (2^m) hi'
  rw [←Nat.mul_assoc (2^m) 2,←Nat.pow_succ,show m.succ=Nat.log 2 p by unfold m;omega] at ht
  have he' := Nat.le_trans ht (Nat.mul_le_mul_right _ h₁)
  have hq := Nat.le_mul_of_pos_left x (by omega : 0<p)
  have hs := h.repeat_odd hh hi ho (v:=p*x-1) (by omega : 2^m*((i+1)*d)≤p*x-1+d)
    (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
  rw [quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono hl))
    (Nat.le_trans hs (term_mono (Nat.sub_le ..)))

theorem Peak.return_height (h : Peak p q z) (hp : 3≤p) (hz : 26≤z) (hb : 0<b)
    (hs : (test p q z).oneSided b) (hf : (test p q z).fits b) :
    ∃ m k, 0<m ∧ p≤2^(3*m) ∧ k^m≤Q p (q*z) ∧ Q z q≤k^(3*Nat.log 2 z-1) := by
  have hq := h.pair.right.large
  have hh := Nat.mul_le_mul hq hz
  obtain ⟨m,k,hm,hp',cap,hk⟩ := h.before.return_multi hp (by omega : 12≤q*z)
    (by rw [Nat.mul_assoc])
  refine ⟨m,k,hm,hp',hk,?_⟩
  let s := z.minFac
  let x := z/s
  have ht : Nat.Prime s := Nat.minFac_prime (by omega)
  have hi := ht.two_le
  have he : s*x=z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hx : 0<x := Nat.pos_of_mul_pos_left (by omega : 0<s*x)
  have hl (r : Nat) (hr : r∈x.primeFactors) : s≤r := by
    obtain ⟨hr',hd,_⟩ := Nat.mem_primeFactors.mp hr
    apply Nat.minFac_le_of_dvd hr'.two_le
    exact Nat.dvd_trans hd (by rw [←he];exact Nat.dvd_mul_left ..)
  obtain ⟨ha,_,hd⟩ := h.step_resets (by omega) hb hs hf
  have hu := pack_charge hx (prime_iff.mpr ht) h.pair.right
    (by rwa [he]) (by rwa [he])
  rw [he] at hu
  obtain ⟨ha₀,hk⟩ := TriplingCap.return_extras cap (by omega) ht.one_lt hx he hl
  have hr := Nat.le_of_dvd (Nat.mul_pos ha₀ (positive (Nat.mul_pos (by omega) hx))) hu
  have hu' := Nat.mul_le_mul_left q (by have := Nat.mul_le_mul_right x hi;omega : 2*x≤z)
  rw [Nat.mul_left_comm q 2] at hu'
  have hv := Nat.le_mul_of_pos_left x (by omega : 0<s)
  have hm : a (q*x)≤k^(Nat.log 2 z+1)*a q := by
    apply TriplingCap.iterate cap (by omega) _ hu'
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (by omega : x≤z)
      (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le)
  have hy := Nat.mul_le_mul hk hm
  rw [←Nat.mul_assoc,←Nat.pow_add] at hy
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q))
  rw [quot,Nat.mul_comm z q]
  refine Nat.le_trans hr (Nat.le_trans hy
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := cap.large;omega) ?_)))
  have hv := Nat.mul_le_mul hi (Nat.pow_log_le_self 2 (by omega : x≠0))
  rw [←Nat.pow_succ',he] at hv
  have := Nat.le_log_of_pow_le (by decide : 1<2) hv
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.return_multi
#print axioms A211384Rounding.Peak.return_height
