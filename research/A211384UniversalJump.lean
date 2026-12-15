import A211384UniversalCert

/-!
# A jump test at 4m with no alignment or factorization of 4m−1

The predecessor of 4m must pass the exact lcm test for a large jump.
Reversing this test through a factorization of m isolates three possible
repeated primes and puts a lower bound on m.
-/

namespace A211384Universal
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384GreedyTable.Fifth A211384Edge
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

def Hard (k B m : ℕ) : Prop :=
  A211384GreedyTable.Fifth.Large 826 m ∨ (B ≤ m ∧ (167^k∣m ∨ 317^k∣m ∨ 431^k∣m))

variable {m : ℕ} {b : Bool}

private theorem no_stop (hm : 0 < m)
    (h : ¬Hard (if b then 4 else 3) (if b then 2^80 else 2^32) m)
    (s : ℕ) (hd : s∣m) : exclude b s=false := by
  rw [←Bool.not_eq_true]
  simp only [exclude,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,decide_eq_true_eq]
  rintro ⟨h₀,p,hp,h₁⟩
  have h₂ := (Nat.dvd_of_mod_eq_zero h₁).trans hd
  apply h
  refine .inr ⟨h₀.trans (Nat.le_of_dvd hm hd),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · exact .inl h₂
  · exact .inr (.inl h₂)
  exact .inr (.inr h₂)

theorem simple_of_smooth (hm : 4 ≤ m) (hu : Bad (4*m))
    (ha : ¬2∣a (2*m)) (hv : mult 2 (2*m)=2)
    (hh : b=true → mult 2 (2*m-1)=3 ∧ ¬3∣a (2*m-1))
    (hs : ¬Hard (if b then 4 else 3) (if b then 2^80 else 2^32) m) :
    SimplePrev (4*m) := by
  have h₀ : Smooth 826 m := by
    by_contra h;exact hs (.inl (large_iff.mpr h))
  have hl := low_double (by omega) hv
  apply checked_prev hu (by omega) hh
  have hc : tree (exclude b) (accept b) (if b then 14 else 8) 1 support=true := by
    cases b
    · exact cube_ok
    exact high_ok
  exact tree_sound hc (one_mul m) (by omega) (no_stop (by omega) hs)
    (fun _ hp hd => mem_support ha hv h₀ hp hd) (fun _ hd => viable_of_dvd ha hv hd)

theorem cube_limit (hm : 4 ≤ m) (hu : Bad (4*m))
    (ha : ¬2∣a (2*m)) (hv : mult 2 (2*m)=2)
    (hj : 5*a (4*m-2) < 4*a (4*m-1)) : Hard 3 (2^32) m := by
  by_contra hs
  have hp := simple_of_smooth (b:=false) hm hu ha hv (by simp) hs
  have h₀ := even_three (show 2∣4*m by omega)
  have h₁ : 2∣a (4*m) := by rw [show 4*m=2*(2*m) by omega,mult_eq 2 (2*m),hv]; simp
  have h₂ := previous_limit (by omega) hu (by omega) (by omega) hp
  have := hu.2.2.2.2
  omega

theorem fourth_limit (hm : 4 ≤ m) (hu : Bad (4*m))
    (ha : ¬2∣a (2*m)) (hv : mult 2 (2*m)=2) (hy : ¬3∣a (2*m-1))
    (hj : 15*a (2*m-1)+4 < 8*a (2*m)) (hx : a (2*m) ≤ 3*a (2*m-1)) :
    Hard 4 (2^80) m := by
  by_contra hs
  have h₁ := even_three (dvd_mul_right 2 (2*m-1))
  rw [mult_eq 2 (2*m-1)] at h₁
  have h₂ := (Nat.prime_three.dvd_mul.mp h₁).resolve_right hy
  have h₃ := increasing (show 2*(2*m-1)<2*(2*m) by omega)
  rw [mult_eq 2 (2*m-1),mult_eq 2 (2*m),hv] at h₃
  have h₄ := mult_lower (show 0<2*m-1 by omega) 2
  have hw : mult 2 (2*m-1)=3 := by
    by_contra! h
    have := Nat.mul_le_mul_right (a (2*m-1))
      (show 6 ≤ mult 2 (2*m-1) by omega)
    omega
  have hp := simple_of_smooth (b:=true) hm hu ha hv (fun _ => ⟨hw,hy⟩) hs
  rw [show 4*m=2*(2*m) by omega] at hp hu
  have := double_limit (by omega) hu hv hp
  rw [hw] at this
  omega

theorem exceptional_double (hm : 4 ≤ m) (hu : Bad (4*m))
    (hv : mult 2 (2*m)=2) (he : a (2*m)=2*a (2*m-1)+1) :
    Hard 4 (2^80) m := by
  have h₀ := even_three (dvd_mul_right 2 m)
  have h₁ := increasing.id_le (2*m-1)
  exact fourth_limit hm hu (by omega) hv (by omega) (by omega) (by omega)

end A211384Universal
#print axioms A211384Universal.cube_limit
#print axioms A211384Universal.fourth_limit
#print axioms A211384Universal.exceptional_double
