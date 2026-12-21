import A211384Track22FiniteJointLossMildMarginBoth

/-!
# The last large jump avoids each of the six supporting primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem joint_margin_gap {m : Nat} (he : z.primeFactors={5,7,11,13,17,19})
    (hm : m=q*(z/5)) (hl : 5*(m/5)<d) (ht : d<m) (hu : m≤d+3)
    (hp : IsPrime p) (hp' : 3<p) (hd : p∣d) : 23≤p := by
  by_contra! hc
  by_cases h : p=5
  · rw [h] at hd
    clear * - hd hl ht
    omega
  have hv : p∈z.primeFactors := by
    rw [he]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have hp'' := prime_iff.mp hp
    clear * - hp' hc hp''
    interval_cases p <;> first | omega | exact False.elim ((by decide : ¬ Nat.Prime _) hp'')
  obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hv
  have h₅ := (joint_bridge_orbit he).1.1
  rw [←Nat.mul_div_cancel' h₅] at hb
  have hg : ¬p∣5 := fun hw => h ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hw
    |>.resolve_left (by omega))
  have hj : p∣m := by rw [hm];exact Nat.dvd_mul_left_of_dvd ((ha.dvd_mul.mp hb).resolve_left hg) q
  have hn := Nat.le_of_dvd (by omega : 0<m-d) (Nat.dvd_sub hj hd)
  omega

theorem joint_margin_term (hp : 23≤p) (hm : q≤47) (ht : d<q*(z/5)) (hd : d=p*x) :
    a x≤jointMargin z := by
  have hh := Nat.mul_le_mul_right x hp
  have hu := Nat.mul_le_mul_right (z/5) hm
  rw [←hd] at hh
  exact term_mono (by clear * - hh hu ht;omega : x≤7*z/17)

theorem joint_margin_pos (hz : 27≤z) : 0<jointMargin z :=
  positive (by omega : 0<7*z/17)

end A211384Rounding
#print axioms A211384Rounding.joint_margin_gap
#print axioms A211384Rounding.joint_margin_term
