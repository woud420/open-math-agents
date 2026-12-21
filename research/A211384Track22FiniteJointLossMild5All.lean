import A211384Track22FiniteJointLossMild5Pay

/-!
# The fifth power ceiling for six odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem JointOrbit.mild5_all (o : JointOrbit (p*x) p r s t u v)
    (h : Prior n) (hx : 0<x) (hn : p*x≤n)
    (hm : a (p*x)=modulus (p*x)) (ha : a (5*(p*x))=modulus (5*(p*x))) :
    14*a (5*(p*x))≤a (p*x-1)^5 := by
  obtain ⟨q,he,hq,hq',hf⟩ := o.mild5_join h hx hn
  have hp := (joint_orbit_factor o.fp).prime
  have h₁ := o.hr
  have h₂ := o.hs
  have h₃ := o.ht
  have h₄ := o.hu
  have h₅ := o.hv
  let e := (p*x).primeFactors.erase p
  have hr : r∈e := Finset.mem_erase.mpr ⟨h₁.ne',o.fr⟩
  have hs : s∈e := Finset.mem_erase.mpr ⟨by omega,o.fs⟩
  have ht : t∈e := Finset.mem_erase.mpr ⟨by omega,o.ft⟩
  have hu : u∈e := Finset.mem_erase.mpr ⟨by omega,o.fu⟩
  have hv : v∈e := Finset.mem_erase.mpr ⟨by omega,o.fv⟩

  have hl := o.hl
  have hdiv : q∣5*p := by
    rcases he with rfl|⟨_,rfl⟩
    · exact Nat.dvd_mul_right ..
    exact one_dvd _
  have hh {i j : Nat} (hi : i∈e) (hj : j∈e) (hi' : 5< i) (hn : i≠j) :
      3≤a (q*(x/i)) ∧ jointMildSource p q x i*a (q*(x/i))≤a (p*x-1) := by
    obtain ⟨pi,di,_⟩ := joint_mild_x hp hi
    obtain ⟨pj,dj,_⟩ := joint_mild_x hp hj
    exact joint_mild5_at hp hq hdiv hi hi' (le_trans pj.two_le (joint_mild_div di dj pi pj hn hx))
  have h₆ := joint_mild_sources hp hx hm ha he
  rw [o.hset,Finset.erase_insert (by simp;omega)] at h₆
  repeat rw [Finset.prod_insert (by simp;omega)] at h₆
  rw [Finset.prod_singleton] at h₆
  obtain ⟨_,cr⟩ := hh hr hs (by omega) (by omega)
  obtain ⟨as',cs⟩ := hh hs hr (by omega) (by omega)
  obtain ⟨at',ct⟩ := hh ht hr (by omega) (by omega)
  obtain ⟨au,_⟩ := hh hu hr (by omega) (by omega)
  obtain ⟨av,_⟩ := hh hv hr (by omega) (by omega)
  have hb := Nat.mul_lt_mul_of_pos_right hq' hx
  apply joint_mild5_pay as' at' au av (E:=jointMildSource p q x u)
    (F:=jointMildSource p q x v) (H:=a (q*x)) (le_trans h₆ (le_of_eq (by ac_rfl)))
    (term_mono (by omega)) cr cs ct
  simp only [joint_mild_source hdiv]
  exact hf

end A211384Rounding
#print axioms A211384Rounding.JointOrbit.mild5_all
