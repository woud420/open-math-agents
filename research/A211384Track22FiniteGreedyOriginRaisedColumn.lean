import A211384Track22FiniteGreedyOriginRaisedPair

/-!
# The actual earlier quotient remains large after removing all common factors at once
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originVertex (p i : Nat) := Q p i
def originGlobal (_p q z b : Nat) := Nat.lcmUpto b^((q*z).log2+2)
def OriginShift (p q z b : Nat) :=
  ∃ i∈originCaps p z, ¬G p (z/i) (q*i)∣originGlobal p q z b ∧
    OriginTwin p (z/i) (q*i) b
def OriginEdge (p z b : Nat) :=
  ∃ i∈originCaps p z, ¬G p (z/i) i∣originGlobal p 1 z b ∧
    OriginTwin p (z/i) i b

theorem origin_global_div (hp : IsPrime p) (hq : 0<q) (hz : 0<z)
    (hi : i∈originCaps p z) (he : ¬G p (z/i) (q*i)∣originGlobal p q z b) :
    OriginTwin p (z/i) (q*i) b := by
  obtain ⟨⟨hi,hr⟩,hh⟩ := (origin_caps_iff hz).mp hi
  apply origin_raised_pair hp hr (fun h=>hh (dvd_of_eq h)) (Nat.mul_pos hq hi.1)
  intro hd
  apply he
  apply Nat.dvd_trans hd
  apply pow_dvd_pow
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right (Nat.mul_le_mul_left _ hi.2.1.le)) _

theorem origin_global_cover (hp : IsPrime p) (hq : 0<q) (hz : 0<z)
    (hn : ¬OriginShift p q z b) (hi : i∈originCaps p z) :
    G p (z/i) (q*i)∣originGlobal p q z b :=
  Classical.byContradiction (fun h=>hn ⟨i,hi,h,origin_global_div hp hq hz hi h⟩)

theorem origin_vertex_damped (hp : IsPrime p) (hz : 0<z) (hn : ¬OriginEdge p z b)
    (hl : l⊆originCaps p z) :
    l.lcm (originVertex p) ∣ l.lcm (originLowD p z b)*
      (Nat.lcmUpto b^(z.log2+1)*originGlobal p 1 z b) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hh : l⊆primeRows z := Finset.Subset.trans hl (Finset.filter_subset ..)
  have hv := (origin_damped_all hp' hz hh (Nat.lcmUpto b)).2
  rw [←Nat.mul_assoc]
  apply Nat.dvd_trans _ (Nat.mul_dvd_mul_right hv _)
  apply Finset.lcm_dvd
  intro i hi
  have hu := ((origin_caps_iff hz).mp (hl hi)).1.1
  have ht : G p (z/i) i∣originGlobal p 1 z b := by
    by_contra he
    apply hn
    refine ⟨i,hl hi,he,?_⟩
    simpa using origin_global_div hp (by decide : 0<1) hz (hl hi) (b:=b)
      (by simpa using he)
  apply Nat.dvd_trans _ (Nat.mul_dvd_mul (Finset.dvd_lcm (f:=cofaceFree p z) hi) ht)
  rw [←hu.complement.2.2,coface_free_eq hp' hu.1,Nat.mul_div_cancel _ hu.1,G,residual_mul]
  exact Nat.dvd_refl _

end A211384Rounding
#print axioms A211384Rounding.origin_vertex_damped
#print axioms A211384Rounding.origin_global_cover
