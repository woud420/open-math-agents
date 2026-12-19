import A211384Track22BendLocal

/-!
# Every reset forces coprime contributions from different prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def CommonCap (p z b : Nat) :=
  ∀ r x, IsPrime r → r≠p → z=r*x → b∣H p r x

theorem common_lower (hp : 1<p) (hr : 1<r) (hx : 1<x)
    (hb : b∣H p r x) : deleted p r x*b∣Q p (r*x) := by
  rw [←delete_quot hp hr hx]
  exact Nat.mul_dvd_mul_left _ hb

theorem reset_common (hp : IsPrime p) (hz : 1<z) (hc : ¬IsPrime z)
    (he : a (p*z)=modulus (p*z)) (hb : CommonCap p z b)
    (hv : b∣Q p z) : b=1 := by
  have hh := hp.large
  have ht := q_pos (by omega : 0<p) (by omega : 0<z)
  have hu := Nat.pos_of_dvd_of_pos hv ht
  have hd : K p z∣Q p z/b := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨r,x,hr,hl,hx,hm⟩ := factor_missing hp (by omega) hn
    subst z
    apply hm
    apply Nat.dvd_of_mul_dvd_mul_right hu
    rw [Nat.div_mul_cancel hv]
    exact common_lower hh hr.large (prime_complement hr hc hz) (hb r x hr hl rfl)
  rw [←reset_quotient he] at hd
  have h₁ := Nat.div_mul_cancel hv
  have h₂ := Nat.pos_of_mul_pos_right (by omega : 0<Q p z/b*b)
  have h₃ := Nat.le_of_dvd h₂ hd
  have := Nat.mul_le_mul_right b h₃
  apply Nat.eq_of_mul_eq_mul_left ht
  rw [Nat.mul_one]
  have := Nat.le_mul_of_pos_right (Q p z) hu
  omega

theorem reset_escape (hp : IsPrime p) (hz : 1<z) (hc : ¬IsPrime z)
    (he : a (p*z)=modulus (p*z)) (hb : 1<b) (hv : b∣Q p z) :
    ∃ r x, IsPrime r ∧ r≠p ∧ z=r*x ∧ 1<x ∧ ¬b∣H p r x := by
  apply Classical.byContradiction
  intro hn
  have hh : CommonCap p z b := by
    intro r x hr hl hx
    subst z
    exact Classical.byContradiction fun hh =>
      hn ⟨r,x,hr,hl,rfl,prime_complement hr hc hz,hh⟩
  have := reset_common hp hz hc he hh hv
  omega

theorem reset_cap (hp : IsPrime p) (hz : 1<z) (hc : ¬IsPrime z)
    (he : a (p*z)=modulus (p*z)) (hb : CommonCap p z b) : b=1 := by
  have ht := hp.large
  have hv : 1<Q p z := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a z)
    rw [quot,Nat.one_mul]
    have := lt_index ht (by omega : 0<z)
    have := gap (by omega : z≤p*z)
    omega
  have hm : ¬K p z∣1 := by
    rw [←reset_quotient he]
    intro hd
    have := Nat.eq_one_of_dvd_one hd
    omega
  obtain ⟨r,x,hr,hl,he',_⟩ := factor_missing hp (by omega) hm
  subst z
  apply reset_common hp hz hc he hb
  rw [←delete_quot ht hr.large (prime_complement hr hc hz)]
  exact Nat.dvd_trans (hb r x hr hl rfl) (Nat.dvd_mul_left ..)

end A211384Rounding
#print axioms A211384Rounding.common_lower
#print axioms A211384Rounding.reset_common
#print axioms A211384Rounding.reset_escape
#print axioms A211384Rounding.reset_cap
