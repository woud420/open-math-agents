import A211384Track22SpanPowerRise

/-!
# Removing the quotient equality hypothesis for a single repeated base prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem no_three_product (hr : IsPrime r) (ht : IsPrime t) (hc : cover r r x) :
    ¬ThreeDistinct (t*(r*x)) := by
  have hv (p) (hp : IsPrime p) (hd : p∣t*(r*x)) : p=t ∨ p=r := by
    have hl := hp.large
    by_cases he : p∣t
    · exact .inl ((ht.factors p he).resolve_left (by omega))
    have hh := (hp.coprime_of_not_dvd he).dvd_of_dvd_mul_left hd
    by_cases hy : p∣r
    · exact .inr ((hr.factors p hy).resolve_left (by omega))
    rcases hc p hl ((hp.coprime_of_not_dvd hy).dvd_of_dvd_mul_left hh) with h|h <;>
      exact .inr ((hp.factors r h).resolve_left (by have := hr.large;omega)).symm
  rintro ⟨i,j,k,hi,hj,hk,_,_,_,ha,hb,hd⟩
  have := hv i hi ha
  have := hv j hj hb
  have := hv k hk hd
  omega

theorem Prior.power_tie (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hx : 1<x) (hc : cover r r x) (hn : t*(r*x)<n)
    (hh : 2*a (t*(r*x)-1)<a (t*(r*x))) :
    Q t (r*x)=Q t x := by
  have hl := lt_index hr.large (by omega : 0<x)
  have hm := lt_index ht.large (by omega : 0<r*x)
  have ha := reset_large (by omega : 3≤t*(r*x)) hh
  have hi : t≠r := by
    rintro rfl
    have hv : cover t t (t*x) := by
      intro y hy hd
      by_cases he : t∣y
      · exact .inl he
      exact hc y hy ((ht.coprime_of_not_dvd he).symm.dvd_of_dvd_mul_left hd)
    rw [←pitch ht.large (by omega),modulus_repeated ht (by omega) hv,Nat.one_mul] at ha
    have := gap (Nat.le_of_lt hm)
    omega
  exact ((reset_face ht hr (by omega) hi (no_three_product hr ht hc) ha).tie h ht hr hi hx hn).2.2.1

theorem Prior.power_interval (h : Prior n) (hr : IsPrime r) (ht : IsPrime t)
    (hk : 0<k) (ho : t≠2 ∨ ¬2∣r-1) (hn : t*r^(k+1)<n)
    (hh : 2*a (t*r^(k+1)-1)<a (t*r^(k+1))) :
    ∃ d, (r-1)*d=r^(k+1)-1 ∧ r^k<d ∧ (r-1)*(d-r^k)=r^k-1 ∧
      (r-1)*2*a (r^k)<r*a d ∧ Q t d<Q t (r^k) := by
  have hx := Nat.one_lt_pow (by omega : k≠0) hr.large
  have hc := hr.power_cover r k
  rw [Nat.pow_succ'] at hn hh ⊢
  obtain ⟨d,hd,hl,hi⟩ := prime_power_neighbors hr.large hx (prime_power_minus hr.large k)
  exact ⟨d,hd,hl,hi,h.power_span hr ht hx hc hn (h.power_tie hr ht hx hc hn hh) hh hd hl ho⟩

end A211384Rounding
#print axioms A211384Rounding.no_three_product
#print axioms A211384Rounding.Prior.power_tie
#print axioms A211384Rounding.Prior.power_interval
