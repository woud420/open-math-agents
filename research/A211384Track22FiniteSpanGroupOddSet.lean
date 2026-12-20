import A211384Track22FiniteSpanGroupBinaryHigh

/-!
# Factoring the nonbinary part of two successive resets at an arbitrary least odd prime
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def SpanOddSet (p v : Nat) (l : List Nat) :=
  ∀ d, d∈l ↔ ∃ r, IsPrime r ∧ p<r ∧ 2*v=r*d

theorem span_odd_set (hh : 2<p) (hv : 0<v)
    (he : SpanAbove (p*v) p) :
    ∃ l, l.Pairwise (· > ·) ∧ SpanOddSet p v l := by
  obtain ⟨l,ho,hl⟩ := span_removals (p:=p) (by omega : 0<2*v)
  refine ⟨l.filter (fun d=>decide (d≠v)),ho.filter _,?_⟩
  intro d
  rw [List.mem_filter,decide_eq_true_eq,hl]
  constructor
  · rintro ⟨⟨r,hr,hr',hr''⟩,hd⟩
    have := hr.large
    have : r≠2 := by intro hh;subst r;omega
    have h₁ := (hr.coprime_of_not_dvd (by intro h₂;have := Nat.le_of_dvd (by decide : 0<2) h₂;omega)).dvd_of_dvd_mul_left (show r∣2*v from ⟨d,hr''⟩)
    have := he r ⟨hr,Nat.dvd_mul_left_of_dvd h₁ _⟩ (by omega)
    exact ⟨r,hr,by omega,hr''⟩
  rintro ⟨r,hr,hr',hr''⟩
  have h₁ := Nat.mul_le_mul_right d (by omega : 3≤r)
  exact ⟨⟨r,hr,by omega,hr''⟩,by omega⟩

theorem SpanOddSet.bucket (hl : SpanOddSet p v l) (hp : IsPrime p)
    (he : SpanAbove (p*v) p) :
    SpanBucket 2 (2*(p*v)) (a (2*v)*fee p l) := by
  intro r y hr hv hy
  have hh := hr.large
  have hh' := hp.large
  have h₁ : r∣p*v := (hr.coprime_of_not_dvd (by intro h₂;have := Nat.le_of_dvd (by decide : 0<2) h₂;omega)).dvd_of_dvd_mul_left (show r∣2*(p*v) from ⟨y,hy⟩)
  have h₂ := he r ⟨hr,h₁⟩ (by omega)
  rw [Nat.mul_left_comm] at hy
  by_cases ht : r=p
  · subst r
    rw [←Nat.mul_left_cancel (by omega : 0<p) hy]
    exact Nat.dvd_mul_right ..
  obtain ⟨d,hd⟩ := (hr.coprime_of_not_dvd (by
    intro hh''
    have := Nat.le_of_dvd (by omega : 0<p) hh''
    omega)).dvd_of_dvd_mul_left (show r∣p*(2*v) from ⟨y,hy⟩)
  have hy' : y=p*d := Nat.mul_left_cancel (by omega : 0<r) (by rw [Nat.mul_left_comm,←hd,hy])
  rw [hy',←quot,Nat.mul_comm]
  exact Nat.mul_dvd_mul (divides ⟨r,by rw [Nat.mul_comm d];exact hd⟩)
    (fee_dvd ((hl d).mpr ⟨r,hr,by omega,hd⟩))

end A211384Rounding
#print axioms A211384Rounding.span_odd_set
#print axioms A211384Rounding.SpanOddSet.bucket
