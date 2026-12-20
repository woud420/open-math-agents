import A211384Track22FiniteSpanSparseThirdList

/-!
# A quotient product covering the nonbinary deletions when fifteen divides the base
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

def SpanThirdSet (x : Nat) (l : List Nat) :=
  ∀ d, d∈l ↔ ∃ p, IsPrime p ∧ 3<p ∧ 10*x=p*d

theorem span_third_set (hx : 0<x) :
    ∃ l, l.Pairwise (· > ·) ∧ SpanThirdSet x l := by
  obtain ⟨l,ho,hl⟩ := span_removals (p:=3) (by omega : 0<10*x)
  refine ⟨l.filter (fun d=>decide (d≠5*x)),ho.filter _,?_⟩
  intro d
  rw [List.mem_filter,decide_eq_true_eq,hl]
  constructor
  · rintro ⟨⟨p,hp,hp',he⟩,hd⟩
    have := hp.large
    have : p≠2 := by intro hh;subst p;omega
    exact ⟨p,hp,by omega,he⟩
  rintro ⟨p,hp,hp',he⟩
  have h₁ := Nat.mul_le_mul_right d hp'
  exact ⟨⟨p,hp,by omega,he⟩,by omega⟩

theorem SpanThirdSet.bucket (hl : SpanThirdSet x l) :
    SpanBucket 2 (2*(15*x)) (a (10*x)*fee 3 l) := by
  intro p y hp hv he
  have hh := hp.large
  by_cases ht : p=3
  · subst p
    rw [show y=10*x by omega]
    exact Nat.dvd_mul_right ..
  obtain ⟨d,hd⟩ := (hp.coprime_of_not_dvd (by
    intro hh'
    have := Nat.le_of_dvd (by decide : 0<3) hh'
    omega)).dvd_of_dvd_mul_left (show p∣3*(10*x) from ⟨y,by omega⟩)
  have hy : y=3*d := Nat.mul_left_cancel (by omega : 0<p) (by rw [Nat.mul_left_comm];omega)
  rw [hy,←quot,Nat.mul_comm]
  exact Nat.mul_dvd_mul (divides ⟨p,by rw [Nat.mul_comm d];exact hd⟩)
    (fee_dvd ((hl d).mpr ⟨p,hp,by omega,hd⟩))

theorem SpanThirdSet.consecutive (hl : SpanThirdSet x l) (hx : 0<x)
    (ha : a (15*x)=modulus (15*x)) (hb : a (2*(15*x))=modulus (2*(15*x))) :
    a (2*(15*x))∣Q 3 (5*x/2)*(a (10*x)*fee 3 l) := by
  have hm : multiplier (15*x)=1 := by
    apply Nat.eq_of_mul_eq_mul_right (modulus_pos (15*x))
    rw [multiplier_eq (by omega),Nat.one_mul,ha]
  rw [hb]
  have h₁ := hl.bucket.single (v:=Q 3 (5*x/2)) (by decide) (by omega)
    (by
      intro y hy
      rw [show y=3*(5*x/2) by omega,←quot]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (divides
        (show 5*x/2∣10*x from ⟨4,by omega⟩)) (Nat.dvd_mul_right ..)))
  rwa [hm,Nat.one_mul] at h₁

end A211384Rounding
#print axioms A211384Rounding.span_third_set
#print axioms A211384Rounding.SpanThirdSet.bucket
#print axioms A211384Rounding.SpanThirdSet.consecutive
