import A211384Track22FiniteReturnCore

/-!
# Product bounds for payments from a selected set of prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def ReturnOld (p x i : Nat) := ∃ r,IsPrime r ∧ p<r ∧ x=r*i

theorem ReturnOld.removed (hi : ReturnOld p x i) : Removed p x i := by
  obtain ⟨r,hr,hv,he⟩ := hi
  exact ⟨r,hr,by omega,he⟩

theorem ReturnOld.idx (hi : ReturnOld p x i) (hx : 0<x) (hc : ¬IsPrime x) :
    1< i ∧ p*i<x := by
  obtain ⟨r,hr,hv,he⟩ := hi
  have hh := Nat.pos_of_mul_pos_left (he ▸ hx : 0<r*i)
  have hl : i≠1 := by rintro rfl;rw [Nat.mul_one] at he;subst x;exact hc hr
  exact ⟨by omega,by rw [he];exact Nat.mul_lt_mul_of_pos_right hv hh⟩

theorem ReturnOld.three (hi : ReturnOld p x i) (hj : ReturnOld p x j) (hk : ReturnOld p x k)
    (hx : 0<x) (hl : j< i) (hu : k<j) :
    ∃ r s t w, IsPrime r ∧ IsPrime s ∧ IsPrime t ∧ p<r ∧ r<s ∧ s<t ∧ 0<w ∧
      x=r*(s*(t*w)) ∧ i=s*(t*w) ∧ j=r*(t*w) ∧ k=r*(s*w) := by
  obtain ⟨r,hr,hr',h₁⟩ := hi
  obtain ⟨s,hs,_,h₂⟩ := hj
  obtain ⟨t,ht,_,h₃⟩ := hk
  have h₄ : r<s := Nat.lt_of_mul_lt_mul_right (a:=j)
    (by have := Nat.mul_lt_mul_of_pos_left hl (Nat.zero_lt_of_lt hr.large);omega)
  have h₅ : s<t := Nat.lt_of_mul_lt_mul_right (a:=k)
    (by have := Nat.mul_lt_mul_of_pos_left hu (Nat.zero_lt_of_lt hs.large);omega)
  have fr : Factor x r := ⟨hr,i,h₁⟩
  have fs : Factor x s := ⟨hs,j,h₂⟩
  have ft : Factor x t := ⟨ht,k,h₃⟩
  obtain ⟨w,he⟩ := ((fr.coprime fs (by omega)).mul_right (fr.coprime ft (by omega))).mul_dvd_of_dvd_of_dvd
    fr.dvd ((fs.coprime ft (by omega)).mul_dvd_of_dvd_of_dvd fs.dvd ft.dvd)
  rw [Nat.mul_assoc,Nat.mul_assoc] at he
  refine ⟨r,s,t,w,hr,hs,ht,hr',h₄,h₅,?_,he,?_,?_,?_⟩
  · rw [he] at hx
    exact Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hx))
  · exact Nat.mul_left_cancel (by omega : 0<r) (h₁.symm.trans he)
  · exact Nat.mul_left_cancel (by omega : 0<s) (by rw [←h₂,he,Nat.mul_left_comm])
  exact Nat.mul_left_cancel (by omega : 0<t) (by rw [←h₃,he];ac_rfl)

theorem Prior.return_old_pair (h : Prior n) (hp : IsPrime p) (hx : 0<x) (hn : p*x≤n)
    (hc : ¬IsPrime x) (hi : ReturnOld p x i) (hj : ReturnOld p x j) (hl : j< i) :
    Q p i*Q p j*a j≤a (p*x-1) := by
  obtain ⟨hv,hw⟩ := hi.idx hx hc
  obtain ⟨hu,_⟩ := hj.idx hx hc
  have hh := hp.large
  by_cases he : p=2
  · subst p
    obtain ⟨r,_,hr,he⟩ := hi
    have := Nat.mul_le_mul_right i (by omega : 3≤r)
    exact h.span_even_double hn (by omega) hl hu
  have he := Nat.mul_lt_mul_of_pos_left hw (by omega : 0<p)
  rw [Nat.mul_assoc,quot]
  exact h.origin_join (by omega) hv (by omega : 0<p)
    (.inl (odd_prime_not_even hp (by omega))) (Nat.mul_le_mul_left _ hl.le) (by omega) (by omega)

end A211384Rounding
#print axioms A211384Rounding.ReturnOld.removed
#print axioms A211384Rounding.ReturnOld.idx
#print axioms A211384Rounding.ReturnOld.three
#print axioms A211384Rounding.Prior.return_old_pair
