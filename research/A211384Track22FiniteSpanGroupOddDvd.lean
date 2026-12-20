import A211384Track22FiniteSpanGroupOddSet

/-!
# Bounding both consecutive resets by one quotient product
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {l : List Nat}

theorem SpanOddSet.consecutive (hl : SpanOddSet p v l) (hp : IsPrime p) (hh : 2<p)
    (hv : 0<v) (he : SpanAbove (p*v) p)
    (ha : a (p*v)=modulus (p*v)) (hb : a (2*(p*v))=modulus (2*(p*v))) :
    a (2*(p*v))∣Q p (v/2)*(a (2*v)*fee p l) := by
  have ht := Nat.mul_pos (by omega : 0<p) hv
  have hm : multiplier (p*v)=1 := by
    apply Nat.eq_of_mul_eq_mul_right (modulus_pos (p*v))
    rw [multiplier_eq (by omega),Nat.one_mul,ha]
  rw [hb]
  have h₁ := (hl.bucket hp he).single (v:=Q p (v/2)) (by decide) (by omega)
    (by
      intro y hy
      obtain ⟨d,hd⟩ := (hp.coprime_of_not_dvd (by
        intro h₂
        have := Nat.le_of_dvd (by decide : 0<2) h₂
        omega)).dvd_of_dvd_mul_left (show p∣2*y from ⟨v,hy.symm⟩)
      have hd' : v=2*d := Nat.mul_left_cancel (by omega : 0<p)
        (by rw [Nat.mul_left_comm,←hd,hy])
      rw [show v/2=d by omega,hd,←quot]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans (divides
        (show d∣2*v from ⟨4,by omega⟩)) (Nat.dvd_mul_right ..)))
  rwa [hm,Nat.one_mul] at h₁

theorem SpanOddSet.entry (hl : SpanOddSet p v l) (hh : 2<p) (hv : 0<v) (hd : d∈l) :
    ∃ r, Factor (p*v) r ∧ p<r ∧ 2*v=r*d ∧ 1<d := by
  obtain ⟨r,hr,hr',he⟩ := (hl d).mp hd
  have h₁ : r∣v := (hr.coprime_of_not_dvd (by
    intro h₂
    have := Nat.le_of_dvd (by decide : 0<2) h₂
    omega)).dvd_of_dvd_mul_left (show r∣2*v from ⟨d,he⟩)
  have h₂ := Nat.le_of_dvd hv h₁
  have h₃ := Nat.pos_of_mul_pos_left (by omega : 0<r*d)
  have h₄ : d≠1 := by intro h₅;rw [h₅,Nat.mul_one] at he;omega
  exact ⟨r,⟨hr,Nat.dvd_mul_left_of_dvd h₁ _⟩,hr',he,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.SpanOddSet.consecutive
#print axioms A211384Rounding.SpanOddSet.entry
