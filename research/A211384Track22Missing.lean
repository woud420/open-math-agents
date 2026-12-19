import A211384Track22Power

/-!
# Locating a proper divisor responsible for a missing factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem prime_factor (hn : 1<n) : ∃ r, IsPrime r ∧ r∣n := by
  obtain ⟨r,⟨hr,hd⟩,hm⟩ := least_of_exists (P:=fun d => 1<d ∧ d∣n)
    ⟨n,hn,Nat.dvd_refl _⟩
  refine ⟨r,⟨hr,?_⟩,hd⟩
  intro d hh
  have hp := Nat.pos_of_dvd_of_pos hh (by omega : 0<r)
  have hl := Nat.le_of_dvd (by omega : 0<r) hh
  by_cases he : d=1
  · exact Or.inl he
  exact Or.inr (Nat.le_antisymm hl (Nat.le_of_not_lt fun h =>
    hm d h ⟨by omega,Nat.dvd_trans hh hd⟩))

theorem prime_deletion (hl : i<n) (hd : i∣n) :
    ∃ r y, IsPrime r ∧ n=r*y ∧ i∣y := by
  obtain ⟨c,he⟩ := hd
  have hg : 1<c := by
    apply Nat.lt_of_mul_lt_mul_left (a:=i)
    rw [Nat.mul_one,←he]
    exact hl
  obtain ⟨r,hr,d,he'⟩ := prime_factor hg
  exact ⟨r,i*d,hr,by rw [he,he',Nat.mul_left_comm],Nat.dvd_mul_right ..⟩

theorem missing_modulus (hm : ¬modulus n∣b) :
    ∃ r y, IsPrime r ∧ n=r*y ∧ ¬a y∣b := by
  have he : ∃ i, 0<i ∧ i<n ∧ i∣n ∧ ¬a i∣b := by
    apply Classical.byContradiction
    intro hn
    apply hm
    apply (part_spec _ _ _).mpr
    exact fun i hi hl hd => Classical.byContradiction fun h => hn ⟨i,hi,hl,hd,h⟩
  obtain ⟨i,_,hl,hd,hh⟩ := he
  obtain ⟨r,y,hr,he',ht⟩ := prime_deletion hl hd
  exact ⟨r,y,hr,he',fun h => hh (Nat.dvd_trans (divides ht) h)⟩

theorem factor_missing (hp : IsPrime p) (hz : 0<z) (hm : ¬K p z∣b) :
    ∃ r x, IsPrime r ∧ r≠p ∧ z=r*x ∧ ¬residual (Q p x) (Q r x) ∣ b := by
  have h₀ := hp.large
  have hy : ¬modulus (p*z)∣b*a z := by
    rw [←pitch h₀ hz]
    exact fun h => hm (Nat.dvd_of_mul_dvd_mul_right (positive hz) h)
  obtain ⟨r,y,hr,he,ht⟩ := missing_modulus hy
  have hn : r≠p := by
    intro h
    subst r
    have := Nat.mul_left_cancel (by omega : 0<p) he
    exact ht (by rw [←this];exact Nat.dvd_mul_left ..)
  have hd := (hr.coprime_of_not_dvd (fun hh => hn
    ((hp.factors r hh).resolve_left (by have := hr.large;omega)))).dvd_of_dvd_mul_left
      (show r∣p*z from ⟨y,he⟩)
  obtain ⟨x,hx⟩ := hd
  rw [hx,Nat.mul_left_comm] at he
  have hh := Nat.mul_left_cancel (by have := hr.large;omega : 0<r) he
  have hx' := Nat.pos_of_mul_pos_left (hx ▸ hz : 0<r*x)
  refine ⟨r,x,hr,hn,hx,?_⟩
  intro hs
  apply ht
  rw [←hh,hx,←quot p x,←quot r x,←Nat.mul_assoc]
  exact Nat.mul_dvd_mul_right ((residual_spec (q_pos (by omega) hx')).mp hs) _

end A211384Rounding
#print axioms A211384Rounding.prime_factor
#print axioms A211384Rounding.prime_deletion
#print axioms A211384Rounding.missing_modulus
#print axioms A211384Rounding.factor_missing
