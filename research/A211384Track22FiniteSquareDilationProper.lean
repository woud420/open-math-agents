import A211384Track22FiniteSquareDilationNested

/-!
# Separation on every proper divisor and on the square-root reset
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

theorem DilationSmall.proper (hc : DilationSmall k H b) (h : Prior n)
    (hx : 2*dilationStart k H^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b)
    (hy : y∣x) (hl : y<x) : JointSparse y := by
  intro p q hd he hp hq hi
  apply Nat.lt_of_not_ge
  intro hu
  obtain ⟨ha,hh⟩ := hc.twin h hx hn hb (Nat.dvd_trans hd hy) (Nat.dvd_trans he hy)
    hp hq hi hu
  have ht := hc.size
  have hv := Nat.le_pow (a:=dilationStart k H) (by decide : 0<2)
  have hm : p.Coprime q := by
    have h₀ := Nat.dvd_sub (Nat.gcd_dvd_right p q) (Nat.gcd_dvd_left p q)
    rw [show q-p=2 by omega] at h₀
    have h₁ := (twoPrime.factors _ h₀).resolve_right (fun hx=>hp
      (by rw [←hx];exact Nat.gcd_dvd_left ..))
    exact Nat.coprime_iff_gcd_eq_one.mpr h₁
  have hk : 0<y := Nat.pos_of_dvd_of_pos hy (by omega)
  have := Nat.le_of_dvd hk (hm.mul_dvd_of_dvd_of_dvd hd he)
  omega

theorem DilationSmall.nested_sparse (hc : DilationSmall k H (b*r^3)) (h : Prior n)
    (hr : 2≤r) (hbr : b≤r)
    (hx : 2*(2*dilationStart k H^2+4)^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b)
    (hf : ¬JointSparse x) :
    ∃ y, (x+1=(y+1)^2 ∨ x+1=(y+2)^2) ∧ y<x ∧ DilationReset r b y ∧ JointSparse y := by
  unfold JointSparse at hf
  push Not at hf
  obtain ⟨p,q,ha,he,hp,hq,hl,hu⟩ := hf
  obtain ⟨hd,hq',y,hy,_,hv⟩ := hc.nested h hr hbr hx hn hb ha he hp hq hl hu
  have h₀ := hc.size
  have h₁ := Nat.le_pow (a:=2*dilationStart k H^2+4) (by decide : 0<2)
  have h₂ := Nat.le_pow (a:=dilationStart k H) (by decide : 0<2)
  have h₃ := Nat.le_of_dvd (by omega : 0<x) he
  have hh : x+1=(p+1)^2 := by rw [←hd,hq'];ring
  refine ⟨y,?_,by omega,hv,?_⟩
  · rcases hy with he|he
    · exact .inr (by rwa [show y+2=p+1 by omega])
    exact .inl (by rwa [he])
  rcases hy with he|he
  · exact hv.2.2.2.2.2.resolve_right (fun he'=>he'.1 (by omega))
  subst y
  exact hc.proper h (by omega) hn (Nat.le_trans hb
    (Nat.le_mul_of_pos_right b (Nat.pow_pos (by omega : 0<r)))) ha (by omega)

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.proper
#print axioms A211384Rounding.DilationSmall.nested_sparse
