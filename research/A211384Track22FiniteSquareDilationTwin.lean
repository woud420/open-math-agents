import A211384Track22FiniteSquareDilationSparse

/-!
# The only close pair of odd divisors is a twin factorization
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

theorem DilationSmall.twin (hc : DilationSmall k H b) (h : Prior n)
    (hx : 2*dilationStart k H^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b)
    (ha : p∣x) (he : q∣x) (hp : ¬2∣p) (hq : ¬2∣q) (hl : p<q) (hu : q≤2*p) :
    p*q=x ∧ q=p+2 := by
  obtain ⟨u,v,hc',h₁,h₂⟩ := Nat.exists_coprime p q
  have hg := Nat.pos_of_mul_pos_left (by omega : 0<u*p.gcd q)
  have hi := Nat.pos_of_mul_pos_right (by omega : 0<u*p.gcd q)
  have hj := Nat.pos_of_mul_pos_right (by omega : 0<v*p.gcd q)
  have hd : u∣p := ⟨_,h₁⟩
  have hd' : v∣q := ⟨_,h₂⟩
  have hz := hc'.mul_dvd_of_dvd_of_dvd (Nat.dvd_trans hd ha) (Nat.dvd_trans hd' he)
  obtain ⟨h₃,h₄⟩ := hc.split h hx hn hb hz (fun hv=>hp (Nat.dvd_trans hv hd))
    (fun hv=>hq (Nat.dvd_trans hv hd')) (Nat.lt_of_mul_lt_mul_right (by omega : u*p.gcd q<v*p.gcd q))
    (Nat.le_of_mul_le_mul_right (by rw [Nat.mul_assoc,←h₁,←h₂];exact hu) hg)
  have ha' : p.gcd q∣v := Nat.dvd_of_mul_dvd_mul_left hi (by rw [←h₁,h₃];exact ha)
  have he' : p.gcd q∣u := Nat.dvd_of_mul_dvd_mul_left hj
    (by rw [←h₂,Nat.mul_comm v u,h₃];exact he)
  have hv := Nat.dvd_gcd he' ha'
  rw [Nat.coprime_iff_gcd_eq_one.mp hc'] at hv
  rw [Nat.eq_one_of_dvd_one hv,Nat.mul_one] at h₁ h₂
  rw [h₁,h₂]
  exact ⟨h₃,h₄⟩

theorem DilationSmall.twin_or_sparse (hc : DilationSmall k H b) (h : Prior n)
    (hx : 2*dilationStart k H^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b) :
    JointSparse x ∨ (¬2∣x ∧ ∃ r, x+1=r^2) := by
  by_cases he : JointSparse x
  · exact .inl he
  unfold JointSparse at he
  push Not at he
  obtain ⟨p,q,ha,hd,hp,hq,hl,hu⟩ := he
  obtain ⟨h₁,h₂⟩ := hc.twin h hx hn hb ha hd hp hq hl hu
  right
  rw [←h₁]
  exact ⟨fun hi=>hq ((twoPrime.coprime_of_not_dvd hp).dvd_of_dvd_mul_left hi),
    p+1,by rw [h₂];ring⟩

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.twin
#print axioms A211384Rounding.DilationSmall.twin_or_sparse
