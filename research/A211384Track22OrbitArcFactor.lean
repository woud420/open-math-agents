import A211384Track22OrbitArcOdd

/-!
# The loss formula at every factorization of a prime predecessor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_arc_factor (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p)) :
    Q d (p*x)*a (p*x)+a (p-1)=Q d ((p+1)*x)*a ((p+1)*x) ∧
    Q d ((p+1)*x) ≤ Q d (p*x) ∧
    Q d ((p+1)*x) * (a ((p+1)*x)-a (p*x)) =
      (Q d (p*x)-Q d ((p+1)*x))*a (p*x)+Q d x*a x := by
  have hi := lt_index hd (by omega : 0<x)
  have hp' := prime_step hp (by omega)
  have hh : d*((p+1)*x)=p*p-1 := by
    rw [Nat.mul_left_comm,he,Nat.mul_sub,Nat.mul_one,Nat.succ_mul]
    omega
  have hm : Q d (p*x)*a (p*x)+a (p-1)=Q d ((p+1)*x)*a ((p+1)*x) := by
    rw [quot,quot,hh,Nat.mul_left_comm d p,he]
    omega
  have ht := Nat.le_mul_of_pos_right p (by omega : 0<x)
  have ht' := gap (by omega : p-1 ≤ p*x)
  have h₁ := gap (by rw [Nat.succ_mul];omega : p*x≤(p+1)*x)
  have h₂ : Q d ((p+1)*x) ≤ Q d (p*x) := by
    apply Nat.le_of_not_lt
    intro h
    have := Nat.mul_le_mul h (by omega : a (p*x)≤a ((p+1)*x))
    rw [Nat.succ_mul] at this
    omega
  refine ⟨hm,h₂,?_⟩
  have := Nat.mul_le_mul_right (a (p*x)) h₂
  rw [Nat.mul_sub,Nat.sub_mul,quot d x,he]
  omega

theorem orbit_arc_divisor (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) :
    Q d (p*x) ∣ Q d x := by
  have hh := (orbit_arc_factor hp hd hx he hs hw).2.2
  rw [←hu,Nat.sub_self,Nat.zero_mul,Nat.zero_add] at hh
  obtain ⟨w,hw'⟩ := Nat.dvd_sub (divides (Nat.dvd_mul_left x (p+1))) (divides (Nat.dvd_mul_left x p))
  exact ⟨w,Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<x))
    (by rw [←hh,hw',Nat.mul_assoc,Nat.mul_comm w])⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_arc_factor
#print axioms A211384Rounding.orbit_arc_divisor
