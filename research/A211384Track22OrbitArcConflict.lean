import A211384Track22OrbitArcFloor

/-!
# Incompatibility of overlapping flat scales with complementary divisor two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_conflict (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x))
    (hv : Q x (p*d)=Q x ((p+1)*d)) (ho : ¬2∣d) :
    Q d 2 < Q d x ∧ 4≤x := by
  have hi := lt_index hd (by omega : 0<x)
  have hf := lt_index hp.large (by omega : 0<p)
  have hb := (h.orbit_arc_odd_three hp hd hx he hs hw hu ho).2.1
  have hl := (h.orbit_arc_next hp hx hd (by rw [Nat.mul_comm,he]) hs hw hv).1
  have hp' := odd_prime_not_even hp (by omega)
  have hx' := (twoPrime.coprime_of_not_dvd ho).dvd_of_dvd_mul_left
    (by omega : 2∣d*x)
  have hn := Nat.mul_le_mul_right (p+1) (Nat.le_mul_of_pos_right d (by omega : 0<x))
  rw [he,Nat.sub_mul,Nat.one_mul,Nat.mul_succ p p] at hn
  have h₀ : (p/2+1)*2=p+1 := by omega
  have h₁ := h.row (by omega : 0<d) (by omega : 0<p/2+1) (by decide : 1<2)
    (.inl ho) (by rw [h₀];omega)
  rw [h₀] at h₁
  have h₂ : x≠2 := by intro he';rw [he'] at hb;omega
  exact ⟨by omega,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_conflict
