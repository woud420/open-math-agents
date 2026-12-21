import A211384Track22OrbitArcLattice

/-!
# A short interval at the smaller scale forces a large decrease at the successor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_arc_next (h : Prior (p*p)) (hp : IsPrime p) (hd : 1<d) (hx : 1<x) (he : d*x=p-1)
    (hs : a (p*p)=a (p*p-1)+1) (hw : a (p*(p-1))+a p=a (p*p))
    (hu : Q d (p*x)=Q d ((p+1)*x)) :
    Q x (p+1) < Q x p ∧
    a p + a x ≤ Q x (p+1)*(a (p+1)-a p) ∧
    a p + a x ≤ Q x (p+1)*modulus (p+1) := by
  have hi := lt_index hd (by omega : 0<x)
  have h₁ := (h.orbit_arc_row hp hd hx he hs hw hu).2.1
  rw [Nat.mul_comm (p+1) x,Nat.mul_comm p x,←quot,←quot x p] at h₁
  have ha := orbit_mesh_left hp (by omega) (by rw [←he];exact Nat.dvd_mul_left .. : x∣p-1)
  have hb := Nat.le_of_dvd (q_pos (by omega : 0<x) (by omega : 0<p)) ha
  have hg := gap (by omega : p≤p+1)
  have hc : Q x (p+1)<Q x p := by
    apply Nat.lt_of_not_ge
    intro hh
    have h₀ : 2 ≤ a (p+1)-a p := by
      have hg' := divides (by have := odd_prime_not_even hp (by omega);omega : 2∣p-1)
      have hi' := divides (by have := odd_prime_not_even hp (by omega);omega : 2∣p+1)
      rw [show a 2=3 by decide] at hg' hi'
      have := prime_step hp (by omega)
      omega
    have hz := Nat.mul_le_mul hh (by omega : a p+2≤a (p+1))
    rw [Nat.mul_add,Nat.mul_comm _ 2] at hz
    have := positive (by omega : 0<x)
    omega
  have ht := Nat.mul_le_mul_right (a p) hc
  rw [Nat.succ_mul] at ht
  have he' : a p + a x ≤ Q x (p+1)*(a (p+1)-a p) := by
    rw [Nat.mul_sub];omega
  have hh := step_le (by omega : 3≤p+1)
  rw [Nat.add_sub_cancel] at hh
  exact ⟨hc,he',Nat.le_trans he' (Nat.mul_le_mul_left _ (by omega))⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_arc_next
