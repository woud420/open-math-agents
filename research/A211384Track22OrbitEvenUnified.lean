import A211384Track22OrbitEvenForce

/-!
# A strict scale comparison at every prime square regardless of width
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_even_unified (h : Prior (p*p)) (hp : IsPrime p)
    (hj : 1<j) (he : p=2*j+1) (hs : a (p*p)=a (p*p-1)+1)
    (hg : Q 2 j < Q 2 (p-1)) :
    ∃ T, Q p p=a (p-1)*T+1 ∧ orbitMesh p j < T ∧
      a (p-1)*a p+Q 2 j*a (p*j)+a p ≤ a (p*p) := by
  have hd := orbit_mesh_eq hp (by omega) (show j∣p-1 by rw [show p-1=2*j by omega];exact Nat.dvd_mul_left ..)
  have hb : Q p j=orbitMesh p j*a p := by
    apply Nat.eq_of_mul_eq_mul_right (positive (by omega : 0<j))
    rw [quot,Nat.mul_comm p,←quot j p,←hd,Nat.mul_right_comm]
  have ht : ∃ T, Q p p=a (p-1)*T+1 ∧ orbitMesh p j < T := by
    by_cases hv : 2∣j
    · obtain ⟨T,hl,_,_,hm⟩ := h.orbit_even_force hp hj he hv hs hg
      exact ⟨T,hl,Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hm⟩
    have hh := h.orbit_even_wide hp (by decide : 1<2) hj (by omega)
      (by intro _ hv';rw [show (p-1)/2=j by omega] at hv';contradiction)
      (show 2=2*1 by decide) (by decide) (.inl rfl) (by rwa [Nat.one_mul])
    obtain ⟨T,_,_,_,_,_,_,_,hl,_⟩ := orbit_bow_square hp hj he hs
    rw [quot,show 2*j=p-1 by omega] at hl
    have hm := quot p p
    rw [hl,Nat.succ_mul] at hm
    have hu := gap (Nat.mul_le_mul_left p (Nat.sub_le p 1))
    have hp₀ := Nat.mul_lt_mul_of_pos_left (by omega : p-1<p) (by omega : 0<p)
    rw [←quot p (p-1)] at hu
    have h₁ : Q p (p-1)≤T*a p := by
      apply Nat.le_of_not_lt
      intro hf
      have h₂ := Nat.mul_le_mul_right (a (p-1)) hf
      rw [Nat.succ_mul,Nat.mul_right_comm T,Nat.mul_comm T (a (p-1))] at h₂
      have h₃ := prime_step hp (by omega)
      have h₄ := Nat.le_mul_of_pos_right 2 (show 0<j by omega)
      have h₅ := positive (by omega : 0<p-1)
      have := Nat.mul_sub p p 1
      rw [Nat.mul_one] at this
      have h₆ := Nat.le_mul_of_pos_right p (by omega : 0<p)
      have hi := gap (show p*(p-1)≤p*p by omega)
      rw [←quot p (p-1)] at hi
      rw [show p*(p-1)=p*p-p by omega,show p*p-(p*p-p)=p by omega] at hi
      omega
    rw [hb] at hh
    refine ⟨T,hl,Nat.lt_of_mul_lt_mul_right (show orbitMesh p j*a p<T*a p from ?_)⟩
    have := positive (by omega : 0<p)
    omega
  obtain ⟨T,hl,hu⟩ := ht
  refine ⟨T,hl,?_⟩
  have h₁ := Nat.mul_le_mul_right (a p) (Nat.mul_le_mul_left (a (p-1)) hu)
  rw [Nat.mul_succ,Nat.add_mul] at h₁
  have hm := quot p p
  rw [hl,Nat.succ_mul] at hm
  have ha : Q 2 j*a (p*j)=a (p-1)*orbitMesh p j*a p := by
    rw [←quot p j,hb,show p-1=2*j by omega,←quot 2 j];ac_rfl
  rw [ha]
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_even_unified
