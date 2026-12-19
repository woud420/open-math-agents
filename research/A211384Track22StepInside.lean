import A211384Track22StepSix

/-!
# Twofold lower bound for the last interior term
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.step_inside (h : Prior n) (hz : 24≤z) (hp : IsPrime p)
    (hl : z≤p) (hn : p*z<n) :
    2*(a p*a (z-1))≤a (p*z-1) := by
  have ho := odd_prime_not_even hp (by omega)
  have h₁ := Nat.le_mul_of_pos_right p (by omega : 0<z)
  have hv : (p+1)*(z-1)≤p*z-1 := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
    omega
  obtain ⟨u,hu,ht,hw⟩ : ∃ u, 0<u ∧ ¬2∣u ∧ p-1≤2*u ∧ 2*u≤p+1 := by
    by_cases hh : 4∣p-1
    · exact ⟨(p+1)/2,by omega,by omega,by omega,by omega⟩
    exact ⟨(p-1)/2,by omega,by omega,by omega,by omega⟩
  have h₀ := prime_ratio hp (by omega)
  have hh := Nat.mul_le_mul_right (a (z-1)) h₀
  rw [Nat.mul_assoc,Nat.mul_assoc] at hh
  have hi := Nat.mul_le_mul_right (a (z-1))
    (h.step_six (by omega : 23≤z-1) (by
      have := Nat.mul_le_mul_right (z-1) (by omega : 2≤p+1)
      omega))
  rw [quot] at hi
  have he : 2*u*(z-1)≤p*z-1 := Nat.le_trans (Nat.mul_le_mul_right _ hw.2) hv
  by_cases ho' : 2∣z
  · let i := (p+1)/2
    have hs : 2*i=p+1 := by unfold i;omega
    have ht' := h.product (by omega : 0<i) (by omega : 0<z-1) (by decide : 1<2)
      (.inr (by omega)) (by rw [show i*((z-1)*2)=2*i*(z-1) by ac_rfl,hs];omega)
    rw [Nat.mul_comm i 2,Nat.mul_comm (z-1) 2,show a 2=3 by decide,
      ←Nat.mul_assoc i 2,Nat.mul_comm i 2,hs] at ht'
    have hr := Nat.le_trans (Nat.mul_le_mul (term_mono (Nat.le_succ p)) hi)
      (Nat.le_trans ht' (Nat.mul_le_mul_right _ (term_mono hv)))
    rw [Nat.mul_left_comm,Nat.mul_comm _ 3] at hr
    omega
  obtain ⟨v,hv'⟩ := (by omega : 2∣z-1)
  have hc : u*(v*4)≤p*z-1 := by
    rw [hv'] at he
    exact Nat.le_trans (Nat.le_of_eq (by rw [show 4=2*2 by decide];ac_rfl)) he
  have ha := h.product hu (by omega : 0<v) (by decide : 1<4) (.inl ht) (by omega)
  have h₂ := Nat.le_mul_of_pos_right (2*u) (by omega : 0<z-1)
  have h₃ := Nat.mul_le_mul_left (2*u) (by omega : 2≤z-1)
  have hb := Nat.mul_le_mul_right (a (2*u)) (h.step_six (by omega : 23≤2*u)
    (by omega))
  rw [quot,show 2*(2*u)=u*4 by omega] at hb
  rw [show 2*(z-1)=v*4 by omega] at hi
  rw [show a 4=6 by decide] at ha
  have hr := Nat.le_trans
    (Nat.mul_le_mul (Nat.le_trans (Nat.mul_le_mul_left 6 (term_mono hw.1)) hb) hi)
    (Nat.le_trans ha (Nat.mul_le_mul_right _ (term_mono hc)))
  rw [Nat.mul_mul_mul_comm 6,Nat.mul_comm _ 6] at hr
  omega

end A211384Rounding
#print axioms A211384Rounding.Prior.step_inside
