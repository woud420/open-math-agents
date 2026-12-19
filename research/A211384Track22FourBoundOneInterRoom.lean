import A211384Track22FourBoundOneInterRange

/-!
# The product of two undeleted primes absorbs the ceiling error
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem SingleInter.room (f : SingleInter n b p A t)
    (hd : Removed p A d) (hz : Removed p A z) (hy : Removed p A y)
    (h₁ : d<z) (h₂ : z<y) (hp : 41≤p) (ht : t≤d) (hi : 0<i) (hl : i*d≤2*(p*z)) :
    2*(p*z+i+2)≤(p*y-1)/3 := by
  have hv := f.space hz hy h₂ (by omega)
  obtain ⟨q,r,u,hq,hr,hq',hr',hu,he,hf,hg⟩ := hz.common hy f.pos h₂
  have h₃ : A=q*y := by rw [hg,he,hf];ac_rfl
  have h₄ := f.first q ⟨hq,Nat.dvd_mul_left_of_dvd ⟨y,h₃⟩ p⟩
  have h₅ := f.lo
  have h₆ : q∣d := by
    obtain ⟨s,hs,_,hh⟩ := hd
    have h₇ : q<s := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right d h)
        (Nat.mul_lt_mul_of_pos_left (by omega : d<y) (by omega))
      omega
    exact factor_of_other ⟨hq,y,h₃⟩ hh hs (by omega)
  have h₇ : 41*q≤d := by
    obtain ⟨r',hr₁,hr₂,hr₃⟩ := hz
    have hq' : Factor A q := ⟨hq,y,h₃⟩
    have h₁' := f.first r' ⟨hr₁,Nat.dvd_mul_left_of_dvd ⟨z,hr₃⟩ p⟩
    have hr₄ : q<r' := by
      have := Nat.mul_lt_mul_of_pos_left h₂ (by omega : 0<q)
      exact Nat.lt_of_mul_lt_mul_right (by omega : q*z<r'*z)
    obtain ⟨v,hv⟩ := h₆
    have hd' := hd.divides_other hr₁ hr₃ (by omega) f.pos
    have h₅' := factor_of_other ⟨hr₁,hd'⟩ hv hq (by omega)
    have hv' : 0<v := Nat.pos_of_mul_pos_left (by have := f.large;omega : 0<q*v)
    have h₆' := Nat.le_of_dvd hv' h₅'
    rw [hv,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₈ : p*z≤q*(p*y-6*(p*z)) := by
    have h₉ : u≤y-6*z := by
      have hs := Nat.lt_of_mul_lt_mul_right (by rw [Nat.mul_assoc,←he,←hf];exact hv : 6*q*u<r*u)
      have := Nat.mul_le_mul_right u (show 6*q+1≤r from hs)
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←he,←hf] at this
      omega
    rw [Nat.mul_left_comm 6,←Nat.mul_sub,Nat.mul_left_comm q p]
    exact Nat.mul_le_mul_left _ (by rw [he];exact Nat.mul_le_mul_left _ (by rwa [←he]))
  have h₉ := Nat.mul_le_mul_left p (show 6*z+1≤y from hv)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm] at h₉
  have ha := Nat.mul_le_mul_left i h₇
  rw [Nat.mul_left_comm i 41,Nat.mul_comm i q] at ha
  have hm := Nat.le_mul_of_pos_right q hi
  have h₁₀ : q*(6*(i+2)+1)≤q*(p*y-6*(p*z)) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm q 6,Nat.mul_add,Nat.mul_comm q 2]
    omega
  have := Nat.le_of_mul_le_mul_left h₁₀ (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.SingleInter.room
