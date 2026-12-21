import A211384Track22FiniteGreedyOriginWideSecond
import A211384Track22OrbitStep

/-!
# Projecting one repeated peak at every prime from twenty-three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_wide_step (h : Peak p p z) (hz : 200≤z)
    (hp : 23≤p) (hu : 0<u) (ho : ¬2∣u)
    (hc : 0<c) (he : c≤3) (hv : 16*(c*u)≤15*p)
    (hl : p*z≤u*((c+1)*(z-1))) :
    Q c (z-1)*a z<a ((c+1)*(z-1)) := by
  have hw := Nat.le_mul_of_pos_left u hc
  have hp' := Nat.mul_le_mul_right z (show u≤p by omega)
  obtain ⟨t,ht,ha,hb⟩ := ceil_mul hu (by positivity : 0<p*z)
  rw [Nat.mul_comm t u] at ha hb
  have h₁ : 1<t := by
    by_contra! ho'
    have := Nat.mul_le_mul_left u ho'
    have := Nat.mul_le_mul_left p hz
    omega
  have h₂ : t≤(c+1)*(z-1) := by
    apply Nat.le_of_lt_add_one
    apply Nat.lt_of_mul_lt_mul_left (a:=u)
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have h₃ : c*(u*(u*t)+2*(z-1))≤p*p*z := by
    have h₄ := Nat.mul_le_mul hv hb.le
    have h₅ := Nat.mul_le_mul_left p (show u≤p by omega)
    have h₆ := Nat.mul_le_mul_left (p*p) hz
    have h₇ := Nat.mul_le_mul_right z (Nat.mul_le_mul hp hp)
    have h₈ := Nat.mul_le_mul_right (2*(z-1)) he
    have h₉ := Nat.sub_le z 1
    nlinarith only [h₄,h₅,h₆,h₇,h₈,h₉,Nat.zero_le z]
  exact lt_of_lt_of_le (h.orbit_step h₁ hu hu (.inl ho) ha ha hc (by omega) h₃)
    (term_mono h₂)

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_wide_step
