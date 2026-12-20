import A211384Track22FiniteReturnHeight
import A211384Track22FiniteSquareDilationDirect

/-!
# Uniform growth proportional to the binary length of the multiplier
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

open private dilation_scale from A211384Track22FiniteSquareDilationDirect

theorem TriplingCap.return_growth (h : TriplingCap z k) (hd : 12≤dilationDepth z) :
    z<k^(2*(20*dilationDepth z+1)) := by
  obtain ⟨j,hj,hu,hz,hr⟩ := dilation_scale rfl rfl hd
  obtain ⟨d,hd₁,hd₂,hr'⟩ := dilation_record (by omega : 10≤dilationDepth z) hj hu
  change 2^(j+20*dilationDepth z+6)≤z at hz
  rw [show j+20*dilationDepth z+6=j+20*dilationDepth z+1+5 by omega,Nat.pow_add] at hz
  have ht := h.two d (by omega) (by omega)
  have hv := Nat.lt_of_lt_of_le hr' (Nat.pow_le_pow_left ht _)
  rw [Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two]
  exact Nat.lt_of_lt_of_le hr (Nat.mul_self_le_mul_self hv.le)

theorem Prior.return_power (h : Prior n) (hp : 3≤p) (hz : 12≤z) (hn : p*z≤n)
    (hd : 12≤dilationDepth z) :
    z^(Nat.log 2 p)<Q p z^(6*(20*dilationDepth z+1)) := by
  obtain ⟨m,k,hm,hp',cap,hk⟩ := h.return_multi hp hz hn
  have ht := Nat.log_mono_right (b:=2) hp'
  rw [Nat.log_pow (by decide)] at ht
  have hv := Nat.pow_lt_pow_left (cap.return_growth hd) (by omega : 3*m≠0)
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0<z) ht)
  rw [←Nat.pow_mul,show 2*(20*dilationDepth z+1)*(3*m)=m*(6*(20*dilationDepth z+1)) by ring,
    Nat.pow_mul k] at hv
  exact Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_left hk _)

def returnThreshold (z b : Nat) := 2^(b*(6*(20*dilationDepth z+1)))

theorem Prior.return_threshold (h : Prior n) (hp : 3≤p) (hz : 12≤z) (hn : p*z≤n)
    (hd : 12≤dilationDepth z) (ht : returnThreshold z b≤p) :
    z^b<Q p z := by
  have hl := Nat.le_log_of_pow_le (by decide : 1<2) ht
  by_contra! he
  have hv := Nat.pow_le_pow_left he (6*(20*dilationDepth z+1))
  rw [←Nat.pow_mul] at hv
  exact Nat.not_lt_of_ge (Nat.le_trans hv (Nat.pow_le_pow_right (by omega) hl))
    (h.return_power hp hz hn hd)

end A211384Rounding
#print axioms A211384Rounding.TriplingCap.return_growth
#print axioms A211384Rounding.Prior.return_power
#print axioms A211384Rounding.Prior.return_threshold
