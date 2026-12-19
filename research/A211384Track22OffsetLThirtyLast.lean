import A211384Track22OffsetLThirtyMiddle

/-!
# Adjusting the final placements to fit four doublings and one tripling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_thirty_last (h : Prior n) (hp : 31≤p) (hp' : p≤47) (hz : 10000≤z)
    (ht : 6*(p*z)≤t) (hn : 2*t<n) (hg : Q 2 z≤b) (hi : Q 2 (p*z)≤b)
    (hj : Q 2 t≤b) :
    Q p z≤b^4*(Q 2 ((61*t+99)/100)*Q 3 ((t+2)/3)) := by
  have hs := Nat.mul_le_mul_right z hp
  have hr := Nat.mul_le_mul_right z hp'
  let w := (p*z+2)/3
  have hw : p*z≤3*w ∧ 3*w≤p*z+2 := by unfold w;omega
  obtain ⟨y,hy,hy',hz',ha⟩ := h.off_five_five (by omega) (by omega : 2*(p*z)+100≤t)
    (by omega : 5*(p*z)+100≤24*(5*(2*z))) hn hj
  obtain ⟨i,h₁,h₂,h₃⟩ := ceil_mul (by omega : 0<2*z) (by omega : 0<w)
  have hb := h.fo_compress (by omega : 1<2*z) (by decide : 0<5) h₁ (.inl (by decide))
    h₂ (by omega) hw.1 (by omega) hi
  obtain ⟨j,h₄,h₅,h₆⟩ := ceil_mul (by omega : 0<w) (by omega : 0<(61*t+99)/100)
  have hc := h.fo_compress (by omega : 1<w) (by decide : 0<3) h₄ (.inl (by decide))
    h₅ (by omega) (by omega : t≤2*((61*t+99)/100)) hn hj
  have hd := Nat.le_trans hb (Nat.mul_le_mul_left _ hc)
  have he := Nat.mul_le_mul hd (Nat.mul_le_mul_right (a z) hg)
  rw [quot,quot] at he
  have hf := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono hy') he))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<z))
  rw [quot]
  apply Nat.le_trans hf
  rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)

theorem Prior.off_thirty_pack (h : Prior n) (hp : 31≤p) (ht : 10000≤t)
    (hn : 2*(p*t)<n) (hk : Q 2 (p*t)≤b) :
    Q 2 ((t+1)/2)^3*(Q 2 ((61*t+99)/100)*Q 3 ((t+2)/3))≤b*Q p t := by
  have hs := Nat.mul_le_mul_right t hp
  let d := (t+1)/2
  let u := (61*t+99)/100
  let v := (t+2)/3
  have hd : t≤2*d ∧ 2*d≤t+1 := by unfold d;omega
  have hu : 61*t≤100*u ∧ 100*u≤61*t+99 := by unfold u;omega
  have hv : t≤3*v ∧ 3*v≤t+2 := by unfold v;omega
  have ha := h.row (by decide : 0<3) (by decide : 0<3) (by omega : 1<v)
    (.inl (by decide)) (by omega)
  have hb := Nat.mul_le_mul ha (term_mono hv.1)
  rw [quot] at hb
  have hc := h.row (by decide : 0<2) (by decide : 0<5) (by omega : 1<u)
    (.inr (by decide)) (by omega)
  have hh := Nat.mul_le_mul hc (Nat.le_trans hb (term_mono (by omega : 3*(3*v)≤5*u)))
  rw [quot] at hh
  have he := h.repeat_odd (by omega : 1<d) (by decide : 0<13) (by decide) (m:=3)
    (by change 8*(14*d)≤2*(p*t)+d;omega) hn
  have hi := Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hh
    (term_mono (by omega : 2*(5*u)≤13*d)))) he
  have hj := Nat.mul_le_mul_right (a (p*t)) hk
  rw [quot] at hj
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc b,quot,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans hi hj

end A211384Rounding
#print axioms A211384Rounding.Prior.off_thirty_last
#print axioms A211384Rounding.Prior.off_thirty_pack
