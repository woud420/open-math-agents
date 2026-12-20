import A211384Track22FiniteFourthDescent

/-!
# A two-remainder test with an explicit growth threshold
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def FourthSeparated (p z R m : Nat) :=
  let D := Q p z
  let r := Q p (z-1)%D
  72*m*D≤r*R ∧ 72*m*D≤(D-r)*R

theorem FourthWindow.separation {P K R : Nat} (ha : FourthWindow P K R m u)
    (hk : 0<K) (hl : 72*m*K≤P%K*R) (hr : 72*m*K≤(K-P%K)*R) : False := by
  have ht := Nat.mod_lt P hk
  have hd := Nat.mod_add_div P K
  have he := congrArg (· * R) hd
  simp only [Nat.add_mul] at he
  rw [Nat.sub_mul] at hr
  rcases ha.neighbors hk with h|h
  · unfold FourthWindow at h
    omega
  unfold FourthWindow at h
  rw [Nat.mul_succ, Nat.add_mul] at h
  omega

theorem FourthAligned.separation (h : FourthAligned p q z) (hp : 0<p) (hz : 0<z)
    (hr : r≤a (Nat.sqrt z)) (hs : FourthSeparated p z r (multiplier (p*q*z))) : False := by
  obtain ⟨_,u,_,_,hw,_⟩ := h
  exact hw.separation (q_pos hp hz)
    (le_trans hs.1 (Nat.mul_le_mul_left _ hr)) (le_trans hs.2 (Nat.mul_le_mul_left _ hr))

theorem Peak.fourth_separated (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : z.primeFactors.card≤8) (hr : r≤a (Nat.sqrt z))
    (hl : FourthSeparated p z r (multiplier (p*q*z)))
    (hd : FourthSeparated q z r (multiplier (p*q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) := by
  apply h.fourth_exclude hz hc hs hh ht
  · exact fun ha=>ha.separation (Nat.zero_lt_of_lt h.pair.left.large) (by omega) hr hl
  exact fun ha=>ha.separation (Nat.zero_lt_of_lt h.pair.right.large) (by omega) hr
    (by rwa [Nat.mul_comm q p])

theorem Peak.fourth_rate (h : Peak p q z) (hz : 27≤z)
    (hc : ¬Nat.Prime z)
    (hs : (test p q z).oneSided (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : z.primeFactors.card≤8)
    (hl : k=Nat.log 2 (Nat.sqrt z)) (hb : b=Nat.log 2 k+1) (hu : 12≤b)
    (hv : c*(352*b)≤k^2)
    (ha : FourthSeparated p z (2^c) (multiplier (p*q*z)))
    (hd : FourthSeparated q z (2^c) (multiplier (p*q*z))) :
    FailedComposite p q z ∧ Earlier (p*q*z) :=
  h.fourth_separated hz hc hs hh ht (h.before.root_dilation h.base
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
      (Nat.zero_lt_of_lt h.pair.right.large))) hl hb hu (by
        rw [←Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) hv)) ha hd

end A211384Rounding
#print axioms A211384Rounding.FourthWindow.separation
#print axioms A211384Rounding.FourthAligned.separation
#print axioms A211384Rounding.Peak.fourth_separated
#print axioms A211384Rounding.Peak.fourth_rate
