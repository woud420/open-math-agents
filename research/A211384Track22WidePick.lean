import A211384Track22WideTiny

/-!
# Selecting a peak where one bound suffices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def ExitBase (z : Nat) :=
  (∃ r x, IsPrime r ∧ z=r*x ∧ 1<x ∧ ¬IsPrime x) ∧ a z≠modulus z

def Favored (p q z : Nat) :=
  ExitBase z ∨ (PreferThree p q z ∧ ∀ i j d, Peak i j d → i*j*d=p*q*z → ¬ExitBase d)

theorem favored_peak (h : ¬Prior n) :
    ∃ p q z, Peak p q z ∧ Favored p q z ∧ p≤q ∧ p*q*z<n := by
  obtain ⟨i,j,d,hi,hj,he,hn⟩ := prefer_three h
  by_cases hh : ∃ p q z, Peak p q z ∧ p*q*z=i*j*d ∧ ExitBase z
  · obtain ⟨p,q,z,hp,hz,hx⟩ := hh
    rcases Nat.le_total p q with ht|ht
    · exact ⟨p,q,z,hp,.inl hx,ht,by omega⟩
    exact ⟨q,p,z,hp.symm,.inl hx,ht,by rw [Nat.mul_comm q p];omega⟩
  exact ⟨i,j,d,hi,.inr ⟨hj,fun p q z hp hz hx=>hh ⟨p,q,z,hp,hz,hx⟩⟩,he,hn⟩

theorem Favored.symm (h : Favored p q z) : Favored q p z := by
  unfold Favored PreferThree
  rwa [Nat.mul_comm q p]

theorem ExitBase.failure (h : Peak p q z) (hv : ExitBase z) (hb : 0<b)
    (hs : (test p q z).oneSided b) : ¬(test p q z).fits b := by
  obtain ⟨⟨r,x,hr,rfl,hx,hc⟩,ha⟩ := hv
  exact second_no_fit h hr hx hc ha hb hs

theorem Peak.favored_failure (h : Peak p q z) (hv : Favored p q z)
    (hc : ¬IsPrime z) (hu : hasPower (Q p z))
    (hz : 24≤z) (hb : 0<b) (hs : (test p q z).oneSided b)
    (ht : ¬ThreeDistinct z) (hp : ¬p^2∣z) (hq : ¬q^2∣z) :
    ¬(test p q z).fits b := by
  rcases hv with he|⟨hm,hi⟩
  · exact he.failure h hb hs
  intro hf
  obtain ⟨r,x,hr,_,hz',hx,hc',hh,ha⟩ := h.second_exit hc hu hz hb hs hf hm ht hp hq
  exact hi _ _ _ hh (by rw [hz'];ac_rfl) ⟨⟨q,x,h.pair.right,rfl,hx,hc'⟩,ha⟩

end A211384Rounding
#print axioms A211384Rounding.favored_peak
#print axioms A211384Rounding.Favored.symm
#print axioms A211384Rounding.ExitBase.failure
#print axioms A211384Rounding.Peak.favored_failure
