import A211384Track22EdgeTop

/-!
# A stronger test using all terms strictly before the top index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def edge (p q z : Nat) :=
  {test p q z with left := G p q z*(a (p*q*z-1)+1)}

theorem Crossing.edge_valid (h : Crossing p q z) : (edge p q z).fits (a z) := by
  have hp := h.hp
  have hq := h.hq
  have hz := h.hz
  have hu := Nat.mul_pos (Nat.mul_pos (by omega : 0<p) (by omega : 0<q)) (by omega : 0<z)
  have hi := gap (by omega : p*q*z-1≤p*q*z)
  have hl : a (p*q*z-1)+1≤a (p*q*z) := by omega
  have hd : G p q z ∣ Q p z := Nat.gcd_dvd_left ..
  have he : G p q z ∣ Q q z := Nat.gcd_dvd_right ..
  simp only [Test.fits,edge,test,rounded_exact hp hz hd,rounded_exact hq hz he]
  refine Nat.le_trans (Nat.mul_le_mul_left _ hl) ?_
  rw [balance hp hq hz]
  exact Nat.mul_le_mul_right _ (top_bound hp hq hz h.drop)

theorem Crossing.edge_witness (h : Crossing p q z) (hi : 1<i) (hl : i≤z)
    (hd : d∣a i) (hf : ¬(edge p q z).fits (proposal a i d z)) :
    z<2*i ∧ a i=a (i-1)+1 ∧ a z-(a i+(z-i))<d :=
  Test.window h.edge_valid growth hi hl hd hf

def edgeBound (p q z b : Nat) :=
  (edge p q z).cost b<(edge p q z).left*b

theorem Crossing.edge_interval (h : Crossing p q z)
    (hi : 1<i) (hl : i≤z) (hd : d∣a i) (h₁ : edgeBound p q z (proposal a i d z))
    (h₂ : edgeBound p q z (largest z)) :
    ¬(edge p q z).fits (proposal a i d z) ∧ a i=a (i-1)+1 := by
  have he : a z<proposal a i d z :=
    Nat.lt_of_not_ge fun hv => (edge p q z).blocked
      ((edge p q z).cost_le proposal_pos hv (step_le h.hz) h₁ h₂) h.edge_valid
  have hf := (edge p q z).below (Nat.le_of_lt he) h₁
  exact ⟨hf,(h.edge_witness hi hl hd hf).2.1⟩

end A211384Rounding
#print axioms A211384Rounding.Crossing.edge_valid
#print axioms A211384Rounding.Crossing.edge_witness
#print axioms A211384Rounding.Crossing.edge_interval
