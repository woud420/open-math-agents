import A211384Track22FiniteOrbitCodeOrder

/-!
# Orienting the two source indices by complementary size
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def OrbitCodePair (q z t b u v x y : Nat) :=
  CornerIndex z x ∧ CornerIndex z y ∧
  1<z/x ∧ z/x<z/y ∧ z/y<q ∧ (z/x)*(z/y)<2*q ∧ Nat.Coprime (z/x) (z/y) ∧
  Nat.lcm x y=z ∧ x∈orbitCodeSites q z b u ∧ y∈orbitCodeSites q z b v ∧
  Q q z∣t*orbitCodeLoss z b*Nat.lcm (cofaceFree q z x) (cofaceFree q z y)

theorem Peak.orbit_code_orient (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 0< i) (hp : 576*(i*i)≤p) (hq : 300*(i*i)≤q) (hw : 24*i≤z-1)
    (ht : 0<t) (hl : t*orbitCodeLoss z b*a (z-1)<a (z-1)^(i-2))
    (hx : CornerIndex z x) (hy : CornerIndex z y)
    (hx' : x=1 ∨ x∈orbitCodeSites q z b u) (hy' : y=1 ∨ y∈orbitCodeSites q z b v)
    (hd : Q q z∣t*orbitCodeLoss z b*Nat.lcm (cofaceFree q z x) (cofaceFree q z y))
    (ho : z/x≤z/y) : OrbitCodePair q z t b u v x y := by
  have ht' := Nat.mul_pos ht (orbit_code_loss z b)
  obtain ⟨ha,h₁,h₂,h₃,h₄⟩ := h.orbit_code_order hz hs hf hh hi hp hq hw ht' hl hx hy hd ho
  have he := (h.orbit_code_full hz hs hf hh hi hp hq hw ht' hl hx hy hd).1
  refine ⟨hx,hy,ha,h₁,h₂,h₃,h₄,he,hx'.resolve_left ?_,hy'.resolve_left ?_,hd⟩
  · rintro rfl
    rw [Nat.lcm_one_left] at he
    exact hy.2.1.ne he
  rintro rfl
  rw [Nat.lcm_one_right] at he
  exact hx.2.1.ne he

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_code_orient
