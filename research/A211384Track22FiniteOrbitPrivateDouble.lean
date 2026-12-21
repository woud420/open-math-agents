import A211384Track22FiniteOrbitPrivatePay

/-!
# Extracting the two covering terms from maximal sites
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_private_double (hq : IsPrime q) (hy : 0<y)
    (hd : y∣z) (hn : y<2^n)
    (hm : (orbitPrivateMax (orbitPrivate q z t b y)).card=2) :
    ∃ x w,x∈orbitPrivate q z t b y ∧ w∈orbitPrivate q z t b y ∧ y/x≤y/w ∧
      cofaceFree q z y∣t*Nat.lcmUpto b^n*Nat.lcm (cofaceFree q z x) (cofaceFree q z w) := by
  have ht : ∀ v∈orbitPrivate q z t b y,0<v :=
    fun _ hv=>Nat.pos_of_dvd_of_pos (orbit_private_dvd hv) hy
  obtain ⟨x,w,_,he⟩ := Finset.card_eq_two.mp hm
  have hx := show x∈orbitPrivateMax (orbitPrivate q z t b y) by simp [he]
  have hw := show w∈orbitPrivateMax (orbitPrivate q z t b y) by simp [he]
  have hx' := (Finset.mem_filter.mp hx).1
  have hw' := (Finset.mem_filter.mp hw).1
  have h₀ : ∀ v∈orbitPrivate q z t b y,v∣x ∨ v∣w := by
    intro v hv
    obtain ⟨u,hu,hu',h₁⟩ := orbit_private_maximal ht hv
    have h₂ : u∈orbitPrivateMax (orbitPrivate q z t b y) := Finset.mem_filter.mpr ⟨hu,h₁⟩
    rw [he,Finset.mem_insert,Finset.mem_singleton] at h₂
    rcases h₂ with rfl|rfl
    · exact .inl hu'
    exact .inr hu'
  have h₁ := orbit_private_pay hq (ht _ hx') (ht _ hw') hy hd hn h₀
  rcases le_total (y/x) (y/w) with ho|ho
  · exact ⟨x,w,hx',hw',ho,h₁⟩
  rw [Nat.lcm_comm] at h₁
  exact ⟨w,x,hw',hx',ho,h₁⟩

end A211384Rounding
#print axioms A211384Rounding.orbit_private_double
