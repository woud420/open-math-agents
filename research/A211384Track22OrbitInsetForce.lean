import A211384Track22OrbitInsetSource

/-!
# A large factor survives cancellation of both the half index and the small prefix
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_inset_trigger (hk : 2 ≤ k) (hx : orbitInsetCap k < x)
    (hu : ∀ v, x = 2*v → orbitInsetCap k < Q 2 v) :
    ∃ i w, k < i ∧ 0 < w ∧ ¬2 ∣ w ∧ x = w*i ∧ a i ≠ modulus i ∧
      a i ≤ 2*a (i-1) := by
  obtain ⟨hc,ha⟩ := orbit_inset_sup k
  have h₁ : 1 < x := by omega
  have hs : ∃ b, ¬a x ∣ b ∧ (∀ i, 0 < i → i ≤ k → a i ∣ b) ∧
      (∀ i, 0 < i → 2*i ∣ x → a i ∣ b) := by
    by_cases he : 2 ∣ x
    · obtain ⟨v,hv⟩ := he
      have hh := hu v hv
      have hp := positive (by omega : 0 < v)
      refine ⟨orbitInsetCap k*a v,?_,fun i hi hl => Nat.dvd_mul_right_of_dvd (ha i hi hl) _,?_⟩
      · have ht := Nat.mul_lt_mul_of_pos_right hh hp
        rw [quot,← hv] at ht
        exact fun hd => Nat.not_le_of_lt ht (Nat.le_of_dvd (Nat.mul_pos hc hp) hd)
      intro i _ hd
      rw [hv] at hd
      exact Nat.dvd_mul_left_of_dvd
        (divides (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd)) _
    exact ⟨orbitInsetCap k,fun hd => Nat.not_le_of_lt (Nat.lt_trans hx (above h₁))
      (Nat.le_of_dvd hc hd),ha,fun i _ hd =>
        False.elim (he (Nat.dvd_trans (Nat.dvd_mul_right ..) hd))⟩
  obtain ⟨b,hb,hi,he⟩ := hs
  obtain ⟨i,w,hl,hw,ho,hf,hn,ht,_⟩ :=
    orbit_inset_source (by omega : 0 < x) hb hi he hk
  exact ⟨i,w,hl,hw,ho,hf,hn,ht⟩

theorem Prior.orbit_inset_raise (h : Prior n) (hx : 3 ≤ x)
    (hn : x*(x-1) < n) (hl : a x ≤ 2*a (x-1))
    (hb : ∀ v, x-1 ≤ v → v ≤ x → ¬2 ∣ v → 6*b < Q 2 v) :
    b*(a x*a x) < a (x*(x-1)) := by
  have hm := h.orbit_mesh_neighbor (b:=6*b+1) hx hn hb
  have ht := Nat.mul_le_mul_left (a x) hl
  rw [Nat.mul_left_comm (a x)] at ht
  have hv := Nat.mul_le_mul_left (3*b) ht
  rw [← Nat.mul_assoc (3*b) 2, Nat.mul_right_comm 3 b 2, show 3*2 = 6 by decide] at hv
  rw [Nat.add_mul,Nat.one_mul, Nat.mul_assoc 6 b] at hm
  have := Nat.mul_pos (positive (by omega : 0 < x)) (positive (by omega : 0 < x-1))
  rw [Nat.mul_assoc 3 b, Nat.mul_assoc 6 b] at hv
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_inset_trigger
#print axioms A211384Rounding.Prior.orbit_inset_raise
