import A211384Track22OrbitTightFloor

/-!
# A unit step at a prime square with no large final rise gives a floor test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def orbitBlockTest (p t q A : Nat) : Prop :=
  let z := (A-1)/a q % a (q-1)
  let d := (A-1)/(a (q-1)*a q)
  t ≤ z ∧ z < a p ∧ a t ∣ z ∧
    residual (a t) (a (q-1)*a q) ∣ d ∧
    (A-1)/a (q-1) % a q = z

theorem orbit_block_test (hp : 3 ≤ p) (h : OrbitBand ((p-1)*p) (p*p) (a p))
    (c : OrbitCross p t q) (ht : 0 < t) :
    orbitBlockTest p t q (a (p*p)) := by
  have := c.large
  obtain ⟨d,z,hz,hw,he,ha,hf,hu,hv,_⟩ := h.floors c.start c.stop
    (term_mono (by omega)) c.unit (by omega)
  unfold orbitBlockTest
  dsimp only
  rw [hu, hf]
  rw [Nat.mul_assoc] at ha
  exact ⟨hz,hw,he,(residual_spec (positive ht)).mpr ha,hv⟩

theorem orbit_square_gap (hp : IsPrime p) (hl : 3 ≤ p)
    (hu : a (p*p) = a (p*p-1)+1) :
    OrbitBand ((p-1)*p) (p*p) (a p) ∨
    a ((p-1)*p)+a p*a p ≤ a (p*p) := by
  have hx := prime_step hp hl
  have he : p*p-1 = (p-1)*(p+1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
    have := Nat.le_mul_of_pos_right p (by omega : 0 < p)
    omega
  have hd := divides (show p-1 ∣ p*p-1 from ⟨p+1,he⟩)
  have hi := divides (Nat.dvd_mul_right (p-1) p)
  have hm := divides (Nat.dvd_mul_left p (p-1))
  have hj := divides (Nat.dvd_mul_right p p)
  have hv := Nat.mul_lt_mul_of_pos_right (by omega : p-1 < p) (by omega : 0 < p)
  have := gap (Nat.le_of_lt hv)
  obtain ⟨m,hf⟩ := Nat.exists_eq_add_of_le (by omega : a ((p-1)*p) ≤ a (p*p-1))
  have hm' : a p ∣ m+1 := by
    rw [hu,hf,Nat.add_assoc] at hj
    exact (Nat.dvd_add_iff_right hm).mpr hj
  rw [hf] at hd
  have hg := (Nat.dvd_add_iff_right hi).mpr hd
  obtain ⟨v,he'⟩ := hm'
  rw [hx, Nat.add_mul, Nat.one_mul] at he'
  have ha : a (p-1) ∣ v-1 := by
    have hv' : m = a (p-1)*v + (v-1) := by
      have : 0 < v := by
        by_cases h : v = 0
        · rw [h,Nat.mul_zero] at he'
          omega
        omega
      omega
    rw [hv'] at hg
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr hg
  by_cases ht : v ≤ 1
  · left
    refine ⟨positive (by omega),?_⟩
    have := Nat.mul_le_mul_left (a (p-1)) ht
    rw [Nat.mul_one] at this
    omega
  have := Nat.le_of_dvd (by omega : 0 < v-1) ha
  have hh := Nat.mul_le_mul_left (a p) (by omega : a p ≤ v)
  have hmul : a p*v = m+1 := by rw [hx, Nat.add_mul, Nat.one_mul, he']
  rw [hmul] at hh
  right
  omega

end A211384Rounding
#print axioms A211384Rounding.orbit_block_test
#print axioms A211384Rounding.orbit_square_gap
