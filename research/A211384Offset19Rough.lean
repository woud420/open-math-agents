import A211384Offset19Shifted

/-!
# An exclusion of small composite divisors of (t − 1) / 2
-/
namespace A211384Offset19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
open A211384Bit19
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

private theorem row_gap (hb : balanced t) (hr : 2*r=3*t-1) (hp : t.Prime)
    (ht : t%32=11) (hl : m<t) (hu : 3*t<4*m)
    (he : mult 2 (2*m-1)=3) (h₄ : a (4*m)≤56*a m) :
    ¬24∣a (r-1) ∧ (12∣a (r-1) → ¬8∣a (t-1)) := by
  have ha := increasing hl
  have hv := increasing hu
  have hy : mult 3 t<56 := Nat.lt_of_mul_lt_mul_right
    (show mult 3 t*a t<56*a t by rw [←mult_eq];omega)
  obtain ⟨hx,_,hg⟩ := hb.row hr hp ht hy
  have h₀ := ((allowed (by omega) hp hy hb.2.1).2 ht).2.1
  have h₁ := (by decide +kernel : 72∣a 16).trans (term_dvd (show 16∣r by omega))
  have h₂ := increasing (show r-1<r by omega)
  have h₃ : a (3*(t-1))=mult 3 t*a (t-1) := by rw [mult_eq 3 (t-1),hb.2.1]
  have h₅ : a (3*(t-1))=mult 2 r*a (r-1) := by
    have hh := hb.2.2
    rw [show (3*t-1)/2=r by omega] at hh
    rw [show 3*(t-1)=2*(r-1) by omega,mult_eq 2 (r-1),hh]
  have h₆ : ¬24∣a (r-1) := by
    intro h
    obtain ⟨_,hh,hh'⟩ := (show a r-a (r-1)=24 ∧ mult 2 r=2 ∧ mult 3 t=52 by omega)
    have h₇ := increasing (show 2*(2*m-1)<4*m by omega)
    rw [mult_eq 2 (2*m-1),he] at h₇
    have h₈ := increasing (show r-1<2*m-1 by omega)
    have h₉ : a m≤a (t-1) := by
      rcases lt_or_eq_of_le (show m≤t-1 by omega) with hi|hi
      · exact (increasing hi).le
      rw [hi]
    rw [hh] at h₅
    rw [hh'] at h₃
    omega
  refine ⟨h₆,fun hd hw => ?_⟩
  have h₇ : 32∣a (3*(t-1)) := by
    rw [h₃]
    exact Nat.mul_dvd_mul (show 4∣mult 3 t by omega) hw
  have h₈ := increasing (show 3*(t-1)<3*t-1 by omega)
  have h₉ := increasing (show 3*t-1<3*t by omega)
  rw [mult_eq 3 t,OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one,←h₃] at h₉
  rw [←hr,mult_eq] at h₉
  rcases hx with hh|hh|hh|hh|hh|hh <;> rw [hh] at h₅ h₉ <;> omega

private theorem check_four (hx : 3 ∣ x) (hu : x<48)
    (hℓ : 0<x) (h₀ : ¬5∣u) (h₁ : ¬18∣u) (h₂ : 12∣v → ¬8∣u) :
    ¬25∣x*u ∧ (2∣u → ¬405∣x*u) ∧ (12∣v → ¬80∣x*u) := by
  have hp : Nat.Coprime 5 u := Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr h₀
  have h₃ : ¬25∣x*u := by
    intro h
    have := (hp.pow_left 2).dvd_of_dvd_mul_right h
    omega
  have h₄ : 5∣x*u → x=15 ∨ x=30 ∨ x=45 := by
    intro h
    have := hp.dvd_of_dvd_mul_right h
    omega
  refine ⟨h₃,fun h k => ?_,fun h k => ?_⟩
  · rcases h₄ (by omega) with rfl|rfl|rfl <;> omega
  rcases h₄ (by omega) with rfl|rfl|rfl <;> have := h₂ h <;> omega


def Rough (u v w z : ℕ) : Prop :=
  ¬18∣u ∧ ¬5∣z ∧ ¬72∣z ∧ ¬24∣v ∧ ¬25∣w ∧ (2∣u → ¬405∣w) ∧ (12∣v → ¬80∣w)

instance (u v w z : ℕ) : Decidable (Rough u v w z) := by unfold Rough;infer_instance

theorem balanced.rough (hb : balanced t) (hp : t.Prime) (ht : t%32=11)
    (hl : m<t) (hu : 3*t<4*m) (he : mult 2 (2*m-1)=3)
    (h₃ : a (3*m)≤48*a m) (h₄ : a (4*m)≤56*a m) (hd : 2*d∣t-1) :
    Rough (a (2*d)) (a (3*d)) (a (4*d)) (a (6*d)) := by
  let r := (3*t-1)/2
  have hr : 2*r=3*t-1 := by unfold r;omega
  obtain ⟨h₀,h₁⟩ := row_gap hb hr hp ht hl hu he h₄
  have ha := increasing hl
  have hv := increasing hu
  have hw := increasing (show 2*t<3*m by omega)
  have hy : mult 3 t<56 := Nat.lt_of_mul_lt_mul_right
    (show mult 3 t*a t<56*a t by rw [←mult_eq];omega)
  have hx : mult 2 t<48 := Nat.lt_of_mul_lt_mul_right
    (show mult 2 t*a t<48*a t by rw [←mult_eq];omega)
  have hx' := scale_constant_dvd (by omega) hp hb.1
  rw [show a 2=3 by decide] at hx'
  have hb' := allowed (by omega) hp hy hb.2.1
  have hf := (hb'.2 ht).2.2
  obtain ⟨h₅,h₆,h₇⟩ := hb'.avoids ht hd
  have h₈ : a (3*d)∣a (r-1) := by
    apply term_dvd
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [show 2*(r-1)=3*(t-1) by omega,show 2*(3*d)=3*(2*d) by omega]
    exact Nat.mul_dvd_mul_left 3 hd
  have h₉ : a (4*d)∣mult 2 t*a (t-1) := by
    rw [←hb.1,←mult_eq]
    exact term_dvd (by rw [show 4*d=2*(2*d) by omega];exact Nat.mul_dvd_mul_left 2 hd)
  have h₁₀ : ¬5∣a (t-1) := fun h => hf.2.1
    (h.trans (term_dvd (dvd_mul_left (t-1) 3)))
  obtain ⟨hs,hj,hk⟩ := check_four hx' hx (by have := mult_lower (show 0<t by omega) 2;omega)
    h₁₀ hf.1 h₁
  exact ⟨h₅,h₆,h₇,fun h => h₀ (h.trans h₈),fun h => hs (h.trans h₉),
    fun h k => hj (h.trans (term_dvd hd)) (k.trans h₉),
    fun h k => hk (h.trans h₈) (k.trans h₉)⟩


def Good (d : ℕ) : Prop :=
  Rough (table5 (2*d)) (table5 (3*d)) (table5 (4*d)) (table5 (6*d))

instance (d : ℕ) : Decidable (Good d) := by unfold Good;infer_instance

def passes (j : ℕ) : Prop := Good j →
    (j≤100 → j=5 ∨ j=23 ∨ j=61) ∧
    (Good (5*j) → j=61) ∧
    (23*j<8285 → ¬Good (23*j)) ∧ (61*j<8285 → Good (61*j) → j=5)

instance (j : ℕ) : Decidable (passes j) := by unfold passes;infer_instance

private theorem pass₀ : ∀ i : Fin 207, passes (2*i.val+3) := by decide +kernel
private theorem pass₁ : ∀ i : Fin 207, passes (2*i.val+417) := by decide +kernel
private theorem pass₂ : ∀ i : Fin 207, passes (2*i.val+831) := by decide +kernel
private theorem pass₃ : ∀ i : Fin 206, passes (2*i.val+1245) := by decide +kernel

theorem roughCert {j : ℕ} (hl : 1<j) (hu : j<1657) (ho : ¬2∣j) : passes j := by
  by_cases h₀ : j<417
  · convert pass₀ ⟨(j-3)/2,by omega⟩ using 1
    dsimp
    omega
  by_cases h₁ : j<831
  · convert pass₁ ⟨(j-417)/2,by omega⟩ using 1
    dsimp
    omega
  by_cases h₂ : j<1245
  · convert pass₂ ⟨(j-831)/2,by omega⟩ using 1
    dsimp
    omega
  convert pass₃ ⟨(j-1245)/2,by omega⟩ using 1
  dsimp
  omega

theorem balanced.no_composite (hb : balanced t) (hp : t.Prime) (ht : t%32=11)
    (hl : m<t) (hu : 3*t<4*m) (he : mult 2 (2*m-1)=3)
    (h₃ : a (3*m)≤48*a m) (h₄ : a (4*m)≤56*a m)
    (hd : 2*d∣t-1) (hd' : 1<d) (hd'' : d<8285) : d.Prime ∨ d=305 := by
  have hh : ∀ j, j∣d → 1<j → ¬2∣j ∧ Good j := by
    intro j hj hj'
    have hj'' := Nat.le_of_dvd (show 0<d by omega) hj
    have hdj := (Nat.mul_dvd_mul_left 2 hj).trans hd
    have hr := hb.rough hp ht hl hu he h₃ h₄ hdj
    rw [←table_eq _ (by omega) (by omega),←table_eq _ (by omega) (by omega),
        ←table_eq _ (by omega) (by omega),←table_eq _ (by omega) (by omega)] at hr
    refine ⟨fun h => ?_,hr⟩
    have := (Nat.mul_dvd_mul_left 2 h).trans hdj
    omega
  by_cases hprime : d.Prime
  · exact .inl hprime
  right
  let p := d.minFac
  have h₀ : p^2≤d := Nat.minFac_sq_le_self (by omega) hprime
  have h₁ : p≤100 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 100≤p by omega) 2
    omega
  have h₂ : 1<p := (Nat.minFac_prime (by omega : d≠1)).one_lt
  obtain ⟨hp₀,hp₁⟩ := hh p (Nat.minFac_dvd _) h₂
  have h₃' : p=5 ∨ p=23 ∨ p=61 := (roughCert h₂ (by omega) hp₀ hp₁).1 h₁
  obtain ⟨j,hj⟩ := (show p∣d from Nat.minFac_dvd _)
  have h₄' : 1<j ∧ j<1657 := by
    rcases h₃' with hp'|hp'|hp' <;> rw [hp'] at h₀ hj <;> omega
  have hj' : j∣d := ⟨p,by rw [mul_comm];exact hj⟩
  obtain ⟨hj₀,hj₁⟩ := hh j hj' h₄'.1
  obtain ⟨_,h₅,h₂₃,h₆₁⟩ := roughCert h₄'.1 h₄'.2 hj₀ hj₁
  have h := (hh d (dvd_refl _) hd').2
  rw [hj] at h
  change (Good (5*j) → j=61) at h₅
  change (23*j<8285 → ¬Good (23*j)) at h₂₃
  change (61*j<8285 → Good (61*j) → j=5) at h₆₁
  rcases h₃' with e|e|e <;> rw [e] at hj h
  · have := h₅ h
    omega
  · exact (h₂₃ (by omega) h).elim
  have := h₆₁ (by omega) h
  omega

end A211384Offset19
#print axioms A211384Offset19.balanced.no_composite
