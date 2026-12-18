import A211384Dyn19Patterns

/-!
# Large prime factors of (t−1)/2 in the branch with Q₂(r)=6
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
open A211384GreedyTable.Fifth
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {m t r x y k q d : ℕ}

def passes (u v w z : ℕ) : Prop :=
  Nat.gcd u 540 ∣ 462 ∧ Nat.gcd v 2520 ∣ 2156 ∧ Nat.gcd z 15120 ∣ 12936 ∧
  (Nat.gcd w 8100 ∣ 6930 ∨ Nat.gcd w 9720 ∣ 8316 ∨
    Nat.gcd w 11340 ∣ 9702 ∨ Nat.gcd w 12960 ∣ 11088)

instance (u v w z : ℕ) : Decidable (passes u v w z) := by unfold passes;infer_instance

theorem roughCert : ∀ i : Fin 1063, 1 < i.val → ¬2∣i.val →
    ¬passes (table5 (2*i.val)) (table5 (3*i.val)) (table5 (4*i.val)) (table5 (6*i.val)) :=
  by decide +kernel

theorem pass_gcd (hd : d∣x) (hx : x=y+k*t) : Nat.gcd d k∣y := by
  have h₀ := (Nat.gcd_dvd_left d k).trans hd
  have h₁ := (Nat.gcd_dvd_right d k).trans (dvd_mul_right k t)
  rw [hx,Nat.dvd_add_left h₁] at h₀
  exact h₀

theorem at_doubled (h : Plateau m) (ht : t∈listed m) (hj : Joint t)
    (hg : mult 3 t=28) : mult 2 t=15 ∨ mult 2 t=18 ∨ mult 2 t=21 ∨ mult 2 t=24 := by
  obtain ⟨hi,hp,hu,_⟩ := mem_filter.mp ht
  have hl := (mem_Ioc.mp hi).1
  have hm := (by decide : 200≤2^128).trans h.large
  have h₁ := increasing (show 2*m<2*t by omega)
  have h₂ := increasing (show 2*t<3*m by omega)
  have h₃ := increasing (show 3*t<4*m by omega)
  have h₄ := increasing hl
  rw [h.twice,mult_eq 2 t] at h₁
  rw [h.thrice,mult_eq 2 t] at h₂
  rw [h.four,mult_eq 3 t,hg] at h₃
  have h₅ := Nat.lt_of_mul_lt_mul_right (show 14*a t< mult 2 t*a t by omega)
  have h₆ := Nat.lt_of_mul_lt_mul_right (show mult 2 t*a t<27*a t by omega)
  have h₇ := scale_constant_dvd (by omega) hp hj.1
  rw [show a 2=3 by decide] at h₇
  omega

theorem rough_data (h : Plateau m) (ht : t∈listed m) (hj : Joint t)
    (hr : 2*r=3*t-1) (hv : mult 2 r=6) (hd : 2*d∣t-1) :
    passes (a (2*d)) (a (3*d)) (a (4*d)) (a (6*d)) := by
  have hm := (by decide : 200≤2^128).trans h.large
  obtain ⟨_,hg,_,hx,_⟩ := (bivalued h ht hj hr).resolve_left (by omega)
  let n := a (t-1)/540
  have hn : a (t-1)=462+540*n := by unfold n;omega
  have hi := at_doubled h ht hj hg
  have h₀ := (mem_Ioc.mp (mem_filter.mp ht).1).1
  have h₁ := mult_eq 3 (t-1)
  rw [hj.2.1,hg] at h₁
  have h₂ := mult_eq 2 (r-1)
  have h₃ := hj.2.2
  rw [show side t=r by unfold side;omega,hv] at h₃
  rw [show 2*(r-1)=3*(t-1) by omega,h₃] at h₂
  have h₄ : 3*d∣r-1 := by
    obtain ⟨b,hb⟩ := hd
    exact ⟨b,by rw [mul_assoc];rw [mul_assoc] at hb;omega⟩
  have h₅ : 6*d∣3*(t-1) := by simpa only [←mul_assoc,show (3:ℕ)*2=6 by decide,show (2:ℕ)*2=4 by decide] using Nat.mul_dvd_mul_left 3 hd
  have h₆ : 4*d∣2*(t-1) := by simpa only [←mul_assoc,show (3:ℕ)*2=6 by decide,show (2:ℕ)*2=4 by decide] using Nat.mul_dvd_mul_left 2 hd
  have h₇ := mult_eq 2 (t-1)
  rw [hj.1] at h₇
  refine ⟨pass_gcd (term_dvd hd) hn,pass_gcd (t:=n) (term_dvd h₄) (by omega),
    pass_gcd (t:=n) (term_dvd h₅) (by omega),?_⟩
  rcases hi with hh|hh|hh|hh <;> rw [hh] at h₇
  · exact .inl (pass_gcd (t:=n) (term_dvd h₆) (by omega))
  · exact .inr (.inl (pass_gcd (t:=n) (term_dvd h₆) (by omega)))
  · exact .inr (.inr (.inl (pass_gcd (t:=n) (term_dvd h₆) (by omega))))
  exact .inr (.inr (.inr (pass_gcd (t:=n) (term_dvd h₆) (by omega))))

theorem rough (h : Plateau m) (ht : t∈listed m) (hj : Joint t)
    (hr : 2*r=3*t-1) (hv : mult 2 r=6) (hd : 2*d∣t-1) (hl : 1<d) :
    1063≤d := by
  by_contra! hu
  have hh := rough_data h ht hj hr hv hd
  rw [←table_eq _ (by omega) (by omega),←table_eq _ (by omega) (by omega),
      ←table_eq _ (by omega) (by omega),←table_eq _ (by omega) (by omega)] at hh
  have ho : ¬2∣d := by
    intro h₂
    have := (Nat.mul_dvd_mul_left 2 h₂).trans hd
    have := (mem_filter.mp ht).2.2.2
    omega
  exact roughCert ⟨d,hu⟩ hl ho hh

end A211384Dyn19
#print axioms A211384Dyn19.rough
