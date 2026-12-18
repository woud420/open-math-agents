import A211384Offset19EvenHits
import A211384Offset19Result

/-!
# Small divisors force the largest possible tripling quotient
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

def ManyBefore (n k : ℕ) : Prop :=
  ∃ f : Fin k ↪o ℕ, ∀ i, 2*f i<n ∧ DoubleHit (f i)

theorem Doubles.before (h : Doubles m n k) : ManyBefore n k := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun i => (hf i).2.2⟩

theorem ManyBefore.earlier (h : ManyBefore n k) (hk : 0<k) : Earlier n := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨hu,_,_,_,_,hh,_⟩ := hf ⟨0,hk⟩
  exact ⟨_,hu,hh⟩

theorem short_limit (hm : 2^128≤ m) (h₃ : 32*a m≤a (3*m)) (h₄ : a (4*m)≤56*a m)
    (hl : 3*m≤2*r) (hu : 5*r≤9*m) (he : ¬ManyBefore (4*m) 100000) :
    3*a r<28*a m := by
  have h₀ := increasing.monotone hl
  by_contra! hb
  exact he (many_doubles (m:=r) (by norm_num at hm;omega) (by omega) (by omega) (by omega)).before

private theorem narrow (hx : 3∣x) (hl : 0<x) (hu : x<48)
    (ha : ¬4∣u) (hb : ¬5∣u) : ¬40∣x*u := by
  intro h
  have hc := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr hb
  have hh := hc.dvd_of_dvd_mul_right (show 5∣x*u by omega)
  rcases (show x=15 ∨ x=30 ∨ x=45 by omega) with rfl|rfl|rfl <;> omega

private def admissible (u v w z : ℕ) : Prop := ¬18∣u ∧ ¬4∣u ∧ ¬5∣z ∧
    ¬16∣z ∧ ¬27∣z ∧ ¬8∣v ∧ ¬3∣v ∧ ¬40∣w

private instance (u v w z : ℕ) : Decidable (admissible u v w z) := by
  unfold admissible
  infer_instance

private theorem small_check : ∀ i : Fin 530,
    ¬admissible (table5 (2*(2*i.val+3))) (table5 (3*(2*i.val+3)))
      (table5 (4*(2*i.val+3))) (table5 (6*(2*i.val+3))) :=
  by decide +kernel

private theorem no_small (hb : balanced t) (hp : t.Prime) (ht : t%32=11)
    (hr : 2*r=3*t-1) (hv : mult 3 t<56) (hx : mult 2 t<48)
    (hd : 2*d∣t-1) (hd' : 1<d) (hd'' : d<1063)
    (hg : a r=a (r-1)+4) (hD : mult 2 r=6 ∨ mult 2 r=9) : False := by
  have h₀ := hb.2.2
  rw [show (3*t-1)/2=r by omega] at h₀
  have h₁ := mult_eq 2 (r-1)
  rw [show 2*(r-1)=3*(t-1) by omega,h₀] at h₁
  have h₂ := (by decide +kernel : 72∣a 16).trans (term_dvd (show 16∣r by omega))
  have h₃ := mult_eq 3 (t-1)
  rw [hb.2.1] at h₃
  have h₄ := allowed (by omega) hp hv hb.2.1
  obtain ⟨_,hY,h₅,h₆,_⟩ := h₄.2 ht
  have h₇ : ¬16∣a (3*(t-1)) ∧ ¬27∣a (3*(t-1)) := by
    rcases hD with h|h <;> rw [h] at h₁ <;> omega
  have h₈ : ¬4∣a (t-1) := by
    intro h
    exact h₇.1 (by rw [h₃];exact Nat.mul_dvd_mul (show 4∣mult 3 t by omega) h)
  have h₉ : ¬5∣a (t-1) := fun h => h₆ (h.trans (term_dvd (dvd_mul_left (t-1) 3)))
  have hx' := scale_constant_dvd (by omega) hp hb.1
  rw [show a 2=3 by decide] at hx'
  have h₁₀ := narrow hx' (by have := mult_lower (by omega : 0<t) 2;omega) hx h₈ h₉
  have he₂ := term_dvd hd
  have he₃ : a (3*d)∣a (r-1) := by
    apply term_dvd
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    rw [show 2*(r-1)=3*(t-1) by omega,show 2*(3*d)=3*(2*d) by omega]
    exact Nat.mul_dvd_mul_left 3 hd
  have he₄ : a (4*d)∣mult 2 t*a (t-1) := by
    rw [←hb.1,←mult_eq]
    exact term_dvd (by rw [show 4*d=2*(2*d) by omega];exact Nat.mul_dvd_mul_left 2 hd)
  have he₆ : a (6*d)∣a (3*(t-1)) := by
    apply term_dvd
    rw [show 6*d=3*(2*d) by omega]
    exact Nat.mul_dvd_mul_left 3 hd
  have ho : ¬2∣d := by
    intro h
    have := (Nat.mul_dvd_mul_left 2 h).trans hd
    omega
  have hc := small_check ⟨(d-3)/2,by omega⟩
  dsimp only [Fin.val_mk] at hc
  rw [show 2*((d-3)/2)+3=d by omega,table_eq _ (by omega) (by omega),
    table_eq _ (by omega) (by omega),table_eq _ (by omega) (by omega),
    table_eq _ (by omega) (by omega)] at hc
  exact hc ⟨fun h => h₅ (h.trans he₂),fun h => h₈ (h.trans he₂),
    fun h => h₆ (h.trans he₆),fun h => h₇.1 (h.trans he₆),fun h => h₇.2 (h.trans he₆),
    fun h => (show ¬8∣a (r-1) by omega) (h.trans he₃),
    fun h => (show ¬3∣a (r-1) by omega) (h.trans he₃),fun h => h₁₀ (h.trans he₄)⟩

def HighRow (t r : ℕ) : Prop :=
  mult 3 t=52 ∧ a (3*t)=a (3*t-1)+4 ∧
  ((mult 2 r=6 ∧ a r=a (r-1)+8 ∧ a (t-1)%540=456) ∨
   (mult 2 r=12 ∧ a r=a (r-1)+4 ∧ a (t-1)%1080=996))

private theorem arithmetic {T U V W : ℕ}
    (hc : 3< x) (hD : x=2 ∨ x=3 ∨ x=4 ∨ x=6 ∨ x=9 ∨ x=12)
    (hY : y=28 ∨ y=32 ∨ y=44 ∨ y=52)
    (hl : 3*U<28*T) (hv : 4∣V) (hu : 72∣U) (hd : V<U) (ht : 3∣T)
    (ht' : W=x*U) (he : y*T=x*V) (hg : W<y*T+y)
    (h : (x=6 ∨ x=9) → U≠V+4) :
    y=52 ∧ W=52*T+48 ∧ ((x=6 ∧ U=V+8) ∨ (x=12 ∧ U=V+4)) := by
  rcases (show x=4 ∨ x=6 ∨ x=9 ∨ x=12 by omega) with rfl|rfl|rfl|rfl
  · have hc₀ : 3∣4*V := by rw [←he]; exact dvd_mul_of_dvd_right ht _
    have hk : 3∣V := by omega
    clear hD h
    rcases hY with rfl|rfl|rfl|rfl <;> omega
  · have hh : U≠V+4 := h (.inl rfl)
    clear hD h
    rcases hY with rfl|rfl|rfl|rfl <;> omega
  · have hh : U≠V+4 := h (.inr rfl)
    clear hD h
    rcases hY with rfl|rfl|rfl|rfl <;> omega
  clear hD h
  rcases hY with rfl|rfl|rfl|rfl <;> omega

private theorem residues {T U W : ℕ} (h : 72∣U) (hd : 360∣W)
    (hw : W=52*T+48) :
    (W=6*U → T%540=456) ∧ (W=12*U → T%1080=996) := by
  constructor
  · intro he
    have hx : 432∣W := he.symm ▸ Nat.mul_dvd_mul_left 6 h
    have hz : 2160∣W := (show 2160∣Nat.lcm 360 432 by decide).trans (Nat.lcm_dvd hd hx)
    rw [hw] at hz
    clear * - hz
    omega
  intro he
  have hx : 864∣W := he.symm ▸ Nat.mul_dvd_mul_left 12 h
  have hz : 4320∣W := (show 4320∣Nat.lcm 360 864 by decide).trans (Nat.lcm_dvd hd hx)
  rw [hw] at hz
  clear * - hz
  omega

theorem promote (hb : balanced t) (hp : t.Prime) (ht : t%32=11) (hr : 2*r=3*t-1)
    (hv : mult 3 t<56) (hx : mult 2 t<48) (h₀ : 3*a r<28*a (t-1))
    (h₁ : 3< mult 2 r)
    (hd : 2*d∣t-1) (hd' : 1<d) (hd'' : d<1063) : HighRow t r := by
  have hy := ((allowed (by omega) hp hv hb.2.1).2 ht).2.1
  obtain ⟨hD,_,hh⟩ := hb.row hr hp ht hv
  have he := hb.2.2
  rw [show (3*t-1)/2=r by omega] at he
  have h₂ := mult_eq 2 r
  have h₃ := mult_eq 2 (r-1)
  rw [show 2*(r-1)=3*(t-1) by omega,he] at h₃
  have h₄ := mult_eq 3 (t-1)
  rw [hb.2.1] at h₄
  have h₆ := (by decide +kernel : 72∣a 16).trans (term_dvd (show 16∣r by omega))
  have h₇ := (by decide +kernel : 360∣a 32).trans
    (term_dvd (show 32∣2*r by omega))
  have h₈ := (by decide : 3∣a 2).trans (term_dvd (show 2∣t-1 by omega))
  have h₉ := increasing (show 2*r<3*t by omega)
  have h₁₀ := mult_eq 3 t
  rw [OMA.A211384.prime_increment t (by omega) hp,mul_add,mul_one] at h₁₀
  have h₁₁ := no_small hb hp ht hr hv hx hd hd' hd''
  have h₁₂ := (by decide : 4∣a 3).trans (term_dvd (show 3∣r-1 by omega))
  have hl₁ := increasing (show r-1<r by omega)
  have h₁₃ := arithmetic h₁ hD hy h₀ h₁₂ h₆ hl₁ h₈ h₂ (h₄.symm.trans h₃) (h₉.trans_eq h₁₀)
    (fun h h' => h₁₁ h' h)
  obtain ⟨hy',hz,hd₀⟩ := h₁₃
  have hf := residues h₆ h₇ hz
  refine ⟨hy',?_,?_⟩
  · rw [←hr,hz,h₁₀,hy']
  rcases hd₀ with ⟨h,h'⟩|⟨h,h'⟩ <;> rw [h] at h₂
  · exact .inl ⟨h,h',hf.1 h₂⟩
  exact .inr ⟨h,h',hf.2 h₂⟩

theorem promote64 (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1))
    (hb : balanced t) (hp : t.Prime) (ht : t%32=11) (hl : 32*q<t) (hu : 5*t<6*(32*q))
    (hr : 2*r=3*t-1) (hd : 2*d∣t-1) (hd' : 1<d) (hd'' : d<1063) :
    ManyBefore (128*q) 100000 ∨ HighRow t r := by
  by_cases he : ManyBefore (128*q) 100000
  · exact .inl he
  right
  obtain ⟨hm,hg,_⟩ := row64 hq hv hw
  have h₂ := (at64 A211384Bit19.four hq hv hw).2.1
  have h₃ : 32*a (32*q)≤a (3*(32*q)) ∧ a (3*(32*q))≤48*a (32*q) := by
    rw [mult_eq 3 (32*q)]
    exact ⟨Nat.mul_le_mul_right _ (show 32≤ mult 3 (32*q) by omega),
      Nat.mul_le_mul_right _ (show mult 3 (32*q)≤48 by omega)⟩
  have h₄ : a (4*(32*q))=56*a (32*q) := by
    rw [show 4*(32*q)=2*(64*q) by omega,mult_eq 2 (64*q),hv,h₂]
    ring
  rw [show 128*q=4*(32*q) by omega] at he
  have hx := short_limit hm.le h₃.1 h₄.le (by omega : 3*(32*q)≤2*r) (by omega) he
  have ha := increasing hl
  have hy := increasing (show 3*t<4*(32*q) by omega)
  have hz := increasing (show 2*t<3*(32*q) by omega)
  have hh := increasing.monotone (show 32*q≤t-1 by omega)
  have hi := increasing.monotone (show 3*(32*q)≤2*r by omega)
  have hj : 3< mult 2 r := by
    by_contra! h
    have := Nat.mul_le_mul_right (a r) h
    rw [←mult_eq] at this
    omega
  apply promote hb hp ht hr _ _ (by omega) hj hd hd' hd''
  · exact Nat.lt_of_mul_lt_mul_right (show mult 3 t*a t<56*a t by rw [←mult_eq];omega)
  exact Nat.lt_of_mul_lt_mul_right (show mult 2 t*a t<48*a t by rw [←mult_eq];omega)

end A211384Offset19
#print axioms A211384Offset19.promote
#print axioms A211384Offset19.promote64
