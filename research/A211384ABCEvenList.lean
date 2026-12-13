import A211384ABCQuartic

/-!
# A second modulus for all even exponents

Write the successive quotients after p² as Y+w. Put
P(t)=∏(t+w), R(t)=(P(t)−P(0))/t and Q=Y+g+1.
At a unit step, Q divides g R(−g−1) + l where gP(0)=lY+1.
If P(0)≤Y then 0<l<g. Thus the integer is nonzero, and its
absolute value can be bounded by telescoping over the list.
-/

namespace A211384Bridge.Quartic
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Composite Filter Finset
set_option maxHeartbeats 2500000

def shifted (t : ℤ) (l : List ℕ) := (l.map (fun w : ℕ => (w : ℤ)+t)).prod

def divided (t : ℤ) : List ℕ → ℤ
  | [] => 0
  | w::l => shifted t l + w * divided t l

theorem shifted_sub (t : ℤ) (l : List ℕ) :
    shifted t l=(l.prod:ℤ)+t*divided t l := by
  induction l with
  | nil => simp [shifted,divided]
  | cons w l ih =>
    rw [show shifted t (w::l)=(w+t)*shifted t l by simp [shifted],divided,
      List.prod_cons, Nat.cast_mul,ih]
    ring

theorem reduce {t s Q : ℤ} (h : Q ∣ t-s) (l : List ℕ) :
    Q ∣ shifted t l-shifted s l ∧ Q ∣ divided t l-divided s l := by
  induction l with
  | nil => simp [shifted,divided]
  | cons w l ih =>
    constructor
    · rw [show shifted t (w::l)=(w+t)*shifted t l by simp [shifted],
        show shifted s (w::l)=(w+s)*shifted s l by simp [shifted],
        show (w+t)*shifted t l-(w+s)*shifted s l=
          (w+t)*(shifted t l-shifted s l)+(t-s)*shifted s l by ring]
      exact dvd_add (dvd_mul_of_dvd_right ih.1 _) (dvd_mul_of_dvd_left h _)
    · rw [divided,divided,add_sub_add_comm,←mul_sub]
      exact dvd_add ih.1 (dvd_mul_of_dvd_right ih.2 _)

theorem estimates {M g : ℕ} (hg : g≤M) (l : List ℕ)
    (hw : ∀ w∈l, 0<w ∧ w≤M) :
    l.prod ≤ M^l.length ∧
    |shifted (-(g:ℤ)-1) l| ≤ (M:ℤ)^l.length ∧
    |(g:ℤ)*divided (-(g:ℤ)-1) l| ≤ l.length*(M:ℤ)^l.length := by
  induction l with
  | nil => simp [shifted,divided]
  | cons w l ih =>
    obtain ⟨h₀,h₁,h₂⟩ := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    obtain ⟨hw₀,hw₁⟩ := hw w List.mem_cons_self
    let t := -(g:ℤ)-1
    have h₃ : |(w:ℤ)+t| ≤ M := by unfold t;rw [abs_le];omega
    have hg₁ : (g:ℤ)≤M := by omega
    have hw₂ : (w:ℤ)≤M := by omega
    rw [List.prod_cons,List.length_cons,pow_succ',pow_succ']
    refine ⟨Nat.mul_le_mul hw₁ h₀,?_,?_⟩
    · change |shifted t (w::l)|≤_
      rw [show shifted t (w::l)=(w+t)*shifted t l by simp [shifted],abs_mul]
      exact mul_le_mul h₃ h₁ (abs_nonneg _) (by positivity)
    · rw [divided,mul_add,mul_left_comm (g:ℤ) w]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul (w:ℤ),abs_of_nonneg (Int.natCast_nonneg g),
        abs_of_nonneg (Int.natCast_nonneg w),Nat.cast_succ]
      calc
        _ ≤ (M:ℤ)*M^l.length+M*(l.length*(M:ℤ)^l.length) :=
          add_le_add (mul_le_mul hg₁ h₁ (abs_nonneg _) (by positivity))
            (mul_le_mul hw₂ h₂ (abs_nonneg _) (by positivity))
        _ = _ := by ring

theorem second_carry {g Y : ℕ} (hg : 1<g) (hy : 0<Y) (l : List ℕ)
    (hpos : 0<l.prod) (hsmall : l.prod≤Y)
    (hd : ((Y:ℤ)*(Y+g+1))∣g*shifted Y l-1) :
    ∃ b : ℤ, 0<b ∧ b<g ∧ ((Y:ℤ)+g+1)∣g*divided (-(g:ℤ)-1) l+b := by
  obtain ⟨u,hu⟩ := hd
  rw [shifted_sub] at hu
  let b := ((Y:ℤ)+g+1)*u-g*divided Y l
  have he : (g:ℤ)*l.prod-1=Y*b := by
    unfold b
    linear_combination hu
  have hb : 0<b := by
    have h₀ : 1<(g:ℤ)*l.prod :=
      lt_of_lt_of_le (by omega : (1:ℤ)<g) (le_mul_of_one_le_right (by omega) (by omega))
    exact pos_of_mul_pos_right (by omega : 0<(Y:ℤ)*b) (by omega)
  have hb' : b<g := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(Y:ℤ))
    have := mul_le_mul_of_nonneg_left (show (l.prod:ℤ)≤Y by omega) (by positivity : 0≤(g:ℤ))
    rw [mul_comm (Y:ℤ) g];omega
  have hr := (reduce (Q:=(Y:ℤ)+g+1) (t:=Y) (s:=-(g:ℤ)-1) (by
    rw [show (Y:ℤ)-(-(g:ℤ)-1)=Y+g+1 by ring]) l).2
  refine ⟨b,hb,hb',?_⟩
  rw [show (g:ℤ)*divided (-(g:ℤ)-1) l+b =
       ((Y:ℤ)+g+1)*u-g*(divided Y l-divided (-(g:ℤ)-1) l) by unfold b;ring]
  exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right hr _)

theorem height {g Y M : ℕ} (hg : 1<g) (hy : 0<Y) (hm : g≤M)
    (l : List ℕ) (hw : ∀ w∈l, 0<w ∧ w≤M)
    (hd : ((Y:ℤ)*(Y+g+1))∣g*shifted Y l-1) :
    Y < (l.length+1)*M^l.length := by
  obtain ⟨hu,_,hl⟩ := estimates hm l hw
  by_cases hs : l.prod ≤ Y
  · obtain ⟨b,hb,hb',h⟩ := second_carry hg hy l
      (List.prod_pos (fun w h => (hw w h).1)) hs hd
    let z := (g:ℤ)*divided (-(g:ℤ)-1) l
    have hz : z+b≠0 := by
      intro he
      have h₀ : (g:ℤ)∣b := by
        rw [show b= -z by omega]
        exact dvd_neg.mpr (dvd_mul_right ..)
      exact (Int.le_of_dvd hb h₀).not_gt hb'
    have h₀ := Int.le_of_dvd (abs_pos.mpr hz) ((dvd_abs _ _).mpr h)
    have h₁ := abs_add_le z b
    rw [abs_of_pos hb] at h₁
    change |z|≤_ at hl
    zify
    have hm₀ : (0:ℤ)≤(M:ℤ)^l.length := by positivity
    rw [add_mul,one_mul]
    omega
  exact lt_of_not_ge hs |>.trans_le (hu.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))

#print axioms height
end A211384Bridge.Quartic
