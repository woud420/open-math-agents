import A211384Extended
import A211384GapDescent

/-!
# A lower bound on H from one divisor of p²−1

At a unit step set X=a(p), Y=X−1 and a(p²−1)=Y(XH+1).
If d divides p²−1, put m=a(d)/gcd(a(d),Y).
Then m divides XH+1. Every proposed residue r with m dividing
Xr+1 and 0<r≤m is consequently a lower bound on H.
The certificate also accepts a nontrivial gcd of m and X, which
excludes the step without using a bound on H.
-/

namespace A211384ResidueBound
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 1600000

def reduced (Z Y : ℕ) := Z / Z.gcd Y

theorem divide {Z Y V : ℕ} (hy : 0 < Y) (hz : Z ∣ Y*V) :
    reduced Z Y ∣ V := by
  have hg := Nat.gcd_pos_of_pos_right Z hy
  have h := Nat.coprime_div_gcd_div_gcd hg
  apply h.dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact hz

private theorem coprime {m X H : ℕ} (hd : m ∣ X*H+1) : X.Coprime m := by
  have hc : (X*H+1).Coprime X := by
    rw [mul_comm X,Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left _
  exact hc.symm.of_dvd_right hd

theorem lower {m X H r : ℕ} (hH : 0 < H) (hd : m ∣ X*H+1)
    (hr : m ∣ X*r+1) (hle : r ≤ m) : r ≤ H := by
  have hc : X.Coprime m := coprime hd
  have h₁ : X*r ≡ X*H [MOD m] :=
    Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (hr.modEq_zero_nat.trans hd.modEq_zero_nat.symm)
  have h₂ : r ≡ H [MOD m] := Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one h₁
  exact h₂.le_of_lt_add (by omega)

def test (X Z r : ℕ) : Bool :=
  let m := reduced Z (X-1)
  X.gcd m != 1 || (r ≤ m && (X*r+1)%m == 0)

theorem sound {p H d r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hH : 0<H)
    (hb : a (p^2-1) = a (p-1)*(a p*H+1)) (hd : d ∣ p^2-1)
    (ht : test (a p) (a d) r = true) : r ≤ H := by
  have hm := divide (Y:=a (p-1)) (V:=a p*H+1) (positive _ (by omega))
    (show a d ∣ _ by rw [← hb]; exact term_dvd hd)
  have hx : a p - 1 = a (p-1) := by rw [OMA.A211384.prime_increment p hp3 hp]; omega
  have hc := coprime hm
  simp only [test,hx,Bool.or_eq_true,bne_iff_ne,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ht
  obtain ⟨h₁,h₂⟩ := ht.resolve_left (not_not.mpr hc.gcd_eq_one)
  exact lower hH hm (Nat.dvd_of_mod_eq_zero h₂) h₁

def row (f : ℕ → ℕ) (N p d r : ℕ) : Bool :=
  0 < d && d ≤ N && (p^2-1)%d == 0 && test (f p) (f d) r &&
    (f p)^5 < (f p * ((f p-1)*r+1))^2 && (2*p > N || f p+1 < r)

theorem growth {f : ℕ → ℕ} {N p r d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hf : ∀ i, 0 < i → i ≤ N → f i = a i) (hN : p ≤ N)
    (hu : a (p^2) = a (p^2-1)+1) (ht : row f N p d r = true) :
    (a p)^5 < (a (p^2))^2 ∧ (2*p ≤ N → (a p)^3 < a (p^2)) := by
  obtain ⟨L,w,hL,_,hb,_,ha⟩ := A211384SquareInterval.decomposition hp hp3 hu
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨⟨hd,hN'⟩,hdv⟩,h₁⟩,h₂⟩,h₃⟩ := ht
  rw [hf _ hp.pos hN,hf _ hd hN'] at h₁
  have hr := sound hp hp3 (by omega : 0<L+w) hb (Nat.dvd_of_mod_eq_zero hdv) h₁
  have hx := OMA.A211384.prime_increment p hp3 hp
  rw [hf _ hp.pos hN,show a p-1=a (p-1) by omega] at h₂
  rw [hf _ hp.pos hN] at h₃
  have h₄ := Nat.mul_le_mul_left (a p)
    (Nat.add_le_add_right (Nat.mul_le_mul_left (a (p-1)) hr) 1)
  rw [ha]
  refine ⟨h₂.trans_le (Nat.pow_le_pow_left h₄ 2),fun h => ?_⟩
  have h₅ := (h₃.resolve_left (by omega)).trans_le hr
  rw [pow_succ',sq]
  apply Nat.mul_lt_mul_of_pos_left _ (positive _ hp.pos)
  have h₆ := Nat.mul_lt_mul_of_pos_left h₅ (positive (p-1) (by omega))
  rw [hx] at h₆ ⊢
  nlinarith

def valid (f code : ℕ → ℕ) (N p : ℕ) : Bool :=
  let u := code p
  !A211384Extended.prime p || row f N p (u%4194304) (u/4194304)

def scan (f code : ℕ → ℕ) (N s : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => scan f code N s i && valid f code N (s+i+1)

theorem extend {f code : ℕ → ℕ} {N s i k : ℕ} (h : scan f code N s i = true)
    (h' : scan f code N (s+i) k = true) : scan f code N s (i+k) = true := by
  induction k with
  | zero => exact h
  | succ j ih =>
    rw [scan,Bool.and_eq_true] at h'
    rw [Nat.add_succ,scan,ih h'.1,← Nat.add_assoc s i j,h'.2]; rfl

def Covered (f : ℕ → ℕ) (N s t : ℕ) :=
  ∀ p, s < p → p ≤ t → p.Prime → ∃ d r, row f N p d r = true

theorem join {f : ℕ → ℕ} {N s t u : ℕ}
    (h : Covered f N s t) (h' : Covered f N t u) : Covered f N s u := by
  intro p hl hu hp
  rcases le_or_gt p t with ht|ht
  · exact h p hl ht hp
  · exact h' p ht hu hp

theorem covered {f code : ℕ → ℕ} {N s i : ℕ} (h : scan f code N s i = true)
    (hi : s+i ≤ 4000000) : Covered f N s (s+i) := by
  intro p hl hu hp
  have h₀ : valid f code N p = true := by
    clear hi
    induction i with
    | zero => omega
    | succ j ih =>
      rw [scan,Bool.and_eq_true] at h
      by_cases he : p = s+j+1
      · rw [he]; exact h.2
      · exact ih h.1 (by omega)
  simp only [valid,(A211384Extended.prime_iff (hu.trans hi)).mpr hp,Bool.not_true,
    Bool.false_or] at h₀
  exact ⟨_,_,h₀⟩

theorem result {f : ℕ → ℕ} {N p : ℕ} (hf : ∀ i, 0 < i → i ≤ N → f i = a i)
    (hc : Covered f N 1000 N) (hp : p.Prime) (hl : 1000 < p) (hu : p ≤ N)
    (hs : a (p^2) = a (p^2-1)+1) :
    (a p)^5 < (a (p^2))^2 ∧ (2*p ≤ N → (a p)^3 < a (p^2)) := by
  obtain ⟨d,r,h⟩ := hc p hl hu hp
  exact growth hp (by omega) hf hu hs h

end A211384ResidueBound
