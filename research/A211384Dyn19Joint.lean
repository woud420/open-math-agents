import A211384Dyn19Census
import A211384Low18Pattern
import A211384AP19Verified

/-!
# A simultaneous bound at the two binary rows and the ternary row

Let r=(3t−1)/2. For each prime t in (m,4m/3) charge nonsteady
Q₂(t), Q₃(t), Q₂(r) to a(2t)+a(3t)+a(2r)−Q₂(r)a(m).
The last subtraction pays for decreases in Q₂(r).
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18 Finset
set_option maxHeartbeats 4000000
variable {m t r x y k q : ℕ}

structure Plateau (m : ℕ) : Prop where
  large : 2^128≤ m
  twice : a (2*m)=18*a m
  thrice : a (3*m)=27*a m
  four : a (4*m)=36*a m
  last : mult 2 (2*m-1)=3
  before : a (2*m-1)<12*a m

theorem plateau128 (hq : q.Prime) (hv : mult 2 (128*q)=2) (hw : 2< mult 2 (128*q-1)) :
    Plateau (64*q) := by
  obtain ⟨_,h₂,h₃,ht,_⟩ := A211384Bit19.at128 hq hv hw
  have h₄ : a (4*(64*q))=36*a (64*q) := by
    rw [show 4*(64*q)=2*(128*q) by omega,mult_eq 2 (128*q),hv,h₂]
    ring
  have := hq.two_le
  have h₀ := A211384Edge.low_double (by omega) hv
  have h₁ := increasing (show 2*(128*q-1)<4*(64*q) by omega)
  rw [mult_eq 2 (128*q-1),ht,h₄] at h₁
  refine ⟨?_,by rwa [show 2*(64*q)=128*q by omega],
    by rwa [show 3*(64*q)=192*q by omega],h₄,
    by rwa [show 2*(64*q)=128*q by omega],by rw [show 2*(64*q)=128*q by omega];omega⟩
  by_contra! he
  have := A211384Universal.Budget.effective (m:=64*q) (z:=4*(64*q)) (by omega) he.le (by omega)
  omega

def side (t : ℕ) := (3*t-1)/2

def Joint (t : ℕ) : Prop :=
  mult 2 (t-1)=mult 2 t ∧ mult 3 (t-1)=mult 3 t ∧
  mult 2 (side t-1)=mult 2 (side t)

theorem charge_drop (_hm : m≤x) (hxy : x<y) (h : mult 2 y< mult 2 x) :
    a (2*x)+mult 2 y*a m+a m≤a (2*y)+mult 2 x*a m := by
  have h₀ := increasing (Nat.mul_lt_mul_of_pos_left hxy (by decide : 0<2))
  have h₁ := Nat.mul_le_mul_right (a m) h
  rw [Nat.succ_mul] at h₁
  omega

theorem charge_bad (h : Plateau m) (hp : t.Prime) (hl : m<t) (hu : 3*t<4*m)
    (hr : 2*r=3*t-1) (hb : ¬Joint t) :
    a (2*(t-1))+2*a (3*(t-1))+mult 2 r*a m+a m ≤
      a (2*t)+a (3*t)+a (2*r)+mult 2 (r-1)*a m := by
  have hm := (by decide : 200≤2^128).trans h.large
  have hr' : 2*(r-1)=3*(t-1) := by omega
  have h₁ := increasing (show 2*(t-1)<2*t by omega)
  have h₂ := increasing (show 3*(t-1)<3*t by omega)
  have h₀ := charge_monotone (by omega : m≤r-1) (by omega : r-1≤r)
  rw [hr'] at h₀
  by_contra! hh
  have hw₂ := bounded_steady (by decide) h.large hp hl hu h.four.le
    (by decide : 1≤2) (by decide) (by omega)
  have hw₃ := bounded_steady (by decide) h.large hp hl hu h.four.le
    (by decide : 1≤3) le_rfl (by omega)
  apply hb
  rw [Joint,show side t=r by unfold side;omega]
  refine ⟨hw₂,hw₃,le_antisymm ?_ ?_⟩
  · by_contra! he
    have h₃ := charge_drop (by omega : m≤r-1) (by omega : r-1<r) he
    rw [hr'] at h₃
    omega
  by_contra! he
  have h₃ := Nat.mul_le_mul_right (a (r-1)) he
  rw [Nat.succ_mul,←mult_eq,hr'] at h₃
  have h₄ := Nat.mul_le_mul_left (mult 2 r) (increasing (show r-1<r by omega)).le
  rw [←mult_eq] at h₄
  have := increasing (show 2*r<3*t by omega)
  have := increasing.monotone (show m≤r-1 by omega)
  omega

theorem charge_set (h : Plateau m) (S : Finset ℕ)
    (hs : ∀ i∈S, i.Prime ∧ m < i ∧ 3*i<4*m ∧ ¬Joint i)
    (x y : ℕ) (hx : m≤x) (hy : m≤y)
    (ht : ∀ i∈S, i≤x ∧ side i≤y) :
    a (2*m)+a (3*m)+S.card*a m+mult 2 y*a m ≤ a (2*x)+a (3*x)+a (2*y) := by
  induction S using Finset.induction_on_max generalizing x y with
  | empty =>
    have := increasing.monotone (Nat.mul_le_mul_left 2 hx)
    have := increasing.monotone (Nat.mul_le_mul_left 3 hx)
    have h₀ := Nat.mul_le_mul_left (mult 2 y) (increasing.monotone hy)
    rw [←mult_eq] at h₀
    rw [card_empty,zero_mul]
    omega
  | @insert i S hmax ih =>
    obtain ⟨hp,hl,hu,hb⟩ := hs i (mem_insert_self i S)
    have hn : i∉S := fun hi => (hmax i hi).false
    have hi := hp.eq_two_or_odd.resolve_left (by have := h.large;norm_num at this;omega)
    have hr : 2*side i=3*i-1 := by unfold side;omega
    have h₀ := ih (fun j hj => hs j (mem_insert_of_mem hj))
      (i-1) (side i-1) (by omega) (by omega) fun j hj => by
        have := hmax j hj
        unfold side
        omega
    have h₁ := charge_bad h hp hl hu hr hb
    have ht₁ := ht i (mem_insert_self i S)
    have h₂ := increasing.monotone (Nat.mul_le_mul_left 2 ht₁.1)
    have h₃ := increasing.monotone (Nat.mul_le_mul_left 3 ht₁.1)
    have h₄ := charge_monotone (by omega : m≤ side i) ht₁.2
    rw [show 2*(side i-1)=3*(i-1) by omega] at h₀
    rw [card_insert_of_notMem hn,add_mul,one_mul]
    omega

theorem charge_total (h : Plateau m) (S : Finset ℕ)
    (hs : ∀ i∈S, i.Prime ∧ m < i ∧ 3*i<4*m ∧ ¬Joint i) :
    S.card≤50 := by
  have hm := (by decide : 200≤2^128).trans h.large
  have h₀ := charge_set h S hs ((4*m-1)/3) (2*m-1) (by omega) (by omega) fun i hi => by
    obtain ⟨_,hl,hu,_⟩ := hs i hi
    unfold side
    omega
  have h₁ := increasing (show 2*((4*m-1)/3)<3*m by omega)
  have h₂ := increasing (show 3*((4*m-1)/3)<4*m by omega)
  have h₃ := increasing (show 2*(2*m-1)<4*m by omega)
  rw [h.twice,h.thrice,h.last] at h₀
  rw [h.thrice] at h₁
  rw [h.four] at h₂ h₃
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
    (show S.card*a m<51*a m by omega))

end A211384Dyn19
#print axioms A211384Dyn19.plateau128
#print axioms A211384Dyn19.charge_total
