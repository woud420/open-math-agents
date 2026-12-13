import A211384ABCEvenList

/-!
# Larger quotient gaps at all even prime powers

For a unit step at p^(k+2), k positive even, the product of the k
quotients above p² is restricted by a(p²−1). The largest offset
from a(p−1) among the k+1 quotients after p has kth power
greater than a(p−1)/(k+1).
-/

namespace A211384Bridge.Quartic
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Composite Filter Finset
set_option maxHeartbeats 2000000

variable {p k Y M g : ℕ}

theorem even_lift (hp : p.Prime) (hp₃ : 3≤p)
    (hy : Y=a (p-1)) (hk : 2∣k+2) (hg : 1<g) (hg' : g≤Y)
    (hs : a (p^2)=a p*(Y+g))
    (hu : a (p^(k+2))=a (p^(k+2)-1)+1)
    (l : List ℕ) (h : (a (p^(k+2)):ℤ)=(a (p^2):ℤ)*shifted Y l) :
    (Y:ℤ)*(Y+g+1)∣g*shifted Y l-1 := by
  have he := predecessor hp hp₃ hy hg hg' hs
  have hd := term_dvd (Nat.pow_sub_one_dvd_pow_sub_one p hk)
  rw [he] at hd
  have h₀ : a (p^2)=Y*(Y+g+1)+g := by
    rw [hs,OMA.A211384.prime_increment p hp₃ hp,←hy];ring
  zify at h₀ hd hu
  have h₁ : (g:ℤ)*shifted Y l-1=
      a (p^(k+2)-1)-(Y:ℤ)*(Y+g+1)*shifted Y l := by
    linear_combination -h + hu - shifted Y l*h₀
  rw [h₁]
  exact dvd_sub hd (dvd_mul_right ..)

theorem list_step (f : ℕ → ℕ)
    (he : ∀ i∈range (k+1), a (p^(i+2))=a (p^(i+1))*(Y+f i)) :
    (a (p^(k+2)):ℤ)=a (p^2)*shifted Y ((List.range k).map fun i => f (i+1)) := by
  induction k with
  | zero => simp [shifted]
  | succ k ih =>
    have h₀ := ih (fun i hi => he i (mem_range.mpr (by have := mem_range.mp hi;omega)))
    have h₁ := he (k+1) (mem_range.mpr (by omega))
    rw [h₁,Nat.cast_mul,h₀,List.range_succ,shifted,shifted,List.map_append,List.map_append,
      List.prod_append,mul_assoc]
    simp [add_comm]

theorem large_offset (hp : p.Prime) (hp₃ : 3≤p)
    (hs : a p^2<a (p^2)) (hk₀ : 0<k) (hk : 2∣k+2)
    (hu : a (p^(k+2))=a (p^(k+2)-1)+1)
    (hm : (k+1)*M^k≤a (p-1)) :
    ∃ i≤k, a (p^(i+1))*(a (p-1)+M) < a (p^(i+2)) := by
  obtain ⟨f,hf,_,he,_⟩ := (prime_power_gaps (k:=k+1) hp hp₃ hu).resolve_left
    (fun h => hs.ne' (h 1 (by omega)))
  have h₀ : a (p^2)=a p*(a (p-1)+f 0) := by
    simpa only [Nat.zero_add,pow_one] using he 0 (mem_range.mpr (by omega))
  have hg : 1<f 0 := by
    rw [h₀,sq] at hs
    have := Nat.lt_of_mul_lt_mul_left hs
    have := OMA.A211384.prime_increment p hp₃ hp
    omega
  by_contra! h
  have hfm (i : ℕ) (hi : i≤k) : f i≤M := by
    have hh := h i hi
    rw [he i (mem_range.mpr (by omega))] at hh
    have := Nat.le_of_mul_le_mul_left hh (pos _ (pow_pos hp.pos (i+1)))
    omega
  have hg' := hfm 0 (by omega)
  have hg'' : f 0≤a (p-1) := hg'.trans ((Nat.le_self_pow hk₀.ne' _).trans
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hm))
  let l := (List.range k).map fun i => f (i+1)
  have hw : ∀ w∈l, 0<w ∧ w≤M := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hi
    exact ⟨hf (i+1) (mem_range.mpr (by omega)),hfm (i+1) (by omega)⟩
  have hd := even_lift hp hp₃ rfl hk hg hg'' h₀ hu l (list_step f he)
  have hv := height hg (pos _ (by omega)) hg' l hw hd
  rw [show l.length=k by simp [l]] at hv
  exact hv.not_ge hm

theorem even_eventually :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ k M : ℕ, 0<k → 2∣k+2 →
      a (p^(k+2))=a (p^(k+2)-1)+1 → (k+1)*M^k≤a (p-1) →
      (a p)^(k+1)*(a (p-1)+M) < a (p^(k+2)) := by
  filter_upwards [A211384Vaughan.prime_square_strict,eventually_ge_atTop 3]
    with p hs hp₃ hp k M hk₀ hk hu hm
  obtain ⟨i,hi,h⟩ := large_offset hp hp₃ (hs hp) hk₀ hk hu hm
  have hd : p-1∣p^(k+2)-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one p (one_dvd (k+2))
  have h₀ : (a p)^(i+1) ≤ a (p^(i+1)) := by
    simpa [show a 1=1 by decide] using power_chain (k:=i+1) (x:=1) hu hp hp₃ hd
      (by decide) (by rw [one_mul];exact pow_dvd_pow _ (by omega))
  have h₁ : p^(i+2)*p^(k-i)=p^(k+2) := by rw [←pow_add,show i+2+(k-i)=k+2 by omega]
  have h₂ := power_chain hu hp hp₃ hd (pow_pos hp.pos (i+2)) (dvd_of_eq h₁)
  rw [h₁] at h₂
  rw [show k+1=i+1+(k-i) by omega,pow_add,mul_right_comm]
  exact (Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ h₀).trans_lt h)
    (pow_pos (pos p hp.pos) _)).trans_le h₂

#print axioms even_eventually
end A211384Bridge.Quartic
