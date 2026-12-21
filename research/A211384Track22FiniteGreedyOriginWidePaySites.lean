import A211384Track22FiniteGreedyOriginWidePaySupport

/-!
# One tall multiplier records many directions of a subproduct
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {K S T : Finset Nat}
theorem origin_pay_peak (ht : Nat.Prime t) (hz : 1<z)
    (hy : 0<y) (x : Nat) (hl : y<2^k*z)
    (he : 0<w) (hb : t^(w-1)≤b)
    (hh : a (z-1)*b^k<t^((a y).factorization t-x)) :
    ∃ d,z≤d ∧ t^w∣multiplier d ∧ d∣y ∧ x<(a d).factorization t := by
  have hv := positive (by omega : 0<z-1)
  obtain ⟨j,hj,hY,h₁⟩ := origin_tall_threshold ht hv
  have h₂ := Nat.mul_le_mul h₁ (Nat.pow_le_pow_left hb k)
  rw [←Nat.pow_mul,←Nat.pow_add] at h₂
  have h₃ : (j-1)+(w-1)*k<(a y).factorization t-x := by
    by_contra! h
    exact Nat.not_le_of_gt hh (le_trans (Nat.pow_le_pow_right ht.pos h) h₂)
  have h₄ : x+(j-1)+k*(w-1)<(a y).factorization t := by
    rw [Nat.mul_comm k];omega
  have h₅ : ∀ d,0<d → d∣y →
      (a d).factorization t>x+(j-1) → z≤d := by
    intro d hd _ h
    by_contra! h'
    have h₆ := Nat.le_of_dvd (positive hd) ((ht.pow_dvd_iff_le_factorization
      (positive hd).ne').mpr (show (j-1)+1≤(a d).factorization t by omega))
    rw [Nat.sub_add_cancel hj] at h₆
    exact Nat.not_le_of_gt hY (le_trans h₆ (term_mono (by omega)))
  obtain ⟨d,hd,hv,hf,hl⟩ := origin_tall_parent hy ht hl h₅ h₄
  rw [Nat.sub_add_cancel he] at hl
  exact ⟨d,hv,hl,hd,by omega⟩

theorem OriginFace.sites (o : OriginFace n x c K) (h : Prior n) (hn : 0<n)
    (hz : 1<z) (hl : n<2^k*z) (hs : S⊂K)
    (hb : 0<b) (hv : 0<v)
    (hc : (a (z-1)*v^k)^(residual (Q (n/x) x) b).primeFactors.card*b≤c)
    (hm : m*(residual (Q (n/x) x) b).primeFactors.card<S.card) :
    ∃ t∈(residual (Q (n/x) x) b).primeFactors,
      ∃ w d,0<w ∧ v<t^w ∧ z≤d ∧ t^w∣multiplier d ∧ d∣originFaceIndex x S ∧
        ∃ T⊆S,m<T.card ∧ ∀ r∈T,¬d∣originFaceIndex x (S.erase r) := by
  have h₂ := Nat.mul_pos (positive (by omega : 0<z-1)) (Nat.pow_pos (n:=k) hv)
  obtain ⟨t,ht,T,hT,hc',he⟩ := origin_tall_family (fun _ hr=>o.edge_prime h hn hs hr hb h₂ hc) hm
  have ht' := (Nat.mem_primeFactors.mp ht).1
  obtain ⟨w,hw,hw',hw''⟩ := origin_tall_threshold ht' hv
  let f := fun r=>(a (originFaceIndex x (S.erase r))).factorization t
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image T f (Finset.card_pos.mp (by omega))
  obtain ⟨d,hd,h₃,h₄,h₅⟩ := origin_pay_peak ht' hz (o.pos hs.1) (f r)
    (lt_trans (o.strict hn hs) hl) hw hw'' (he _ hr)
  refine ⟨t,ht,w,d,hw,hw',hd,h₃,h₄,T,hT,hc',?_⟩
  intro s hs' h
  have h₆ := o.pos ((Finset.erase_subset s S).trans hs.1)
  exact Nat.not_le_of_gt h₅ (le_trans (joint_value_dvd (positive (by omega)) (positive h₆)
    (divides h) t) (hmax _ hs'))

end A211384Rounding
#print axioms A211384Rounding.origin_pay_peak
#print axioms A211384Rounding.OriginFace.sites
