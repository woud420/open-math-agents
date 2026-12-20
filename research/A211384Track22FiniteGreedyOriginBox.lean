import A211384Track22FiniteGreedyOriginDigit

/-!
# Uniform count of choices for a bounded vector of deleted prime powers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem origin_layer_count (hz : 0<z) (hs : z.primeFactors.card≤s) (k : Nat) :
    (originLayer z k).card≤(k.log2+1)^s := by
  let f : Nat → z.primeFactors → Fin (k.log2+1) :=
    fun i r=>⟨(z/i).factorization r % (k.log2+1),Nat.mod_lt _ (by omega)⟩
  have hh : Set.InjOn f ↑(originLayer z k) := by
    intro i hi j hj he
    apply origin_layer_inj hz hi hj
    intro r hr
    have hm := congrArg Fin.val (congrFun he ⟨r,hr⟩)
    change (z/i).factorization r % (k.log2+1)=(z/j).factorization r % (k.log2+1) at hm
    rwa [Nat.mod_eq_of_lt (origin_layer_digits hi hr),Nat.mod_eq_of_lt
      (origin_layer_digits hj hr)] at hm
  have ht := Finset.card_le_card_of_injOn f (t:=Finset.univ) (fun _ _=>Finset.mem_univ _) hh
  rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at ht
  exact le_trans ht (Nat.pow_le_pow_right (by omega) hs)

theorem origin_layer_cap (hz : 0<z) (hs : z.primeFactors.card≤s) (hk : 0<k)
    (hi : i∈originLayer z k) : z/i<k^s := by
  have hv := (origin_layer_row hz hi).complement
  have hp := hv.1
  have hm := Nat.primeFactors_mono hv.2.1 hz.ne'
  have he : ∀ r∈(z/i).primeFactors,r^(z/i).factorization r<k :=
    fun r hr=>(Finset.mem_filter.mp hi).2 r (hm hr)
  have ht := Finset.prod_lt_prod (f:=fun r=>r^(z/i).factorization r)
    (fun r hr=>Nat.pow_pos (Nat.mem_primeFactors.mp hr).1.pos) (fun r hr=>(he r hr).le) (by
    obtain ⟨r,hr⟩ := Nat.nonempty_primeFactors.mpr hp
    exact ⟨r,hr,he r hr⟩)
  rw [←Nat.prod_primeFactors_pow_factorization (by omega),Finset.prod_const] at ht
  exact lt_of_lt_of_le ht (Nat.pow_le_pow_right hk (le_trans (Finset.card_le_card hm) hs))

theorem origin_layer_missing (hz : 0<z) (hi : CornerIndex z i) (he : i∉originLayer z k) :
    ∃ r∈z.primeFactors,r^originDigit r k∣z/i := by
  obtain ⟨r,hr,hu⟩ := not_forall.mp (fun hv=>he
    (Finset.mem_filter.mpr ⟨(corner_row_iff hz).mpr hi,hv⟩)) |>.imp
      (fun r h=>Classical.not_imp.mp h)
  exact ⟨r,hr,Nat.pow_dvd_of_le_of_pow_dvd
    (origin_digit_le (Nat.mem_primeFactors.mp hr).1.one_lt (Nat.le_of_not_lt hu))
    (Nat.ordProj_dvd _ _)⟩

end A211384Rounding
#print axioms A211384Rounding.origin_layer_count
#print axioms A211384Rounding.origin_layer_cap
