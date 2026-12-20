import A211384Track22FiniteCofaceTailShare

/-!
# Earlier paired steps for every prime in each removed factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat}

def tailBlock (p q z b d : Nat) (l e : Finset Nat) (r : Nat) :=
  cutShare (tailDebt p q z b d) (tailRow p q z b d) (tailRow q p z b d) l e r

theorem tail_front_pos (hp : 0<p) (hl : l⊆tailFront p z) :
    ∀ i∈l,0<tailRow p q z b d i :=
  fun _ hi=>joint_tag_pos hp (Finset.mem_filter.mp (hl hi)).1

theorem tail_block_div (hp : 0<p) (hl : l⊆tailFront p z) (hr : r∈l) :
    tailBlock p q z b d l e r ∣ Nat.gcd (tailDebt p q z b d) (spanRisePart p z r) := by
  have hu := cut_share_dvd (x:=tailDebt p q z b d) (r:=r) (C:=tailRow q p z b d) (e:=e)
    (tail_front_pos (q:=q) (b:=b) (d:=d) hp hl)
  exact Nat.dvd_gcd (Nat.dvd_trans hu (Nat.gcd_dvd_left ..))
    (Nat.dvd_trans hu (Nat.dvd_trans (Nat.gcd_dvd_right ..)
      (joint_tag_dvd hp (Finset.mem_filter.mp (hl hr)).1)))

theorem tail_block_pair (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<b) (hd : 0<d)
    (hl : l⊆tailFront p z) (he : e⊆tailFront q z)
    (hr : r∈l) (ht : IsPrime t) (hw : t∣tailBlock p q z b d l e r) :
    TailPair p q z b d r t l e := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hi := cut_share_prime hw ht
  obtain ⟨ht',_,hs,hv⟩ := cut_private_mem hi
  have hh := cut_private_hit hi (tail_front_pos hp' hl)
  obtain ⟨ht₀,ht₁,ht₂⟩ := Nat.mem_primeFactors.mp ht'
  have hk : 0<(tailDebt p q z b d).factorization t := (ht₀.dvd_iff_one_le_factorization ht₂).mp ht₁
  have hu : JointTagPrivate p q z b (tailCost q z b d) r t
      ((tailDebt p q z b d).factorization t) l := ⟨ht,hk,hh,hv⟩
  have hl' : l⊆z.primeFactors.erase p := by
    intro i hi'
    obtain ⟨ha,_,hc⟩ := Finset.mem_filter.mp (hl hi')
    exact Finset.mem_erase.mpr ⟨hc,ha⟩
  obtain ⟨i,ha,ha',hu',hm,hn⟩ := hu.witness hp hq hz hb (tail_cost_pos hq' hb hd) hl' hr
  have h₁ : TailHit p q z b d t i r := ⟨ha,ha',hm,hn⟩
  obtain ⟨s,hs',hv'⟩ := rise_attain_power _ (tail_front_pos hq' he) ht hk hs
  have hu'' : JointTagPrivate q p z b (tailCost p z b d) s t
      ((tailDebt p q z b d).factorization t) {s} := by
    refine ⟨ht,hk,hv',?_⟩
    rw [Finset.erase_singleton,Finset.lcm_empty]
    exact fun hh=>ht₀.ne_one (Nat.eq_one_of_dvd_one (Nat.dvd_trans (dvd_pow_self _ hk.ne') hh))
  obtain ⟨hc,_,hc'⟩ := Finset.mem_filter.mp (he hs')
  obtain ⟨j,hj,hj',_,hj₁,hj₂⟩ := hu''.witness hq hp hz hb (tail_cost_pos hp' hb hd)
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hc',hc⟩)) (Finset.mem_singleton_self _)
  have h₂ : TailHit q p z b d t j s := ⟨hj,hj',hj₁,by rwa [tail_debt_swap q p]⟩
  have h₃ := h₁.cell h₂ hp hq hz hb hd ht'
  exact ⟨ht',s,hs',i,j,h₁,h₂,hu',h₃.1,h₃.2,h₁.grid h₂ hp hq hz hb hd ht'⟩

end A211384Rounding
#print axioms A211384Rounding.tail_front_pos
#print axioms A211384Rounding.tail_block_div
#print axioms A211384Rounding.tail_block_pair
