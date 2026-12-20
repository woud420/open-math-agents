import A211384Track22FiniteCofaceTailCost

/-!
# Attaining the full exponent at a multiplier in a short prime range
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def TailCover (p q z b d : Nat) (l : Finset Nat) :=
  l⊆tailFront p z ∧ tailDebt p q z b d∣l.lcm (tailRow p q z b d)

def TailHit (p q z b d t i r : Nat) :=
  CornerIndex z i ∧ i∣z/r ∧ b.factorization t<(multiplier (p*i)).factorization t ∧
    (tailDebt p q z b d).factorization t+(tailCost q z b d).factorization t+
      b.factorization t≤jointVal p q z t i

theorem TailCover.hit (h : TailCover p q z b d l)
    (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z) (hb : 0<b) (hd : 0<d)
    (ht : t∈(tailDebt p q z b d).primeFactors) :
    ∃ r∈l,∃ i,TailHit p q z b d t i r := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  obtain ⟨ht',ht'',hn⟩ := Nat.mem_primeFactors.mp ht
  let k := (tailDebt p q z b d).factorization t
  have hk : 0<k := (ht'.dvd_iff_one_le_factorization hn).mp ht''
  have hu := (ht'.pow_dvd_iff_le_factorization hn).mpr (le_refl k)
  obtain ⟨r,hr,h₁⟩ := rise_attain_power (tailRow p q z b d)
    (fun _ h'=>joint_tag_pos hp' (Finset.mem_filter.mp (h.1 h')).1)
    (prime_iff.mpr ht') hk (Nat.dvd_trans hu h.2)
  have hv : JointTagPrivate p q z b (tailCost q z b d) r t k {r} := by
    refine ⟨prime_iff.mpr ht',hk,h₁,?_⟩
    rw [Finset.erase_singleton,Finset.lcm_empty]
    exact fun hh=>ht'.ne_one (Nat.eq_one_of_dvd_one (Nat.dvd_trans (dvd_pow_self _ hk.ne') hh))
  obtain ⟨h₂,_,h₃⟩ := Finset.mem_filter.mp (h.1 hr)
  obtain ⟨i,hi,hi',_,hm,hw⟩ := hv.witness hp hq hz hb (tail_cost_pos hq' hb hd)
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨h₃,h₂⟩)) (Finset.mem_singleton_self _)
  exact ⟨r,hr,i,hi,hi',hm,hw⟩

end A211384Rounding
#print axioms A211384Rounding.TailCover.hit
