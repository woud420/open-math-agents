import A211384Track22FiniteCofaceTailGrid

/-!
# Every indispensable deletion carries an entire primary component
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def TailEssential (p q z b d : Nat) (l : Finset Nat) :=
  TailCover p q z b d l ∧
  ∀ r∈l, ∃ t∈(tailDebt p q z b d).primeFactors, JointTagPrivate p q z b (tailCost q z b d)
    r t ((tailDebt p q z b d).factorization t) l

theorem tail_essential (hp : IsPrime p) (hq : IsPrime q) (hz : 0<z)
    (ha : a (p*z)=modulus (p*z)) (b d : Nat) :
    ∃ l,TailEssential p q z b d l := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hq' := Nat.zero_lt_of_lt hq.large
  have hv := tail_debt_pos (b:=b) (d:=d) hp' hq' hz
  obtain ⟨l,hl,hg,ht⟩ := joint_uniq_cover hv
    (fun _ hr=>joint_tag_pos hp' (Finset.mem_filter.mp hr).1) (tail_row_cover hp hq hz ha b d)
  refine ⟨l,⟨hl,hg⟩,?_⟩
  intro r hr
  obtain ⟨t,k,ht',hk,hu,_,hn⟩ := ht r hr
  have h₁ := prime_iff.mp ht'
  have h₂ := (h₁.pow_dvd_iff_le_factorization hv.ne').mp hu
  have h₃ := (h₁.pow_dvd_iff_le_factorization hv.ne').mpr
    (le_refl ((tailDebt p q z b d).factorization t))
  have hh : ¬t^(tailDebt p q z b d).factorization t∣(l.erase r).lcm (tailRow p q z b d) :=
    fun he=>hn (Nat.dvd_trans (Nat.pow_dvd_pow _ h₂) he)
  have hi := lt_of_lt_of_le hk h₂
  refine ⟨t,Nat.mem_primeFactors.mpr ⟨h₁,Nat.dvd_trans (dvd_pow_self _ hk.ne') hu,hv.ne'⟩,
    ht',hi,?_,hh⟩
  obtain ⟨s,hs,hd⟩ := rise_attain_power (tailRow p q z b d)
    (fun _ hi=>joint_tag_pos hp' (Finset.mem_filter.mp (hl hi)).1)
    ht' hi (Nat.dvd_trans h₃ hg)
  rcases eq_or_ne s r with rfl|he
  · exact hd
  exact False.elim (hh (Nat.dvd_trans hd (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨he,hs⟩))))

end A211384Rounding
#print axioms A211384Rounding.tail_essential
