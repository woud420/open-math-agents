import A211384Track22FiniteCofaceTailFull

/-!
# Divisibility and coprimality for the factors lost with individual rows
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e L E : Finset Nat} {D C W V : Nat → Nat}

theorem cut_private_hit (ht : t∈cutPrivate x D C l e r) (hp : ∀ i∈l,0<D i) :
    fullPart x t∣D r := by
  obtain ⟨hh,hu,_,hv⟩ := cut_private_mem ht
  obtain ⟨ht',ht'',hn⟩ := Nat.mem_primeFactors.mp hh
  obtain ⟨s,hs,hw⟩ := rise_attain_power D hp (prime_iff.mpr ht')
    ((ht'.dvd_iff_one_le_factorization hn).mp ht'') hu
  rcases eq_or_ne s r with h|h
  · exact h ▸ hw
  exact False.elim (hv (Nat.dvd_trans hw (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨h,hs⟩))))

def cutShare (x : Nat) (D C : Nat → Nat) (l e : Finset Nat) (r : Nat) :=
  ∏ t∈cutPrivate x D C l e r,fullPart x t

theorem cut_share_dvd (hp : ∀ i∈l,0<D i) :
    cutShare x D C l e r∣Nat.gcd x (D r) :=
  fullPart_prod_dvd (fun _ ht=>(cut_private_mem ht).1) fun _ ht=>
    Nat.dvd_gcd (fullPart_dvd (cut_private_mem ht).1) (cut_private_hit ht hp)

theorem cut_share_prime (ht : t∣cutShare x D C l e r) (hp : IsPrime t) :
    t∈cutPrivate x D C l e r := by
  obtain ⟨s,hs,hu⟩ := ((Nat.prime_iff.mp (prime_iff.mp hp)).dvd_finsetProd_iff _).mp ht
  have he := (Nat.mem_primeFactors.mp (cut_private_mem hs).1).1
  exact ((Nat.prime_dvd_prime_iff_eq (prime_iff.mp hp) he).mp
    ((prime_iff.mp hp).dvd_of_dvd_pow hu)).symm ▸ hs

theorem cut_share_coprime (hp : ∀ i∈l,0<D i) (hs : s∈l) (hne : s≠r) :
    Nat.Coprime (cutShare x D C l e r) (cutShare x D C l e s) := by
  apply Nat.coprime_of_dvd'
  intro t ht h₁ h₂
  have hr := cut_share_prime h₁ (prime_iff.mpr ht)
  have hu := cut_private_hit (cut_share_prime h₂ (prime_iff.mpr ht)) hp
  exfalso
  exact (cut_private_mem hr).2.2.2
    (Nat.dvd_trans hu (Finset.dvd_lcm (Finset.mem_erase.mpr ⟨hne,hs⟩)))

end A211384Rounding
#print axioms A211384Rounding.cut_private_hit
#print axioms A211384Rounding.cut_share_dvd
#print axioms A211384Rounding.cut_share_prime
#print axioms A211384Rounding.cut_share_coprime
