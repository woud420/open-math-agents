import A211384ProngOrdered

/-!
# A lower bound on the scale from ordered prime crossings

Suppose A=a(p²)=a(p(p−1))+X, the half rise is at most Y and
the doubling quotient changes. Inside any [2i(s−1),2is] in the
last p indices before p² with s>p prime, at most H ordered
prime crossings [kt,(k+1)(t−1)] with k even and t>p can occur.
No size assumption on A or factorization hypothesis is needed.
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem ordered_pack {p j i s : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hs : s.Prime) (hps : p<s)
    (hl : p*(p-1)≤2*(i*(s-1))) (hr : 2*(i*s)<p^2)
    (S : Finset ℕ) (k : ℕ→ℕ)
    (hS : ∀ t∈S, t.Prime ∧ p<t ∧ 2∣k t ∧
      2*(i*(s-1))≤k t*t ∧ k t*t<(k t+1)*(t-1) ∧ (k t+1)*(t-1)≤2*(i*s))
    (hdis : ∀ t∈S, ∀ r∈S, t<r → k t*t<k r*r) :
    S.card≤ scale p := by
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  have hsize : S.card≤j := by
    let f (t : ℕ) := k t*t/2
    have h₀ : ∀ t∈S, f t ∈ Finset.Ico (p*j) (p*j+j) := by
      intro t ht
      obtain ⟨_,_,_,ht₁,ht₂,ht₃⟩ := hS t ht
      rw [Finset.mem_Ico];unfold f;omega
    have h₁ : Set.InjOn f S := by
      intro t ht r hr' h
      obtain ⟨_,_,hk,_,hm,_⟩ := hS t ht
      obtain ⟨_,_,hf,_,hm',_⟩ := hS r hr'
      have ht' := dvd_mul_of_dvd_left hk t
      have hr'' := dvd_mul_of_dvd_left hf r
      by_contra! hne'
      have hh := hdis t ht r hr'
      have hh' := hdis r hr' t ht
      have hh'' : k t*t≠k r*r := by
        rcases lt_or_gt_of_ne hne' with hn|hn
        · exact (hh hn).ne
        exact (hh' hn).ne'
      unfold f at h
      omega
    have := Finset.card_le_card_of_injOn f h₀ h₁
    rwa [Nat.card_Ico,Nat.add_sub_cancel_left] at this
  by_cases hh : scale p≤a j
  swap
  · exact hsize.trans ((increasing.id_le j).trans (lt_of_not_ge hh).le)
  obtain ⟨d,hd,hall⟩ := large_plateau (i:=i) hp hp₀ hu hj hw hne hs' hs hps
    (by omega) (by omega) hh
  let g (t : ℕ) := difference (k t) t
  have h₀ : ∀ t∈S, g t∈Finset.Icc 1 (scale p) := by
    intro t ht
    obtain ⟨ht',hpt,hk,hL,hm,hR⟩ := hS t ht
    have ht₂ : 2∣t-1 := by obtain ⟨m,hm⟩ := ht'.odd_of_ne_two (by omega);omega
    obtain ⟨x,hx⟩ := dvd_mul_of_dvd_left hk t
    obtain ⟨y,hy⟩ := dvd_mul_of_dvd_right ht₂ (k t+1)
    obtain ⟨h₁,h₂,_⟩ := center hp hp₀ hu ht' hw hpt (hl.trans hL) hm (hR.trans_lt hr)
      hk hx hy (hall _ (by omega) (by omega)) (hall _ (by omega) (by omega))
    rw [Finset.mem_Icc];unfold g difference;omega
  have h₁ (t : ℕ) (ht : t∈S) (r : ℕ) (hr' : r∈S)
      (htr : t<r) : g t≠g r := by
    have hsep := hdis t ht r hr' htr
    obtain ⟨ht',hpt,hk,hL,hm,_⟩ := hS t ht
    obtain ⟨hr'',hpr,hf,_,hm',hR⟩ := hS r hr'
    have hsep' : (k t+1)*(t-1)≤(k r+1)*(r-1) := by
      have hk' : k r≤k t := by
        by_contra! h
        have h₀ := Nat.mul_le_mul (show k t+1≤k r by omega) htr.le
        rw [add_mul,one_mul] at h₀
        have h₁ := hl.trans hL
        have h₂ := hm'.trans_le hR
        rw [Nat.mul_sub,mul_one,←sq] at h₁
        omega
      simp only [Nat.mul_sub,add_mul,one_mul,mul_one]
      omega
    exact ordered_difference_ne hp hp₀ hu hw ht' hpt hr'' htr hk hf
      (hl.trans hL) hm hsep hsep' hm' 
      (hR.trans_lt hr) hd (by intro n hn hn';exact hall _ (by omega) (by omega))
  have h₂ : Set.InjOn g S := by
    intro t ht r hr' h
    by_contra! hne'
    rcases lt_or_gt_of_ne hne' with h'|h'
    · exact h₁ t ht r hr' h' h
    exact h₁ r hr' t ht h' h.symm
  have := Finset.card_le_card_of_injOn g h₀ h₂
  rwa [Nat.card_Icc,Nat.add_sub_cancel] at this

#print axioms ordered_pack
end A211384Prong
