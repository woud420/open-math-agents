import A211384ProngCount

/-!
# A scale bound using all crossings in a scaled prime step

No separate ordering or disjointness assumptions are required.
For L>0 the number of crossings is at most (⌊p/L⌋+1)H+7L².
-/

namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

theorem total_pack {p j i s : ℕ} (hp : p.Prime) (hp₀ : 3≤p)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hne : mult 2 (p*j)≠mult 2 (p*j+j))
    (hs' : a (p*j+j)-a (p*j)≤a (p-1))
    (hs : s.Prime) (hps : p<s)
    (hl : p*(p-1)≤2*(i*(s-1))) (hr : 2*(i*s)<p^2)
    {L : ℕ} (hL : 0<L) (S : Finset ℕ) (k : ℕ→ℕ)
    (hS : ∀ t∈S, t.Prime ∧ p<t ∧ t≤2*p ∧ 2∣k t ∧
      2*(i*(s-1))≤k t*t ∧ k t*t<(k t+1)*(t-1) ∧ (k t+1)*(t-1)≤2*(i*s))
    : S.card≤(p/L+1)*scale p+7*L^2 := by
  obtain ⟨hb,he,_⟩ := half_indices hp₀ hj
  by_cases hh : scale p≤a j
  swap
  · have h₀ : S⊆Finset.Icc (p+1) (2*p) := by
      intro t ht
      obtain ⟨_,h₁,h₂,_⟩ := hS t ht
      exact Finset.mem_Icc.mpr ⟨h₁,h₂⟩
    have h₁ := Finset.card_le_card h₀
    rw [Nat.card_Icc] at h₁
    have h₂ := (show j≤a j from increasing.id_le j)
    by_cases h₉ : L≤p
    · have h₁₀ : 1≤p/L := (Nat.le_div_iff_mul_le hL).mpr (by rw [one_mul];omega)
      have h₁₁ := Nat.mul_le_mul_right (scale p) (show 2≤p/L+1 by omega)
      omega
    have h₁₀ := Nat.le_self_pow (by decide : (2:ℕ)≠0) L
    omega
  obtain ⟨d,hd,hall⟩ := large_plateau (i:=i) hp hp₀ hu hj hw hne hs' hs hps
    (by omega) (by omega) hh
  let g (t : ℕ) := difference (k t) t
  have h₀ : ∀ t∈S, g t∈Finset.Icc 1 (scale p) := by
    intro t ht
    obtain ⟨ht',hpt,_,hk,hL,hm,hR⟩ := hS t ht
    have ht₂ : 2∣t-1 := by obtain ⟨m,hm⟩ := ht'.odd_of_ne_two (by omega);omega
    obtain ⟨x,hx⟩ := dvd_mul_of_dvd_left hk t
    obtain ⟨y,hy⟩ := dvd_mul_of_dvd_right ht₂ (k t+1)
    obtain ⟨h₁,h₂,_⟩ := center hp hp₀ hu ht' hw hpt (hl.trans hL) hm (hR.trans_lt hr)
      hk hx hy (hall _ (by omega) (by omega)) (hall _ (by omega) (by omega))
    rw [Finset.mem_Icc];unfold g difference;omega
  apply slope_count hp₀ hL S k g
  · intro t ht
    obtain ⟨_,hpt,ht₂,_,hL,hm,hR⟩ := hS t ht
    exact ⟨hpt,ht₂,hl.trans hL,hm.trans_le hR |>.trans hr,Finset.mem_Icc.mp (h₀ _ ht)⟩
  intro t ht r hr' htr he
  obtain ⟨ht',hpt,_,hk,hL,hm,hR⟩ := hS t ht
  obtain ⟨hr'',_,_,hf,hL',hm',hR'⟩ := hS r hr'
  exact nesting hp hp₀ hu hw ht' hpt hr'' htr hk hf (hl.trans hL) hm (hR.trans_lt hr)
    (hl.trans hL') hm' (hR'.trans_lt hr) hd
    (by intro n hn hn';exact hall _ (by omega) (by omega)) he

#print axioms total_pack
end A211384Prong
