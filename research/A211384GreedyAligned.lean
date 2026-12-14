import A211384GreedyLattice

/-!
# A test at every aligned odd prime divisor p

The index n may be any multiple of p with p-1 and p+1 dividing n-1.
The quotient test requires neither the size budget nor a factorization
assumption on either term.
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

def height (n p : ℕ) := (a (n-1)/a (p-1)-1)/a p

def close (P Y K W H : ℕ) : Prop :=
  diff (K*(P-Y)*H) (W*(P-Y)*H+K*(H+1)) < spacing P Y K W

theorem aligned_height {n p : ℕ} (hu : Bad n) (hp : p.Prime) (h₃ : 3≤p)
    (hn : p<n) (hd : p∣n) (hm : p-1∣n-1) :
    0<height n p ∧ a (n-1)=a (p-1)*(a p*height n p+1) := by
  have h₀ := OMA.A211384.prime_increment p h₃ hp
  obtain ⟨V,hv⟩ := term_dvd hm
  have h₁ := increasing (show p-1<n-1 by omega)
  have h₂ : 1<V := Nat.lt_of_mul_lt_mul_left (show a (p-1)*1<a (p-1)*V by omega)
  have h₄ := term_dvd hd
  rw [hu.2.2.2.2,hv,h₀] at h₄
  have h₅ := dvd_mul_right (a p) V
  rw [h₀,add_mul,one_mul] at h₅
  have h₆ := Nat.dvd_sub h₅ h₄
  rw [Nat.add_sub_add_left,←h₀] at h₆
  obtain ⟨H,hH⟩ := h₆
  have hH₀ := Nat.pos_of_mul_pos_left (show 0<a p*H by omega)
  have hj : height n p=H := by
    unfold height
    rw [hv,Nat.mul_div_cancel_left _ (pos _ (by omega)),hH,Nat.mul_div_cancel_left _ (pos _ hp.pos)]
  rw [hj]
  exact ⟨hH₀,by rw [hv,←hH, Nat.sub_add_cancel (by omega)]⟩

theorem aligned {n p q K W : ℕ} (hu : Bad n) (hp : p.Prime) (hq : 3≤q)
    (he : p+1=2*q) (hn : p<n) (hd : p∣n) (hm : p-1∣n-1) (hp' : p+1∣n-1)
    (hk : a (p-1)=K*a (q-1)) (hw : a (p+1)=W*a q) :
    let H := height n p
    let G := a q-a (q-1)
    close (a (p+1)) (a (p-1)) K W H →
    G∣12 ∧ G≤6 ∧ ∃ D L : ℕ, 0<D ∧ 0<L ∧ D*L*H=(D+L)*(H+1) ∧
      G∣L ∧ ratios H (D+L) ∧ G^2*a (p-1)=(D+L)*a q*a (q-1) ∧
      G*a (p+1)=G*a (p-1)+D*a q ∧ G*K=G*W+L := by
  intro H G hs
  obtain ⟨hh,hv⟩ := aligned_height hu hp (by omega) hn hd hm
  have h₀ := term_dvd hp'
  rw [hv,OMA.A211384.prime_increment p (by omega) hp] at h₀
  have h₁ := increasing (show p-1<p+1 by omega)
  have h₂ := increasing (show q-1<q by omega)
  have h₃ := Nat.pos_of_mul_pos_right (show 0<K*a (q-1) by rw [←hk];exact pos _ (by omega))
  have h₄ := Nat.pos_of_mul_pos_right (show 0<W*a q by rw [←hw];exact pos _ (by omega))
  obtain ⟨D,L,hD,hL,h₅,h₆,h₇,h₈⟩ := direct (pos _ (by omega))
    (Nat.sub_pos_of_lt h₂) h₃ h₄ (Nat.sub_pos_of_lt h₁) (Nat.add_sub_of_le h₂.le).symm
    hk hw (Nat.add_sub_of_le h₁.le).symm h₀ (small_spacing h₁ h₀ hs)
  obtain ⟨h₉,h₁₀⟩ := exact_limit hD hL hh h₅
  obtain ⟨h₁₁,h₁₂⟩ := possibilities hD hL hh h₉ h₅ h₆ h₁₀
  exact ⟨h₁₁,(Nat.le_of_dvd hL h₆).trans (denominator hD hL hh h₅),
    D,L,hD,hL,h₅,h₆,h₁₂,h₇,h₈⟩

#print axioms aligned
end A211384Greedy
