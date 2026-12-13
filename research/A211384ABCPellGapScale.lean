import A211384ABCPellGapChain

/-!
# Half-index restrictions at any prime p

Put q=(p+1)/2, G=a(q)−a(q−1), K=a(p−1)/a(q−1), L=a(p+1)/a(q).
When H,G,L−K are at most polynomial in p, either the descent
ends within the prescribed number of iterations or K must be large.
-/

namespace A211384ABC
open Filter SuperGrowth A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 2000000

private theorem gap_small {E K G H W n : ℕ} (hh : 0<H) (hg : 0<G)
    (he : E ≤ W*K) (hk : 0<K)
    (hsize : (H*G^2)^(n+1)*K^(n+2) ≤ E^(n+1)) :
    E ≤ W^(n+2) := by
  have h₀ : K^(n+2) ≤ (W*K)^(n+1) :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0<(H*G^2)^(n+1))).trans
      (hsize.trans (Nat.pow_le_pow_left he _))
  rw [pow_succ' K (n+1),mul_pow] at h₀
  have h₁ := Nat.le_of_mul_le_mul_right h₀ (pow_pos hk (n+1))
  rw [pow_succ' W (n+1)]
  exact he.trans (Nat.mul_le_mul_left W h₁)

private theorem gap_size {E G H K L P n W : ℕ} (hh : 2≤H) (hg : 0<G) (hk : 2≤K)
    (hsize : (H*G^2)^(n+1)*K^(n+2) ≤ E^(n+1))
    (h₀ : H≤W) (h₁ : G≤W) (h₂ : L-K≤W)
    (h : E≤(P*(L-K+1)+H*G*(L-K)^2+(H*G*(L-K)^2+(L-K)*(H+1)))*K)
    (hE : W^((100*(n+2)+3)*(n+2))<E) :
    let d := L-K
    let A := H*G*d^2
    let B := A+d*(H+1)
    let c := H*G*d
    W^(100*(n+2))<P ∧ (1+c^2)*(B*(c+1)^n)^2 < P := by
  intro d A B c
  have hw : 2≤W := by omega
  have hw₀ : 0<W := by omega
  have h₃ : c≤W^3 := by
    unfold c
    rw [pow_succ,sq]
    gcongr
  have h₄ : A≤W^4 := by
    unfold A
    rw [show 4=2+2 by decide,pow_add,sq W,sq d]
    gcongr
  have h₅ : W+1≤W^2 := by nlinarith
  have h₆ : A+B≤W^6 := by
    have hi : d*(H+1)≤W^3 := by
      rw [pow_succ']
      exact Nat.mul_le_mul h₂ (by omega)
    have hj : W^3≤W^4 := Nat.pow_le_pow_right hw₀ (by decide)
    unfold B
    rw [show 6=2+4 by decide,pow_add]
    exact (show A+(A+d*(H+1)) ≤ 3*W^4 by omega).trans
      (Nat.mul_le_mul_right _ (by nlinarith))
  have h₇ : c+1≤W^4 := by
    rw [pow_succ']
    have := Nat.mul_le_mul_right (W^3) hw
    have h₀ : 0<W^3 := by positivity
    omega
  have h₈ : 1+c^2≤W^8 := by
    rw [show 8=4*2 by decide,pow_mul]
    nlinarith only [Nat.pow_le_pow_left h₇ 2, Nat.zero_le c]
  have h₉ : (1+c^2)*(B*(c+1)^n)^2 ≤ W^(20+8*n) := by
    apply (Nat.mul_le_mul h₈ (Nat.pow_le_pow_left (Nat.mul_le_mul
      (show B≤W^6 by omega) (Nat.pow_le_pow_left h₇ n)) 2)).trans
    rw [←pow_mul,←pow_add,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right hw₀ (by omega)
  have hh₁ : W^(100*(n+2))<P := by
    by_contra! hp
    have h₁₀ := gap_small (by omega : 0<H) hg h (by omega) hsize
    have h₁₁ : P*(d+1)+A+B≤W^(100*(n+2)+3) := by
      have hi := Nat.mul_le_mul hp (show d+1≤W^2 by omega)
      rw [←pow_add] at hi
      have hj := Nat.pow_le_pow_right hw₀ (by omega : 6≤100*(n+2)+2)
      rw [show 100*(n+2)+3=(100*(n+2)+2)+1 by omega,pow_succ']
      exact (show P*(d+1)+A+B ≤ 2*W^(100*(n+2)+2) by omega).trans
        (Nat.mul_le_mul_right _ hw)
    rw [pow_mul] at hE
    exact hE.not_ge (h₁₀.trans (Nat.pow_le_pow_left h₁₁ _))
  exact ⟨hh₁,h₉.trans_lt ((Nat.pow_le_pow_right hw₀ (by omega)).trans_lt hh₁)⟩

theorem gap_alternative {E F G X K L H n W : ℕ} (he : E=F+G) (hx : X=K*F+1)
    (hg : 0<G) (hk : 2≤K) (hh : 2≤H) (hl : X<L*E)
    (hdiv : L*E ∣ K*F*(X*H+1))
    (hsize : (H*G^2)^(n+1)*K^(n+2) ≤ E^(n+1))
    (hh' : H≤W) (hg' : G≤W) (hd : L-K≤W)
    (he₀ : W^((100*(n+2)+3)*(n+2))<E) :
    ∃ P m : ℕ, W^(100*(n+2))<P ∧ 3 ≤ m ∧ m≤n+2 ∧ GapOrbit E G K L H P m := by
  obtain ⟨P,_,he,hp'⟩ := gap_descent he hx hg hk hh hl hdiv hsize
  obtain ⟨hp₁,hp₂⟩ := gap_size hh hg hk hsize hh' hg' hd he he₀
  have hr := hp'.resolve_left (by
    intro ht
    have ht' : P.toNat≤(1+(H*G*(L-K))^2)*
        ((H*G*(L-K)^2+(L-K)*(H+1))*(H*G*(L-K)+1)^n)^2 := by
      apply Int.toNat_le.mpr
      exact_mod_cast ht
    omega)
  obtain ⟨m,hm,hm',h⟩ := hr
  exact ⟨P.toNat,m,hp₁,hm,hm',h⟩

theorem gap_scale (D n T : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H G : ℕ, p+1=2*q → p.Prime →
      a (p-1)=K*a (q-1) → a (p+1)=L*a q → a q=a (q-1)+G →
      2≤H → H≤p^D → G≤p^D → L-K≤p^D →
      a (p^2-1)=a (p-1)*(a p*H+1) →
      (a q)^(n+1)<(H*G^2)^(n+1)*K^(n+2) ∨
        ∃ P m : ℕ, p^T<P ∧ 3 ≤ m ∧ m≤n+2 ∧ GapOrbit (a q) G K L H P m := by
  let j := 2*(D+T)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial (j*((100*(n+2)+3)*(n+2))))
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop 5] with p hn hp₀ q K L H G
    hq hp hK hL hG hh hh' hg' hd hb
  by_cases hs : (a q)^(n+1)<(H*G^2)^(n+1)*K^(n+2)
  · exact .inl hs
  right
  have he₀ := hN q (by omega)
  rw [pow_mul] at he₀
  have hw : p^(D+T)≤q^j := by
    unfold j
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hw' := (Nat.pow_le_pow_right hp.pos (by omega : D≤D+T)).trans hw
  have hg : 0<G := by have := increasing (show q-1<q by omega); omega
  have hk : 2≤K := by
    have h := increasing (show q-1 < p-1 by omega)
    exact Nat.lt_of_mul_lt_mul_right (show 1*a (q-1) < K*a (q-1) by omega)
  have hx := OMA.A211384.prime_increment p (by omega) hp
  rw [hK] at hx
  have hl := increasing (show p<p+1 by omega)
  rw [hL] at hl
  have hdiv : L*a q ∣ K*a (q-1)*(a p*H+1) := by
    rw [← hK,← hb,← hL]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  obtain ⟨P,m,hp₁,hm,hm',h⟩ := gap_alternative hG hx hg hk hh hl hdiv (not_lt.mp hs)
    (hh'.trans hw') (hg'.trans hw') (hd.trans hw') he₀
  have h₀ : q^j ≤ (q^j)^(100*(n+2)) := Nat.le_self_pow (by omega) _
  exact ⟨P,m,(((Nat.pow_le_pow_right hp.pos (by omega : T≤D+T)).trans hw).trans h₀).trans_lt hp₁,
    hm,hm',h⟩

end A211384ABC

#print axioms A211384ABC.gap_scale
