import A211384ExactScale

/-!
# A gap in the increments after a multiple of p

Let p−1 = ij and a(jp) = kX, where X = a(p). If the square term is X²,
each increment D = a(jp+m)−a(jp), 0 < m ≤ j, is either larger than k²
or lies in [1,k] and satisfies k ∣ (a(p−1)/a(i))D. This uses the terms
at i(jp+m), all of whose indices lie between p(p−1) and p²−1.
-/

namespace A211384ExactLattice
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 1800000

private theorem arithmetic {X Y k h r Z D V v : ℕ}
    (hx : X = Y+1) (hy : 0 < Y) (hk : 0 < k)
    (hr : Y = k*r) (hh : Y = Z*h) (hz : 0 < Z)
    (hd : 0 < D) (hs : D ≤ k^2)
    (hv : V = (k*X+D)*v)
    (hl : Y*X < V) (hu : V ≤ Y*X+Y) (hdiv : Z ∣ V) :
    V = Y*X+r*D ∧ D ≤ k ∧ k ∣ h*D := by
  have hr₀ : 0 < r := Nat.pos_of_mul_pos_left (show 0 < k*r by omega)
  have he : Y*X = k*X*r := by rw [hr]; ring
  have h₁ : v ≤ r := by
    by_contra! hn
    have h₀ := Nat.mul_le_mul_left (k*X) (show r+1 ≤ v by omega)
    rw [mul_add,mul_one,← he] at h₀
    have h₂ := Nat.mul_le_mul_right v (show k*X ≤ k*X+D by omega)
    have h₃ := Nat.le_mul_of_pos_left X hk
    omega
  have h₂ : r ≤ v := by
    by_contra! hn
    have h₀ := Nat.mul_le_mul_left (k*X) (show v+1 ≤ r by omega)
    rw [mul_add,mul_one,← he] at h₀
    have h₃ := Nat.mul_le_mul hs h₁
    rw [sq,mul_assoc,← hr] at h₃
    have h₄ := Nat.mul_le_mul_left k (show Y ≤ X by omega)
    rw [add_mul] at hv
    omega
  have hv' : V = Y*X+r*D := by
    rw [hv,add_mul,le_antisymm h₁ h₂,← he,mul_comm D]
  have h₃ : D ≤ k := by
    have h₀ : r*D ≤ k*r := by omega
    rw [mul_comm k] at h₀
    exact Nat.le_of_mul_le_mul_left h₀ hr₀
  refine ⟨hv',h₃,?_⟩
  have hdiv' : Z ∣ r*D := by
    rw [hv'] at hdiv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left (show Z ∣ Y from ⟨h,hh⟩) X)).mp hdiv
  obtain ⟨z,hz'⟩ := hdiv'
  refine ⟨z, Nat.eq_of_mul_eq_mul_left hz ?_⟩
  rw [← mul_assoc,← hh,hr,mul_assoc,hz',mul_left_comm]

private theorem endpoints {p i j : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hij : p-1 = i*j) (he : a (p^2) = (a p)^2) :
    a (i*(j*p)) = a (p-1)*a p ∧
    a (i*(j*p+j)) = a (p-1)*a p + a (p-1) := by
  obtain ⟨h₁,h₂,_⟩ := A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he
  have hb : i*(j*p+j) = p^2-1 := by
    rw [mul_add,←mul_assoc,← hij,Nat.sub_mul,one_mul,sq]
    have := Nat.le_mul_of_pos_left p hp.pos
    omega
  rw [hb,← mul_assoc,← hij,mul_comm (p-1),h₁,h₂,mul_add,mul_one]
  exact ⟨rfl,rfl⟩

theorem lattice {p i j k m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hij : p-1 = i*j) (he : a (p^2) = (a p)^2)
    (hk : a (j*p) = k*a p) (hm : 0 < m) (hm' : m ≤ j)
    (hs : a (j*p+m)-a (j*p) ≤ k^2) :
    let D := a (j*p+m)-a (j*p)
    a (i*(j*p+m)) = a (p-1)*a p + (a (p-1)/k)*D ∧
    D ≤ k ∧ k ∣ (a (p-1)/a i)*D := by
  obtain ⟨h₁,h₂⟩ := endpoints hp hp3 hij he
  have hi := Nat.pos_of_mul_pos_right (show 0 < i*j by omega)
  have hy := positive (p-1) (by omega)
  have hk₀ := Nat.pos_of_mul_pos_right
    (show 0 < k*a p by rw [← hk]; exact positive _ (Nat.mul_pos (by omega) hp.pos))
  have hdk : k ∣ a (p-1) := by
    have hd := term_dvd (dvd_mul_left (j*p) i)
    rw [h₁,hk] at hd
    exact Nat.dvd_of_mul_dvd_mul_right (positive _ hp.pos) hd
  have hdi := term_dvd (show i ∣ p-1 from ⟨j,hij⟩)
  have h₃ := increasing (show j*p < j*p+m by omega)
  have h₄ := increasing (Nat.mul_lt_mul_of_pos_left (show j*p < j*p+m by omega) hi)
  have h₅ := increasing.monotone (Nat.mul_le_mul_left i (Nat.add_le_add_left hm' (j*p)))
  obtain ⟨v,hv⟩ := term_dvd (dvd_mul_left (j*p+m) i)
  have hv' : a (i*(j*p+m)) = (k*a p + (a (j*p+m)-a (j*p)))*v := by
    rw [show k*a p + (a (j*p+m)-a (j*p)) = a (j*p+m) by omega]
    exact hv
  exact arithmetic (OMA.A211384.prime_increment p hp3 hp) hy hk₀
    (Nat.mul_div_cancel' hdk).symm (Nat.mul_div_cancel' hdi).symm
    (positive _ hi) (Nat.sub_pos_of_lt h₃) hs hv' (h₁ ▸ h₄) (h₂ ▸ h₅)
    (term_dvd (dvd_mul_right ..))

theorem prime {p i j k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hij : p-1 = i*j) (he : a (p^2) = (a p)^2)
    (hk : a (j*p) = k*a p) (ht : (j*p+1).Prime) :
    k ∣ a (p-1)/a i := by
  have hj := Nat.pos_of_mul_pos_left (show 0 < i*j by omega)
  have h₀ := Nat.le_mul_of_pos_left p hj
  have hk₀ := Nat.pos_of_mul_pos_right
    (show 0 < k*a p by rw [← hk]; exact positive _ (Nat.mul_pos hj hp.pos))
  have h₁ := OMA.A211384.prime_increment _ (by omega) ht
  rw [Nat.add_sub_cancel] at h₁
  have h₂ : a (j*p+1)-a (j*p) = 1 := by omega
  have h₃ := (lattice hp hp3 hij he hk (by decide : 0 < 1) hj
    (by rw [h₂]; exact Nat.one_le_pow _ _ hk₀)).2.2
  rwa [h₂,mul_one] at h₃

private theorem scaled {k h d : ℕ} (hk : 0 < k) (hd : k ∣ h*d) :
    k/(k.gcd h) ∣ d := by
  have hg := Nat.gcd_pos_of_pos_left h hk
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]

private theorem steps {x t : ℕ} (f : ℕ → ℕ) (hf : StrictMono f)
    (hx : ∀ i, 0 < i → i ≤ t → x ∣ f i-f 0) :
    t*x ≤ f t-f 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₀ := ih (fun i hi hi' => hx i hi (by omega))
    have h₁ : x ∣ f t-f 0 := by
      rcases Nat.eq_zero_or_pos t with ht|ht
      · simp [ht]
      exact hx t ht (by omega)
    have h₂ := hx (t+1) (by omega) (le_refl _)
    have h₃ := hf (show t < t+1 by omega)
    have h₄ := hf.monotone (Nat.zero_le t)
    have h₅ := Nat.le_of_dvd (show 0 < (f (t+1)-f 0)-(f t-f 0) by omega) (Nat.dvd_sub h₂ h₁)
    rw [add_mul,one_mul]
    omega

theorem count {p i j k m : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hij : p-1 = i*j) (he : a (p^2) = (a p)^2)
    (hk : a (j*p) = k*a p) (hm : 0 < m) (hm' : m ≤ j)
    (hs : a (j*p+m)-a (j*p) ≤ k^2) :
    m ≤ k.gcd (a (p-1)/a i) ∧ (m < j → m < k.gcd (a (p-1)/a i)) := by
  have hk₀ := Nat.pos_of_mul_pos_right
    (show 0 < k*a p by rw [← hk]; exact positive _ (Nat.mul_pos (by omega) hp.pos))
  let g := k.gcd (a (p-1)/a i)
  have hg : g*(k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have hg' := Nat.pos_of_mul_pos_left (show 0 < g*(k/g) by omega)
  have hx := steps (t:=m) (x:=k/g) (fun n => a (j*p+n))
    (fun s t hst => increasing (Nat.add_lt_add_left hst _)) (by
      intro n hn hn'
      have h₀ := increasing.monotone (Nat.add_le_add_left hn' (j*p))
      exact scaled hk₀ (lattice hp hp3 hij he hk hn (by omega) (by omega)).2.2)
  obtain ⟨h₁,h₂,_⟩ := lattice hp hp3 hij he hk hm hm' hs
  have h₃ : m ≤ g := Nat.le_of_mul_le_mul_right (hx.trans (h₂.trans hg.ge)) hg'
  refine ⟨h₃,?_⟩
  intro hlt
  by_contra! hn
  have hm₀ : m = g := le_antisymm h₃ hn
  have h₄ : a (j*p+m)-a (j*p) = k := by
    change m*(k/g) ≤ a (j*p+m)-a (j*p) at hx
    rw [show m*(k/g) = k by rw [hm₀,hg]] at hx
    omega
  obtain ⟨h₅,h₆⟩ := endpoints hp hp3 hij he
  have hi := Nat.pos_of_mul_pos_right (show 0 < i*j by omega)
  have h₇ := increasing (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left hlt (j*p)) hi)
  have hdk : k ∣ a (p-1) := by
    have hd := term_dvd (dvd_mul_left (j*p) i)
    rw [h₅,hk] at hd
    exact Nat.dvd_of_mul_dvd_mul_right (positive _ hp.pos) hd
  rw [h₄,Nat.div_mul_cancel hdk] at h₁
  omega

theorem jump {p i j k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hij : p-1 = i*j) (he : a (p^2) = (a p)^2)
    (hk : a (j*p) = k*a p) (hg : k.gcd (a (p-1)/a i) < j) :
    a (j*p)+k^2 < a (j*p+k.gcd (a (p-1)/a i)) := by
  have hk₀ := Nat.pos_of_mul_pos_right
    (show 0 < k*a p by rw [← hk]; exact positive _ (Nat.mul_pos (by omega) hp.pos))
  by_contra! hn
  have h := (count hp hp3 hij he hk (Nat.gcd_pos_of_pos_left _ hk₀) hg.le (by omega)).2 hg
  exact (lt_irrefl _ h)

end A211384ExactLattice
