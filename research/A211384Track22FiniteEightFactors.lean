import A211384Track22FiniteSevenEven

/-!
# Ordering an additional prime divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def EightFactors (d : Nat) :=
  ∃ p r s t u v w y, Factor d p ∧ Factor d r ∧ Factor d s ∧ Factor d t ∧
    Factor d u ∧ Factor d v ∧ Factor d w ∧ Factor d y ∧ p<r ∧ r<s ∧ s<t ∧ t<u ∧ u<v ∧ v<w ∧ w<y

theorem Factor.separate_eight (fp : Factor d p) (fr : Factor d r) (fs : Factor d s)
    (ft : Factor d t) (fu : Factor d u) (fv : Factor d v) (fw : Factor d w) (fy : Factor d y)
    (h₁ : p<r) (h₂ : r<s) (h₃ : s<t) (h₄ : t<u) (h₅ : u<v) (h₆ : v<w)
    (hw : y≠p) (hr : y≠r) (hs : y≠s) (ht : y≠t) (hu : y≠u) (hv : y≠v) (hy : y≠w) :
    EightFactors d := by
  by_cases he0 : y<p
  · exact ⟨y,p,r,s,t,u,v,w,fy,fp,fr,fs,ft,fu,fv,fw,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he1 : y<r
  · exact ⟨p,y,r,s,t,u,v,w,fp,fy,fr,fs,ft,fu,fv,fw,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he2 : y<s
  · exact ⟨p,r,y,s,t,u,v,w,fp,fr,fy,fs,ft,fu,fv,fw,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he3 : y<t
  · exact ⟨p,r,s,y,t,u,v,w,fp,fr,fs,fy,ft,fu,fv,fw,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he4 : y<u
  · exact ⟨p,r,s,t,y,u,v,w,fp,fr,fs,ft,fy,fu,fv,fw,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he5 : y<v
  · exact ⟨p,r,s,t,u,y,v,w,fp,fr,fs,ft,fu,fy,fv,fw,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he6 : y<w
  · exact ⟨p,r,s,t,u,v,y,w,fp,fr,fs,ft,fu,fv,fy,fw,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨p,r,s,t,u,v,w,y,fp,fr,fs,ft,fu,fv,fw,fy,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Factor.seven_dvd (fp : Factor d p) (fr : Factor d r) (fs : Factor d s)
    (ft : Factor d t) (fu : Factor d u) (fv : Factor d v) (fw : Factor d w)
    (hr : p<r) (hs : r<s) (ht : s<t) (hu : t<u) (hv : u<v) (hw : v<w) :
    p*(r*(s*(t*(u*(v*w)))))∣d :=
  ((fp.coprime fr (by omega)).mul_right ((fp.coprime fs (by omega)).mul_right
    ((fp.coprime ft (by omega)).mul_right ((fp.coprime fu (by omega)).mul_right
      ((fp.coprime fv (by omega)).mul_right (fp.coprime fw (by omega))))))).mul_dvd_of_dvd_of_dvd
        fp.dvd (fr.six_dvd fs ft fu fv fw hs ht hu hv hw)

end A211384Rounding
#print axioms A211384Rounding.Factor.separate_eight
#print axioms A211384Rounding.Factor.seven_dvd
