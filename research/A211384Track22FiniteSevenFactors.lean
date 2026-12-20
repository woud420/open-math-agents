import A211384Track22FiniteSixEven

/-!
# Inserting a seventh prime in a sorted list
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def SevenFactors (d : Nat) :=
  ∃ p r s t u v w, Factor d p ∧ Factor d r ∧ Factor d s ∧ Factor d t ∧
    Factor d u ∧ Factor d v ∧ Factor d w ∧ p<r ∧ r<s ∧ s<t ∧ t<u ∧ u<v ∧ v<w

theorem Factor.separate_seven (fp : Factor d p) (fr : Factor d r) (fs : Factor d s)
    (ft : Factor d t) (fu : Factor d u) (fv : Factor d v) (fw : Factor d w)
    (h₁ : p<r) (h₂ : r<s) (h₃ : s<t) (h₄ : t<u) (h₅ : u<v)
    (hw : w≠p) (hr : w≠r) (hs : w≠s) (ht : w≠t) (hu : w≠u) (hv : w≠v) :
    SevenFactors d := by
  by_cases he0 : w<p
  · exact ⟨w,p,r,s,t,u,v,fw,fp,fr,fs,ft,fu,fv,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he1 : w<r
  · exact ⟨p,w,r,s,t,u,v,fp,fw,fr,fs,ft,fu,fv,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he2 : w<s
  · exact ⟨p,r,w,s,t,u,v,fp,fr,fw,fs,ft,fu,fv,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he3 : w<t
  · exact ⟨p,r,s,w,t,u,v,fp,fr,fs,fw,ft,fu,fv,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he4 : w<u
  · exact ⟨p,r,s,t,w,u,v,fp,fr,fs,ft,fw,fu,fv,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  by_cases he5 : w<v
  · exact ⟨p,r,s,t,u,w,v,fp,fr,fs,ft,fu,fw,fv,
    by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨p,r,s,t,u,v,w,fp,fr,fs,ft,fu,fv,fw,
    by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Factor.six_dvd (fp : Factor d p) (fr : Factor d r) (fs : Factor d s)
    (ft : Factor d t) (fu : Factor d u) (fv : Factor d v)
    (h₁ : p<r) (h₂ : r<s) (h₃ : s<t) (h₄ : t<u) (h₅ : u<v) :
    p*(r*(s*(t*(u*v))))∣d :=
  ((fp.coprime fr (by omega)).mul_right ((fp.coprime fs (by omega)).mul_right
    ((fp.coprime ft (by omega)).mul_right ((fp.coprime fu (by omega)).mul_right
      (fp.coprime fv (by omega)))))).mul_dvd_of_dvd_of_dvd fp.dvd
        (fr.corner_five fs ft fu fv h₂ h₃ h₄ h₅)

theorem SlotSix.ordered (h : SlotSix d) :
    ∃ p r s t u v, Factor d p ∧ Factor d r ∧ Factor d s ∧ Factor d t ∧
      Factor d u ∧ Factor d v ∧ p<r ∧ r<s ∧ s<t ∧ t<u ∧ u<v := by
  rcases h with ⟨he,h⟩|⟨p,r,s,t,u,v,fp,fr,fs,ft,fu,fv,_,hh⟩
  · obtain ⟨r,s,t,u,v,fr,fs,ft,fu,fv,hh⟩ := h.ordered
    exact ⟨2,r,s,t,u,v,⟨twoPrime,he⟩,fr,fs,ft,fu,fv,hh⟩
  exact ⟨p,r,s,t,u,v,fp,fr,fs,ft,fu,fv,hh⟩

end A211384Rounding
#print axioms A211384Rounding.Factor.separate_seven
#print axioms A211384Rounding.Factor.six_dvd
#print axioms A211384Rounding.SlotSix.ordered
