import A211384SuperTripleCard

/-!
# Certificates for first primes between 59 and 251
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

theorem card_59 (hl : 59≤p) (hr : p≤61) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=60)
    (cs:=[])
    (upper:=[
      ⟨60,70,63,10,15,96,7,90,5⟩,
      ⟨70,84,63,12,18,96,7,90,5⟩,
      ⟨84,100,63,15,20,84,7,96,5⟩,
      ⟨100,120,63,18,24,84,7,96,5⟩,
      ⟨120,147,63,21,32,96,7,84,5⟩,
      ⟨147,180,63,27,36,84,7,96,5⟩])
    (by decide +kernel) hl hr ho hq

theorem card_67 (hl : 67≤p) (hr : p≤73) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=68)
    (cs:=[])
    (upper:=[
      ⟨68,80,75,27,40,112,3,105,2⟩,
      ⟨80,98,75,10,14,105,10,108,7⟩,
      ⟨98,108,75,28,36,105,4,120,3⟩,
      ⟨108,125,75,18,25,105,7,112,5⟩,
      ⟨125,147,75,21,30,108,7,108,5⟩,
      ⟨147,175,75,25,36,108,7,105,5⟩,
      ⟨175,210,75,30,42,105,7,108,5⟩])
    (by decide +kernel) hl hr ho hq

theorem card_79 (hl : 79≤p) (hr : p≤89) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=80)
    (cs:=[])
    (upper:=[
      ⟨80,84,90,15,21,135,6,135,4⟩,
      ⟨84,98,90,35,49,126,3,135,2⟩,
      ⟨98,105,90,27,35,125,4,147,3⟩,
      ⟨105,112,90,5,7,135,24,135,16⟩,
      ⟨112,126,90,15,21,126,9,135,6⟩,
      ⟨126,140,90,35,49,135,4,135,3⟩,
      ⟨140,147,90,35,49,126,5,135,3⟩,
      ⟨147,168,90,5,7,126,35,135,24⟩,
      ⟨168,180,90,35,45,125,6,147,4⟩,
      ⟨180,210,90,25,35,126,9,135,6⟩,
      ⟨210,245,90,35,49,135,7,135,5⟩])
    (by decide +kernel) hl hr ho hq

theorem card_97 (hl : 97≤p) (hr : p≤103) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=98)
    (cs:=[])
    (upper:=[
      ⟨98,112,105,16,25,168,7,135,5⟩,
      ⟨112,135,105,20,27,147,7,160,5⟩,
      ⟨135,162,105,18,27,160,9,147,6⟩,
      ⟨162,196,105,28,42,160,7,147,5⟩,
      ⟨196,245,105,35,50,150,7,150,5⟩,
      ⟨245,294,105,30,42,147,10,160,7⟩])
    (by decide +kernel) hl hr ho hq

theorem card_107 (hl : 107≤p) (hr : p≤113) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=108)
    (cs:=[])
    (upper:=[
      ⟨108,126,120,15,21,168,9,175,6⟩,
      ⟨126,147,120,15,21,175,10,175,7⟩,
      ⟨147,175,120,25,35,175,7,175,5⟩,
      ⟨175,210,120,15,21,175,14,175,10⟩,
      ⟨210,250,120,5,7,175,50,175,36⟩,
      ⟨250,294,120,35,49,168,9,175,6⟩,
      ⟨294,350,120,25,35,175,14,175,10⟩])
    (by decide +kernel) hl hr ho hq

theorem card_127 (hl : 127≤p) (hr : p≤139) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=128)
    (cs:=[])
    (upper:=[
      ⟨128,144,140,7,9,189,24,225,16⟩,
      ⟨144,162,140,21,27,189,9,225,6⟩,
      ⟨162,180,140,35,45,189,6,225,4⟩,
      ⟨180,196,140,5,7,225,40,225,28⟩,
      ⟨196,216,140,21,27,189,12,225,8⟩,
      ⟨216,245,140,35,49,196,7,210,5⟩,
      ⟨245,270,140,35,45,189,9,225,6⟩,
      ⟨270,315,140,15,21,196,21,210,15⟩,
      ⟨315,350,140,27,35,189,15,225,10⟩,
      ⟨350,392,140,5,7,196,81,225,56⟩])
    (by decide +kernel) hl hr ho hq

theorem card_149 (hl : 149≤p) (hr : p≤167) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=150)
    (cs:=[])
    (upper:=[
      ⟨150,175,168,25,35,243,7,243,5⟩,
      ⟨175,210,168,15,21,243,14,243,10⟩,
      ⟨210,250,168,5,7,243,50,243,36⟩,
      ⟨250,294,168,15,21,243,20,243,14⟩,
      ⟨294,350,168,25,35,243,14,243,10⟩,
      ⟨350,420,168,15,21,243,28,243,20⟩,
      ⟨420,500,168,5,7,243,100,243,72⟩])
    (by decide +kernel) hl hr ho hq

theorem card_173 (hl : 173≤p) (hr : p≤199) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=174)
    (cs:=[])
    (upper:=[
      ⟨174,189,200,21,27,315,9,315,7⟩,
      ⟨189,196,200,5,7,315,40,315,28⟩,
      ⟨196,210,200,27,35,270,9,315,6⟩,
      ⟨210,245,200,35,49,280,7,288,5⟩,
      ⟨245,252,200,7,9,315,36,315,28⟩,
      ⟨252,270,200,35,45,270,9,315,6⟩,
      ⟨270,315,200,15,21,280,21,288,15⟩,
      ⟨315,343,200,5,7,280,75,315,49⟩,
      ⟨343,350,200,35,45,315,10,315,8⟩,
      ⟨350,378,200,21,27,315,18,315,14⟩,
      ⟨378,405,200,21,27,270,21,315,15⟩,
      ⟨405,441,200,7,9,315,63,315,49⟩,
      ⟨441,525,200,25,35,280,21,288,15⟩])
    (by decide +kernel) hl hr ho hq

theorem card_211 (hl : 211≤p) (hr : p≤251) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=212)
    (cs:=[])
    (upper:=[
      ⟨212,224,252,5,7,375,45,375,32⟩,
      ⟨224,250,252,5,7,375,50,375,36⟩,
      ⟨250,280,252,5,7,375,56,375,40⟩,
      ⟨280,315,252,15,21,375,21,375,15⟩,
      ⟨315,350,252,25,35,375,14,375,10⟩,
      ⟨350,392,252,5,7,360,81,375,56⟩,
      ⟨392,420,252,35,49,375,12,375,9⟩,
      ⟨420,448,252,5,7,375,90,375,64⟩,
      ⟨448,504,252,15,21,360,35,375,24⟩,
      ⟨504,560,252,5,7,375,112,375,81⟩,
      ⟨560,630,252,15,21,375,42,375,30⟩,
      ⟨630,700,252,25,35,375,28,375,20⟩])
    (by decide +kernel) hl hr ho hq

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.card_59
#print axioms SuperGrowth.Triple.Seven.card_67
#print axioms SuperGrowth.Triple.Seven.card_79
#print axioms SuperGrowth.Triple.Seven.card_97
#print axioms SuperGrowth.Triple.Seven.card_107
#print axioms SuperGrowth.Triple.Seven.card_127
#print axioms SuperGrowth.Triple.Seven.card_149
#print axioms SuperGrowth.Triple.Seven.card_173
#print axioms SuperGrowth.Triple.Seven.card_211
