import A211384SuperTripleCard

/-!
# Certificates for first primes between 13 and 53
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

theorem card_13 (hl : 13≤p) (hr : p≤13) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=29)
    (cs:=[
      ⟨17,20,14,5,7,21,4,21,3⟩,
      ⟨23,25,14,5,7,21,5,21,4⟩])
    (upper:=[
      ⟨29,35,14,5,7,21,7,21,5⟩,
      ⟨35,42,14,15,21,20,3,21,2⟩,
      ⟨42,49,14,5,7,21,10,21,7⟩,
      ⟨49,56,14,5,7,21,12,21,8⟩,
      ⟨56,60,14,15,21,21,4,21,3⟩,
      ⟨60,70,14,25,35,20,3,21,2⟩,
      ⟨70,80,14,5,7,21,16,21,12⟩,
      ⟨80,90,14,5,7,21,18,21,14⟩])
    (by decide +kernel) hl hr ho hq

theorem card_17 (hl : 17≤p) (hr : p≤17) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=23)
    (cs:=[
      ⟨19,21,18,3,5,30,7,25,5⟩])
    (upper:=[
      ⟨23,25,18,5,7,27,5,27,4⟩,
      ⟨25,28,18,5,7,27,6,27,4⟩,
      ⟨28,35,18,5,7,27,7,27,5⟩,
      ⟨35,40,18,5,7,27,8,27,6⟩,
      ⟨40,49,18,5,7,27,10,27,7⟩,
      ⟨49,56,18,5,7,27,12,27,8⟩,
      ⟨56,70,18,5,7,27,14,27,10⟩])
    (by decide +kernel) hl hr ho hq

theorem card_19 (hl : 19≤p) (hr : p≤19) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=65)
    (cs:=[
      ⟨23,27,20,7,9,27,4,32,3⟩,
      ⟨29,35,20,5,7,28,7,30,5⟩,
      ⟨41,45,20,7,9,27,8,32,5⟩,
      ⟨47,50,20,21,25,25,3,35,2⟩,
      ⟨53,54,20,21,27,27,3,35,2⟩,
      ⟨59,63,20,21,35,35,3,25,2⟩])
    (upper:=[
      ⟨65,70,20,27,35,27,3,35,2⟩,
      ⟨70,81,20,21,27,27,4,32,3⟩,
      ⟨81,84,20,21,35,35,4,25,3⟩,
      ⟨84,105,20,15,21,28,7,30,5⟩,
      ⟨105,112,20,5,7,28,27,35,16⟩,
      ⟨112,120,20,15,25,35,8,25,6⟩,
      ⟨120,135,20,35,45,27,4,32,3⟩,
      ⟨135,147,20,35,49,28,5,30,3⟩,
      ⟨147,175,20,25,35,28,7,30,5⟩,
      ⟨175,189,20,27,45,35,7,25,5⟩,
      ⟨189,200,20,21,25,25,12,35,8⟩])
    (by decide +kernel) hl hr ho hq

theorem card_23 (hl : 23≤p) (hr : p≤23) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=24)
    (cs:=[])
    (upper:=[
      ⟨24,28,24,5,7,35,6,35,4⟩,
      ⟨28,35,24,5,7,35,7,35,5⟩,
      ⟨35,42,24,15,21,35,3,35,2⟩,
      ⟨42,49,24,5,7,35,10,35,7⟩,
      ⟨49,60,24,15,21,35,4,35,3⟩,
      ⟨60,70,24,25,35,35,3,35,2⟩,
      ⟨70,84,24,15,21,35,6,35,4⟩])
    (by decide +kernel) hl hr ho hq

theorem card_29 (hl : 29≤p) (hr : p≤29) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=30)
    (cs:=[])
    (upper:=[
      ⟨30,35,30,5,7,45,7,45,5⟩,
      ⟨35,42,30,15,21,45,3,45,2⟩,
      ⟨42,49,30,5,7,45,10,45,7⟩,
      ⟨49,60,30,15,21,45,4,45,3⟩,
      ⟨60,70,30,27,35,40,3,49,2⟩,
      ⟨70,84,30,15,21,45,6,45,4⟩,
      ⟨84,105,30,15,21,45,7,45,5⟩])
    (by decide +kernel) hl hr ho hq

theorem card_31 (hl : 31≤p) (hr : p≤31) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=32)
    (cs:=[])
    (upper:=[
      ⟨32,35,32,5,7,45,8,49,5⟩,
      ⟨35,42,32,15,21,45,3,49,2⟩,
      ⟨42,49,32,5,7,45,10,49,7⟩,
      ⟨49,60,32,15,21,45,4,48,3⟩,
      ⟨60,70,32,25,35,45,3,49,2⟩,
      ⟨70,84,32,15,21,45,6,49,4⟩,
      ⟨84,105,32,15,21,45,7,49,5⟩])
    (by decide +kernel) hl hr ho hq

theorem card_37 (hl : 37≤p) (hr : p≤41) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=71)
    (cs:=[
      ⟨41,42,42,15,21,63,3,63,2⟩,
      ⟨43,49,42,5,7,63,10,63,7⟩,
      ⟨53,56,42,5,7,63,12,63,8⟩,
      ⟨59,60,42,15,21,63,4,63,3⟩,
      ⟨61,70,42,25,35,60,3,63,2⟩])
    (upper:=[
      ⟨71,75,42,15,25,70,5,63,3⟩,
      ⟨75,80,42,5,7,63,16,63,12⟩,
      ⟨80,84,42,15,21,63,6,63,4⟩,
      ⟨84,90,42,5,7,63,18,63,14⟩,
      ⟨90,105,42,15,21,63,7,63,5⟩,
      ⟨105,112,42,5,7,63,24,63,16⟩,
      ⟨112,126,42,15,21,60,9,63,6⟩,
      ⟨126,140,42,35,49,63,4,63,3⟩,
      ⟨140,147,42,21,35,70,7,54,5⟩,
      ⟨147,168,42,5,7,60,35,63,24⟩,
      ⟨168,180,42,15,21,63,12,63,9⟩,
      ⟨180,210,42,15,21,63,14,63,10⟩,
      ⟨210,245,42,35,49,63,7,63,5⟩])
    (by decide +kernel) hl hr ho hq

theorem card_43 (hl : 43≤p) (hr : p≤47) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=44)
    (cs:=[])
    (upper:=[
      ⟨44,49,48,5,7,75,10,75,7⟩,
      ⟨49,54,48,21,27,63,3,75,2⟩,
      ⟨54,60,48,15,21,75,4,70,3⟩,
      ⟨60,63,48,21,35,81,3,63,2⟩,
      ⟨63,72,48,7,9,63,12,75,8⟩,
      ⟨72,81,48,21,27,63,4,75,3⟩,
      ⟨81,90,48,35,45,63,3,75,2⟩,
      ⟨90,105,48,15,21,70,7,70,5⟩,
      ⟨105,112,48,5,7,75,24,75,16⟩,
      ⟨112,126,48,15,21,70,9,75,6⟩,
      ⟨126,144,48,7,9,63,24,75,16⟩])
    (by decide +kernel) hl hr ho hq

theorem card_53 (hl : 53≤p) (hr : p≤53) (ho : p<q) (hq : q.Prime) :
    Plan p q ∨ Special p q := by
  exact use_cards (k:=54)
    (cs:=[])
    (upper:=[
      ⟨54,70,54,5,7,81,14,81,10⟩,
      ⟨70,84,54,15,21,81,6,81,4⟩,
      ⟨84,105,54,27,35,75,4,84,3⟩,
      ⟨105,126,54,15,21,81,9,81,6⟩,
      ⟨126,147,54,21,35,90,7,75,5⟩,
      ⟨147,180,54,15,21,81,12,81,9⟩])
    (by decide +kernel) hl hr ho hq

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.card_13
#print axioms SuperGrowth.Triple.Seven.card_17
#print axioms SuperGrowth.Triple.Seven.card_19
#print axioms SuperGrowth.Triple.Seven.card_23
#print axioms SuperGrowth.Triple.Seven.card_29
#print axioms SuperGrowth.Triple.Seven.card_31
#print axioms SuperGrowth.Triple.Seven.card_37
#print axioms SuperGrowth.Triple.Seven.card_43
#print axioms SuperGrowth.Triple.Seven.card_53
