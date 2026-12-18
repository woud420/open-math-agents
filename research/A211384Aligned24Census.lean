import A211384Aligned24Lift

/-!
# Stages 1 through 8 of the sieve for 1039
-/
namespace A211384Reflect19.Aligned
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {n p q l V c i j r s R k t z x y B H : ℕ}

set_option maxHeartbeats 20000000
variable {v : ℕ}
def pool0 : List ℕ := [0]

def pool1 : List ℕ := [0,1]
private def markers1 : List ℕ := []

theorem layer1 (h : Aligned n p q 1038 V) (he : V=a 1038)
    (hv : q-p=4*v) (hy : v%1 ∈ pool0) :
    v%3 ∈ pool1 := by
  have hd : rows 1038 4313928 3 1 2156964 4152 24936 markers1=true := by decide +kernel
  have hc : passes 1038 4313928 4 3 1 pool0 pool1 markers1=true := by decide +kernel
  exact lift_sieve h he hv (by decide) (by decide)
    ((by decide : 3≤2200).trans_lt h.limits.1) hy hd hc


def pool2 : List ℕ := [0,3,6,1,10,13]
private def markers2 : List ℕ := []

theorem layer2 (h : Aligned n p q 1038 V) (he : V=a 1038)
    (hv : q-p=4*v) (hy : v%3 ∈ pool1) :
    v%15 ∈ pool2 := by
  have hd : rows 1038 4313928 5 3 2156964 4152 24936 markers2=true := by decide +kernel
  have hc : passes 1038 4313928 4 5 3 pool1 pool2 markers2=true := by decide +kernel
  exact lift_sieve h he hv (by decide) (by decide)
    ((by decide : 5≤2200).trans_lt h.limits.1) hy hd hc


def pool3 : List ℕ := [0,45,3,63,78,21,36,66,1,31,91,10,70,28,43,73]
private def markers3 : List ℕ := [2422,3633,6055]

theorem layer3 (h : Aligned n p q 1038 V) (he : V=a 1038)
    (hv : q-p=4*v) (hy : v%15 ∈ pool2) :
    v%105 ∈ pool3 := by
  have hd : rows 1038 4313928 7 15 2156964 4152 24936 markers3=true := by decide +kernel
  have hc : passes 1038 4313928 4 7 15 pool2 pool3 markers3=true := by decide +kernel
  exact lift_sieve h he hv (by decide) (by decide)
    ((by decide : 7≤2200).trans_lt h.limits.1) hy hd hc


def pool4 : List ℕ := [0,393,603,441,771,1116,1,526,946,346,616,826,385,595,253,778,988]
private def markers4 : List ℕ := [1848,3080,7612,3960,5709,6930]

theorem layer4 (h : Aligned n p q 1038 V) (he : V=a 1038)
    (hv : q-p=4*v) (hy : v%105 ∈ pool3) :
    v%1155 ∈ pool4 := by
  have hd : rows 1038 4313928 11 105 2156964 4152 24936 markers4=true := by decide +kernel
  have hc : passes 1038 4313928 4 11 105 pool3 pool4 markers4=true := by decide +kernel
  exact lift_sieve h he hv (by decide) (by decide)
    ((by decide : 11≤2200).trans_lt h.limits.1) hy hd hc


def pool5 : List ℕ := [0,1155,393,1548,603,441,1596,771,1926,1116,2271,1,1156,526,946,346,1501,616,826,1981,385,1540,1750,253,1408,778,1933,2143]
private def markers5 : List ℕ := [2640]

theorem layer5 (h : Aligned n p q 1038 V) (he : V=a 1038)
    (hv : q-p=4*v) (hy : v%1155 ∈ pool4) :
    v%2310 ∈ pool5 := by
  have hd : rows 1038 4313928 2 1155 2156964 4152 24936 markers5=true := by decide +kernel
  have hc : passes 1038 4313928 4 2 1155 pool4 pool5 markers5=true := by decide +kernel
  exact lift_sieve h he hv (by decide) (by decide)
    ((by decide : 2≤2200).trans_lt h.limits.1) hy hd hc


def pool6 : List ℕ := [0,2310,1155,3465,393,2703,1548,3858,603,2913,441,2751,1596,3906,771,3081,1926,4236,1116,2271,4581,2311,1156,3466,526,2836,946,3256,346,2656,1501,3811,2926,826,1981,4291,385,2695,1540,3850,1750,4060,253,2563,1408,3088,1933,4243,2143,4453]
private def markers6 : List ℕ := [10080]

theorem layer6 (h : Aligned n p q 1038 V) (he : V=a 1038)
    (hv : q-p=4*v) (hy : v%2310 ∈ pool5) :
    v%4620 ∈ pool6 := by
  have hd : rows 1038 4313928 2 2310 2156964 4152 24936 markers6=true := by decide +kernel
  have hc : passes 1038 4313928 4 2 2310 pool5 pool6 markers6=true := by decide +kernel
  exact lift_sieve h he hv (by decide) (by decide)
    ((by decide : 2≤2200).trans_lt h.limits.1) hy hd hc


def pool7 : List ℕ := [0,4620,9240,2310,6930,1155,10395,3465,8085,12705,11943,1548,8478,603,9843,2913,5061,1596,8526,771,5391,3081,12321,6546,11166,4236,8856,13476,5736,10356,6891,9201,6931,3466,9766,946,7546,10066,13531,5005,11935,1540,4060,253,4873,11803,10648,3088,6553,11173,4243,6763,9073,13693]
private def markers7 : List ℕ := [3780,4320,4671,8316]

theorem layer7 (h : Aligned n p q 1038 V) (he : V=a 1038)
    (hv : q-p=4*v) (hy : v%4620 ∈ pool6) :
    v%13860 ∈ pool7 := by
  have hd : rows 1038 4313928 3 4620 2156964 4152 24936 markers7=true := by decide +kernel
  have hc : passes 1038 4313928 4 3 4620 pool6 pool7 markers7=true := by decide +kernel
  exact lift_sieve h he hv (by decide) (by decide)
    ((by decide : 3≤2200).trans_lt h.limits.1) hy hd hc


def pool8 : List ℕ := [0,13860,4620,18480,9240,23100,2310,20790,1155,15015,10395,24255,17325,8085,26565,25803,1548,15408,22338,603,9843,2913,16773,5061,1596,15456,8526,771,19251,3081,16941,12321,26181,6546,25026,4236,18096,8856,22716,13476,27336,5736,19596,10356,24216,20751,9201,23061,6931,20791,17326,9766,14806,7546,21406,10066,23926,27391,5005,18865,11935,15400,17920,253,18733,11803,25663,10648,24508,3088,16948,20413,11173,4243,18103,6763,20623,22933,13693]
private def markers8 : List ℕ := [4032]

theorem layer8 (h : Aligned n p q 1038 V) (he : V=a 1038)
    (hv : q-p=4*v) (hy : v%13860 ∈ pool7) :
    v%27720 ∈ pool8 := by
  have hd : rows 1038 4313928 2 13860 2156964 4152 24936 markers8=true := by decide +kernel
  have hc : passes 1038 4313928 4 2 13860 pool7 pool8 markers8=true := by decide +kernel
  exact lift_sieve h he hv (by decide) (by decide)
    ((by decide : 2≤2200).trans_lt h.limits.1) hy hd hc

end A211384Reflect19.Aligned
#print axioms A211384Reflect19.Aligned.layer1
#print axioms A211384Reflect19.Aligned.layer2
#print axioms A211384Reflect19.Aligned.layer3
#print axioms A211384Reflect19.Aligned.layer4
#print axioms A211384Reflect19.Aligned.layer5
#print axioms A211384Reflect19.Aligned.layer6
#print axioms A211384Reflect19.Aligned.layer7
#print axioms A211384Reflect19.Aligned.layer8
