import A211384GreedyWindowCheck

/-!
# Earlier terms for composite bases through ten thousand
-/

namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

set_option maxRecDepth 48000
set_option maxHeartbeats 30000000

def defaultClue (d : ℕ) : Clues := ((d,d-1),(d,d-1),(d,d-1))

def repeatClue (w : Pair) : Clues := (w,w,w)

private def clues0 (d : ℕ) : Clues :=
  match d%100 with
  | 6 => repeatClue (9,35)
  | 8 => repeatClue (2,63)
  | 10 => repeatClue (2,99)
  | 14 => repeatClue (4,195)
  | 15 => ((3,224),(27,14),(27,14))
  | 18 => repeatClue (2,323)
  | 20 => repeatClue (2,399)
  | 24 => repeatClue (2,575)
  | 25 => ((125,624),(125,24),(125,24))
  | 26 => repeatClue (2,675)
  | 30 => repeatClue (25,899)
  | 32 => repeatClue (2,1023)
  | 35 => ((5,1224),(49,34),(49,34))
  | 38 => repeatClue (4,1443)
  | 42 => repeatClue (686,1763)
  | 44 => repeatClue (2,1935)
  | 48 => repeatClue (3,2303)
  | 54 => repeatClue (3,2915)
  | 60 => repeatClue (2,3599)
  | 62 => repeatClue (2,3843)
  | 66 => repeatClue (2,4355)
  | 68 => repeatClue (2,4623)
  | 74 => repeatClue (2,5475)
  | 80 => repeatClue (2,6399)
  | 85 => ((5,7224),(125,84),(125,84))
  | 87 => ((3,7568),(27,86),(27,86))
  | 90 => repeatClue (2,8099)
  | _ => defaultClue d

private def clues1 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (3,10403)
  | 4 => repeatClue (2,10815)
  | 10 => repeatClue (4,12099)
  | 14 => repeatClue (2,12995)
  | 38 => repeatClue (2,19043)
  | 40 => repeatClue (2,19599)
  | 46 => repeatClue (2,21315)
  | 50 => repeatClue (2,22499)
  | 52 => repeatClue (2,23103)
  | 55 => ((5,24024),(25,154),(25,154))
  | 56 => repeatClue (2,24335)
  | 58 => repeatClue (2,24963)
  | 64 => repeatClue (2,26895)
  | 74 => repeatClue (2,30275)
  | 82 => repeatClue (4,33123)
  | 92 => repeatClue (2,36863)
  | 94 => repeatClue (2,37635)
  | 98 => repeatClue (3,39203)
  | _ => defaultClue d

private def clues2 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,39999)
  | 3 => ((7,41208),(5887,202),(5887,202))
  | 7 => ((3,42848),(27,206),(27,206))
  | 12 => repeatClue (2,44943)
  | 24 => repeatClue (2,50175)
  | 28 => repeatClue (64,51983)
  | 34 => repeatClue (2,54755)
  | 40 => repeatClue (3,57599)
  | 42 => repeatClue (2,58563)
  | 58 => repeatClue (2,66563)
  | 64 => repeatClue (2,69695)
  | 66 => repeatClue (2,70755)
  | 70 => repeatClue (3,72899)
  | 72 => repeatClue (2,73983)
  | 78 => repeatClue (2,77283)
  | 82 => repeatClue (2,79523)
  | 84 => repeatClue (2,80655)
  | 94 => repeatClue (2,86435)
  | _ => defaultClue d

private def clues3 (d : ℕ) : Clues :=
  match d%100 with
  | 12 => repeatClue (108,97343)
  | 14 => repeatClue (2,98595)
  | 18 => repeatClue (2,101123)
  | 26 => repeatClue (2,106275)
  | 29 => ((7,108240),(49,328),(49,328))
  | 32 => repeatClue (4,110223)
  | 38 => repeatClue (2,114243)
  | 54 => repeatClue (3,125315)
  | 60 => repeatClue (2,129599)
  | 61 => ((19,130320),(130321,360),(130321,360))
  | 62 => repeatClue (2,131043)
  | 74 => repeatClue (2,139875)
  | 80 => repeatClue (4,144399)
  | 82 => repeatClue (2,145923)
  | 90 => repeatClue (2,152099)
  | 95 => ((5,156024),(1975,394),(625,394))
  | 98 => repeatClue (2,158403)
  | _ => defaultClue d

private def clues4 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,161603)
  | 20 => repeatClue (3,176399)
  | 22 => repeatClue (2,178083)
  | 32 => repeatClue (729,186623)
  | 34 => repeatClue (2,188355)
  | 40 => repeatClue (2,193599)
  | 44 => repeatClue (2,197135)
  | 46 => repeatClue (2,198915)
  | 50 => repeatClue (2,202499)
  | 58 => repeatClue (2,209763)
  | 62 => repeatClue (9,213443)
  | 64 => repeatClue (2,215295)
  | 68 => repeatClue (2,219023)
  | 82 => repeatClue (2,232323)
  | 85 => ((5,235224),(125,484),(125,484))
  | 88 => repeatClue (2,238143)
  | 92 => repeatClue (2,242063)
  | _ => defaultClue d

private def clues5 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (4,249999)
  | 10 => repeatClue (2,260099)
  | 22 => repeatClue (108,272483)
  | 24 => repeatClue (2,274575)
  | 30 => repeatClue (2,280899)
  | 42 => repeatClue (2,293763)
  | 43 => ((3,294848),(9,542),(9,542))
  | 48 => repeatClue (2,300303)
  | 54 => repeatClue (2,306915)
  | 55 => ((3,308024),(27,554),(27,554))
  | 58 => repeatClue (2,311363)
  | 64 => repeatClue (2,318095)
  | 66 => repeatClue (2,320355)
  | 70 => repeatClue (5,324899)
  | 72 => repeatClue (2,327183)
  | 78 => repeatClue (4,334083)
  | 86 => repeatClue (2,343395)
  | 90 => repeatClue (2,348099)
  | _ => defaultClue d

private def clues6 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,359999)
  | 2 => repeatClue (2,362403)
  | 8 => repeatClue (2,369663)
  | 14 => repeatClue (2,376995)
  | 20 => repeatClue (2,384399)
  | 32 => repeatClue (2,399423)
  | 34 => repeatClue (2,401955)
  | 35 => ((5,403224),(403225,634),(625,634))
  | 42 => repeatClue (642,412163)
  | 44 => repeatClue (2,414735)
  | 48 => repeatClue (2,419903)
  | 54 => repeatClue (2,427715)
  | 62 => repeatClue (2,438243)
  | 74 => repeatClue (2,454275)
  | 78 => repeatClue (2,459683)
  | 84 => repeatClue (2,467855)
  | 92 => repeatClue (2,478863)
  | 95 => ((5,483024),(125,694),(125,694))
  | 96 => repeatClue (2,484415)
  | 98 => repeatClue (2,487203)
  | 99 => ((3,488600),(9,698),(9,698))
  | _ => defaultClue d

private def clues7 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (3,492803)
  | 7 => ((7,499848),(34643,706),(16807,706))
  | 10 => repeatClue (4,504099)
  | 13 => ((529,508368),(961,712),(961,712))
  | 14 => repeatClue (2,509795)
  | 18 => repeatClue (2,515523)
  | 22 => repeatClue (2,521283)
  | 34 => repeatClue (2,538755)
  | 40 => repeatClue (2,547599)
  | 44 => repeatClue (2,553535)
  | 46 => repeatClue (2,556515)
  | 52 => repeatClue (2,565503)
  | 58 => repeatClue (2,574563)
  | 62 => repeatClue (3,580643)
  | 63 => ((7,582168),(49,762),(49,762))
  | 64 => repeatClue (2,583695)
  | 70 => repeatClue (2,592899)
  | 74 => repeatClue (2,599075)
  | 88 => repeatClue (2,620943)
  | 94 => repeatClue (2,630435)
  | _ => defaultClue d

private def clues8 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,643203)
  | 3 => ((11,644808),(121,802),(121,802))
  | 10 => repeatClue (2,656099)
  | 12 => repeatClue (2,659343)
  | 22 => repeatClue (3,135137)
  | 24 => repeatClue (2,678975)
  | 30 => repeatClue (4,688899)
  | 41 => ((707281,707280),(707281,840),(707281,840))
  | 42 => repeatClue (2,708963)
  | 58 => repeatClue (2,736163)
  | 60 => repeatClue (2,739599)
  | 78 => repeatClue (2,770883)
  | 79 => ((3,772640),(27,878),(27,878))
  | 84 => repeatClue (2,781455)
  | 99 => ((899,808200),(961,898),(961,898))
  | _ => defaultClue d

private def clues9 (d : ℕ) : Clues :=
  match d%100 with
  | 8 => repeatClue (2,824463)
  | 12 => repeatClue (3,831743)
  | 14 => repeatClue (2,835395)
  | 15 => ((3,837224),(27,914),(27,914))
  | 20 => repeatClue (2,846399)
  | 30 => repeatClue (2,864899)
  | 38 => repeatClue (2,879843)
  | 42 => repeatClue (2,887363)
  | 54 => repeatClue (2,910115)
  | 68 => repeatClue (2,937023)
  | 72 => repeatClue (2,944783)
  | 78 => repeatClue (2,956483)
  | 82 => repeatClue (2,964323)
  | 92 => repeatClue (4,984063)
  | 98 => repeatClue (2,996003)
  | _ => defaultClue d

private def clues10 (d : ℕ) : Clues :=
  match d%100 with
  | 10 => repeatClue (2,1020099)
  | 14 => repeatClue (2,1028195)
  | 22 => repeatClue (2,1044483)
  | 34 => repeatClue (2,1069155)
  | 40 => repeatClue (2,1081599)
  | 42 => repeatClue (2,1085763)
  | 52 => repeatClue (2,1106703)
  | 55 => ((5,1113024),(125,1054),(125,1054))
  | 62 => repeatClue (2,1127843)
  | 64 => repeatClue (2,1132095)
  | 70 => repeatClue (2,1144899)
  | 82 => repeatClue (2,1170723)
  | 88 => repeatClue (2,1183743)
  | 94 => repeatClue (2,1196835)
  | 98 => repeatClue (3,1205603)
  | _ => defaultClue d

private def clues11 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,1218815)
  | 10 => repeatClue (2,1232099)
  | 15 => ((5,1243224),(248645,1114),(625,1114))
  | 18 => repeatClue (2,1249923)
  | 24 => repeatClue (2,1263375)
  | 27 => ((7,1270128),(3703,1126),(3703,1126))
  | 30 => repeatClue (2,1276899)
  | 38 => repeatClue (2,1295043)
  | 52 => repeatClue (3,1327103)
  | 54 => repeatClue (2,1331715)
  | 58 => repeatClue (2,1340963)
  | 64 => repeatClue (2,1354895)
  | 72 => repeatClue (2,1373583)
  | 88 => repeatClue (2,1411343)
  | 94 => repeatClue (3,1425635)
  | _ => defaultClue d

private def clues12 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,1444803)
  | 14 => repeatClue (2,1473795)
  | 18 => repeatClue (2,1483523)
  | 27 => ((3,1505528),(27,1226),(27,1226))
  | 30 => repeatClue (625,1512899)
  | 32 => repeatClue (2,1517823)
  | 38 => repeatClue (2,1532643)
  | 41 => ((17,1540080),(289,1240),(289,1240))
  | 42 => repeatClue (2,1542563)
  | 50 => repeatClue (2,1562499)
  | 60 => repeatClue (2,1587599)
  | 62 => repeatClue (2,1592643)
  | 68 => repeatClue (2,1607823)
  | 71 => ((961,1615440),(961,1270),(961,1270))
  | 72 => repeatClue (2,1617983)
  | 74 => repeatClue (2,1623075)
  | 78 => repeatClue (9,1633283)
  | 90 => repeatClue (2,1664099)
  | 92 => repeatClue (4,1669263)
  | 94 => repeatClue (2,1674435)
  | 98 => repeatClue (2,1684803)
  | _ => defaultClue d

private def clues13 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (3,1695203)
  | 4 => repeatClue (2,1700415)
  | 8 => repeatClue (2,1710863)
  | 22 => repeatClue (2,1747683)
  | 37 => ((7,1787568),(49,1336),(49,1336))
  | 46 => repeatClue (2,1811715)
  | 51 => ((7,1825200),(49,1350),(49,1350))
  | 52 => repeatClue (2,1827903)
  | 55 => ((5,1836024),(6775,1354),(625,1354))
  | 62 => repeatClue (2,1855043)
  | 70 => repeatClue (2,1876899)
  | 74 => repeatClue (2,1887875)
  | 79 => ((7,1901640),(49,1378),(49,1378))
  | 80 => repeatClue (2,1904399)
  | 82 => repeatClue (4,1909923)
  | _ => defaultClue d

private def clues14 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,1959999)
  | 6 => repeatClue (2,1976835)
  | 10 => repeatClue (2,1988099)
  | 28 => repeatClue (2,2039183)
  | 30 => repeatClue (2,2044899)
  | 34 => repeatClue (2,2056355)
  | 40 => repeatClue (2,2073599)
  | 52 => repeatClue (11,2108303)
  | 54 => repeatClue (2,2114115)
  | 60 => repeatClue (2,2131599)
  | 66 => repeatClue (2,2149155)
  | 72 => repeatClue (4,2166783)
  | 88 => repeatClue (9,2214143)
  | 94 => repeatClue (2,2232035)
  | _ => defaultClue d

private def clues15 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,2249999)
  | 1 => ((19,2253000),(6241,1500),(6241,1500))
  | 2 => repeatClue (2,2256003)
  | 3 => ((3,2259008),(27,1502),(27,1502))
  | 12 => repeatClue (2,2286143)
  | 14 => repeatClue (2,2292195)
  | 22 => repeatClue (2,2316483)
  | 38 => repeatClue (2,2365443)
  | 44 => repeatClue (2,2383935)
  | 50 => repeatClue (2,2402499)
  | 60 => repeatClue (3,2433599)
  | 68 => repeatClue (4,2458623)
  | 72 => repeatClue (2,2471183)
  | 80 => repeatClue (2,2496399)
  | 84 => repeatClue (2,7915)
  | _ => defaultClue d

private def clues16 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,366629)
  | 8 => repeatClue (1206,1609)
  | 10 => repeatClue (2,864033)
  | 14 => repeatClue (2,95)
  | 22 => repeatClue (2,1623)
  | 38 => repeatClue (3,11)
  | 58 => repeatClue (2,21)
  | 64 => repeatClue (4,3)
  | 68 => repeatClue (81,1667)
  | 70 => repeatClue (2,929633)
  | 86 => repeatClue (2,406085)
  | 94 => repeatClue (2,339)
  | 98 => repeatClue (144,1699)
  | _ => defaultClue d

private def clues17 (d : ℕ) : Clues :=
  match d%100 with
  | 7 => ((3,4),(9,1706),(9,1706))
  | 10 => repeatClue (2,1711)
  | 22 => repeatClue (441,1723)
  | 24 => repeatClue (2,115)
  | 31 => ((3,4),(27,1730),(27,1730))
  | 34 => repeatClue (3,347)
  | 42 => repeatClue (2,21)
  | 48 => repeatClue (2,33)
  | 51 => ((17,153300),(289,1750),(289,1750))
  | 52 => repeatClue (3,29801)
  | 54 => repeatClue (2,27)
  | 62 => repeatClue (2,123)
  | 63 => ((1681,2),(1681,1762),(1681,1762))
  | 64 => repeatClue (2,205)
  | 78 => repeatClue (4,3)
  | 88 => repeatClue (1341,1787)
  | 90 => repeatClue (2,597)
  | _ => defaultClue d

private def clues18 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,1082401)
  | 22 => repeatClue (4,3)
  | 32 => repeatClue (2,141)
  | 39 => ((3,4),(27,1838),(27,1838))
  | 48 => repeatClue (2,1849)
  | 62 => repeatClue (2,27)
  | 72 => repeatClue (1458,1871)
  | 74 => repeatClue (2,375)
  | 78 => repeatClue (144,1879)
  | 83 => ((49,3),(72361,1882),(16807,1882))
  | 90 => repeatClue (5,1891)
  | 95 => ((5,632),(47375,1894),(625,1894))
  | _ => defaultClue d

private def clues19 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,1903)
  | 14 => repeatClue (2,9565)
  | 22 => repeatClue (2,339)
  | 32 => repeatClue (343,1933)
  | 34 => repeatClue (2,645)
  | 39 => ((7,456),(49,1938),(49,1938))
  | 40 => repeatClue (2,21)
  | 43 => ((67,3884),(4489,1942),(4489,1942))
  | 46 => repeatClue (2,33)
  | 50 => repeatClue (108,1951)
  | 52 => repeatClue (2,21)
  | 67 => ((49,3),(49,1966),(49,1966))
  | 68 => repeatClue (2,1253)
  | 74 => repeatClue (2,1975)
  | 82 => repeatClue (2,21)
  | 88 => repeatClue (2,101337)
  | 94 => repeatClue (2,21)
  | 98 => repeatClue (2,365)
  | _ => defaultClue d

private def clues20 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,57971)
  | 4 => repeatClue (3,803203)
  | 12 => repeatClue (2,33)
  | 18 => repeatClue (4,3)
  | 30 => repeatClue (2,1373633)
  | 54 => repeatClue (2,685)
  | 64 => repeatClue (2,608585)
  | 70 => repeatClue (3,225521)
  | 77 => ((961,2),(961,2076),(961,2076))
  | 78 => repeatClue (2,21)
  | 82 => repeatClue (6246,2081)
  | 84 => repeatClue (2,868611)
  | 88 => repeatClue (439002,2087)
  | 90 => repeatClue (2,123)
  | _ => defaultClue d

private def clues21 (d : ℕ) : Clues :=
  match d%100 with
  | 6 => repeatClue (2,245)
  | 12 => repeatClue (1296,2111)
  | 14 => repeatClue (2,141)
  | 19 => ((13,80),(169,2118),(169,2118))
  | 20 => repeatClue (2,21)
  | 27 => ((3,4),(27,2126),(27,2126))
  | 30 => repeatClue (81,2131)
  | 38 => repeatClue (2,93)
  | 42 => repeatClue (952,2141)
  | 44 => repeatClue (2,33)
  | 47 => ((19,13246),(12769,2146),(12769,2146))
  | 54 => repeatClue (2,2155)
  | 59 => ((17,172640),(289,2158),(289,2158))
  | 62 => repeatClue (2,21)
  | 65 => ((5,722),(125,2164),(125,2164))
  | 74 => repeatClue (2,123)
  | 80 => repeatClue (2,6537)
  | 91 => ((7,584),(49,2190),(49,2190))
  | 92 => repeatClue (2,21)
  | _ => defaultClue d

private def clues22 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,21)
  | 19 => ((7,37),(49,2218),(49,2218))
  | 22 => repeatClue (2,57)
  | 40 => repeatClue (2,27)
  | 44 => repeatClue (2,9893)
  | 57 => ((37,4512),(1369,2256),(1369,2256))
  | 63 => ((961,2),(961,2262),(961,2262))
  | 64 => repeatClue (2,453)
  | 68 => repeatClue (2,1525)
  | 70 => repeatClue (2,2271)
  | 74 => repeatClue (2,455)
  | 82 => repeatClue (2,425)
  | 85 => ((5,127),(25,2284),(25,2284))
  | 88 => repeatClue (2,21)
  | 94 => repeatClue (2,27)
  | 98 => repeatClue (2,121)
  | _ => defaultClue d

private def clues23 (d : ℕ) : Clues :=
  match d%100 with
  | 3 => ((7,27624),(15463,2302),(15463,2302))
  | 6 => repeatClue (2,2307)
  | 12 => repeatClue (2,771)
  | 23 => ((23,125496),(12167,2322),(12167,2322))
  | 24 => repeatClue (2,93)
  | 34 => repeatClue (3,2335)
  | 42 => repeatClue (2,33)
  | 48 => repeatClue (2,27)
  | 52 => repeatClue (9,13)
  | 58 => repeatClue (2,1469)
  | 62 => repeatClue (2,2363)
  | 72 => repeatClue (2,21)
  | 78 => repeatClue (2,2379)
  | 82 => repeatClue (2,365)
  | 84 => repeatClue (2,159)
  | 90 => repeatClue (2,196969)
  | 94 => repeatClue (2,2395)
  | _ => defaultClue d

private def clues24 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (3,49)
  | 18 => repeatClue (2,425)
  | 24 => repeatClue (2,2425)
  | 35 => ((5,203),(60875,2434),(625,2434))
  | 38 => repeatClue (2,2439)
  | 42 => repeatClue (3,2443)
  | 48 => repeatClue (2,5365)
  | 60 => repeatClue (3,107)
  | 62 => repeatClue (2,466265)
  | 63 => ((3,4),(27,2462),(27,2462))
  | 68 => repeatClue (2,2469)
  | 74 => repeatClue (2,33)
  | 78 => repeatClue (2,27785)
  | 98 => repeatClue (2,21)
  | _ => defaultClue d

private def clues25 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,2505)
  | 13 => ((7,5024),(49,2512),(49,2512))
  | 14 => repeatClue (2,2515)
  | 22 => repeatClue (4,3)
  | 32 => repeatClue (2,2533)
  | 40 => repeatClue (2,21)
  | 44 => repeatClue (3,2545)
  | 52 => repeatClue (2,8885)
  | 54 => repeatClue (2,365)
  | 58 => repeatClue (2,5045)
  | 70 => repeatClue (2,2571)
  | 92 => repeatClue (2,205)
  | 94 => repeatClue (4,3)
  | _ => defaultClue d

private def clues26 (d : ℕ) : Clues :=
  match d%100 with
  | 3 => ((19,1736),(18769,2602),(18769,2602))
  | 6 => repeatClue (2,33)
  | 10 => repeatClue (3,2611)
  | 18 => repeatClue (2,27)
  | 22 => repeatClue (2,47413)
  | 34 => repeatClue (2,8749)
  | 48 => repeatClue (4,3)
  | 58 => repeatClue (3,185)
  | 60 => repeatClue (4,3)
  | 64 => repeatClue (2,205)
  | 72 => repeatClue (2,27)
  | 78 => repeatClue (2,57)
  | 84 => repeatClue (2,895)
  | 90 => repeatClue (2,299)
  | 94 => repeatClue (2,245)
  | _ => defaultClue d

private def clues27 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,2701)
  | 8 => repeatClue (2,21)
  | 12 => repeatClue (2,1470989)
  | 14 => repeatClue (2,905)
  | 20 => repeatClue (4,3)
  | 22 => repeatClue (2,2723)
  | 30 => repeatClue (117,2731)
  | 32 => repeatClue (2,40345)
  | 42 => repeatClue (9,13)
  | 43 => ((13,49),(169,2742),(169,2742))
  | 54 => repeatClue (2,95)
  | 59 => ((89,1104),(961,2758),(961,2758))
  | 60 => repeatClue (3,11)
  | 62 => repeatClue (2,921)
  | 68 => repeatClue (2,213)
  | 90 => repeatClue (9,13)
  | 92 => repeatClue (2,21)
  | 98 => repeatClue (2,933)
  | _ => defaultClue d

private def clues28 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (144,5)
  | 4 => repeatClue (2,33)
  | 9 => ((2809,5),(148877,2808),(148877,2808))
  | 20 => repeatClue (2,217)
  | 34 => repeatClue (2,21)
  | 38 => repeatClue (2,205)
  | 44 => repeatClue (64,5)
  | 46 => repeatClue (2,2847)
  | 52 => repeatClue (2,951)
  | 58 => repeatClue (2,2859)
  | 62 => repeatClue (108,7)
  | 63 => ((7,108),(49,2862),(49,2862))
  | 88 => repeatClue (2,27)
  | 98 => repeatClue (2,2899)
  | _ => defaultClue d

private def clues29 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,205)
  | 18 => repeatClue (2,21)
  | 23 => ((37,1948),(6241,2922),(6241,2922))
  | 24 => repeatClue (4,3)
  | 28 => repeatClue (2,100861)
  | 30 => repeatClue (2,2931)
  | 42 => repeatClue (2,27)
  | 54 => repeatClue (2,629)
  | 58 => repeatClue (3,11)
  | 70 => repeatClue (7425,29)
  | 72 => repeatClue (2,845)
  | 74 => repeatClue (2,119)
  | 87 => ((29,5976),(86623,2986),(86623,2986))
  | _ => defaultClue d

private def clues30 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,21)
  | 12 => repeatClue (3,131)
  | 38 => repeatClue (2,3039)
  | 50 => repeatClue (2,27)
  | 62 => repeatClue (2,1875169)
  | 63 => ((3,4),(27,3062),(27,3062))
  | 68 => repeatClue (2,33)
  | 80 => repeatClue (2,1027)
  | 84 => repeatClue (3,41533)
  | 86 => repeatClue (2,21)
  | 90 => repeatClue (2,7769)
  | 98 => repeatClue (4,3)
  | 99 => ((3,4),(27,3098),(27,3098))
  | _ => defaultClue d

private def clues31 (d : ℕ) : Clues :=
  match d%100 with
  | 22 => repeatClue (2,3123)
  | 34 => repeatClue (2,33)
  | 38 => repeatClue (2,3139)
  | 55 => ((5,1052),(125,3154),(125,3154))
  | 61 => ((11881,51),(91669,3160),(91669,3160))
  | 62 => repeatClue (2,6245)
  | 64 => repeatClue (4,3)
  | 70 => repeatClue (2,21)
  | 82 => repeatClue (2,3183)
  | 88 => repeatClue (2,685)
  | 92 => repeatClue (2,2037773)
  | 93 => ((103,6388),(961,3192),(961,3192))
  | 94 => repeatClue (2,213)
  | _ => defaultClue d

private def clues32 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (64,5)
  | 10 => repeatClue (2,247)
  | 15 => ((5,804),(125,3214),(125,3214))
  | 18 => repeatClue (2,3219)
  | 22 => repeatClue (2,505)
  | 39 => ((1681,2),(1681,3238),(1681,3238))
  | 40 => repeatClue (3,3241)
  | 52 => repeatClue (64,5)
  | 54 => repeatClue (2,21)
  | 58 => repeatClue (2,365)
  | 66 => repeatClue (2,27)
  | 72 => repeatClue (4,3)
  | 74 => repeatClue (4,3)
  | 93 => ((37,61),(7921,3292),(7921,3292))
  | _ => defaultClue d

private def clues33 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (9,1181)
  | 2 => repeatClue (2,3303)
  | 8 => repeatClue (2,23945)
  | 14 => repeatClue (2,3315)
  | 20 => repeatClue (2,27)
  | 24 => repeatClue (2,95)
  | 30 => repeatClue (2960,3331)
  | 32 => repeatClue (2,33)
  | 38 => repeatClue (2,21)
  | 60 => repeatClue (4536,3361)
  | 62 => repeatClue (2,57)
  | 72 => repeatClue (3,2274077)
  | 87 => ((3,4),(27,3386),(27,3386))
  | 90 => repeatClue (3051,3391)
  | 92 => repeatClue (2,261)
  | 98 => repeatClue (2,33)
  | _ => defaultClue d

private def clues34 (d : ℕ) : Clues :=
  match d%100 with
  | 8 => repeatClue (2,3409)
  | 14 => repeatClue (2,8489)
  | 19 => ((13,9),(2197,3418),(2197,3418))
  | 27 => ((529,1713),(529,3426),(529,3426))
  | 28 => repeatClue (2,27)
  | 38 => repeatClue (2,9809)
  | 50 => repeatClue (2,119)
  | 58 => repeatClue (2,365)
  | 62 => repeatClue (2,685)
  | 64 => repeatClue (2,21)
  | 73 => ((529,279),(529,3472),(529,3472))
  | 74 => repeatClue (2,3475)
  | 81 => ((59,2320),(59,7),(1,1))
  | 82 => repeatClue (2,27)
  | 92 => repeatClue (2,377)
  | 98 => repeatClue (3,719765)
  | _ => defaultClue d

private def clues35 (d : ℕ) : Clues :=
  match d%100 with
  | 3 => ((113,219),(961,3502),(961,3502))
  | 6 => repeatClue (2,21)
  | 12 => repeatClue (2,3513)
  | 18 => repeatClue (2,391)
  | 30 => repeatClue (2,33)
  | 34 => repeatClue (2,505)
  | 42 => repeatClue (2,3543)
  | 48 => repeatClue (2,21)
  | 58 => repeatClue (2,205)
  | 63 => ((7,66),(49,3562),(49,3562))
  | 72 => repeatClue (4,3)
  | 74 => repeatClue (2,143)
  | 94 => repeatClue (3,719)
  | _ => defaultClue d

private def clues36 (d : ℕ) : Clues :=
  match d%100 with
  | 8 => repeatClue (2,1203)
  | 14 => repeatClue (2,723)
  | 18 => repeatClue (3,11)
  | 32 => repeatClue (2,21)
  | 38 => repeatClue (4,3)
  | 44 => repeatClue (2,27)
  | 50 => repeatClue (4,3)
  | 60 => repeatClue (3,3661)
  | 62 => repeatClue (2,33)
  | 72 => repeatClue (64,5)
  | 74 => repeatClue (2,21)
  | 78 => repeatClue (3,3679)
  | 92 => repeatClue (2,3693)
  | 95 => ((5,88),(5,169),(625,3694))
  | 98 => repeatClue (2,27)
  | _ => defaultClue d

private def clues37 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,3703)
  | 10 => repeatClue (2,1037)
  | 20 => repeatClue (2,3721)
  | 28 => repeatClue (2,33)
  | 34 => repeatClue (2,249)
  | 40 => repeatClue (2,1681)
  | 43 => ((19,48646),(71117,3742),(71117,3742))
  | 62 => repeatClue (3,71)
  | 70 => repeatClue (2,1257)
  | 78 => repeatClue (2,64585)
  | 86 => repeatClue (2,270449)
  | 92 => repeatClue (2,59665)
  | 94 => repeatClue (2,33)
  | _ => defaultClue d

private def clues38 (d : ℕ) : Clues :=
  match d%100 with
  | 12 => repeatClue (2,93)
  | 22 => repeatClue (2,205)
  | 24 => repeatClue (2,425)
  | 46 => repeatClue (2,901)
  | 48 => repeatClue (2,505)
  | 52 => repeatClue (2,6505)
  | 54 => repeatClue (2,771)
  | 64 => repeatClue (2,3865)
  | 78 => repeatClue (2,3879)
  | 82 => repeatClue (2,5785)
  | 90 => repeatClue (4,3)
  | 93 => ((229,88),(289,3892),(289,3892))
  | 98 => repeatClue (2,3899)
  | _ => defaultClue d

private def clues39 (d : ℕ) : Clues :=
  match d%100 with
  | 8 => repeatClue (2,1174805)
  | 12 => repeatClue (2,559)
  | 18 => repeatClue (2,1937)
  | 20 => repeatClue (2,3921)
  | 24 => repeatClue (3,785)
  | 30 => repeatClue (25,2309)
  | 32 => repeatClue (2,57)
  | 38 => repeatClue (2,1313)
  | 44 => repeatClue (2,789)
  | 48 => repeatClue (2,3949)
  | 58 => repeatClue (2,3959)
  | 68 => repeatClue (2,21)
  | 74 => repeatClue (2,159)
  | 86 => repeatClue (2,533)
  | 90 => repeatClue (2,3991)
  | 98 => repeatClue (2,93)
  | _ => defaultClue d

private def clues40 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (3,185)
  | 4 => repeatClue (2,4005)
  | 14 => repeatClue (2,365)
  | 20 => repeatClue (288,1901)
  | 22 => repeatClue (2,27)
  | 28 => repeatClue (2,4029)
  | 50 => repeatClue (2,3961)
  | 52 => repeatClue (2,21)
  | 58 => repeatClue (2,33)
  | 74 => repeatClue (2,4075)
  | 80 => repeatClue (2,4081)
  | 87 => ((61,657),(3721,4086),(3721,4086))
  | 92 => repeatClue (64,5)
  | 94 => repeatClue (2,21)
  | _ => defaultClue d

private def clues41 (d : ℕ) : Clues :=
  match d%100 with
  | 12 => repeatClue (2,1371)
  | 30 => repeatClue (2,27)
  | 34 => repeatClue (2,4135)
  | 41 => ((1681,2),(1681,4140),(1681,4140))
  | 42 => repeatClue (2,1319705)
  | 46 => repeatClue (2,143)
  | 54 => repeatClue (2,4155)
  | 58 => repeatClue (2,3545)
  | 60 => repeatClue (2,57)
  | 78 => repeatClue (2,21)
  | 98 => repeatClue (2,247)
  | _ => defaultClue d

private def clues42 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,1401)
  | 12 => repeatClue (2,629)
  | 20 => repeatClue (2,21)
  | 42 => repeatClue (3,7445)
  | 44 => repeatClue (2,1415)
  | 60 => repeatClue (20164,4259)
  | 62 => repeatClue (2,21)
  | 72 => repeatClue (9,13)
  | 74 => repeatClue (2,57)
  | 86 => repeatClue (4,3)
  | 90 => repeatClue (2,4291)
  | 98 => repeatClue (2,4299)
  | _ => defaultClue d

private def clues43 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,21)
  | 21 => ((149,2074560),(22201,4320),(22201,4320))
  | 22 => repeatClue (2,33)
  | 28 => repeatClue (2,4329)
  | 34 => repeatClue (2,4335)
  | 38 => repeatClue (2,33785)
  | 40 => repeatClue (4,3)
  | 43 => ((1849,2),(1849,4342),(1849,4342))
  | 44 => repeatClue (3,11)
  | 58 => repeatClue (2,965)
  | 64 => repeatClue (2,873)
  | 74 => repeatClue (2,625)
  | 79 => ((4379,1606),(22801,4378),(22801,4378))
  | 80 => repeatClue (3,4381)
  | 92 => repeatClue (2,4393)
  | 98 => repeatClue (2,4399)
  | _ => defaultClue d

private def clues44 (d : ℕ) : Clues :=
  match d%100 with
  | 6 => repeatClue (2,339)
  | 15 => ((5,64),(125,4414),(125,4414))
  | 22 => repeatClue (2,5989)
  | 24 => repeatClue (2,1475)
  | 42 => repeatClue (2,4443)
  | 48 => repeatClue (2,4449)
  | 52 => repeatClue (2,4453)
  | 58 => repeatClue (2,19465)
  | 64 => repeatClue (2,95)
  | 69 => ((1681,2),(1681,4468),(1681,4468))
  | 82 => repeatClue (2,379025)
  | 87 => ((7,66),(7,37),(16807,4486))
  | _ => defaultClue d

private def clues45 (d : ℕ) : Clues :=
  match d%100 with
  | 14 => repeatClue (2,21)
  | 20 => repeatClue (2,33)
  | 24 => repeatClue (2,905)
  | 38 => repeatClue (2,9565)
  | 41 => ((19,1816),(57121,4540),(57121,4540))
  | 42 => repeatClue (2,205)
  | 48 => repeatClue (64,5)
  | 50 => repeatClue (2,123)
  | 53 => ((157,69),(24649,4552),(24649,4552))
  | 62 => repeatClue (2,27)
  | 68 => repeatClue (2,1625)
  | 71 => ((7,1016),(31997,4570),(16807,4570))
  | 74 => repeatClue (2,1525)
  | 79 => ((19,687),(58081,4578),(58081,4578))
  | 84 => repeatClue (2,48529)
  | 92 => repeatClue (4,3)
  | 94 => repeatClue (2,377)
  | 98 => repeatClue (2,21)
  | _ => defaultClue d

private def clues46 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,921)
  | 7 => ((17,1326528),(289,4606),(289,4606))
  | 8 => repeatClue (3,11)
  | 19 => ((149,152394),(961,4618),(961,4618))
  | 22 => repeatClue (2,201)
  | 38 => repeatClue (3,37805)
  | 52 => repeatClue (2,33)
  | 58 => repeatClue (4,3)
  | 64 => repeatClue (2,933)
  | 85 => ((5,88),(125,4684),(125,4684))
  | 88 => repeatClue (2,1563)
  | 92 => repeatClue (2,247)
  | _ => defaultClue d

private def clues47 (d : ℕ) : Clues :=
  match d%100 with
  | 9 => ((289,3),(289,4708),(289,4708))
  | 10 => repeatClue (3,4711)
  | 22 => repeatClue (81,85)
  | 24 => repeatClue (2,21)
  | 30 => repeatClue (2,57)
  | 34 => repeatClue (2,4735)
  | 39 => ((7,21804),(49,4738),(49,4738))
  | 52 => repeatClue (2,679)
  | 60 => repeatClue (4,3)
  | 84 => repeatClue (2,33)
  | 88 => repeatClue (2,205)
  | 90 => repeatClue (4,3)
  | _ => defaultClue d

private def clues48 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,377)
  | 11 => ((289,3),(289,4810),(289,4810))
  | 12 => repeatClue (3,745)
  | 14 => repeatClue (2,963)
  | 18 => repeatClue (2,625)
  | 32 => repeatClue (2,27)
  | 47 => ((37,3232),(50653,4846),(50653,4846))
  | 62 => repeatClue (2,4863)
  | 72 => repeatClue (2,545)
  | 78 => repeatClue (2,119)
  | 83 => ((19,11),(66049,4882),(66049,4882))
  | 90 => repeatClue (2,4891)
  | _ => defaultClue d

private def clues49 (d : ℕ) : Clues :=
  match d%100 with
  | 10 => repeatClue (4,3)
  | 20 => repeatClue (2,133)
  | 34 => repeatClue (2,21)
  | 38 => repeatClue (2,545)
  | 44 => repeatClue (2,115)
  | 52 => repeatClue (2,205)
  | 58 => repeatClue (2,57)
  | 70 => repeatClue (4,3)
  | 74 => repeatClue (2,38597)
  | 88 => repeatClue (4,3)
  | 94 => repeatClue (2,27)
  | 97 => ((19,136),(1314211,4996),(130321,4996))
  | 98 => repeatClue (2,16085)
  | _ => defaultClue d

private def clues50 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,377)
  | 4 => repeatClue (2,143)
  | 7 => ((3,4),(9,5006),(9,5006))
  | 10 => repeatClue (3,343837)
  | 24 => repeatClue (2,201)
  | 40 => repeatClue (2,5041)
  | 52 => repeatClue (2,205)
  | 60 => repeatClue (2,21)
  | 63 => ((61,1068082),(3721,5062),(3721,5062))
  | 78 => repeatClue (2,5079)
  | 98 => repeatClue (2,1985)
  | _ => defaultClue d

private def clues51 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,21)
  | 8 => repeatClue (2,393)
  | 14 => repeatClue (2,33)
  | 20 => repeatClue (2,5121)
  | 50 => repeatClue (4,3)
  | 54 => repeatClue (144,5)
  | 55 => ((5,10308),(125,5154),(125,5154))
  | 68 => repeatClue (2,5169)
  | 72 => repeatClue (2,5173)
  | 80 => repeatClue (2,33)
  | 90 => repeatClue (2,5191)
  | 98 => repeatClue (2,205)
  | _ => defaultClue d

private def clues52 (d : ℕ) : Clues :=
  match d%100 with
  | 10 => repeatClue (2,27)
  | 28 => repeatClue (2,21)
  | 38 => repeatClue (2,5239)
  | 62 => repeatClue (2,505)
  | 74 => repeatClue (9,5275)
  | 80 => repeatClue (2,216439)
  | 82 => repeatClue (4,3)
  | 95 => ((3,4),(27,5294),(27,5294))
  | 98 => repeatClue (2,205)
  | _ => defaultClue d

private def clues53 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (9,5305)
  | 6 => repeatClue (2,316333)
  | 15 => ((5,1329),(26575,5314),(625,5314))
  | 18 => repeatClue (2,27)
  | 24 => repeatClue (2,213)
  | 27 => ((7,37),(49,85747),(16807,5326))
  | 34 => repeatClue (2,629)
  | 48 => repeatClue (2,377)
  | 52 => repeatClue (2,5353)
  | 63 => ((173,1532),(961,5362),(961,5362))
  | 64 => repeatClue (2,5365)
  | 82 => repeatClue (2,725)
  | 88 => repeatClue (3,5389)
  | 94 => repeatClue (2,415)
  | _ => defaultClue d

private def clues54 (d : ℕ) : Clues :=
  match d%100 with
  | 8 => repeatClue (2,39257)
  | 14 => repeatClue (2,57)
  | 20 => repeatClue (2,1807)
  | 32 => repeatClue (2,5433)
  | 38 => repeatClue (2,21)
  | 42 => repeatClue (2,3365)
  | 44 => repeatClue (2,33)
  | 50 => repeatClue (2,1817)
  | 72 => repeatClue (3,5473)
  | 78 => repeatClue (2,845)
  | 80 => repeatClue (2,21)
  | _ => defaultClue d

private def clues55 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,365)
  | 20 => repeatClue (2,13429)
  | 22 => repeatClue (2,21)
  | 28 => repeatClue (2,57)
  | 32 => repeatClue (3,11)
  | 58 => repeatClue (2,1853)
  | 64 => repeatClue (2,21)
  | 70 => repeatClue (2,1857)
  | 74 => repeatClue (3,5575)
  | 82 => repeatClue (2,5583)
  | 85 => ((5,98),(125,5584),(125,5584))
  | 92 => repeatClue (2,119)
  | _ => defaultClue d

private def clues56 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,5603)
  | 24 => repeatClue (2,375)
  | 42 => repeatClue (2,27)
  | 48 => repeatClue (2,21)
  | 52 => repeatClue (64,5)
  | 54 => repeatClue (2,377)
  | 58 => repeatClue (69,5)
  | 67 => ((3,4),(27,5666),(27,5666))
  | 70 => repeatClue (3,107)
  | 84 => repeatClue (4,3)
  | 86 => repeatClue (2,121)
  | 90 => repeatClue (2,21)
  | 94 => repeatClue (2,335)
  | _ => defaultClue d

private def clues57 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (4,3)
  | 3 => ((3,4),(27,5702),(27,5702))
  | 12 => repeatClue (3,5713)
  | 14 => repeatClue (4,3)
  | 18 => repeatClue (2,133)
  | 38 => repeatClue (4,3)
  | 42 => repeatClue (2,114085)
  | 44 => repeatClue (2,1149)
  | 80 => repeatClue (2,123)
  | 84 => repeatClue (2,1037)
  | 92 => repeatClue (4,3)
  | 94 => repeatClue (2,95)
  | _ => defaultClue d

private def clues58 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (108,7)
  | 3 => ((49,3),(49,5802),(49,5802))
  | 4 => repeatClue (2,27)
  | 8 => repeatClue (3,5809)
  | 14 => repeatClue (2,5815)
  | 22 => repeatClue (2,16805)
  | 40 => repeatClue (2,33)
  | 44 => repeatClue (2,1169)
  | 52 => repeatClue (2,629)
  | 54 => repeatClue (2,5617)
  | 55 => ((5,64),(29275,5854),(625,5854))
  | 58 => repeatClue (2,21)
  | 62 => repeatClue (2,143)
  | 70 => repeatClue (2,57)
  | 78 => repeatClue (4,3)
  | 82 => repeatClue (2,159)
  | 98 => repeatClue (3,347)
  | _ => defaultClue d

private def clues59 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,13021)
  | 6 => repeatClue (2,33)
  | 17 => ((61,748),(3721,5916),(3721,5916))
  | 18 => repeatClue (4,3)
  | 24 => repeatClue (2,1185)
  | 28 => repeatClue (2,121)
  | 38 => repeatClue (2,224585)
  | 42 => repeatClue (2,21)
  | 54 => repeatClue (2,1985)
  | 59 => ((59,720),(601859,5958),(601859,5958))
  | 82 => repeatClue (3,5983)
  | _ => defaultClue d

private def clues60 (d : ℕ) : Clues :=
  match d%100 with
  | 8 => repeatClue (4,3)
  | 12 => repeatClue (2,681965)
  | 30 => repeatClue (2,6031)
  | 38 => repeatClue (2,33)
  | 44 => repeatClue (2,93)
  | 54 => repeatClue (2,1211)
  | 68 => repeatClue (2,21)
  | 74 => repeatClue (2,27)
  | 90 => repeatClue (2,13073)
  | 92 => repeatClue (4,3)
  | _ => defaultClue d

private def clues61 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,377)
  | 22 => repeatClue (4,3)
  | 32 => repeatClue (64,5)
  | 34 => repeatClue (2,2045)
  | 44 => repeatClue (2,6145)
  | 52 => repeatClue (2,21)
  | 58 => repeatClue (2,2230645)
  | 59 => ((3,4),(27,6158),(27,6158))
  | 64 => repeatClue (2,685)
  | 67 => ((7,6168),(776161,6166),(16807,6166))
  | 98 => repeatClue (144,5)
  | _ => defaultClue d

private def clues62 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,365)
  | 12 => repeatClue (2,57)
  | 18 => repeatClue (2,425)
  | 22 => repeatClue (2,209261)
  | 48 => repeatClue (4,3)
  | 58 => repeatClue (3,11)
  | 64 => repeatClue (2,895)
  | 72 => repeatClue (2,123)
  | 78 => repeatClue (2,21)
  | _ => defaultClue d

private def clues63 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,14417)
  | 2 => repeatClue (2,33)
  | 18 => repeatClue (3,71)
  | 30 => repeatClue (2,6331)
  | 38 => repeatClue (2,6339)
  | 44 => repeatClue (2,27)
  | 54 => repeatClue (2,205)
  | 62 => repeatClue (2,21)
  | 68 => repeatClue (2,33)
  | 74 => repeatClue (2,375)
  | 80 => repeatClue (2,174697)
  | 82 => repeatClue (4,3)
  | 83 => ((13,32),(2197,6382),(2197,6382))
  | 90 => repeatClue (3,11)
  | 95 => ((5,69),(125,6394),(125,6394))
  | 98 => repeatClue (2,27)
  | _ => defaultClue d

private def clues64 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,21)
  | 19 => ((7,1284),(16807,6418),(16807,6418))
  | 22 => repeatClue (2,2426005)
  | 28 => repeatClue (2,205)
  | 37 => ((157,148),(1681,6436),(1681,6436))
  | 43 => ((289,3),(2441897,6442),(83521,6442))
  | 44 => repeatClue (2,1122301)
  | 50 => repeatClue (3,5597)
  | 52 => repeatClue (2,27)
  | 70 => repeatClue (4,3)
  | 74 => repeatClue (2,259)
  | 82 => repeatClue (2,646405)
  | 92 => repeatClue (2,845)
  | _ => defaultClue d

private def clues65 (d : ℕ) : Clues :=
  match d%100 with
  | 3 => ((7,542),(7,91351),(16807,6502))
  | 9 => ((23,113890),(12167,6508),(12167,6508))
  | 10 => repeatClue (2,6511)
  | 14 => repeatClue (4,3)
  | 15 => ((5,543),(162875,6514),(625,6514))
  | 22 => repeatClue (3,11)
  | 30 => repeatClue (2,21)
  | 48 => repeatClue (2,2183)
  | 52 => repeatClue (2,482345)
  | 54 => repeatClue (2,57)
  | 64 => repeatClue (2,505)
  | 70 => repeatClue (9,13)
  | 72 => repeatClue (2,21)
  | 78 => repeatClue (2,2193)
  | _ => defaultClue d

private def clues66 (d : ℕ) : Clues :=
  match d%100 with
  | 8 => repeatClue (4,3)
  | 20 => repeatClue (4,3)
  | 38 => repeatClue (2,144469)
  | 49 => ((61,665),(3721,6648),(3721,6648))
  | 54 => repeatClue (2,121)
  | 62 => repeatClue (2,6663)
  | 74 => repeatClue (2,533)
  | 80 => repeatClue (2,393)
  | 83 => ((163,1671),(1681,6682),(1681,6682))
  | 90 => repeatClue (5,169)
  | 92 => repeatClue (2,205)
  | 98 => repeatClue (2,21)
  | _ => defaultClue d

private def clues67 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (81,85)
  | 4 => repeatClue (2,447)
  | 10 => repeatClue (4,3)
  | 34 => repeatClue (2,1347)
  | 38 => repeatClue (2,6739)
  | 62 => repeatClue (2,365)
  | 64 => repeatClue (2,33)
  | 73 => ((13,5079),(2197,6772),(2197,6772))
  | 80 => repeatClue (25,6781)
  | 82 => repeatClue (2,21)
  | 92 => repeatClue (64,5)
  | 94 => repeatClue (2,453)
  | _ => defaultClue d

private def clues68 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (7,1361)
  | 22 => repeatClue (108,6823)
  | 24 => repeatClue (2,21)
  | 28 => repeatClue (64,5)
  | 30 => repeatClue (2,27)
  | 34 => repeatClue (3,1367)
  | 42 => repeatClue (2,10705)
  | 58 => repeatClue (2,505)
  | 64 => repeatClue (3,28781)
  | 72 => repeatClue (2,555581)
  | 84 => repeatClue (2,27)
  | _ => defaultClue d

private def clues69 (d : ℕ) : Clues :=
  match d%100 with
  | 6 => repeatClue (9,6907)
  | 12 => repeatClue (3,1345)
  | 13 => ((223,41484),(961,6912),(961,6912))
  | 14 => repeatClue (2,84013)
  | 15 => ((3,4),(9,6914),(9,6914))
  | 18 => repeatClue (2,629)
  | 38 => repeatClue (2,27)
  | 48 => repeatClue (2,83665)
  | 50 => repeatClue (2,21)
  | 60 => repeatClue (9,13)
  | 62 => repeatClue (2,33)
  | 68 => repeatClue (4,3)
  | 72 => repeatClue (2,1676165)
  | 78 => repeatClue (3,6979)
  | 84 => repeatClue (3,11)
  | 92 => repeatClue (2,21)
  | 98 => repeatClue (2,6999)
  | _ => defaultClue d

private def clues70 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,205)
  | 14 => repeatClue (2,115)
  | 28 => repeatClue (2,33)
  | 40 => repeatClue (4,3)
  | 44 => repeatClue (2,7045)
  | 58 => repeatClue (2,5765)
  | 66 => repeatClue (4,3)
  | 67 => ((37,372),(1349797,7066),(1349797,7066))
  | 70 => repeatClue (4,3)
  | _ => defaultClue d

private def clues71 (d : ℕ) : Clues :=
  match d%100 with
  | 18 => repeatClue (2,21)
  | 22 => repeatClue (2,1749065)
  | 23 => ((289,3),(289,7122),(289,7122))
  | 24 => repeatClue (2,57)
  | 28 => repeatClue (64,5)
  | 30 => repeatClue (4,3)
  | 33 => ((7,10698),(49,7132),(49,7132))
  | 34 => repeatClue (2,218429)
  | 42 => repeatClue (2,3601)
  | 48 => repeatClue (2,7149)
  | 52 => repeatClue (64,5)
  | 53 => ((529,894),(529,7152),(529,7152))
  | 54 => repeatClue (2,27)
  | 60 => repeatClue (2,21)
  | 78 => repeatClue (2,901)
  | _ => defaultClue d

private def clues72 (d : ℕ) : Clues :=
  match d%100 with
  | 8 => repeatClue (2,27)
  | 12 => repeatClue (2,1285)
  | 14 => repeatClue (2,7215)
  | 20 => repeatClue (2,249)
  | 30 => repeatClue (108,7)
  | 32 => repeatClue (4,3)
  | 38 => repeatClue (2,57)
  | 44 => repeatClue (2,21)
  | 48 => repeatClue (2,205)
  | 54 => repeatClue (124,5)
  | 74 => repeatClue (2,1455)
  | 84 => repeatClue (2,235)
  | 95 => ((5,64),(125,7294),(125,7294))
  | 98 => repeatClue (2,685)
  | _ => defaultClue d

private def clues73 (d : ℕ) : Clues :=
  match d%100 with
  | 10 => repeatClue (4,3)
  | 22 => repeatClue (2,7323)
  | 28 => repeatClue (2,21)
  | 34 => repeatClue (2,489)
  | 50 => repeatClue (3,556933)
  | 52 => repeatClue (2,57)
  | 67 => ((2809,127),(2809,7366),(2809,7366))
  | 70 => repeatClue (2,21)
  | 83 => ((3,4),(27,7382),(27,7382))
  | 94 => repeatClue (2,563621)
  | _ => defaultClue d

private def clues74 (d : ℕ) : Clues :=
  match d%100 with
  | 3 => ((11,3),(121,7402),(121,7402))
  | 12 => repeatClue (2,21)
  | 15 => ((5,88),(125,7414),(125,7414))
  | 18 => repeatClue (4,3)
  | 34 => repeatClue (2,7435)
  | 52 => repeatClue (3,7453)
  | 58 => repeatClue (88,5)
  | 60 => repeatClue (4,3)
  | 64 => repeatClue (2,7465)
  | 72 => repeatClue (2,141)
  | 78 => repeatClue (2,27)
  | 82 => repeatClue (86,5)
  | 83 => ((7,4988),(49,7482),(49,7482))
  | 90 => repeatClue (2,33)
  | _ => defaultClue d

private def clues75 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (3,7501)
  | 8 => repeatClue (2,7509)
  | 18 => repeatClue (2,425)
  | 38 => repeatClue (2,21)
  | 42 => repeatClue (2,12913)
  | 48 => repeatClue (9,13)
  | 50 => repeatClue (4,3)
  | 56 => repeatClue (2,33)
  | 60 => repeatClue (7,12653)
  | 62 => repeatClue (2,169685)
  | 74 => repeatClue (2,505)
  | 78 => repeatClue (2,143)
  | 84 => repeatClue (2,205)
  | 90 => repeatClue (135,7591)
  | _ => defaultClue d

private def clues76 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,845)
  | 8 => repeatClue (2,965)
  | 22 => repeatClue (2,21)
  | 40 => repeatClue (2,27)
  | 50 => repeatClue (108,7)
  | 51 => ((7,1224),(49,7650),(49,7650))
  | 70 => repeatClue (2,7671)
  | 74 => repeatClue (2,1535)
  | 82 => repeatClue (2,625)
  | 88 => repeatClue (2,33)
  | _ => defaultClue d

private def clues77 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,453)
  | 18 => repeatClue (2,93)
  | 24 => repeatClue (2,309)
  | 42 => repeatClue (2,2581)
  | 54 => repeatClue (2,33)
  | 60 => repeatClue (2,597)
  | 63 => ((49,3),(1229881,7762),(16807,7762))
  | 64 => repeatClue (2,1629181)
  | 78 => repeatClue (2,259645)
  | 79 => ((3,4),(27,7778),(27,7778))
  | 90 => repeatClue (2,21)
  | 94 => repeatClue (2,7795)
  | _ => defaultClue d

private def clues78 (d : ℕ) : Clues :=
  match d%100 with
  | 30 => repeatClue (2,7831)
  | 38 => repeatClue (2,201)
  | 42 => repeatClue (3,11)
  | 62 => repeatClue (4,3)
  | 63 => ((3,4),(27,7862),(27,7862))
  | 68 => repeatClue (2,505)
  | 74 => repeatClue (2,21)
  | 78 => repeatClue (2,79061)
  | 80 => repeatClue (2,213)
  | 84 => repeatClue (2,95)
  | _ => defaultClue d

private def clues79 (d : ℕ) : Clues :=
  match d%100 with
  | 14 => repeatClue (2,7915)
  | 20 => repeatClue (2,7921)
  | 28 => repeatClue (4,3)
  | 34 => repeatClue (2,115)
  | 38 => repeatClue (2,3005)
  | 39 => ((289,3),(289,7938),(289,7938))
  | 40 => repeatClue (2,7941)
  | 52 => repeatClue (2,33)
  | 86 => repeatClue (2,629)
  | 94 => repeatClue (2,123)
  | _ => defaultClue d

private def clues80 (d : ℕ) : Clues :=
  match d%100 with
  | 6 => repeatClue (2,8007)
  | 10 => repeatClue (5,853)
  | 12 => repeatClue (4,3)
  | 14 => repeatClue (4,3)
  | 18 => repeatClue (2,27)
  | 27 => ((349,9),(12167,8026),(12167,8026))
  | 33 => ((76729,2),(76729,8032),(76729,8032))
  | 34 => repeatClue (3,8035)
  | 42 => repeatClue (2,21)
  | 54 => repeatClue (2,895)
  | 70 => repeatClue (25,8071)
  | 77 => ((1681,2),(1681,8076),(1681,8076))
  | 78 => repeatClue (4,3)
  | 82 => repeatClue (108,59)
  | 84 => repeatClue (2,21)
  | 88 => repeatClue (64,5)
  | 90 => repeatClue (2,93)
  | 94 => repeatClue (2,8095)
  | _ => defaultClue d

private def clues81 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,1865)
  | 12 => repeatClue (2,133)
  | 19 => ((23,57072),(529,8118),(529,8118))
  | 20 => repeatClue (2,8121)
  | 24 => repeatClue (2,625)
  | 37 => ((103,624),(6241,8136),(6241,8136))
  | 38 => repeatClue (2,8139)
  | 44 => repeatClue (2,905)
  | 53 => ((263,7248),(961,8152),(961,8152))
  | 62 => repeatClue (2,8163)
  | 72 => repeatClue (3,11)
  | 80 => repeatClue (2,27)
  | 86 => repeatClue (4,3)
  | 87 => ((3,4),(27,8186),(27,8186))
  | 92 => repeatClue (2,8321)
  | _ => defaultClue d

private def clues82 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,8203)
  | 10 => repeatClue (2,21)
  | 22 => repeatClue (2,365)
  | 30 => repeatClue (4,3)
  | 34 => repeatClue (2,27)
  | 38 => repeatClue (2,8239)
  | 44 => repeatClue (2,1649)
  | 64 => repeatClue (2,57)
  | 70 => repeatClue (2,2757)
  | 74 => repeatClue (2,1655)
  | 79 => ((17,74502),(289,8278),(289,8278))
  | 88 => repeatClue (2,27)
  | 94 => repeatClue (2,21)
  | 98 => repeatClue (2,1299185)
  | _ => defaultClue d

private def clues83 (d : ℕ) : Clues :=
  match d%100 with
  | 12 => repeatClue (2,489)
  | 15 => ((5,88),(41575,8314),(625,8314))
  | 18 => repeatClue (2,141)
  | 30 => repeatClue (4,3)
  | 54 => repeatClue (4,3)
  | 59 => ((13,35),(2197,8358),(2197,8358))
  | 64 => repeatClue (2,377)
  | 70 => repeatClue (3,11)
  | 88 => repeatClue (2,472205)
  | 90 => repeatClue (2,8391)
  | _ => defaultClue d

private def clues84 (d : ℕ) : Clues :=
  match d%100 with
  | 20 => repeatClue (2,21)
  | 30 => repeatClue (3,1920673)
  | 32 => repeatClue (2,1625)
  | 44 => repeatClue (2,1689)
  | 58 => repeatClue (4,3)
  | 59 => ((11,3),(121,8458),(121,8458))
  | 62 => repeatClue (2,21)
  | 68 => repeatClue (2,1525)
  | _ => defaultClue d

private def clues85 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,8503)
  | 9 => ((67,555),(4489,8508),(4489,8508))
  | 14 => repeatClue (2,1703)
  | 19 => ((7,355),(49,8518),(49,8518))
  | 22 => repeatClue (2,8523)
  | 28 => repeatClue (2,8529)
  | 38 => repeatClue (3,145)
  | 40 => repeatClue (2,2847)
  | 64 => repeatClue (4,3)
  | 82 => repeatClue (2,8583)
  | 98 => repeatClue (2,1937)
  | _ => defaultClue d

private def clues86 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,141)
  | 10 => repeatClue (3,8611)
  | 24 => repeatClue (2,115)
  | 28 => repeatClue (2,39745)
  | 30 => repeatClue (2,21)
  | 42 => repeatClue (2,201)
  | 48 => repeatClue (2,93)
  | 70 => repeatClue (2,299)
  | 78 => repeatClue (2,33)
  | 82 => repeatClue (2,76525)
  | 90 => repeatClue (2,8691)
  | 94 => repeatClue (2,235)
  | _ => defaultClue d

private def clues87 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (2,791)
  | 8 => repeatClue (2,1649)
  | 14 => repeatClue (2,21)
  | 17 => ((23,11624),(529,8716),(529,8716))
  | 20 => repeatClue (2,27)
  | 32 => repeatClue (2,123)
  | 38 => repeatClue (2,2063585)
  | 42 => repeatClue (2,205)
  | 62 => repeatClue (4,3)
  | 80 => repeatClue (2,8781)
  | _ => defaultClue d

private def clues88 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,2935)
  | 8 => repeatClue (2,8809)
  | 18 => repeatClue (2,2965)
  | 22 => repeatClue (4,3)
  | 38 => repeatClue (144,5)
  | 40 => repeatClue (2,21)
  | 50 => repeatClue (2,8851)
  | 58 => repeatClue (2,845)
  | 62 => repeatClue (2,545)
  | 64 => repeatClue (2,2955)
  | 68 => repeatClue (2,685)
  | 88 => repeatClue (2,205)
  | 94 => repeatClue (2,2965)
  | _ => defaultClue d

private def clues89 (d : ℕ) : Clues :=
  match d%100 with
  | 3 => ((307,1415418),(258187,8902),(258187,8902))
  | 15 => ((5,8916),(125,18319),(625,8914))
  | 30 => repeatClue (2,2977)
  | 34 => repeatClue (3,4717)
  | 42 => repeatClue (2,33)
  | 46 => repeatClue (2,1649)
  | 52 => repeatClue (2,365)
  | 70 => repeatClue (1095120,41)
  | 72 => repeatClue (2,2965)
  | _ => defaultClue d

private def clues90 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,9003)
  | 5 => ((5,632),(125,9004),(125,9004))
  | 6 => repeatClue (2,1111069)
  | 8 => repeatClue (2,21)
  | 12 => repeatClue (64,5)
  | 14 => repeatClue (2,1417)
  | 30 => repeatClue (2,7241)
  | 42 => repeatClue (88,5)
  | 44 => repeatClue (2,27)
  | 47 => ((83,3),(986123,9046),(986123,9046))
  | 50 => repeatClue (2,21)
  | 60 => repeatClue (2,533)
  | 68 => repeatClue (2,1985)
  | 92 => repeatClue (2,21)
  | 98 => repeatClue (2,27)
  | _ => defaultClue d

private def clues91 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,9105)
  | 7 => ((7,66),(49,9106),(49,9106))
  | 10 => repeatClue (4,3)
  | 22 => repeatClue (4,3)
  | 23 => ((3,4),(27,9122),(27,9122))
  | 28 => repeatClue (2,9129)
  | 38 => repeatClue (2,247)
  | 52 => repeatClue (2,27)
  | 58 => repeatClue (2,213)
  | 67 => ((89,382),(7921,9166),(7921,9166))
  | 82 => repeatClue (2,4625)
  | 88 => repeatClue (2,9189)
  | 94 => repeatClue (2,3065)
  | _ => defaultClue d

private def clues92 (d : ℕ) : Clues :=
  match d%100 with
  | 0 => repeatClue (4,3)
  | 4 => repeatClue (2,1841)
  | 10 => repeatClue (2,8381)
  | 18 => repeatClue (2,21)
  | 22 => repeatClue (2,5785)
  | 28 => repeatClue (3,11)
  | 33 => ((7,108),(49,9232),(49,9232))
  | 34 => repeatClue (2,1189)
  | 36 => repeatClue (4,3)
  | 40 => repeatClue (126,9239)
  | 42 => repeatClue (2,1027)
  | 58 => repeatClue (2,9259)
  | 82 => repeatClue (2,505)
  | 84 => repeatClue (2,1857)
  | 94 => repeatClue (2,143)
  | _ => defaultClue d

private def clues93 (d : ℕ) : Clues :=
  match d%100 with
  | 5 => ((5,88),(125,9304),(125,9304))
  | 12 => repeatClue (64,5)
  | 14 => repeatClue (2,27)
  | 20 => repeatClue (4,3)
  | 38 => repeatClue (2,33)
  | 42 => repeatClue (9,13)
  | 50 => repeatClue (2,3117)
  | 55 => ((5,28068),(125,9354),(125,9354))
  | 72 => repeatClue (2,1339)
  | 78 => repeatClue (2,9379)
  | 83 => ((11,3),(121,9382),(121,9382))
  | 89 => ((229,5),(1681,9388),(1681,9388))
  | 92 => repeatClue (2,93)
  | 98 => repeatClue (2,205)
  | _ => defaultClue d

private def clues94 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (2,33)
  | 14 => repeatClue (3,1345)
  | 22 => repeatClue (2,27)
  | 34 => repeatClue (2,629)
  | 38 => repeatClue (88,5)
  | 40 => repeatClue (2,3147)
  | 46 => repeatClue (2,141)
  | 62 => repeatClue (2,205)
  | 64 => repeatClue (2,1893)
  | 68 => repeatClue (2,9469)
  | 74 => repeatClue (81,9475)
  | 80 => repeatClue (2,2191961)
  | 81 => ((19,11),(180139,9480),(130321,9480))
  | 92 => repeatClue (2,604685)
  | 98 => repeatClue (2,1357)
  | _ => defaultClue d

private def clues95 (d : ℕ) : Clues :=
  match d%100 with
  | 12 => repeatClue (2,21)
  | 22 => repeatClue (2,9385)
  | 48 => repeatClue (2,3183)
  | 52 => repeatClue (2,9553)
  | 67 => ((3,4),(27,9566),(27,9566))
  | 74 => repeatClue (2,9575)
  | _ => defaultClue d

private def clues96 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (2,33)
  | 8 => repeatClue (2,9609)
  | 14 => repeatClue (2,99493)
  | 20 => repeatClue (4,3)
  | 24 => repeatClue (2,385)
  | 32 => repeatClue (2,57)
  | 38 => repeatClue (2,21)
  | 44 => repeatClue (2,1929)
  | 50 => repeatClue (4,3)
  | 62 => repeatClue (4,3)
  | 68 => repeatClue (2,33)
  | 78 => repeatClue (3,1565)
  | 80 => repeatClue (2,21)
  | 90 => repeatClue (2,685373)
  | 98 => repeatClue (2,159)
  | _ => defaultClue d

private def clues97 (d : ℕ) : Clues :=
  match d%100 with
  | 3 => ((961,2),(961,9702),(961,9702))
  | 4 => repeatClue (2,3235)
  | 20 => repeatClue (225,17)
  | 22 => repeatClue (2,21)
  | 34 => repeatClue (2,33)
  | 40 => repeatClue (2,573)
  | 44 => repeatClue (64,5)
  | 46 => repeatClue (2,27)
  | 50 => repeatClue (2,1393)
  | 55 => ((5,1084),(125,9754),(125,9754))
  | 61 => ((1849,2),(1849,9760),(1849,9760))
  | 62 => repeatClue (2,629)
  | 68 => repeatClue (2,2249)
  | 70 => repeatClue (2,9771)
  | 82 => repeatClue (2,1285)
  | 88 => repeatClue (2,753)
  | 92 => repeatClue (3,9793)
  | _ => defaultClue d

private def clues98 (d : ℕ) : Clues :=
  match d%100 with
  | 4 => repeatClue (3,185)
  | 6 => repeatClue (2,21)
  | 12 => repeatClue (4,3)
  | 18 => repeatClue (2,625)
  | 30 => repeatClue (2,339)
  | 40 => repeatClue (9,13)
  | 58 => repeatClue (124,5)
  | 60 => repeatClue (2,57)
  | 72 => repeatClue (2,205)
  | 82 => repeatClue (2,365)
  | 84 => repeatClue (4,3)
  | _ => defaultClue d

private def clues99 (d : ℕ) : Clues :=
  match d%100 with
  | 2 => repeatClue (4,3)
  | 8 => repeatClue (2,27)
  | 13 => ((529,472),(529,9912),(529,9912))
  | 14 => repeatClue (2,1983)
  | 24 => repeatClue (2,1985)
  | 30 => repeatClue (3,6757)
  | 47 => ((49,3),(5887,9946),(5887,9946))
  | 50 => repeatClue (2,93)
  | 68 => repeatClue (2,9969)
  | 74 => repeatClue (2,21)
  | 92 => repeatClue (2,9993)
  | 95 => ((5,98),(125,9994),(125,9994))
  | _ => defaultClue d

def clues (d : ℕ) : Clues :=
  match d/100 with
  | 0 => clues0 d
  | 1 => clues1 d
  | 2 => clues2 d
  | 3 => clues3 d
  | 4 => clues4 d
  | 5 => clues5 d
  | 6 => clues6 d
  | 7 => clues7 d
  | 8 => clues8 d
  | 9 => clues9 d
  | 10 => clues10 d
  | 11 => clues11 d
  | 12 => clues12 d
  | 13 => clues13 d
  | 14 => clues14 d
  | 15 => clues15 d
  | 16 => clues16 d
  | 17 => clues17 d
  | 18 => clues18 d
  | 19 => clues19 d
  | 20 => clues20 d
  | 21 => clues21 d
  | 22 => clues22 d
  | 23 => clues23 d
  | 24 => clues24 d
  | 25 => clues25 d
  | 26 => clues26 d
  | 27 => clues27 d
  | 28 => clues28 d
  | 29 => clues29 d
  | 30 => clues30 d
  | 31 => clues31 d
  | 32 => clues32 d
  | 33 => clues33 d
  | 34 => clues34 d
  | 35 => clues35 d
  | 36 => clues36 d
  | 37 => clues37 d
  | 38 => clues38 d
  | 39 => clues39 d
  | 40 => clues40 d
  | 41 => clues41 d
  | 42 => clues42 d
  | 43 => clues43 d
  | 44 => clues44 d
  | 45 => clues45 d
  | 46 => clues46 d
  | 47 => clues47 d
  | 48 => clues48 d
  | 49 => clues49 d
  | 50 => clues50 d
  | 51 => clues51 d
  | 52 => clues52 d
  | 53 => clues53 d
  | 54 => clues54 d
  | 55 => clues55 d
  | 56 => clues56 d
  | 57 => clues57 d
  | 58 => clues58 d
  | 59 => clues59 d
  | 60 => clues60 d
  | 61 => clues61 d
  | 62 => clues62 d
  | 63 => clues63 d
  | 64 => clues64 d
  | 65 => clues65 d
  | 66 => clues66 d
  | 67 => clues67 d
  | 68 => clues68 d
  | 69 => clues69 d
  | 70 => clues70 d
  | 71 => clues71 d
  | 72 => clues72 d
  | 73 => clues73 d
  | 74 => clues74 d
  | 75 => clues75 d
  | 76 => clues76 d
  | 77 => clues77 d
  | 78 => clues78 d
  | 79 => clues79 d
  | 80 => clues80 d
  | 81 => clues81 d
  | 82 => clues82 d
  | 83 => clues83 d
  | 84 => clues84 d
  | 85 => clues85 d
  | 86 => clues86 d
  | 87 => clues87 d
  | 88 => clues88 d
  | 89 => clues89 d
  | 90 => clues90 d
  | 91 => clues91 d
  | 92 => clues92 d
  | 93 => clues93 d
  | 94 => clues94 d
  | 95 => clues95 d
  | 96 => clues96 d
  | 97 => clues97 d
  | 98 => clues98 d
  | 99 => clues99 d
  | _ => defaultClue d

theorem scan_start : scanGates clues 0 500=true := by decide +kernel

#print axioms scan_start
end A211384GreedyTable.Fifth
