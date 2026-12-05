module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Error bound for the asymptotic
   expansion of the Hartman-Watson integral", arXiv:2504.04992,
   https://arxiv.org/abs/2504.04992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Horner Truncation Polynomials for the `ρ = 1` Uniformizing Expansion

This module provides the degree-`10` Horner polynomials and exact algebraic divisibility
identities modulo `u ^ 11` used in `Papers.arxiv-2504.04992.SmallTauSeries` to determine the
first eleven Taylor coefficients of the transformed integrand `Ψ(w)` at `w = 0`.

## Main declarations

- `s1Poly`, `s3Poly`, `aPoly`, `bPoly`, `qBPoly`, `psiPoly`, `psiPolyCoeff`
- `tPoly0` .. `tPoly9`, `qStepPoly0` .. `qStepPoly9`, `qFinalPoly`
- `poly_step_B`, `poly_step_0` .. `poly_step_9`, `poly_step_final`

## Source correspondence

Supports the local series inversion of Section 3.1 (`\eqref{zetaeq}`, `\eqref{gzeta}`) in
Dan Pirjol, *Error bound for the asymptotic expansion of the Hartman-Watson integral*
(`arXiv:2504.04992`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2504_04992

@[expose] public section

/-- Degree-10 Horner polynomial for `S₁(u)`. -/
noncomputable def s1Poly (u : ℂ) : ℂ :=
    ((1 : ℂ) + u * ((1 / 6 : ℂ) + u * ((1 / 120 : ℂ) + u * ((1 / 5040 : ℂ) +
      u * ((1 / 362880 : ℂ) + u * ((1 / 39916800 : ℂ) +
      u * ((1 / 6227020800 : ℂ) + u * ((1 / 1307674368000 : ℂ) +
      u * ((1 / 355687428096000 : ℂ) + u * ((1 / 121645100408832000 : ℂ) +
      u * (1 / 51090942171709440000 : ℂ)))))))))))

/-- Degree-10 Horner polynomial for `S₃(u)`. -/
noncomputable def s3Poly (u : ℂ) : ℂ :=
    ((1 / 6 : ℂ) + u * ((1 / 120 : ℂ) + u * ((1 / 5040 : ℂ) +
      u * ((1 / 362880 : ℂ) + u * ((1 / 39916800 : ℂ) +
      u * ((1 / 6227020800 : ℂ) + u * ((1 / 1307674368000 : ℂ) +
      u * ((1 / 355687428096000 : ℂ) + u * ((1 / 121645100408832000 : ℂ) +
      u * ((1 / 51090942171709440000 : ℂ) +
      u * (1 / 25852016738884976640000 : ℂ)))))))))))

/-- Degree-10 Horner polynomial for `A(u)`. -/
noncomputable def aPoly (u : ℂ) : ℂ :=
    ((1 : ℂ) + u * ((1 / 30 : ℂ) + u * ((1 / 1680 : ℂ) +
      u * ((1 / 151200 : ℂ) + u * ((1 / 19958400 : ℂ) +
      u * ((1 / 3632428800 : ℂ) + u * ((1 / 871782912000 : ℂ) +
      u * ((1 / 266765571072000 : ℂ) + u * ((1 / 101370917007360000 : ℂ) +
      u * ((1 / 46833363657400320000 : ℂ) +
      u * (1 / 25852016738884976640000 : ℂ)))))))))))

/-- Degree-10 Horner polynomial for `B(u) = √A(u)`. -/
noncomputable def bPoly (u : ℂ) : ℂ :=
    ((1 : ℂ) + u * ((1 / 60 : ℂ) + u * ((1 / 6300 : ℂ) +
      u * ((1 / 1512000 : ℂ) + u * ((1 / 698544000 : ℂ) +
      u * ((1 / 113513400000 : ℂ) + u * ((-1 / 52009776000000 : ℂ) +
      u * ((-1 / 6650138880000000 : ℂ) +
      u * ((186427 / 51223991500281600000000 : ℂ) +
      u * ((-31973 / 1229375796006758400000000 : ℂ) +
      u * (-2024489 / 55137504450903114240000000000 : ℂ)))))))))))

/-- Quotient polynomial for `bPoly u ^ 2 - aPoly u = u ^ 11 * qBPoly u`. -/
noncomputable def qBPoly (u : ℂ) : ℂ :=
    ((-7404307 / 1362220698198782822400000000000 : ℂ) +
      u * ((-64392553 / 1698235137087815918592000000000000 : ℂ) +
      u * ((-170508593 / 3209664409095972086138880000000000000 : ℂ) +
      u * ((-8319704177 / 12222402069837461704016855040000000000000 : ℂ) +
      u * ((-13252144901 / 17875263027137287742124650496000000000000000 : ℂ) +
      u * ((70543639258111 / 3138181177044222236007403641077760000000000000000 : ℂ) +
      u * ((-1290975668341 / 7241956562409743621555546864025600000000000000000 : ℂ) +
      u * ((4622133362851 / 11297452237359200049626653107879936000000000000000000 : ℂ) +
      u * ((64728986797 / 33892356712077600148879959323639808000000000000000000 : ℂ) +
      u *
        (4098555711121 /
          3040144397073360733354532351330490777600000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_9(u)` of degree `1`. -/
noncomputable def tPoly9 (u : ℂ) : ℂ :=
    ((-3196177 / 85754450056275000000 : ℂ) +
      u * (136866795413 / 179935911960989184000000000 : ℂ))

/-- Quotient polynomial for Horner step `9`. -/
noncomputable def qStepPoly9 (u : ℂ) : ℂ :=
    ((136866795413 / 10796154717659351040000000000 : ℂ) +
      u * ((136866795413 / 1133596245354231859200000000000 : ℂ) +
      u * ((136866795413 / 272063098885015646208000000000000 : ℂ) +
      u * ((136866795413 / 125693151684877228548096000000000000 : ℂ) +
      u * ((136866795413 / 20425137148792549639065600000000000000 : ℂ) +
      u * ((-136866795413 / 9358426475446768198262784000000000000000 : ℂ) +
      u * ((-136866795413 / 1196598804040031215777873920000000000000000 : ℂ) +
      u * ((25515666068459351 / 9217035624885128245616150554214400000000000000000 : ℂ) +
      u * ((-4376042049739849 / 221208854997243077894787613301145600000000000000000 : ℂ) +
      u *
      (-277085321778868957 /
        9921217146626352043581224456556380160000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_8(u)` of degree `2`. -/
noncomputable def tPoly8 (u : ℂ) : ℂ :=
    ((1495665023 / 1034828111116800000000 : ℂ) +
      u * ((-3196177 / 85754450056275000000 : ℂ) +
      u * (828062574133 / 5937885094712643072000000000 : ℂ)))

/-- Quotient polynomial for Horner step `8`. -/
noncomputable def qStepPoly8 (u : ℂ) : ℂ :=
    ((2408866148917 / 356273105682758584320000000000 : ℂ) +
      u * ((718893766001 / 7481735219337930270720000000000 : ℂ) +
      u * ((44413301485639 / 98758904895260679573504000000000000 : ℂ) +
      u * ((68351425324327 / 89870603454687218411888640000000000000 : ℂ) +
      u * ((1363534789949 / 183826234339132946751590400000000000000 : ℂ) +
      u * ((-173645154185533 / 19250283259994002183826546688000000000000000 : ℂ) +
      u * ((-144854572358036767 / 579356524992779489724443749122048000000000000000 : ℂ) +
      u * ((1136851337655810103 / 304162175621209232105332968289075200000000000000000 : ℂ) +
      u *
      ((-8737270018773825449 / 474492993969086402084319430530957312000000000000000000 : ℂ) +
      u *
      (-277085321778868957 /
        9921217146626352043581224456556380160000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_7(u)` of degree `3`. -/
noncomputable def tPoly7 (u : ℂ) : ℂ :=
    ((-761 / 15196606425000 : ℂ) +
      u * ((1495665023 / 1034828111116800000000 : ℂ) +
      u * ((-81031130083 / 6146878980033792000000000 : ℂ) +
      u * (-7491136987073 / 29689425473563215360000000000 : ℂ))))

/-- Quotient polynomial for Horner step `7`. -/
noncomputable def qStepPoly7 (u : ℂ) : ℂ :=
    ((-853738727129 / 323884641529780531200000000000 : ℂ) +
      u * ((-3509932537 / 7875510757197821337600000000000 : ℂ) +
      u * ((110430800492933 / 2139776272730648057425920000000000000 : ℂ) +
      u * ((-6592705818043 / 42126845369384633630572800000000000000 : ℂ) +
      u * ((9503084982049499 / 5500080931426857766807584768000000000000000 : ℂ) +
      u * ((5282026050609001 / 645450674011563602634184212480000000000000000 : ℂ) +
      u * ((-281286658668377377 / 1448391312481948724311109372805120000000000000000 : ℂ) +
      u *
        ((56298610788574225259 /
          39541082830757200173693285877579776000000000000000000 : ℂ) +
      u *
        ((-357192242153628643 /
          158164331323028800694773143510319104000000000000000000 : ℂ) +
      u *
      (-1676403572643943037 /
        327400165838669617438180407066360545280000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_6(u)` of degree `4`. -/
noncomputable def tPoly6 (u : ℂ) : ℂ :=
    ((44081 / 27243216000000 : ℂ) + u * ((-761 / 15196606425000 : ℂ) +
      u * ((145841713 / 238806487180800000000 : ℂ) +
      u * ((699225169 / 236418422308992000000000 : ℂ) +
      u * (-72766124281 / 263906004209450803200000000 : ℂ)))))

/-- Quotient polynomial for Horner step `6`. -/
noncomputable def qStepPoly6 (u : ℂ) : ℂ :=
    ((-2142990273379 / 395859006314176204800000000000 : ℂ) +
      u * ((-305669874341327 / 6484170523426206234624000000000000 : ℂ) +
      u * ((-55222912753471 / 320966440909597208613888000000000000 : ℂ) +
      u * ((-518335251451877 / 1041681994588420031592345600000000000000 : ℂ) +
      u * ((-4169361674693 / 1760025898056594485378427125760000000000 : ℂ) +
      u * ((83995326583748941 / 6270092261826617854160646635520000000000000000 : ℂ) +
      u * ((-4310548264937438861 / 94145435311326667080222109232332800000000000000000 : ℂ) +
      u *
        ((-16568183330476552433 /
          26360721887171466782462190585053184000000000000000000 : ℂ) +
      u *
        ((8358372204136872497 /
          1186232484922716005210798576327393280000000000000000000 : ℂ) +
      u *
      (15165724427822430697 /
        1637000829193348087190902035331802726400000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_5(u)` of degree `5`. -/
noncomputable def tPoly5 (u : ℂ) : ℂ :=
    ((-353 / 7094587500 : ℂ) + u * ((44081 / 27243216000000 : ℂ) +
      u * ((-136217 / 5894441280000000 : ℂ) +
      u * ((9293327 / 282225848486400000000 : ℂ) +
      u * ((38464127777 / 6146878980033792000000000 : ℂ) +
      u * (-9518409097727 / 59378850947126430720000000000 : ℂ))))))

/-- Quotient polynomial for Horner step `5`. -/
noncomputable def qStepPoly5 (u : ℂ) : ℂ :=
    ((-87525299622247 / 23157751869379307980800000000000 : ℂ) +
      u * ((-2876762008721 / 69473255608137923942400000000000 : ℂ) +
      u * ((-129916562563813 / 755215155081405196738560000000000000 : ℂ) +
      u * ((-5606808232204493 / 15278002587296827130021068800000000000000 : ℂ) +
      u * ((-15411578045782057 / 5500080931426857766807584768000000000000000 : ℂ) +
      u * ((263807927868352423 / 31698799768123456929367713546240000000000000000 : ℂ) +
      u *
      ((14378439215081335333 / 376581741245306668320888436929331200000000000000000 : ℂ) +
      u *
      ((-3354416153574171047 / 3041621756212092321053329682890752000000000000000000 : ℂ) +
      u *
      ((234339467320216607 / 33181328249586461684218141995171840000000000000000000 : ℂ) +
      u *
      (147314218179517409 /
        14551118481718649663919129202949357568000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_4(u)` of degree `6`. -/
noncomputable def tPoly4 (u : ℂ) : ℂ :=
    ((7 / 4752000 : ℂ) + u * ((-353 / 7094587500 : ℂ) +
      u * ((551 / 698544000000 : ℂ) + u * ((-18709 / 4631346720000000 : ℂ) +
      u * ((-3186481 / 24835874666803200000 : ℂ) +
      u * ((3178759531 / 768359872504224000000000 : ℂ) +
      u * (-12386911689721 / 192981265578160899840000000000 : ℂ)))))))

/-- Quotient polynomial for Horner step `4`. -/
noncomputable def qStepPoly4 (u : ℂ) : ℂ :=
    ((-19388817089371 / 11578875934689653990400000000000 : ℂ) +
      u * ((-417954717426949 / 19452511570278618703872000000000000 : ℂ) +
      u * ((-37640743827157 / 389050231405572374077440000000000000 : ℂ) +
      u * ((-470733473426291 / 2864625485118155086878950400000000000000 : ℂ) +
      u * ((-118819782947403793 / 71501052108549150968498601984000000000000000 : ℂ) +
      u * ((1599101542277309003 / 570578395826222224728618843832320000000000000000 : ℂ) +
      u *
        ((17650643359696400971 /
          376581741245306668320888436929331200000000000000000 : ℂ) +
      u *
        ((-11820462522342468793 /
          15816433132302880069477314351031910400000000000000000 : ℂ) +
      u *
      ((6230467755065938591 / 1581643313230288006947731435103191040000000000000000000 : ℂ) +
      u *
      (19269914515848236503 /
        3274001658386696174381804070663605452800000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_3(u)` of degree `7`. -/
noncomputable def tPoly3 (u : ℂ) : ℂ :=
    ((-1 / 23625 : ℂ) + u * ((7 / 4752000 : ℂ) +
      u * ((-22889 / 908107200000 : ℂ) + u * ((5267 / 27243216000000 : ℂ) +
      u * ((65333 / 29925624960000000 : ℂ) +
      u * ((-691346573 / 6829865533370880000000 : ℂ) +
      u * ((11193032309 / 6146878980033792000000000 : ℂ) +
      u * (-23118958673 / 1312797725021502720000000000 : ℂ))))))))

/-- Quotient polynomial for Horner step `3`. -/
noncomputable def qStepPoly3 (u : ℂ) : ℂ :=
    ((-182344084303 / 367583363006020761600000000000 : ℂ) +
      u * ((-95256586291 / 12413135356367606784000000000000 : ℂ) +
      u * ((-121710448373011 / 3209664409095972086138880000000000000 : ℂ) +
      u * ((-1105890629827649 / 22917003880945240695031603200000000000000 : ℂ) +
      u * ((-2480330253913177 / 3763213268871007945710452736000000000000000 : ℂ) +
      u * ((260751163379071 / 1178880983112029389935162900480000000000000000 : ℂ) +
      u *
        ((5308630557778807613 /
          188290870622653334160444218464665600000000000000000 : ℂ) +
      u *
        ((-492783922588520399 /
          1464484549287303710136788365836288000000000000000000 : ℂ) +
      u *
      ((163640313960083383 / 107839316811156000473708961484308480000000000000000000 : ℂ) +
      u *
      (25077166459811577569 /
        10640505389756762566740863229656717721600000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_2(u)` of degree `8`. -/
noncomputable def tPoly2 (u : ℂ) : ℂ :=
    ((1 / 840 : ℂ) + u * ((-1 / 23625 : ℂ) + u * ((383 / 498960000 : ℂ) +
      u * ((-913 / 123832800000 : ℂ) + u * ((-311 / 14859936000000 : ℂ) +
      u * ((1352797 / 583549686720000000 : ℂ) +
      u * ((-1676193503 / 34149327666854400000000 : ℂ) +
      u * ((600316747 / 1024479830005632000000000 : ℂ) +
      u * (-178726936429 / 96490632789080449920000000000 : ℂ)))))))))

/-- Quotient polynomial for Horner step `2`. -/
noncomputable def qStepPoly2 (u : ℂ) : ℂ :=
    ((-513180797209 / 7719250623126435993600000000000 : ℂ) +
      u * ((-60988282682221 / 35662937878844134290432000000000000 : ℂ) +
      u * ((-21679458990887 / 2139776272730648057425920000000000000 : ℂ) +
      u * ((-63614204960783 / 10185335058197884753347379200000000000000 : ℂ) +
      u * ((-9670268781401 / 56522570836797747801184665600000000000000 : ℂ) +
      u * ((-768847224829365163 / 2092120784696148157338269094051840000000000000000 : ℂ) +
      u * ((171311862354261983 / 14483913124819487243111093728051200000000000000000 : ℂ) +
      u *
      ((-1217113835179891633 / 11297452237359200049626653107879936000000000000000000 : ℂ) +
      u *
      ((132568147000668989 / 338923567120776001488799593236398080000000000000000000 : ℂ) +
      u *
        (46804077524943097 /
          72384390406508588889393627412630732800000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_1(u)` of degree `9`. -/
noncomputable def tPoly1 (u : ℂ) : ℂ :=
    ((2 / 15 : ℂ) + u * ((1 / 840 : ℂ) + u * ((-17 / 756000 : ℂ) +
      u * ((877 / 3492720000 : ℂ) + u * ((-29 / 56756700000 : ℂ) +
      u * ((-55219 / 1144215072000000 : ℂ) +
      u * ((1069 / 850655520000000 : ℂ) +
      u * ((-612720601 / 34149327666854400000000 : ℂ) +
      u * ((730703549 / 6146878980033792000000000 : ℂ) +
      u * (120190719217 / 77192506231264359936000000000 : ℂ))))))))))

/-- Quotient polynomial for Horner step `1`. -/
noncomputable def qStepPoly1 (u : ℂ) : ℂ :=
    ((126027342533 / 3859625311563217996800000000000 : ℂ) +
      u * ((5248238289907 / 106988813636532402871296000000000000 : ℂ) +
      u * ((-97668402089 / 107887879297343599534080000000000000 : ℂ) +
      u * ((20907325777463 / 6547715394555783055723315200000000000000 : ℂ) +
      u * ((-783025470715253 / 71501052108549150968498601984000000000000000 : ℂ) +
      u * ((-70165510582163081 / 241398552080324787385184895467520000000000000000 : ℂ) +
      u * ((135666828597167503 / 37658174124530666832088843692933120000000000000000 : ℂ) +
      u * ((-3297055455988981 / 163392904259327273445013578006528000000000000000000 : ℂ) +
      u *
      ((31622335717281227 / 1186232484922716005210798576327393280000000000000000000 : ℂ) +
      u *
      (361830716804209781 /
        5320252694878381283370431614828358860800000000000000000000 : ℂ))))))))))

/-- Horner intermediate polynomial `T_0(u)` of degree `10`. -/
noncomputable def tPoly0 (u : ℂ) : ℂ :=
    ((1 : ℂ) + u * ((2 / 15 : ℂ) + u * ((43 / 12600 : ℂ) +
      u * ((1 / 54000 : ℂ) + u * ((67 / 436590000 : ℂ) +
      u * ((59 / 54486432000 : ℂ) + u * ((-2363 / 81729648000000 : ℂ) +
      u * ((2339 / 4558981927500000 : ℂ) +
      u * ((-166562639 / 34149327666854400000000 : ℂ) +
      u * ((-31937987 / 3073439490016896000000000 : ℂ) +
      u * (5585753809 / 3859625311563217996800000000 : ℂ)))))))))))

/-- Quotient polynomial for Horner step `0`. -/
noncomputable def qStepPoly0 (u : ℂ) : ℂ :=
    ((56539431919 / 1654125133527093427200000000000 : ℂ) +
      u * ((67106008377299 / 213977627273064805742592000000000000 : ℂ) +
      u * ((13062293801093 / 12838657636383888344555520000000000000 : ℂ) +
      u * ((754785494159 / 231484887686315562576076800000000000000 : ℂ) +
      u * ((1089509502443 / 54539322737260984720441344000000000000000 : ℂ) +
      u * ((-25827065776155349 / 179324638688241270628994493775872000000000000000 : ℂ) +
      u * ((4856306250708233 / 7845452942610555590018509102694400000000000000000 : ℂ) +
      u * ((15043711799237189 / 4651892097736141196905092456185856000000000000000000 : ℂ) +
      u * ((-201565446436759 / 4493304867131500019737873395179520000000000000000000 : ℂ) +
      u *
      (-243324788956905113 /
        4256202155902705026696345291862687088640000000000000000000 : ℂ))))))))))

/-- Quotient polynomial for `s1Poly u * bPoly u - 6 * s3Poly u * tPoly0 u`. -/
noncomputable def qFinalPoly (u : ℂ) : ℂ :=
    ((-295523924051 / 9263100747751723192320000000000 : ℂ) +
      u * ((-708148272721 / 594382297980735571507200000000000 : ℂ) +
      u * ((-1005861178571 / 51354630545535553378222080000000000 : ℂ) +
      u * ((-5048879956433 / 26190861578223132222893260800000000000 : ℂ) +
      u * ((-4611486731 / 3576483198706940324554752000000000000 : ℂ) +
      u * ((-27366662339623 / 4347263968199788378884715000627200000000000 : ℂ) +
      u * ((-30675394405307 / 1304179190459936513665414500188160000000000000 : ℂ) +
      u * ((-1490750691127 / 21518956642588952475479339253104640000000000000 : ℂ) +
      u * ((-243458133623 / 1446073886381977606352211597808631808000000000000 : ℂ) +
      u *
      (-1679311512719 / 4988954908017822741915130012439779737600000000000000 : ℂ))))))))))

/-- Degree-10 Taylor polynomial of `Ψ(w)` at `w = 0`. -/
noncomputable def psiPoly (w : ℂ) : ℂ :=
    ((1 : ℂ) + w * ((2 / 15 : ℂ) + w * ((1 / 840 : ℂ) +
      w * ((-1 / 23625 : ℂ) + w * ((7 / 4752000 : ℂ) +
      w * ((-353 / 7094587500 : ℂ) + w * ((44081 / 27243216000000 : ℂ) +
      w * ((-761 / 15196606425000 : ℂ) +
      w * ((1495665023 / 1034828111116800000000 : ℂ) +
      w * ((-3196177 / 85754450056275000000 : ℂ) +
      w * (136866795413 / 179935911960989184000000000 : ℂ)))))))))))

/-- Complex rational Taylor coefficients of `psiPoly` up to degree `10`. -/
noncomputable def psiPolyCoeff : ℕ → ℂ
  | 0 => (1 : ℂ)
  | 1 => (2 / 15 : ℂ)
  | 2 => (1 / 840 : ℂ)
  | 3 => (-1 / 23625 : ℂ)
  | 4 => (7 / 4752000 : ℂ)
  | 5 => (-353 / 7094587500 : ℂ)
  | 6 => (44081 / 27243216000000 : ℂ)
  | 7 => (-761 / 15196606425000 : ℂ)
  | 8 => (1495665023 / 1034828111116800000000 : ℂ)
  | 9 => (-3196177 / 85754450056275000000 : ℂ)
  | 10 => (136866795413 / 179935911960989184000000000 : ℂ)
  | _ => 0

/-- Horner truncation identity at step `9`. -/
theorem poly_step_9 (u : ℂ) :
    psiPolyCoeff 9 + (u * bPoly u) * ((136866795413 / 179935911960989184000000000 : ℂ)) =
      tPoly9 u + u ^ 2 * qStepPoly9 u := by
  simp only [psiPolyCoeff, bPoly, tPoly9, qStepPoly9]
  ring

/-- Horner truncation identity at step `8`. -/
theorem poly_step_8 (u : ℂ) :
    psiPolyCoeff 8 + (u * bPoly u) * (tPoly9 u) =
      tPoly8 u + u ^ 3 * qStepPoly8 u := by
  simp only [psiPolyCoeff, bPoly, tPoly8, qStepPoly8, tPoly9]
  ring

/-- Horner truncation identity at step `7`. -/
theorem poly_step_7 (u : ℂ) :
    psiPolyCoeff 7 + (u * bPoly u) * (tPoly8 u) =
      tPoly7 u + u ^ 4 * qStepPoly7 u := by
  simp only [psiPolyCoeff, bPoly, tPoly7, qStepPoly7, tPoly8]
  ring

/-- Horner truncation identity at step `6`. -/
theorem poly_step_6 (u : ℂ) :
    psiPolyCoeff 6 + (u * bPoly u) * (tPoly7 u) =
      tPoly6 u + u ^ 5 * qStepPoly6 u := by
  simp only [psiPolyCoeff, bPoly, tPoly6, qStepPoly6, tPoly7]
  ring

/-- Horner truncation identity at step `5`. -/
theorem poly_step_5 (u : ℂ) :
    psiPolyCoeff 5 + (u * bPoly u) * (tPoly6 u) =
      tPoly5 u + u ^ 6 * qStepPoly5 u := by
  simp only [psiPolyCoeff, bPoly, tPoly5, qStepPoly5, tPoly6]
  ring

/-- Horner truncation identity at step `4`. -/
theorem poly_step_4 (u : ℂ) :
    psiPolyCoeff 4 + (u * bPoly u) * (tPoly5 u) =
      tPoly4 u + u ^ 7 * qStepPoly4 u := by
  simp only [psiPolyCoeff, bPoly, tPoly4, qStepPoly4, tPoly5]
  ring

/-- Horner truncation identity at step `3`. -/
theorem poly_step_3 (u : ℂ) :
    psiPolyCoeff 3 + (u * bPoly u) * (tPoly4 u) =
      tPoly3 u + u ^ 8 * qStepPoly3 u := by
  simp only [psiPolyCoeff, bPoly, tPoly3, qStepPoly3, tPoly4]
  ring

/-- Horner truncation identity at step `2`. -/
theorem poly_step_2 (u : ℂ) :
    psiPolyCoeff 2 + (u * bPoly u) * (tPoly3 u) =
      tPoly2 u + u ^ 9 * qStepPoly2 u := by
  simp only [psiPolyCoeff, bPoly, tPoly2, qStepPoly2, tPoly3]
  ring

/-- Horner truncation identity at step `1`. -/
theorem poly_step_1 (u : ℂ) :
    psiPolyCoeff 1 + (u * bPoly u) * (tPoly2 u) =
      tPoly1 u + u ^ 10 * qStepPoly1 u := by
  simp only [psiPolyCoeff, bPoly, tPoly1, qStepPoly1, tPoly2]
  ring

/-- Horner truncation identity at step `0`. -/
theorem poly_step_0 (u : ℂ) :
    psiPolyCoeff 0 + (u * bPoly u) * (tPoly1 u) =
      tPoly0 u + u ^ 11 * qStepPoly0 u := by
  simp only [psiPolyCoeff, bPoly, tPoly0, qStepPoly0, tPoly1]
  ring

/-- Final remainder identity modulo `u ^ 11` for `S₁ B - 6 S₃ T₀`. -/
theorem poly_step_final (u : ℂ) :
    s1Poly u * bPoly u - 6 * s3Poly u * tPoly0 u = u ^ 11 * qFinalPoly u := by
  simp only [s1Poly, bPoly, s3Poly, tPoly0, qFinalPoly]
  ring

/-- Polynomial square remainder identity `bPoly u ^ 2 - aPoly u = u ^ 11 * qBPoly u`. -/
theorem poly_step_B (u : ℂ) :
    bPoly u ^ 2 - aPoly u = u ^ 11 * qBPoly u := by
  simp only [bPoly, aPoly, qBPoly]
  ring

/-- Unfolding lemma for `s1Poly`. -/
theorem s1Poly_def (u : ℂ) :
    s1Poly u = ((1 : ℂ) + u * ((1 / 6 : ℂ) + u * ((1 / 120 : ℂ) + u * ((1 / 5040 : ℂ) +
      u * ((1 / 362880 : ℂ) + u * ((1 / 39916800 : ℂ) +
      u * ((1 / 6227020800 : ℂ) + u * ((1 / 1307674368000 : ℂ) +
      u * ((1 / 355687428096000 : ℂ) + u * ((1 / 121645100408832000 : ℂ) +
      u * (1 / 51090942171709440000 : ℂ))))))))))) := rfl

/-- Unfolding lemma for `s3Poly`. -/
theorem s3Poly_def (u : ℂ) :
    s3Poly u = ((1 / 6 : ℂ) + u * ((1 / 120 : ℂ) + u * ((1 / 5040 : ℂ) +
      u * ((1 / 362880 : ℂ) + u * ((1 / 39916800 : ℂ) +
      u * ((1 / 6227020800 : ℂ) + u * ((1 / 1307674368000 : ℂ) +
      u * ((1 / 355687428096000 : ℂ) + u * ((1 / 121645100408832000 : ℂ) +
      u * ((1 / 51090942171709440000 : ℂ) +
      u * (1 / 25852016738884976640000 : ℂ))))))))))) := rfl

/-- Unfolding lemma for `aPoly`. -/
theorem aPoly_def (u : ℂ) :
    aPoly u = ((1 : ℂ) + u * ((1 / 30 : ℂ) + u * ((1 / 1680 : ℂ) +
      u * ((1 / 151200 : ℂ) + u * ((1 / 19958400 : ℂ) +
      u * ((1 / 3632428800 : ℂ) + u * ((1 / 871782912000 : ℂ) +
      u * ((1 / 266765571072000 : ℂ) + u * ((1 / 101370917007360000 : ℂ) +
      u * ((1 / 46833363657400320000 : ℂ) +
      u * (1 / 25852016738884976640000 : ℂ))))))))))) := rfl

/-- Value `bPoly 0 = 1`. -/
@[simp] theorem bPoly_zero : bPoly 0 = 1 := by simp [bPoly]

/-- Remainder polynomial after subtracting the quadratic truncation of `bPoly`. -/
noncomputable def bPolyRem3 (u : ℂ) : ℂ :=
    (1 / 1512000 : ℂ) + u * ((1 / 698544000 : ℂ) +
    u * ((1 / 113513400000 : ℂ) + u * ((-1 / 52009776000000 : ℂ) +
    u * ((-1 / 6650138880000000 : ℂ) +
    u * ((186427 / 51223991500281600000000 : ℂ) +
    u * ((-31973 / 1229375796006758400000000 : ℂ) +
    u * (-2024489 / 55137504450903114240000000000 : ℂ)))))))

/-- Quadratic truncation remainder identity for `bPoly`. -/
theorem bPoly_sub_quad_eq (u : ℂ) :
    bPoly u - (1 + (1 / 60 : ℂ) * u + (1 / 6300 : ℂ) * u ^ 2) = u ^ 3 * bPolyRem3 u := by
  simp only [bPoly, bPolyRem3]
  ring

/-- Monomial sum representation of `psiPoly`. -/
theorem sum_range_11_psiPolyCoeff (w : ℂ) :
    (∑ k ∈ Finset.range 11, psiPolyCoeff k * w ^ k) = psiPoly w := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, psiPolyCoeff, psiPoly]
  ring

/-- Horner accumulator for `psiPoly`. -/
noncomputable def hHorner : ℕ → ℂ → ℂ
  | 0, _ => psiPolyCoeff 10
  | m + 1, w => psiPolyCoeff (10 - (m + 1)) + w * hHorner m w

/-- Base value `hHorner 0 w = psiPolyCoeff 10`. -/
@[simp] theorem hHorner_zero (w : ℂ) : hHorner 0 w = psiPolyCoeff 10 := rfl

/-- Step equation for `hHorner`. -/
theorem hHorner_succ (m : ℕ) (w : ℂ) :
    hHorner (m + 1) w = psiPolyCoeff (10 - (m + 1)) + w * hHorner m w := rfl

/-- Full Horner evaluation `hHorner 10 w = psiPoly w`. -/
theorem hHorner_ten (w : ℂ) : hHorner 10 w = psiPoly w := by
  simp only [hHorner, psiPolyCoeff, psiPoly]

/-- Exact value `psiPolyCoeff 0 = 1`. -/
@[simp] theorem psiPolyCoeff_zero : psiPolyCoeff 0 = 1 := rfl

/-- Exact value `psiPolyCoeff 1 = 2 / 15`. -/
@[simp] theorem psiPolyCoeff_one : psiPolyCoeff 1 = 2 / 15 := rfl

/-- Exact value `psiPolyCoeff 2 = 1 / 840`. -/
@[simp] theorem psiPolyCoeff_two : psiPolyCoeff 2 = 1 / 840 := rfl

/-- Exact value `psiPolyCoeff 3 = -1 / 23625`. -/
@[simp] theorem psiPolyCoeff_three : psiPolyCoeff 3 = -1 / 23625 := rfl

/-- Exact value `psiPolyCoeff 4 = 7 / 4752000`. -/
@[simp] theorem psiPolyCoeff_four : psiPolyCoeff 4 = 7 / 4752000 := rfl

/-- Exact value `psiPolyCoeff 5 = -353 / 7094587500`. -/
@[simp] theorem psiPolyCoeff_five : psiPolyCoeff 5 = -353 / 7094587500 := rfl

/-- Exact value `psiPolyCoeff 6 = 44081 / 27243216000000`. -/
@[simp] theorem psiPolyCoeff_six : psiPolyCoeff 6 = 44081 / 27243216000000 := rfl

/-- Exact value `psiPolyCoeff 7 = -761 / 15196606425000`. -/
@[simp] theorem psiPolyCoeff_seven : psiPolyCoeff 7 = -761 / 15196606425000 := rfl

/-- Exact value `psiPolyCoeff 8 = 1495665023 / 1034828111116800000000`. -/
@[simp] theorem psiPolyCoeff_eight : psiPolyCoeff 8 = 1495665023 / 1034828111116800000000 := rfl

/-- Exact value `psiPolyCoeff 9 = -3196177 / 85754450056275000000`. -/
@[simp] theorem psiPolyCoeff_nine : psiPolyCoeff 9 = -3196177 / 85754450056275000000 := rfl

/-- Exact value `psiPolyCoeff 10 = 136866795413 / 179935911960989184000000000`. -/
@[simp] theorem psiPolyCoeff_ten :
    psiPolyCoeff 10 = 136866795413 / 179935911960989184000000000 := rfl

/-- Continuity of `bPoly`. -/
theorem continuous_bPoly : Continuous bPoly := by unfold bPoly; fun_prop

/-- Continuity of `bPolyRem3`. -/
theorem continuous_bPolyRem3 : Continuous bPolyRem3 := by unfold bPolyRem3; fun_prop

/-- Continuity of `qBPoly`. -/
theorem continuous_qBPoly : Continuous qBPoly := by unfold qBPoly; fun_prop

/-- Continuity of `tPoly0`. -/
theorem continuous_tPoly0 : Continuous tPoly0 := by unfold tPoly0; fun_prop

/-- Continuity of `qStepPoly9`. -/
theorem continuous_qStepPoly9 : Continuous qStepPoly9 := by unfold qStepPoly9; fun_prop

/-- Continuity of `qStepPoly8`. -/
theorem continuous_qStepPoly8 : Continuous qStepPoly8 := by unfold qStepPoly8; fun_prop

/-- Continuity of `qStepPoly7`. -/
theorem continuous_qStepPoly7 : Continuous qStepPoly7 := by unfold qStepPoly7; fun_prop

/-- Continuity of `qStepPoly6`. -/
theorem continuous_qStepPoly6 : Continuous qStepPoly6 := by unfold qStepPoly6; fun_prop

/-- Continuity of `qStepPoly5`. -/
theorem continuous_qStepPoly5 : Continuous qStepPoly5 := by unfold qStepPoly5; fun_prop

/-- Continuity of `qStepPoly4`. -/
theorem continuous_qStepPoly4 : Continuous qStepPoly4 := by unfold qStepPoly4; fun_prop

/-- Continuity of `qStepPoly3`. -/
theorem continuous_qStepPoly3 : Continuous qStepPoly3 := by unfold qStepPoly3; fun_prop

/-- Continuity of `qStepPoly2`. -/
theorem continuous_qStepPoly2 : Continuous qStepPoly2 := by unfold qStepPoly2; fun_prop

/-- Continuity of `qStepPoly1`. -/
theorem continuous_qStepPoly1 : Continuous qStepPoly1 := by unfold qStepPoly1; fun_prop

/-- Continuity of `qStepPoly0`. -/
theorem continuous_qStepPoly0 : Continuous qStepPoly0 := by unfold qStepPoly0; fun_prop

/-- Continuity of `qFinalPoly`. -/
theorem continuous_qFinalPoly : Continuous qFinalPoly := by unfold qFinalPoly; fun_prop

end

end Papers.arxiv_2504_04992
