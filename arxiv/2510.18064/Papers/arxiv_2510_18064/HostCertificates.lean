module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Hamrick, Gary Hu, "Lower Bounds on
   Intersection Families for Certain Graphs", arXiv:2510.18064 (v2),
   https://arxiv.org/abs/2510.18064. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2510_18064.CatalanBfs
import Papers.arxiv_2510_18064.HostCertificatesCore
import Papers.arxiv_2510_18064.HostCertificatesEightA
import Papers.arxiv_2510_18064.HostCertificatesEightB

/-!
# Branch-and-Color Clique Certificates for $P_4$-Intersecting Subgraph Families

This module formalizes branch-and-color clique upper-bound certificates on the auxiliary
$P_4$-intersection compatibility graph of subgraphs of a 6-vertex host graph, proving that any
pairwise $P_4$-intersecting family of subgraphs of a connected 6-vertex simple graph with 7 (resp.
8) edges has cardinality at most `17` (resp. `34`).

## Main declarations

* `Papers.«arxiv-2510.18064».card_le_seventeen_of_mem_canonMasks7`,
  `Papers.«arxiv-2510.18064».card_le_thirtyFour_of_mem_canonMasks8`: verified clique bounds on the
  19 (resp. 22) canonical 15-bit host masks.
* `Papers.«arxiv-2510.18064».card_le_seventeen_of_connected_six_seven`,
  `Papers.«arxiv-2510.18064».card_le_thirtyFour_of_connected_six_eight`: isomorphism-invariant upper
  bounds `#𝒢 ≤ 17` and `#𝒢 ≤ 34` for arbitrary finite 6-vertex connected host graphs with 7 and 8
  edges.

## Source correspondence

* Section 5 (`arXiv:2510.18064v2`, `main3.tex`, lines 275–281,
  Theorem 5.3): maximum size of pairwise $P_4$-intersecting families inside connected 6-vertex host
  graphs with 7 or 8 edges.
-/

public section

namespace Papers.arxiv_2510_18064

open Finset SimpleGraph

/-! ### Precomputed Branch-and-Color Certificates for 7-Edge Canonical Hosts -/

private def hints7 : List CertTree := [(.l [44463786832844,66942568526669,70587973128588,
  36091835482574,27218536865863,27229204558543,30862732727176,66797615501965,1327299]),(.s 177 (.l
  [49217339670854,44470244999234,769020949001]) (.s 149 (.l [53339201761739,17812439748737,
  6530044558]) (.l [27283949900554,9490941891204,36093902467280,30864912987018,39660973200325,
  57396988793550,57734295760969,9498372096271,7618188047]))),(.l [31076487844166,17801754448837,
  31417855681291,67071519518854,35880308863106,13608655565580,57735267795525,5513701503236,
  7620547533]),(.l [49417058304974,18430882771909,44806325412549,62002268221832,53466021777612,
  52987080761921,49416990122570,61656623235269,3453071]),(.l [57877020332943,61643723432265,
  49425513755594,61857363977038,53820489470851,35466851942795,36085462995075,18076580237449,5]),
  (.l [57597763007052,5307659203022,36217498956620,57465708499207,57388364497090,53412398428687,
  44682880024833,22953649529806,48594538471818,452]),(.s 184 (.l [49217339670854,43981575873228,
  629332275721]) (.l [57945586950592,39804851999489,27290424111941,66392915985346,44199562212360,
  44602281484368,18568254632007,57870525928336,422234313548])),(.l [18434152526406,53677563896141,
  62208559075720,9772279062731,18419105452744,58221521302159,17809334898766,22680903881284,
  487697466056]),(.s 216 (.l [49206437142854,40270724129484,629332275712]) (.l [26465624929024,
  57660174803525,44467109008196,18017608061131,5170236011465,27091700297871,52922707141638,
  66465929138955,13])),(.l [48666427040207,27020915422017,66462707663750,61646841888975,
  48942260482510,36288281998159,39726535467596,5302188540687,45383]),(.l [62608848765769,
  27151929713540,13897625817285,44057895154629,40683259057032,13967336436551,66942638543682,
  17942461870346,2301911946]),(.l [31144136196487,44259892048646,26953238987663,27365488517319,
  67010097066439,53823526179724,22347960057922,53542355513933,129]),(.l [27012192035532,
  35464738255695,13402597028237,53063332963202,31066592161869,62675570963405,36023216685709,
  13965357273228,26463695573768,118784265]),(.s 676 (.l [48597625492358,39661910917706,
  769020948992]) (.s 804 (.l [31413511701194,13883716964360,6661914891]) (.l [40483474698633,
  22278098682823,62618729488645,71400847061193,44057979560073,58139010420939,57522681840259,
  53748314170119,553798]))),(.l [14103703244996,18501780931330,27224878387340,44064403399621,
  66043932623819,36014495670667,31557292937421,44954600890762,14089793356229,4]),(.l
  [48802760291211,9566169076686,36156327633228,17948704821455,53472561783375,62136418591431,
  18563101115337,26538689733197,449]),(.l [62469462356234,62402922570567,48593481790031,
  58151813546060,18158134784969,49410398278018,36018723541511,22687158658058,0]),(.l
  [66247892157322,26605411955330,9495321047493,44394093019917,40071159149569,13405887717836,
  70448339288705,57938072355657,17939191316878,454]),(.l [62337326523082,66531427668679,
  40629334991439,14100529742728,18430930248712,417803580033])]

private lemma canonMasks7_len : canonMasks7.length = 19 := by decide
private lemma canonMasks8_len : canonMasks8.length = 22 := by decide
private lemma hints7_len : hints7.length = canonMasks7.length := by decide

private lemma cert7_slice_0 : checkCertSlice canonMasks7 hints7 17 0 10 = true := rfl
private lemma cert7_slice_1 : checkCertSlice canonMasks7 hints7 17 10 9 = true := rfl

/-! ### Main Upper-Bound Theorems for Canonical and Arbitrary 6-Vertex Host Graphs -/

/-- Every pairwise $P_4$-intersecting family of subgraphs of `graphOfMask m` for `m ∈ canonMasks7`
has cardinality at most `17`. -/
theorem card_le_seventeen_of_mem_canonMasks7 {m : ℕ} (hm : m ∈ canonMasks7)
    {𝒢 : Finset (SimpleGraph (Fin 6))} (hsub : ∀ F ∈ 𝒢, F ≤ graphOfMask m)
    (hint : ∀ F₁ ∈ 𝒢, ∀ F₂ ∈ 𝒢, pathGraph 4 ⊑ F₁ ⊓ F₂) : #𝒢 ≤ 17 := by
  rcases List.mem_iff_getElem.mp hm with ⟨i, hi, rfl⟩
  have hi19 : i < 19 := canonMasks7_len ▸ hi
  have ⟨t, hok⟩ : ∃ t : CertTree, checkHostCert (canonMasks7[i]'hi) t 17 = true :=
    if h10 : i < 10 then
      checkCertSlice_sound hints7_len cert7_slice_0 (Nat.zero_le i) h10 hi
    else
      checkCertSlice_sound hints7_len cert7_slice_1 (by omega) (by omega) hi
  exact card_le_of_checkHostCert hok hsub hint

/-- Every pairwise $P_4$-intersecting family of subgraphs of `graphOfMask m` for `m ∈ canonMasks8`
has cardinality at most `34`. -/
theorem card_le_thirtyFour_of_mem_canonMasks8 {m : ℕ} (hm : m ∈ canonMasks8)
    {𝒢 : Finset (SimpleGraph (Fin 6))} (hsub : ∀ F ∈ 𝒢, F ≤ graphOfMask m)
    (hint : ∀ F₁ ∈ 𝒢, ∀ F₂ ∈ 𝒢, pathGraph 4 ⊑ F₁ ⊓ F₂) : #𝒢 ≤ 34 := by
  rcases List.mem_iff_getElem.mp hm with ⟨i, hi, rfl⟩
  have hi22 : i < 22 := canonMasks8_len ▸ hi
  have ⟨t, hok⟩ : ∃ t : CertTree, checkHostCert (canonMasks8[i]'hi) t 34 = true :=
    if hi11 : i < 11 then exists_cert_eight_lo hi11 hi
    else exists_cert_eight_hi (by omega) hi
  exact card_le_of_checkHostCert hok hsub hint

private lemma card_le_of_iso_graphOfMask {V : Type*} {G : SimpleGraph V} {m K : ℕ}
    (iso : G ≃g graphOfMask m)
    (hm_bound : ∀ {𝒢' : Finset (SimpleGraph (Fin 6))},
      (∀ F ∈ 𝒢', F ≤ graphOfMask m) → (∀ F₁ ∈ 𝒢', ∀ F₂ ∈ 𝒢', pathGraph 4 ⊑ F₁ ⊓ F₂) → #𝒢' ≤ K)
    {𝒢 : Finset (SimpleGraph V)} (hsub : ∀ F ∈ 𝒢, F ≤ G)
    (hint : ∀ F₁ ∈ 𝒢, ∀ F₂ ∈ 𝒢, pathGraph 4 ⊑ F₁ ⊓ F₂) : #𝒢 ≤ K := by
  classical
  let pull : SimpleGraph V → SimpleGraph (Fin 6) := fun F ↦ F.comap iso.symm
  have hinj : Function.Injective pull := fun F₁ F₂ h ↦ by
    ext x y
    have hxy := congrArg (fun H : SimpleGraph (Fin 6) ↦ H.Adj (iso x) (iso y)) h
    exact Eq.to_iff (by simpa only [pull, comap_adj, RelIso.symm_apply_apply] using hxy)
  rw [← Finset.card_image_of_injective 𝒢 hinj]
  refine hm_bound (fun F' hF' ↦ ?_) (fun F₁' hF₁' F₂' hF₂' ↦ ?_)
  · rcases Finset.mem_image.mp hF' with ⟨F, hF, rfl⟩
    intro u v huv
    exact iso.symm.map_adj_iff.mp (hsub F hF huv)
  · rcases Finset.mem_image.mp hF₁' with ⟨F₁, hF₁, rfl⟩
    rcases Finset.mem_image.mp hF₂' with ⟨F₂, hF₂, rfl⟩
    exact (hint F₁ hF₁ F₂ hF₂).trans
      (SimpleGraph.Iso.comap iso.symm.toEquiv (F₁ ⊓ F₂)).symm.isContained

/-- Every pairwise $P_4$-intersecting family of subgraphs of a connected 6-vertex simple graph with
7 edges has cardinality at most `17`. -/
theorem card_le_seventeen_of_connected_six_seven {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hV : Fintype.card V = 6) (hconn : G.Connected)
    (hedges : #G.edgeFinset = 7) {𝒢 : Finset (SimpleGraph V)} (hsub : ∀ F ∈ 𝒢, F ≤ G)
    (hint : ∀ F₁ ∈ 𝒢, ∀ F₂ ∈ 𝒢, pathGraph 4 ⊑ F₁ ⊓ F₂) : #𝒢 ≤ 17 := by
  obtain ⟨cm, hcm, ⟨iso⟩⟩ := exists_iso_canonSevenMask hV hconn hedges
  exact card_le_of_iso_graphOfMask iso (card_le_seventeen_of_mem_canonMasks7 hcm) hsub hint

/-- Every pairwise $P_4$-intersecting family of subgraphs of a connected 6-vertex simple graph with
8 edges has cardinality at most `34`. -/
theorem card_le_thirtyFour_of_connected_six_eight {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hV : Fintype.card V = 6) (hconn : G.Connected)
    (hedges : #G.edgeFinset = 8) {𝒢 : Finset (SimpleGraph V)} (hsub : ∀ F ∈ 𝒢, F ≤ G)
    (hint : ∀ F₁ ∈ 𝒢, ∀ F₂ ∈ 𝒢, pathGraph 4 ⊑ F₁ ⊓ F₂) : #𝒢 ≤ 34 := by
  obtain ⟨cm, hcm, ⟨iso⟩⟩ := exists_iso_canonEightMask hV hconn hedges
  exact card_le_of_iso_graphOfMask iso (card_le_thirtyFour_of_mem_canonMasks8 hcm) hsub hint

end Papers.arxiv_2510_18064
