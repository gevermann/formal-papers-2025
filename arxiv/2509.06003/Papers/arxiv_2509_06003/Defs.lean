module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Siddharth
   Gupta, Ravindra Pawar, Tarkeshwar Singh, "Neighborhood Balanced k-Coloring of Graphs",
   arXiv:2509.06003 (v2), https://arxiv.org/abs/2509.06003v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodBalanced.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Neighborhood Balanced $k$-Colorings: Core Definitions and Necessary Conditions

Formalizes the core definitions and initial structural results of Almeida, Gupta, Pawar, and
Singh, *Neighborhood Balanced $k$-Coloring of Graphs* (`arXiv:2509.06003v2`, Sections 1–2):

- **Core definitions**: `colorNeighborCount`, `IsEquallyColored`, `IsRainbow`, `IsKNBC`,
  `AdmitsKNBC`, `cyclicShift`, `colorClassFinset`, `colorVertexCount`, `crossEdgeCount`,
  `sameColorEdgeCount`, `oddColorVal`, `evenColorVal`, `oddSignedSum`, and `evenSignedSum`,
  plus `admitsKNBC_two_iff_admitsNBC`.
- **Necessary conditions and edge-distribution identities**: degree divisibility (`th:prep1`), order
  lower bound $2k \le |V|$ (`th:order of nbc graph`), divisor palette reduction, exact color-class
  edge counts (`th:thm1`), and regular graph corollaries (`th: regular graphs necessary condition`
  and `order and size condition`).

## Source correspondence

- `introduction.tex`:
  - `\label{def:nbc}` (`introduction.tex:25-29`): `IsKNBC`, `AdmitsKNBC`, `cyclicShift`,
    `IsKNBC.cyclicShift`.
  - Signed sum criterion (`introduction.tex:32-34`): `oddSignedSum_eq_zero_of_isKNBC`,
    `evenSignedSum_eq_zero_of_isKNBC`, `isKNBC_two_iff_evenSignedSum_eq_zero`, and counterexamples
    `signedSum_zero_not_sufficient_three`, `signedSum_zero_not_sufficient_four`.
  - `\label{def:equally-colored-set}` (`introduction.tex:38-42`): `IsEquallyColored`, `IsRainbow`.
- `necessary_conditions.tex`:
  - `\label{th:prep1}` (`necessary_conditions.tex:5-7`): `isKNBC_dvd_degree`,
    `admitsKNBC_dvd_degree`.
  - `\label{th:order of nbc graph}` (`necessary_conditions.tex:11-13`):
    `two_le_colorVertexCount_of_no_isolated`, `two_mul_le_card_of_admitsKNBC`.
  - Divisor lemma (`necessary_conditions.tex:21-26`): `isKNBC_mod_of_dvd`, `admitsKNBC_of_dvd`.
  - `\label{th:thm1}` (`necessary_conditions.tex:34-61`): `mul_sq_crossEdgeCount_eq`,
    `mul_sq_sameColorEdgeCount_eq`, and rational forms `crossEdgeCount_rat_eq`,
    `sameColorEdgeCount_rat_eq`.
  - `\label{th: regular graphs necessary condition}` & `\label{order and size condition}`
    (`necessary_conditions.tex:67-87`): literal `r = 0` counterexamples
    `regular_zero_unequal_classes_counterexample` and `regular_zero_order_counterexample`, plus
    sharp `0 < r` repairs `colorVertexCount_eq_of_regular`,
    `mul_colorVertexCount_eq_card_of_regular`, `dvd_card_of_regular`, and
    `sq_dvd_card_edgeFinset_of_regular`.

## Formalization notes

1. `introduction.tex:32-34` states that $G$ admits a neighborhood-balanced $(2k+1)$- or
   $2k$-coloring iff $w(v) = 0$ for all $v$. While $w(v) = 0$ is necessary (and sufficient for
   $k = 2$), it is insufficient for $k \ge 3$ (disproved on $K_{2,2}$ for $3$- and $4$-colorings).
2. `necessary_conditions.tex:67-82` omits `0 < r` from the regular-graph corollaries; $E_3$ at
   $k = 2$ disproves both `|V_i| = |V(G)|/k` and `|V(G)| \equiv 0 \pmod k` at `r = 0`.
-/

public section

namespace Papers.arxiv_2509_06003

/-! ### Section 1: $k$-Color Neighbor Counts, Equally Colored Sets, and $k$-NBC -/

section CoreDefs

variable {V W : Type*}

/-- Number of neighbors of `v` in `G` receiving color `i : Fin k` under `c : V → Fin k`. -/
noncomputable def colorNeighborCount (G : SimpleGraph V) [Fintype V] {k : ℕ}
    (c : V → Fin k) (i : Fin k) (v : V) : ℕ :=
  let _ := Classical.decRel G.Adj
  ((G.neighborFinset v).filter fun u ↦ c u = i).card

/-- Definitional unfolding of `colorNeighborCount`. -/
lemma colorNeighborCount_def (G : SimpleGraph V) [Fintype V] {k : ℕ} (c : V → Fin k)
    (i : Fin k) (v : V) :
    colorNeighborCount G c i v =
      (let _ := Classical.decRel G.Adj; ((G.neighborFinset v).filter fun u ↦ c u = i).card) := by
  rfl

private lemma colorNeighborCount_eq_ncard (G : SimpleGraph V) [Fintype V] {k : ℕ}
    (c : V → Fin k) (i : Fin k) (v : V) :
    colorNeighborCount G c i v = (G.neighborSet v ∩ {u | c u = i}).ncard := by
  classical
  rw [colorNeighborCount_def, Set.ncard_eq_toFinset_card']
  exact congrArg Finset.card (by ext u; simp)

/-- When `G.Adj` is decidable, `colorNeighborCount G c i v` equals the cardinality of the
filtered `G.neighborFinset v`. -/
theorem colorNeighborCount_eq_card_filter (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (c : V → Fin k) (i : Fin k) (v : V) :
    colorNeighborCount G c i v = ((G.neighborFinset v).filter fun u ↦ c u = i).card := by
  rw [colorNeighborCount_eq_ncard, Set.ncard_eq_toFinset_card']
  exact congrArg Finset.card (by ext u; simp)

/-- Summing `colorNeighborCount G c i v` over all colors `i : Fin k` yields `G.degree v`. -/
theorem sum_colorNeighborCount (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (c : V → Fin k) (v : V) :
    ∑ i : Fin k, colorNeighborCount G c i v = G.degree v := by
  simp_rw [colorNeighborCount_eq_card_filter, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm, ← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

/-- Graph isomorphisms preserve `colorNeighborCount` under pushforward of colorings. -/
theorem colorNeighborCount_iso_comp [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} (c : V → Fin k) (i : Fin k) (v : V) :
    colorNeighborCount H (c ∘ e.symm) i (e v) = colorNeighborCount G c i v := by
  rw [colorNeighborCount_eq_ncard, colorNeighborCount_eq_ncard]
  have him : e '' (G.neighborSet v ∩ {u | c u = i}) =
      H.neighborSet (e v) ∩ {w | (c ∘ e.symm) w = i} := by
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, SimpleGraph.mem_neighborSet,
      Set.mem_ofPred_eq, Function.comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hvu, hcu⟩, rfl⟩
      exact ⟨e.map_adj_iff.mpr hvu, by simpa using hcu⟩
    · rintro ⟨hvw, hcw⟩
      refine ⟨e.symm w, ⟨e.map_adj_iff.mp ?_, hcw⟩, e.apply_symm_apply w⟩
      simpa using hvw
  rw [← him, Set.ncard_image_of_injective _ e.injective]

/-- A subset `X : Finset V` is *equally colored* under `c : V → Fin k` if every color appears the
same number of times in `X`. -/
def IsEquallyColored {k : ℕ} (c : V → Fin k) (X : Finset V) : Prop :=
  ∀ i j : Fin k, (X.filter fun u ↦ c u = i).card = (X.filter fun u ↦ c u = j).card

/-- Definitional unfolding of `IsEquallyColored`. -/
lemma isEquallyColored_def {k : ℕ} (c : V → Fin k) (X : Finset V) :
    IsEquallyColored c X =
      (∀ i j : Fin k, (X.filter fun u ↦ c u = i).card = (X.filter fun u ↦ c u = j).card) := by
  rfl

/-- Equivalence characterization of `IsEquallyColored`. -/
@[simp, grind =]
lemma isEquallyColored_iff {k : ℕ} {c : V → Fin k} {X : Finset V} :
    IsEquallyColored c X ↔
      ∀ i j : Fin k, (X.filter fun u ↦ c u = i).card = (X.filter fun u ↦ c u = j).card := by
  rfl

/-- An equally colored subset `X : Finset V` is a *rainbow* set under `c : V → Fin k` if every
color appears in `X` exactly once. -/
def IsRainbow {k : ℕ} (c : V → Fin k) (X : Finset V) : Prop :=
  ∀ i : Fin k, (X.filter fun u ↦ c u = i).card = 1

/-- Definitional unfolding of `IsRainbow`. -/
lemma isRainbow_def {k : ℕ} (c : V → Fin k) (X : Finset V) :
    IsRainbow c X = ∀ i : Fin k, (X.filter fun u ↦ c u = i).card = 1 := by
  rfl

/-- Equivalence characterization of `IsRainbow`. -/
@[simp, grind =]
lemma isRainbow_iff {k : ℕ} {c : V → Fin k} {X : Finset V} :
    IsRainbow c X ↔ ∀ i : Fin k, (X.filter fun u ↦ c u = i).card = 1 := by
  rfl

/-- Every rainbow set is equally colored. -/
theorem IsRainbow.isEquallyColored {k : ℕ} {c : V → Fin k} {X : Finset V}
    (hX : IsRainbow c X) : IsEquallyColored c X :=
  fun i j ↦ (hX i).trans (hX j).symm

/-- Every rainbow set under `c : V → Fin k` has cardinality `k`. -/
theorem IsRainbow.card_eq {k : ℕ} {c : V → Fin k} {X : Finset V} (hX : IsRainbow c X) :
    X.card = k := by
  have hsum : ∑ i : Fin k, (X.filter fun u ↦ c u = i).card = X.card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  calc
    X.card = ∑ i : Fin k, (X.filter fun u ↦ c u = i).card := hsum.symm
    _ = ∑ _i : Fin k, 1 := Finset.sum_congr rfl fun i _ ↦ hX i
    _ = k := by simp

/-- A $k$-coloring `c : V → Fin k` of `G` is a *neighborhood-balanced $k$-coloring* (`IsKNBC`) if
every vertex has an equal number of neighbors of each color. -/
def IsKNBC (G : SimpleGraph V) [Fintype V] {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ v : V, ∀ i j : Fin k, colorNeighborCount G c i v = colorNeighborCount G c j v

/-- Definitional unfolding of `IsKNBC`. -/
lemma isKNBC_def (G : SimpleGraph V) [Fintype V] {k : ℕ} (c : V → Fin k) :
    IsKNBC G c =
      (∀ v : V, ∀ i j : Fin k, colorNeighborCount G c i v = colorNeighborCount G c j v) := by
  rfl

/-- Equivalence characterization of `IsKNBC`. -/
@[simp, grind =]
lemma isKNBC_iff (G : SimpleGraph V) [Fintype V] {k : ℕ} {c : V → Fin k} :
    IsKNBC G c ↔
      ∀ v : V, ∀ i j : Fin k, colorNeighborCount G c i v = colorNeighborCount G c j v := by
  rfl

/-- A $k$-coloring is a $k$-NBC iff every open neighborhood `G.neighborFinset v` is equally
colored. -/
theorem isKNBC_iff_isEquallyColored (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (c : V → Fin k) :
    IsKNBC G c ↔ ∀ v : V, IsEquallyColored c (G.neighborFinset v) := by
  rw [isKNBC_iff]
  refine forall_congr' fun v ↦ ?_
  rw [isEquallyColored_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]

/-- A finite simple graph `G` *admits* a neighborhood-balanced $k$-coloring (`AdmitsKNBC G k`) if
there exists `c : V → Fin k` satisfying `IsKNBC G c`. -/
def AdmitsKNBC (G : SimpleGraph V) [Fintype V] (k : ℕ) : Prop :=
  ∃ c : V → Fin k, IsKNBC G c

/-- Definitional unfolding of `AdmitsKNBC`. -/
lemma admitsKNBC_def (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    AdmitsKNBC G k = ∃ c : V → Fin k, IsKNBC G c := by
  rfl

/-- Equivalence characterization of `AdmitsKNBC`. -/
@[grind =]
lemma admitsKNBC_iff (G : SimpleGraph V) [Fintype V] (k : ℕ) :
    AdmitsKNBC G k ↔ ∃ c : V → Fin k, IsKNBC G c := by
  rfl

/-- Equivalence between `IsKNBC G c` (`k = 2`) and
`PaperLib.SimpleGraph.IsNBC G (finTwoEquiv ∘ c)`. -/
theorem isKNBC_two_iff_isNBC (G : SimpleGraph V) [Fintype V] (c : V → Fin 2) :
    IsKNBC G c ↔ PaperLib.SimpleGraph.IsNBC G (fun v ↦ finTwoEquiv (c v)) := by
  classical
  have h0 : ∀ x : Fin 2, (x = 0) ↔ (finTwoEquiv x = false) := fun x ↦ by fin_cases x <;> decide
  have h1 : ∀ x : Fin 2, (x = 1) ↔ (finTwoEquiv x = true) := fun x ↦ by fin_cases x <;> decide
  have hc0 : colorNeighborCount G c 0 =
      PaperLib.SimpleGraph.colorNeighborCount G (fun v ↦ finTwoEquiv (c v)) false := by
    ext v
    rw [colorNeighborCount_eq_card_filter,
      PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter]
    congr 2; ext u
    exact h0 (c u)
  have hc1 : colorNeighborCount G c 1 =
      PaperLib.SimpleGraph.colorNeighborCount G (fun v ↦ finTwoEquiv (c v)) true := by
    ext v
    rw [colorNeighborCount_eq_card_filter,
      PaperLib.SimpleGraph.colorNeighborCount_eq_card_filter]
    congr 2; ext u
    exact h1 (c u)
  rw [isKNBC_iff, PaperLib.SimpleGraph.isNBC_iff]
  constructor
  · intro h v
    rw [← hc1, ← hc0]
    exact h v 1 0
  · intro h v i j
    fin_cases i <;> fin_cases j
    · rfl
    · change colorNeighborCount G c 0 v = colorNeighborCount G c 1 v
      rw [hc0, hc1]; exact (h v).symm
    · change colorNeighborCount G c 1 v = colorNeighborCount G c 0 v
      rw [hc1, hc0]; exact h v
    · rfl

/-- A finite simple graph admits a `2`-NBC iff it satisfies `PaperLib.SimpleGraph.AdmitsNBC`. -/
theorem admitsKNBC_two_iff_admitsNBC (G : SimpleGraph V) [Fintype V] :
    AdmitsKNBC G 2 ↔ PaperLib.SimpleGraph.AdmitsNBC G := by
  rw [admitsKNBC_iff, PaperLib.SimpleGraph.admitsNBC_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨_, (isKNBC_two_iff_isNBC G c).mp hc⟩, fun ⟨b, hb⟩ ↦ ?_⟩
  refine ⟨fun v ↦ finTwoEquiv.symm (b v), (isKNBC_two_iff_isNBC G _).mpr ?_⟩
  simpa using hb

/-- Graph isomorphisms preserve and reflect `IsKNBC` under pushforward of colorings. -/
theorem isKNBC_iso_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} (c : V → Fin k) :
    IsKNBC H (c ∘ e.symm) ↔ IsKNBC G c := by
  rw [isKNBC_def, isKNBC_def]
  refine ⟨fun h v i j ↦ ?_, fun h w i j ↦ ?_⟩
  · simpa [colorNeighborCount_iso_comp e] using h (e v) i j
  · have hw := h (e.symm w) i j
    rw [← colorNeighborCount_iso_comp e, ← colorNeighborCount_iso_comp e] at hw
    simpa using hw

/-- Graph isomorphisms preserve and reflect `AdmitsKNBC`. -/
theorem admitsKNBC_iso_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    AdmitsKNBC G k ↔ AdmitsKNBC H k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (isKNBC_iso_iff e c).mpr hc⟩,
    fun ⟨d, hd⟩ ↦ ⟨d ∘ e, ?_⟩⟩
  have hcomp : ((d ∘ e) ∘ e.symm) = d := by ext w; simp
  exact (isKNBC_iso_iff e (d ∘ e)).mp (by rwa [hcomp])

/-- Cyclic shift of a `Fin k`-coloring by `s : Fin k`. -/
def cyclicShift {k : ℕ} (c : V → Fin k) (s : Fin k) (v : V) : Fin k :=
  c v + s

/-- Definitional unfolding of `cyclicShift`. -/
lemma cyclicShift_def {k : ℕ} (c : V → Fin k) (s : Fin k) :
    cyclicShift c s = fun v ↦ c v + s := by
  rfl

/-- Pointwise evaluation of `cyclicShift`. -/
@[simp]
lemma cyclicShift_apply {k : ℕ} (c : V → Fin k) (s : Fin k) (v : V) :
    cyclicShift c s v = c v + s := by
  rfl

/-- Shifting a coloring by `s` permutes neighbor color counts by `-s`. -/
theorem colorNeighborCount_cyclicShift (G : SimpleGraph V) [Fintype V] {k : ℕ}
    (c : V → Fin k) (s i : Fin k) (v : V) :
    colorNeighborCount G (cyclicShift c s) i v = colorNeighborCount G c (i - s) v := by
  classical
  have : NeZero k := ⟨(Fin.pos i).ne'⟩
  rw [colorNeighborCount_eq_card_filter, colorNeighborCount_eq_card_filter]
  congr 2; ext u
  simp [cyclicShift_apply, eq_sub_iff_add_eq]

/-- Any cyclic shift of a $k$-NBC is again a $k$-NBC (`introduction.tex:35-36`). -/
theorem IsKNBC.cyclicShift {G : SimpleGraph V} [Fintype V] {k : ℕ} {c : V → Fin k}
    (hc : IsKNBC G c) (s : Fin k) : IsKNBC G (cyclicShift c s) := by
  intro v i j
  rw [colorNeighborCount_cyclicShift, colorNeighborCount_cyclicShift]
  exact hc v (i - s) (j - s)

end CoreDefs

/-! ### Section 2: Signed Integer Formulation ($w(v) = 0$) and Discrepancy at $k \ge 3$ -/

section SignedFormulation

variable {V : Type*}

/-- Bijection from `Fin (2 * k + 1)` onto `{-k, ..., 0, ..., k}` (`introduction.tex:32-34`). -/
def oddColorVal {k : ℕ} (i : Fin (2 * k + 1)) : ℤ :=
  (i.1 : ℤ) - k

/-- Definitional unfolding of `oddColorVal`. -/
lemma oddColorVal_def {k : ℕ} (i : Fin (2 * k + 1)) :
    oddColorVal i = (i.1 : ℤ) - k := by
  rfl

/-- Bijection from `Fin (2 * k)` onto `{-k, ..., -1, 1, ..., k}` (`introduction.tex:32-34`). -/
def evenColorVal {k : ℕ} (i : Fin (2 * k)) : ℤ :=
  if i.1 < k then (i.1 : ℤ) - k else (i.1 : ℤ) - k + 1

/-- Definitional unfolding of `evenColorVal`. -/
lemma evenColorVal_def {k : ℕ} (i : Fin (2 * k)) :
    evenColorVal i = if i.1 < k then (i.1 : ℤ) - k else (i.1 : ℤ) - k + 1 := by
  rfl

private lemma sum_oddColorVal (k : ℕ) : ∑ i : Fin (2 * k + 1), oddColorVal i = 0 := by
  let revEquiv : Fin (2 * k + 1) ≃ Fin (2 * k + 1) :=
    ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev : ∑ i : Fin (2 * k + 1), oddColorVal i.rev = ∑ i : Fin (2 * k + 1), oddColorVal i :=
    Fintype.sum_equiv revEquiv _ _ (fun _ ↦ rfl)
  have hpair : ∀ i : Fin (2 * k + 1), oddColorVal i + oddColorVal i.rev = 0 := by
    intro i
    simp only [oddColorVal_def, Fin.val_rev]
    omega
  have h2 : (∑ i : Fin (2 * k + 1), oddColorVal i) +
      (∑ i : Fin (2 * k + 1), oddColorVal i.rev) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ hpair i
  omega

private lemma sum_evenColorVal (k : ℕ) : ∑ i : Fin (2 * k), evenColorVal i = 0 := by
  let revEquiv : Fin (2 * k) ≃ Fin (2 * k) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev : ∑ i : Fin (2 * k), evenColorVal i.rev = ∑ i : Fin (2 * k), evenColorVal i :=
    Fintype.sum_equiv revEquiv _ _ (fun _ ↦ rfl)
  have hpair : ∀ i : Fin (2 * k), evenColorVal i + evenColorVal i.rev = 0 := by
    intro i
    simp only [evenColorVal_def, Fin.val_rev]
    split_ifs <;> omega
  have h2 : (∑ i : Fin (2 * k), evenColorVal i) +
      (∑ i : Fin (2 * k), evenColorVal i.rev) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ hpair i
  omega

/-- Signed neighbor sum $w(v) = \sum_{u \in N(v)} c(u)$ for a $(2k+1)$-coloring mapped into
`{-k, ..., 0, ..., k}`. -/
noncomputable def oddSignedSum (G : SimpleGraph V) [Fintype V] {k : ℕ}
    (c : V → Fin (2 * k + 1)) (v : V) : ℤ :=
  let _ := Classical.decRel G.Adj
  ∑ u ∈ G.neighborFinset v, oddColorVal (c u)

/-- Signed neighbor sum $w(v) = \sum_{u \in N(v)} c(u)$ for a $2k$-coloring mapped into
`{-k, ..., -1, 1, ..., k}`. -/
noncomputable def evenSignedSum (G : SimpleGraph V) [Fintype V] {k : ℕ}
    (c : V → Fin (2 * k)) (v : V) : ℤ :=
  let _ := Classical.decRel G.Adj
  ∑ u ∈ G.neighborFinset v, evenColorVal (c u)

private lemma sum_neighbor_weight (G : SimpleGraph V) [Fintype V] {m : ℕ}
    (c : V → Fin m) (w : Fin m → ℤ) (v : V) :
    (let _ := Classical.decRel G.Adj; ∑ u ∈ G.neighborFinset v, w (c u)) =
      ∑ i : Fin m, (colorNeighborCount G c i v : ℤ) * w i := by
  classical
  let _ := Classical.decRel G.Adj
  have hfib : ∑ u ∈ G.neighborFinset v, w (c u) =
      ∑ i : Fin m, ∑ _u ∈ (G.neighborFinset v).filter (fun u ↦ c u = i), w i := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := G.neighborFinset v)
      (t := (Finset.univ : Finset (Fin m))) (g := c) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    rw [(Finset.mem_filter.mp hu).2]
  rw [hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, colorNeighborCount_eq_card_filter]

/-- Under any neighborhood-balanced $(2k+1)$-coloring, every vertex satisfies `oddSignedSum = 0`. -/
theorem oddSignedSum_eq_zero_of_isKNBC (G : SimpleGraph V) [Fintype V] {k : ℕ}
    {c : V → Fin (2 * k + 1)} (hc : IsKNBC G c) (v : V) :
    oddSignedSum G c v = 0 := by
  rw [oddSignedSum, sum_neighbor_weight]
  have hconst : ∀ i : Fin (2 * k + 1),
      colorNeighborCount G c i v = colorNeighborCount G c 0 v :=
    fun i ↦ hc v i 0
  simp_rw [hconst, ← Finset.mul_sum, sum_oddColorVal, mul_zero]

/-- Under any neighborhood-balanced $2k$-coloring, every vertex satisfies `evenSignedSum = 0`. -/
theorem evenSignedSum_eq_zero_of_isKNBC (G : SimpleGraph V) [Fintype V] {k : ℕ}
    {c : V → Fin (2 * k)} (hc : IsKNBC G c) (v : V) :
    evenSignedSum G c v = 0 := by
  by_cases hk : k = 0
  · subst hk
    exact (c v).elim0
  · rw [evenSignedSum, sum_neighbor_weight]
    let z : Fin (2 * k) := ⟨0, by omega⟩
    have hconst : ∀ i : Fin (2 * k),
        colorNeighborCount G c i v = colorNeighborCount G c z v :=
      fun i ↦ hc v i z
    simp_rw [hconst, ← Finset.mul_sum, sum_evenColorVal, mul_zero]

/-- For $k = 2$ (using `Fin (2 * 1)`), a coloring is a $2$-NBC if and only if
`evenSignedSum G c v = 0` for all `v`. -/
theorem isKNBC_two_iff_evenSignedSum_eq_zero (G : SimpleGraph V) [Fintype V]
    (c : V → Fin (2 * 1)) :
    IsKNBC G c ↔ ∀ v : V, evenSignedSum G c v = 0 := by
  refine ⟨fun hc v ↦ evenSignedSum_eq_zero_of_isKNBC G hc v, fun hw v i j ↦ ?_⟩
  have hv := hw v
  rw [evenSignedSum, sum_neighbor_weight, Fin.sum_univ_two] at hv
  have h0 : evenColorVal (0 : Fin (2 * 1)) = -1 := by simp [evenColorVal_def]
  have h1 : evenColorVal (1 : Fin (2 * 1)) = 1 := by simp [evenColorVal_def]
  change (colorNeighborCount G c 0 v : ℤ) * evenColorVal 0 +
      (colorNeighborCount G c 1 v : ℤ) * evenColorVal 1 = 0 at hv
  rw [h0, h1] at hv
  fin_cases i <;> fin_cases j
  · rfl
  · change colorNeighborCount G c 0 v = colorNeighborCount G c 1 v; omega
  · change colorNeighborCount G c 1 v = colorNeighborCount G c 0 v; omega
  · rfl

private lemma k22_neighborFinset_inl (i : Fin 2) :
    let _ := Classical.decRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj
    (completeBipartiteGraph (Fin 2) (Fin 2)).neighborFinset (.inl i) = {.inr 0, .inr 1} := by
  ext w
  rcases w with a | b
  · simp [SimpleGraph.mem_neighborFinset]
  · simp only [SimpleGraph.mem_neighborFinset, completeBipartiteGraph_adj, Sum.isLeft_inl,
      Sum.isRight_inr, and_self, Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr, or_false,
      Fin.isValue, Finset.mem_insert, Sum.inr.injEq, Finset.mem_singleton, true_iff]
    fin_cases b <;> simp

private lemma k22_neighborFinset_inr (i : Fin 2) :
    let _ := Classical.decRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj
    (completeBipartiteGraph (Fin 2) (Fin 2)).neighborFinset (.inr i) = {.inl 0, .inl 1} := by
  ext w
  rcases w with a | b
  · simp only [SimpleGraph.mem_neighborFinset, completeBipartiteGraph_adj, Sum.isLeft_inr,
      Bool.false_eq_true, Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true,
      Fin.isValue, Finset.mem_insert, Sum.inl.injEq, Finset.mem_singleton, true_iff]
    fin_cases a <;> simp
  · simp [SimpleGraph.mem_neighborFinset]

/-- Counterexample showing `oddSignedSum = 0` is insufficient for $k = 3$
(`introduction.tex:32-34`): on $K_{2,2}$, coloring one vertex of each part `2` (`+1`) and the
other `0` (`-1`) gives `oddSignedSum = 0` everywhere, while $K_{2,2}$ admits no $3$-NBC. -/
theorem signedSum_zero_not_sufficient_three :
    let G := completeBipartiteGraph (Fin 2) (Fin 2)
    ∃ c : Fin 2 ⊕ Fin 2 → Fin (2 * 1 + 1),
      (∀ v, oddSignedSum G c v = 0) ∧ ¬ IsKNBC G c ∧ ¬ AdmitsKNBC G 3 := by
  classical
  dsimp only
  let c : Fin 2 ⊕ Fin 2 → Fin 3 := fun
    | .inl 0 => 2
    | .inl 1 => 0
    | .inr 0 => 2
    | .inr 1 => 0
  have h20 : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1 := by decide
  have h21 : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ .inl 1 := by decide
  refine ⟨c, ?_, ?_, ?_⟩
  · intro v
    rw [oddSignedSum]
    rcases v with i | j
    · rw [k22_neighborFinset_inl i, Finset.sum_pair h20]
      simp [c, oddColorVal_def]
    · rw [k22_neighborFinset_inr j, Finset.sum_pair h21]
      simp [c, oddColorVal_def]
  · intro hc
    have h01 := hc (.inl 0) 2 1
    have hc2 : colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c 2 (.inl 0) = 1 := by
      rw [colorNeighborCount_eq_card_filter, k22_neighborFinset_inl]
      simp [Finset.filter_insert, Finset.filter_singleton, c]
    have hc1 : colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c 1 (.inl 0) = 0 := by
      rw [colorNeighborCount_eq_card_filter, k22_neighborFinset_inl]
      simp [Finset.filter_insert, Finset.filter_singleton, c]
    omega
  · rintro ⟨c', hc'⟩
    have hdeg : (completeBipartiteGraph (Fin 2) (Fin 2)).degree (.inl 0) = 2 := by
      rw [← (completeBipartiteGraph (Fin 2) (Fin 2)).card_neighborFinset_eq_degree,
        k22_neighborFinset_inl, Finset.card_pair h20]
    have hsum := sum_colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' (.inl 0)
    rw [hdeg, Fin.sum_univ_three] at hsum
    have h1 := hc' (.inl 0) 0 1
    have h2 := hc' (.inl 0) 0 2
    change colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' 0 (.inl 0) +
      colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' 1 (.inl 0) +
      colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' 2 (.inl 0) = 2 at hsum
    omega

/-- Counterexample showing `evenSignedSum = 0` is insufficient for $k = 4$
(`introduction.tex:32-34`): on $K_{2,2}$, coloring vertices `+1` and `-1` in each part gives
`evenSignedSum = 0` everywhere, while $K_{2,2}$ admits no $4$-NBC. -/
theorem signedSum_zero_not_sufficient_four :
    let G := completeBipartiteGraph (Fin 2) (Fin 2)
    ∃ c : Fin 2 ⊕ Fin 2 → Fin (2 * 2),
      (∀ v, evenSignedSum G c v = 0) ∧ ¬ IsKNBC G c ∧ ¬ AdmitsKNBC G 4 := by
  classical
  dsimp only
  let c : Fin 2 ⊕ Fin 2 → Fin 4 := fun
    | .inl 0 => 2
    | .inl 1 => 1
    | .inr 0 => 2
    | .inr 1 => 1
  have h20 : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ .inr 1 := by decide
  have h21 : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ .inl 1 := by decide
  refine ⟨c, ?_, ?_, ?_⟩
  · intro v
    rw [evenSignedSum]
    rcases v with i | j
    · rw [k22_neighborFinset_inl i, Finset.sum_pair h20]
      simp [c, evenColorVal_def]
    · rw [k22_neighborFinset_inr j, Finset.sum_pair h21]
      simp [c, evenColorVal_def]
  · intro hc
    have h20c := hc (.inl 0) 2 0
    have hc2 : colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c 2 (.inl 0) = 1 := by
      rw [colorNeighborCount_eq_card_filter, k22_neighborFinset_inl]
      simp [Finset.filter_insert, Finset.filter_singleton, c]
    have hc0 : colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c 0 (.inl 0) = 0 := by
      rw [colorNeighborCount_eq_card_filter, k22_neighborFinset_inl]
      simp [Finset.filter_insert, Finset.filter_singleton, c]
    omega
  · rintro ⟨c', hc'⟩
    have hdeg : (completeBipartiteGraph (Fin 2) (Fin 2)).degree (.inl 0) = 2 := by
      rw [← (completeBipartiteGraph (Fin 2) (Fin 2)).card_neighborFinset_eq_degree,
        k22_neighborFinset_inl, Finset.card_pair h20]
    have hsum := sum_colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' (.inl 0)
    rw [hdeg, Fin.sum_univ_four] at hsum
    have h1 := hc' (.inl 0) 0 1
    have h2 := hc' (.inl 0) 0 2
    have h3 := hc' (.inl 0) 0 3
    change colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' 0 (.inl 0) +
      colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' 1 (.inl 0) +
      colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' 2 (.inl 0) +
      colorNeighborCount (completeBipartiteGraph (Fin 2) (Fin 2)) c' 3 (.inl 0) = 2 at hsum
    omega

end SignedFormulation

/-! ### Section 3: Necessary Conditions, Order Bounds, and Divisor Reduction -/

section NecessaryConditions

variable {V : Type*}

/-- Each color appears `G.degree v / k` times among neighbors of `v` in a $k$-NBC. -/
theorem mul_colorNeighborCount_eq_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} {c : V → Fin k} (hc : IsKNBC G c) (v : V) (i : Fin k) :
    k * colorNeighborCount G c i v = G.degree v := by
  have hsum := sum_colorNeighborCount G c v
  have heq : ∀ j : Fin k, colorNeighborCount G c j v = colorNeighborCount G c i v :=
    fun j ↦ hc v j i
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

/-- Lemma: if `c : V → Fin k` is a $k$-NBC of `G`, then `k ∣ G.degree v` for
every vertex `v`. -/
theorem isKNBC_dvd_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    {c : V → Fin k} (hc : IsKNBC G c) (v : V) : k ∣ G.degree v :=
  ⟨colorNeighborCount G c (c v) v, (mul_colorNeighborCount_eq_degree hc v (c v)).symm⟩

/-- Lemma: if `G` admits a $k$-NBC, then `k ∣ G.degree v` for every `v`. -/
theorem admitsKNBC_dvd_degree {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hG : AdmitsKNBC G k) (v : V) : k ∣ G.degree v :=
  let ⟨_, hc⟩ := hG
  isKNBC_dvd_degree hc v

/-- The color class $V_i^c = \{v \in V \mid c(v) = i\}$ as a `Finset V`. -/
def colorClassFinset [Fintype V] {k : ℕ} (c : V → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter fun v ↦ c v = i

/-- Definitional unfolding of `colorClassFinset`. -/
lemma colorClassFinset_def [Fintype V] {k : ℕ} (c : V → Fin k) (i : Fin k) :
    colorClassFinset c i = Finset.univ.filter fun v ↦ c v = i := by
  rfl

/-- Membership characterization for `colorClassFinset`. -/
@[simp, grind =]
lemma mem_colorClassFinset [Fintype V] {k : ℕ} {c : V → Fin k} {i : Fin k} {v : V} :
    v ∈ colorClassFinset c i ↔ c v = i := by
  simp [colorClassFinset_def]

/-- Cardinality $|V_i^c|$ of color class `i`. -/
def colorVertexCount [Fintype V] {k : ℕ} (c : V → Fin k) (i : Fin k) : ℕ :=
  (colorClassFinset c i).card

/-- Definitional unfolding of `colorVertexCount`. -/
lemma colorVertexCount_def [Fintype V] {k : ℕ} (c : V → Fin k) (i : Fin k) :
    colorVertexCount c i = (colorClassFinset c i).card := by
  rfl

/-- The sizes of the $k$ color classes sum to `Fintype.card V`. -/
theorem sum_colorVertexCount [Fintype V] {k : ℕ} (c : V → Fin k) :
    ∑ i : Fin k, colorVertexCount c i = Fintype.card V := by
  simp_rw [colorVertexCount_def, colorClassFinset_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

/-- In a nonempty graph without isolated vertices admitting a $k$-NBC `c`, every color class
`V_i` has at least `2` vertices (`necessary_conditions.tex:9-13`). -/
theorem two_le_colorVertexCount_of_no_isolated {G : SimpleGraph V} [Fintype V] [Nonempty V]
    (hiso : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} {c : V → Fin k} (hc : IsKNBC G c) (i : Fin k) :
    2 ≤ colorVertexCount c i := by
  classical
  have hex_adj : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    by_contra h
    push Not at h
    exact hiso v h
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hw₀⟩ := hex_adj v₀
  have hpos_i : 0 < colorNeighborCount G c i v₀ := by
    rw [hc v₀ i (c w₀), colorNeighborCount_eq_card_filter, Finset.card_pos]
    exact ⟨w₀, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v₀ w₀).mpr hw₀, rfl⟩⟩
  rw [colorNeighborCount_eq_card_filter, Finset.card_pos] at hpos_i
  obtain ⟨u, hu⟩ := hpos_i
  have hcu : c u = i := (Finset.mem_filter.mp hu).2
  obtain ⟨wu, hwu⟩ := hex_adj u
  have hpos_ui : 0 < colorNeighborCount G c i u := by
    rw [hc u i (c wu), colorNeighborCount_eq_card_filter, Finset.card_pos]
    exact ⟨wu, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u wu).mpr hwu, rfl⟩⟩
  rw [colorNeighborCount_eq_card_filter, Finset.card_pos] at hpos_ui
  obtain ⟨u', hu'⟩ := hpos_ui
  have hadj : G.Adj u u' := (G.mem_neighborFinset u u').mp (Finset.mem_filter.mp hu').1
  have hcu' : c u' = i := (Finset.mem_filter.mp hu').2
  have hne : u ≠ u' := G.ne_of_adj hadj
  have hsub : {u, u'} ⊆ colorClassFinset c i := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hcu, hcu']
  calc
    2 = ({u, u'} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ (colorClassFinset c i).card := Finset.card_le_card hsub
    _ = colorVertexCount c i := rfl

/-- Lemma: if `G` is a nonempty $k$-NBC graph without isolated
vertices, then `2 * k ≤ Fintype.card V`. -/
theorem two_mul_le_card_of_admitsKNBC {G : SimpleGraph V} [Fintype V] [Nonempty V]
    (hiso : ∀ v : V, ¬ G.IsIsolated v) {k : ℕ} (hG : AdmitsKNBC G k) :
    2 * k ≤ Fintype.card V := by
  obtain ⟨c, hc⟩ := hG
  calc
    2 * k = ∑ _i : Fin k, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin k, colorVertexCount c i :=
      Finset.sum_le_sum fun i _ ↦ two_le_colorVertexCount_of_no_isolated hiso hc i
    _ = Fintype.card V := sum_colorVertexCount c

/-- Divisor lemma (`necessary_conditions.tex:21-23`): reducing a $k$-NBC modulo a positive divisor
`p ∣ k` yields a $p$-NBC. -/
theorem isKNBC_mod_of_dvd {G : SimpleGraph V} [Fintype V] {k p : ℕ} (hp : 0 < p) (hpk : p ∣ k)
    {c : V → Fin k} (hc : IsKNBC G c) :
    IsKNBC G (fun v ↦ ⟨(c v).1 % p, Nat.mod_lt _ hp⟩) := by
  classical
  obtain ⟨q, rfl⟩ := hpk
  let c' : V → Fin p := fun v ↦ ⟨(c v).1 % p, Nat.mod_lt _ hp⟩
  have hcount : ∀ (v : V) (r : Fin p),
      colorNeighborCount G c' r v =
        ∑ t : Fin q, colorNeighborCount G c ⟨r.1 + t.1 * p, by nlinarith [r.2, t.2]⟩ v := by
    intro v r
    rw [colorNeighborCount_eq_card_filter]
    have hflt : (G.neighborFinset v).filter (fun u ↦ c' u = r) =
        (Finset.univ : Finset (Fin q)).biUnion (fun t ↦
          (G.neighborFinset v).filter (fun u ↦
            c u = ⟨r.1 + t.1 * p, by nlinarith [r.2, t.2]⟩)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.ext_iff, c']
      constructor
      · intro ⟨huv, hmod⟩
        refine ⟨⟨(c u).1 / p, Nat.div_lt_of_lt_mul (c u).2⟩, huv, ?_⟩
        dsimp only
        calc
          (c u).1 = p * ((c u).1 / p) + (c u).1 % p := (Nat.div_add_mod (c u).1 p).symm
          _ = r.1 + ((c u).1 / p) * p := by rw [hmod, Nat.mul_comm, add_comm]
      · rintro ⟨t, huv, hval⟩
        refine ⟨huv, ?_⟩
        rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    rw [hflt, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun t _ ↦ (colorNeighborCount_eq_card_filter G c _ v).symm
    · intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      have e1 := (Finset.mem_filter.mp hu1).2
      have e2 := (Finset.mem_filter.mp hu2).2
      have hval := congrArg Fin.val (e1.symm.trans e2)
      dsimp only at hval
      have heq : t₁.1 = t₂.1 := by nlinarith
      exact hne (Fin.ext heq)
  intro v r₁ r₂
  rw [hcount v r₁, hcount v r₂]
  refine Finset.sum_congr rfl fun t _ ↦ hc v _ _

/-- Divisor lemma (`necessary_conditions.tex:21-23`): if `G` admits a $k$-NBC and `0 < p` divides
`k`, then `G` admits a $p$-NBC. -/
theorem admitsKNBC_of_dvd {G : SimpleGraph V} [Fintype V] {k p : ℕ} (hp : 0 < p) (hpk : p ∣ k)
    (hG : AdmitsKNBC G k) : AdmitsKNBC G p :=
  let ⟨_, hc⟩ := hG
  ⟨_, isKNBC_mod_of_dvd hp hpk hc⟩

end NecessaryConditions

/-! ### Section 4: Edge-Distribution Identities and Regular-Graph Corollaries -/

section EdgeDistribution

variable {V : Type*}

/-- Number of edges of `G` with one endpoint colored `i` and the other colored `j`. When
`i = j`, this equals `sameColorEdgeCount G c i`. -/
noncomputable def crossEdgeCount (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (i j : Fin k) : ℕ :=
  (G.edgeSet ∩ {e | ∃ u v : V, e = s(u, v) ∧ c u = i ∧ c v = j}).ncard

/-- Definitional unfolding of `crossEdgeCount`. -/
lemma crossEdgeCount_def (G : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (i j : Fin k) :
    crossEdgeCount G c i j =
      (G.edgeSet ∩ {e | ∃ u v : V, e = s(u, v) ∧ c u = i ∧ c v = j}).ncard := by
  rfl

/-- Number of edges of `G` with both endpoints colored `i`. -/
noncomputable def sameColorEdgeCount (G : SimpleGraph V) {k : ℕ}
    (c : V → Fin k) (i : Fin k) : ℕ :=
  crossEdgeCount G c i i

/-- Definitional unfolding of `sameColorEdgeCount`. -/
lemma sameColorEdgeCount_def (G : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (i : Fin k) :
    sameColorEdgeCount G c i = crossEdgeCount G c i i := by
  rfl

/-- Symmetry of `crossEdgeCount` in the two colors. -/
theorem crossEdgeCount_comm (G : SimpleGraph V) {k : ℕ} (c : V → Fin k)
    (i j : Fin k) : crossEdgeCount G c i j = crossEdgeCount G c j i := by
  simp only [crossEdgeCount_def]
  congr 2; ext e
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨u, v, rfl, hcu, hcv⟩
    exact ⟨v, u, Sym2.eq_swap, hcv, hcu⟩
  · rintro ⟨u, v, rfl, hcu, hcv⟩
    exact ⟨v, u, Sym2.eq_swap, hcv, hcu⟩

private lemma crossEdgeCount_eq_sum_of_ne (G : SimpleGraph V) [Fintype V]
    {k : ℕ} (c : V → Fin k) {i j : Fin k} (hij : i ≠ j) :
    crossEdgeCount G c i j = ∑ u ∈ colorClassFinset c i, colorNeighborCount G c j u := by
  classical
  let E := G.edgeFinset.filter fun e ↦ ∃ u v : V, e = s(u, v) ∧ c u = i ∧ c v = j
  let P := (colorClassFinset c i ×ˢ colorClassFinset c j).filter fun p ↦ G.Adj p.1 p.2
  have hncard : crossEdgeCount G c i j = E.card := by
    rw [crossEdgeCount_def, Set.ncard_eq_toFinset_card']
    congr 1; ext e
    simp [E]
  have hbij : P.card = E.card := by
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_colorClassFinset, P] at hp
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, E]
      exact ⟨hp.2, u, v, rfl, hp.1.1, hp.1.2⟩
    · rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, mem_colorClassFinset, P] at h1 h2
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (hij (h1.1.1.symm.trans h2.1.2))
    · intro e he
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, E] at he
      rcases he with ⟨heG, u, v, rfl, hcu, hcv⟩
      exact ⟨(u, v), by simp [P, hcu, hcv, G.mem_edgeSet.mp heG], rfl⟩
  have hsumP : P.card = ∑ u ∈ colorClassFinset c i, colorNeighborCount G c j u := by
    let S := (colorClassFinset c i).sigma (fun u ↦ (G.neighborFinset u).filter fun v ↦ c v = j)
    have hPS : P.card = S.card := by
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product, mem_colorClassFinset, P] at hp
        simp only [Finset.mem_sigma, mem_colorClassFinset, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset, S]
        exact ⟨hp.1.1, hp.2, hp.1.2⟩
      · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
        cases heq
        rfl
      · rintro ⟨u, v⟩ hs
        simp only [Finset.mem_sigma, mem_colorClassFinset, Finset.mem_filter,
          SimpleGraph.mem_neighborFinset, S] at hs
        exact ⟨(u, v), by simp [P, hs.1, hs.2.1, hs.2.2], rfl⟩
    rw [hPS, Finset.card_sigma]
    refine Finset.sum_congr rfl fun u _ ↦ (colorNeighborCount_eq_card_filter G c j u).symm
  rw [hncard, ← hbij, hsumP]

private lemma two_mul_sameColorEdgeCount_eq_sum (G : SimpleGraph V) [Fintype V]
    {k : ℕ} (c : V → Fin k) (i : Fin k) :
    2 * sameColorEdgeCount G c i = ∑ u ∈ colorClassFinset c i, colorNeighborCount G c i u := by
  classical
  let H := G.induce {v | c v = i}
  have hncard : sameColorEdgeCount G c i = H.edgeFinset.card := by
    rw [sameColorEdgeCount_def, crossEdgeCount_def, Set.ncard_eq_toFinset_card']
    symm
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      simp only [SimpleGraph.mem_edgeFinset, H] at he
      induction e using Sym2.ind with
      | _ u v =>
        change s(u.1, v.1) ∈
          (G.edgeSet ∩ {e | ∃ u v : V, e = s(u, v) ∧ c u = i ∧ c v = i}).toFinset
        simp only [Set.mem_toFinset, Set.mem_inter_iff, SimpleGraph.mem_edgeSet, Set.mem_ofPred_eq]
        exact ⟨he, u.1, v.1, rfl, u.2, v.2⟩
    · intro e₁ _ e₂ _ heq
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c' d =>
          change s(a.1, b.1) = s(c'.1, d.1) at heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
    · intro e he
      simp only [Set.mem_toFinset, Set.mem_inter_iff, Set.mem_ofPred_eq] at he
      rcases he with ⟨heG, u, v, rfl, hcu, hcv⟩
      exact ⟨s(⟨u, hcu⟩, ⟨v, hcv⟩), by simp [H, G.mem_edgeSet.mp heG], rfl⟩
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hdegsum : ∑ x : {v | c v = i}, H.degree x =
      ∑ u ∈ colorClassFinset c i, colorNeighborCount G c i u := by
    have hpt : ∀ x : {v | c v = i}, H.degree x = colorNeighborCount G c i x.1 := by
      intro x
      rw [← H.card_neighborFinset_eq_degree, colorNeighborCount_eq_card_filter]
      refine Finset.card_bij (fun y _ ↦ y.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro y hy
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, H] at hy
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨hy, y.2⟩
      · intro u hu
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
        exact ⟨⟨u, hu.2⟩, by simp [H, hu.1], rfl⟩
    simp_rw [hpt]
    symm
    refine Finset.sum_bij (fun (u : V) hu ↦ ⟨u, (mem_colorClassFinset).mp hu⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x _ ↦ ⟨x.1, mem_colorClassFinset.mpr x.2, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
  rw [hncard, ← hhand, hdegsum]

private lemma sum_degree_colorClass_eq_k_mul_cross (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} {c : V → Fin k} (hc : IsKNBC G c) {i j : Fin k} (hij : i ≠ j) :
    ∑ u ∈ colorClassFinset c i, G.degree u = k * crossEdgeCount G c i j := by
  have hdeg : ∀ u, G.degree u = k * colorNeighborCount G c j u :=
    fun u ↦ (mul_colorNeighborCount_eq_degree hc u j).symm
  simp_rw [hdeg, ← Finset.mul_sum, ← crossEdgeCount_eq_sum_of_ne G c hij]

/-- Theorem: for any $k$-NBC `c` of `G` and any `i ≠ j`,
$k^2 |E(V_i, V_j)| = 2 |E(G)|$. -/
theorem mul_sq_crossEdgeCount_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    {c : V → Fin k} (hc : IsKNBC G c) {i j : Fin k} (hij : i ≠ j) :
    k ^ 2 * crossEdgeCount G c i j = 2 * G.edgeFinset.card := by
  classical
  have h2E : 2 * G.edgeFinset.card = ∑ r : Fin k, ∑ u ∈ colorClassFinset c r, G.degree u := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    symm
    rw [← Finset.sum_biUnion (fun a _ b _ hab ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro u hu1 hu2
      exact hab ((mem_colorClassFinset.mp hu1).symm.trans (mem_colorClassFinset.mp hu2)))]
    congr 1
    ext u
    simp
  have hall : ∀ r : Fin k, ∑ u ∈ colorClassFinset c r, G.degree u =
      k * crossEdgeCount G c i j := by
    intro r
    by_cases hri : r = i
    · subst hri; exact sum_degree_colorClass_eq_k_mul_cross G hc hij
    · calc
        ∑ u ∈ colorClassFinset c r, G.degree u = k * crossEdgeCount G c r i :=
          sum_degree_colorClass_eq_k_mul_cross G hc hri
        _ = k * crossEdgeCount G c i r := by rw [crossEdgeCount_comm]
        _ = ∑ u ∈ colorClassFinset c i, G.degree u :=
          (sum_degree_colorClass_eq_k_mul_cross G hc (Ne.symm hri)).symm
        _ = k * crossEdgeCount G c i j := sum_degree_colorClass_eq_k_mul_cross G hc hij
  rw [h2E]
  simp_rw [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Theorem: for any $k$-NBC `c` of `G` and any color `i`,
$k^2 |E(V_i, V_i)| = |E(G)|$. -/
theorem mul_sq_sameColorEdgeCount_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    {c : V → Fin k} (hc : IsKNBC G c) (i : Fin k) :
    k ^ 2 * sameColorEdgeCount G c i = G.edgeFinset.card := by
  have hk_pos : 0 < k := Fin.pos i
  by_cases hk1 : k = 1
  · subst hk1
    have h2 : 2 * sameColorEdgeCount G c i = 2 * G.edgeFinset.card := by
      rw [two_mul_sameColorEdgeCount_eq_sum, ← G.sum_degrees_eq_twice_card_edges]
      have hsub : colorClassFinset c i = Finset.univ := by
        ext u; simp [Subsingleton.elim (c u) i]
      have hpt : ∀ u : V, colorNeighborCount G c i u = G.degree u := fun u ↦ by
        have h := sum_colorNeighborCount G c u
        rwa [Fin.sum_univ_one, Subsingleton.elim (0 : Fin 1) i] at h
      simp_rw [hsub, hpt]
    simp only [one_pow, one_mul]
    omega
  · have hk2 : 2 ≤ k := by omega
    let j : Fin k := if i.1 = 0 then ⟨1, hk2⟩ else ⟨0, hk_pos⟩
    have hij : i ≠ j := by
      dsimp only [j]
      split_ifs with hi0
      · exact Fin.ne_of_val_ne (by dsimp; omega)
      · exact Fin.ne_of_val_ne (by dsimp; omega)
    have hsum_eq : ∑ u ∈ colorClassFinset c i, colorNeighborCount G c i u =
        ∑ u ∈ colorClassFinset c i, colorNeighborCount G c j u :=
      Finset.sum_congr rfl fun u _ ↦ hc u i j
    have h2same : 2 * sameColorEdgeCount G c i = crossEdgeCount G c i j := by
      rw [two_mul_sameColorEdgeCount_eq_sum, hsum_eq, ← crossEdgeCount_eq_sum_of_ne G c hij]
    have hcross := mul_sq_crossEdgeCount_eq hc hij
    rw [← h2same] at hcross
    have hmul : 2 * (k ^ 2 * sameColorEdgeCount G c i) = 2 * G.edgeFinset.card := by
      linarith
    exact Nat.mul_left_cancel (by decide : 0 < 2) hmul

/-- Rational form of `mul_sq_crossEdgeCount_eq`. -/
theorem crossEdgeCount_rat_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    {c : V → Fin k} (hc : IsKNBC G c) {i j : Fin k} (hij : i ≠ j) :
    (crossEdgeCount G c i j : ℚ) = 2 * (G.edgeFinset.card : ℚ) / (k : ℚ) ^ 2 := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  have hnat := congrArg (Nat.cast (R := ℚ)) (mul_sq_crossEdgeCount_eq hc hij)
  push_cast at hnat
  field_simp
  linarith

/-- Rational form of `mul_sq_sameColorEdgeCount_eq`. -/
theorem sameColorEdgeCount_rat_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    {c : V → Fin k} (hc : IsKNBC G c) (i : Fin k) :
    (sameColorEdgeCount G c i : ℚ) = (G.edgeFinset.card : ℚ) / (k : ℚ) ^ 2 := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  have hnat := congrArg (Nat.cast (R := ℚ)) (mul_sq_sameColorEdgeCount_eq hc i)
  push_cast at hnat
  field_simp
  linarith

/-- Counterexample showing `th: regular graphs necessary condition` and `order and size condition`
(`necessary_conditions.tex:67-82`) fail at `r = 0`: the `0`-regular edgeless graph on `3` vertices
admits a `2`-NBC with unequal color class sizes `2 ≠ 1` and `2 ∤ 3`. -/
theorem regular_zero_unequal_classes_counterexample :
    let G : SimpleGraph (Fin 3) := ⊥
    G.IsRegularOfDegree 0 ∧ ∃ c : Fin 3 → Fin 2, IsKNBC G c ∧
      colorVertexCount c 0 ≠ colorVertexCount c 1 ∧ ¬ (2 ∣ Fintype.card (Fin 3)) := by
  refine ⟨fun v ↦ by rw [← SimpleGraph.card_neighborFinset_eq_degree]; simp,
    ![0, 0, 1], ?_, ?_, by decide⟩
  · intro v i j
    simp [colorNeighborCount_eq_card_filter]
  · decide

/-- Literal counterexample for `order and size condition` (`necessary_conditions.tex:80-82`) at
`r = 0`. -/
theorem regular_zero_order_counterexample :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsRegularOfDegree 0 ∧ AdmitsKNBC G 2 ∧ ¬ (2 ∣ Fintype.card V) := by
  refine ⟨Fin 3, inferInstance, ⊥, inferInstance,
    fun v ↦ by rw [← SimpleGraph.card_neighborFinset_eq_degree]; simp,
    ⟨![0, 0, 1], fun v _ _ ↦ ?_⟩, by decide⟩
  simp [colorNeighborCount_eq_card_filter]

/-- Repaired Corollary (`\label{th: regular graphs necessary condition}` with `0 < r`): in an
`r`-regular (`0 < r`) graph admitting a $k$-NBC `c`, all color classes have the same size. -/
theorem colorVertexCount_eq_of_regular {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (hreg : G.IsRegularOfDegree r) {k : ℕ} {c : V → Fin k}
    (hc : IsKNBC G c) (i j : Fin k) :
    colorVertexCount c i = colorVertexCount c j := by
  by_cases hij : i = j
  · subst hij; rfl
  · have hsum_i := sum_degree_colorClass_eq_k_mul_cross G hc hij
    have hsum_j := sum_degree_colorClass_eq_k_mul_cross G hc (Ne.symm hij)
    rw [crossEdgeCount_comm] at hsum_j
    have hi : ∑ u ∈ colorClassFinset c i, G.degree u = colorVertexCount c i * r := by
      rw [Finset.sum_congr rfl fun u _ ↦ hreg u, Finset.sum_const, smul_eq_mul,
        colorVertexCount_def]
    have hj : ∑ u ∈ colorClassFinset c j, G.degree u = colorVertexCount c j * r := by
      rw [Finset.sum_congr rfl fun u _ ↦ hreg u, Finset.sum_const, smul_eq_mul,
        colorVertexCount_def]
    have heq : colorVertexCount c i * r = colorVertexCount c j * r := by
      rw [← hi, ← hj, hsum_i, hsum_j]
    exact Nat.eq_of_mul_eq_mul_right hr heq

/-- Repaired Corollary (`\label{th: regular graphs necessary condition}` with `0 < r`):
$k |V_i| = |V(G)|$. -/
theorem mul_colorVertexCount_eq_card_of_regular {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r) (hreg : G.IsRegularOfDegree r) {k : ℕ}
    {c : V → Fin k} (hc : IsKNBC G c) (i : Fin k) :
    k * colorVertexCount c i = Fintype.card V := by
  have hsum := sum_colorVertexCount c
  have heq : ∀ j : Fin k, colorVertexCount c j = colorVertexCount c i :=
    fun j ↦ colorVertexCount_eq_of_regular hr hreg hc j i
  simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

/-- Rational form of `mul_colorVertexCount_eq_card_of_regular` (`|V_i| = |V(G)| / k`). -/
theorem colorVertexCount_rat_eq_of_regular {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : ℕ} (hr : 0 < r) (hreg : G.IsRegularOfDegree r) {k : ℕ} {c : V → Fin k}
    (hc : IsKNBC G c) (i : Fin k) :
    (colorVertexCount c i : ℚ) = (Fintype.card V : ℚ) / (k : ℚ) := by
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fin.pos i))
  have hnat := congrArg (Nat.cast (R := ℚ)) (mul_colorVertexCount_eq_card_of_regular hr hreg hc i)
  push_cast at hnat
  field_simp
  linarith

/-- Repaired Corollary (`\label{order and size condition}` with `0 < r`): $k \mid |V(G)|$. -/
theorem dvd_card_of_regular {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {r : ℕ}
    (hr : 0 < r) (hreg : G.IsRegularOfDegree r) {k : ℕ} (hG : AdmitsKNBC G k) :
    k ∣ Fintype.card V := by
  obtain ⟨c, hc⟩ := hG
  by_cases hV : IsEmpty V
  · simp [Fintype.card_eq_zero]
  · obtain ⟨v⟩ := not_isEmpty_iff.mp hV
    exact ⟨colorVertexCount c (c v),
      (mul_colorVertexCount_eq_card_of_regular hr hreg hc (c v)).symm⟩

/-- Corollary: $k^2 \mid |E(G)|$ for every regular graph
admitting a $k$-NBC. -/
theorem sq_dvd_card_edgeFinset_of_regular {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hG : AdmitsKNBC G k) : k ^ 2 ∣ G.edgeFinset.card := by
  obtain ⟨c, hc⟩ := hG
  by_cases hV : IsEmpty V
  · have hemp : G.edgeFinset = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦ by
      induction e using Sym2.ind with | _ u _ => exact hV.false u
    simp [hemp]
  · obtain ⟨v⟩ := not_isEmpty_iff.mp hV
    exact ⟨sameColorEdgeCount G c (c v), (mul_sq_sameColorEdgeCount_eq hc (c v)).symm⟩

end EdgeDistribution

end Papers.arxiv_2509_06003
