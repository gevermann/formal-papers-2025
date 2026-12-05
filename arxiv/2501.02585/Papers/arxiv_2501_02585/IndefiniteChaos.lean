module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Francis Peters, Tane Vergili, Fatih
   Ucan, Divagar Vakeesan, "Indefinite Descriptive Proximities Inherent in Dynamical Systems. An
   Axiomatic Approach", arXiv:2501.02585, https://arxiv.org/abs/2501.02585v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (formalization adaptations licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2501_02585/README.md.
-/

public import Papers.arxiv_2501_02585.DescriptiveProximity

/-!
# Chaotic Dynamical Systems, Indefinite Proximities, and Indefinite Hausdorff Topology

This module formalizes Section 3 (*Chaotic dynamical system*) of Peters, Vergili, Ucan, and
Vakeesan (`arXiv:2501.02585v1`, `arxivdynamic.tex`, lines 417–490):

- Relational component systems (`RelationalSystem`), time-evolving physical dynamical systems
  carrying multi-stage probe families (`PhysicalDynamicalSystem`), and self-similar chaotic
  dynamical systems (`ChaoticDynamicalSystem`) satisfying Schief's metric separation
  characterization of the open set condition (`SatisfiesSchiefSeparation`), subset description
  containment in $(\mathcal{K}_\Phi^Y, d_H^\Phi, \tau_H^\Phi)$, and multi-stage indefinite
  characteristics.
- A concrete non-degenerate infinite-piece self-similar waveform model (`bikerWaveformCDS`) on
  $[0, 1] \subseteq \mathbb{R}$ verifying all conditions of `ChaoticDynamicalSystem` (Example 3).
- Indefiniteness of every descriptive proximity space on a collection of physical objects, on a
  dynamical system, and on a chaotic dynamical system (both via canonical embedding of static
  probes and along uniformly convergent probe sequences), paired with a counterexample refuting the
  literal zero-limit conflation $d^\Phi(A, B) = 0$ on descriptively separated sets.
- Construction of the extended supremum Hausdorff pseudometric and induced indefinite descriptive
  Hausdorff topology $\tau_H^{\lim\boldsymbol{\Phi}}$ on `IndefiniteCompactDescribedSet`, proving
  that every physical system and every dynamical system carries an indefinite descriptive Hausdorff
  topology (and demonstrating non-indiscreteness), paired with a counterexample refuting the
  intermediate proof assertion that $d_H(\Phi(A), \Phi(B))$ vanishes for all $A, B$.

## Main declarations

- `Papers.arxiv_2501_02585.RelationalSystem`,
  `Papers.arxiv_2501_02585.PhysicalDynamicalSystem`,
  `Papers.arxiv_2501_02585.SatisfiesSchiefSeparation`,
  `Papers.arxiv_2501_02585.ChaoticDynamicalSystem`
- `Papers.arxiv_2501_02585.bikerWaveformCDS`,
  `Papers.arxiv_2501_02585.bikerWaveformCDS_infinite_pieces`
- `Papers.arxiv_2501_02585.exists_descriptiveDist_ne_zero_squeeze_limit`,
  `Papers.arxiv_2501_02585.tendsto_descriptiveDist_of_tendstoUniformlyOn`,
  `Papers.arxiv_2501_02585.descriptiveProximitySpace_isIndefinite`,
  `Papers.arxiv_2501_02585.dynamicalSystem_descriptiveProximity_isIndefinite`,
  `Papers.arxiv_2501_02585.chaoticDynamicalSystem_descriptiveProximity_isIndefinite`
- `Papers.arxiv_2501_02585.not_forall_descriptiveHausdorffDist_eq_zero`,
  `Papers.arxiv_2501_02585.IndefiniteCompactDescribedSet`,
  `Papers.arxiv_2501_02585.indefiniteDescriptiveHausdorffTopology_physical`,
  `Papers.arxiv_2501_02585.dynamicalSystem_has_indefiniteDescriptiveHausdorffTopology`,
  `Papers.arxiv_2501_02585.bikerWaveformCDS_indefiniteTopology_nontrivial`

## Source correspondence

- `arxivdynamic.tex:420-423`: `RelationalSystem`
- `arxivdynamic.tex:425-428`: `PhysicalDynamicalSystem`
- `arxivdynamic.tex:430-439`: `SatisfiesSchiefSeparation`,
  `ChaoticDynamicalSystem`, `ChaoticDynamicalSystem.completeDescription_subset`
- `arxivdynamic.tex:441-451` (Example 3): `bikerWaveformPiece`, `bikerWaveformCDS`,
  `bikerWaveformCDS_infinite_pieces`
- `arxivdynamic.tex:454-461`:
  `exists_descriptiveDist_ne_zero_squeeze_limit`,
  `tendsto_descriptiveDist_of_tendstoUniformlyOn`, `descriptiveProximitySpace_isIndefinite`
- `arxivdynamic.tex:463-467`:
  `dynamicalSystem_descriptiveProximity_isIndefinite`
- `arxivdynamic.tex:469-474`:
  `chaoticDynamicalSystem_descriptiveProximity_isIndefinite`
- `arxivdynamic.tex:476-483`:
  `not_forall_descriptiveHausdorffDist_eq_zero`, `IndefiniteCompactDescribedSet`,
  `indefiniteDescriptiveHausdorffTopology_physical`
- `arxivdynamic.tex:485-490`:
  `dynamicalSystem_has_indefiniteDescriptiveHausdorffTopology`,
  `bikerWaveformCDS_indefiniteTopology_nontrivial`

## Formalization Notes

1. In `arxivdynamic.tex:460` (`\label{lemma:indefiniteDescriptively}` proof), equating static
   $d^\Phi(A, B)$ with the vanishing squeeze limit $\lim_{d_H^\Phi(A', B') \to 0} d^\Phi(A', B') =
   0$ fails whenever $d^\Phi(A, B) > 0$ (`exists_descriptiveDist_ne_zero_squeeze_limit`); modeling
   indefiniteness via sequential probe families `IndefiniteProbeFamily` recovers the exact identity
   $d^{\lim\Phi}(A, B) = d^\Phi(A, B)$ for lifted static probes and uniformly convergent probe
   sequences (`descriptiveProximitySpace_isIndefinite`,
   `tendsto_descriptiveDist_of_tendstoUniformlyOn`).
2. In `arxivdynamic.tex:482` (`\label{lemma:indefiniteTop}` proof), the intermediate sentence
   claiming that all descriptive Hausdorff distances $d_H(\Phi(A), \Phi(B))$ approach zero fails on
   any probe taking at least two distinct values (`not_forall_descriptiveHausdorffDist_eq_zero`);
   the theorem conclusions of `lemma:indefiniteTop` and `theorem:indefiniteDescrHausdorffTop` hold
   unconditionally via the supremum Hausdorff extended pseudometric on
   `IndefiniteCompactDescribedSet`, which yields a genuine non-indiscrete topology without
   requiring distances to vanish (`indefiniteDescriptiveHausdorffTopology_physical`,
   `dynamicalSystem_has_indefiniteDescriptiveHausdorffTopology`,
   `bikerWaveformCDS_indefiniteTopology_nontrivial`).
-/

public section

namespace Papers.arxiv_2501_02585

open Filter Metric Set TopologicalSpace
open scoped Topology

universe u v

/-! ### Relational systems, physical dynamical systems, and self-similar CDS structures -/

/-- A relational system on a nonempty component carrier $X$ equipped with a binary component
relationship. -/
structure RelationalSystem (X : Type u) [Nonempty X] where
  /-- Binary interaction relation linking functioning components of $X$. -/
  rel : X → X → Prop

/-- A physical dynamical system on a nonempty state space $X$, combining temporal evolution
`evolve : X → X` with an evolving multi-stage probe family `probes : IndefiniteProbeFamily X n`. -/
structure PhysicalDynamicalSystem (X : Type u) [Nonempty X] (n : ℕ)
    extends RelationalSystem X where
  /-- Single-step state evolution map $f : X \to X$. -/
  evolve : X → X
  /-- Multi-stage physical feature probe family $(\Phi_k)_{k \in \mathbb{N}}$. -/
  probes : IndefiniteProbeFamily X n
  rel x y := evolve x = y

/-- Canonical construction of a `PhysicalDynamicalSystem` from a self-map $f : X \to X$ and a
static probe $\Phi : X \to \mathbb{R}^n$. -/
def PhysicalDynamicalSystem.ofStaticProbe {X : Type u} [Nonempty X] {n : ℕ}
    (f : X → X) (Φ : X → EuclideanSpace ℝ (Fin n)) : PhysicalDynamicalSystem X n where
  evolve := f
  probes := IndefiniteProbeFamily.ofStatic Φ

/-- Set-to-set infimum distance $\inf_{x \in A,\, y \in B} \mathrm{dist}(x, y)$ in a metric space
$Y$, used in Schief's metric separation characterization of the open set condition. -/
noncomputable def setInfDist {Y : Type u} [PseudoMetricSpace Y] (A B : Set Y) : ℝ :=
  sInf ((fun p : Y × Y ↦ dist p.1 p.2) '' (A ×ˢ B))

/-- Schief's metric separation property for an indexed family of pieces $\{A_i\}_{i \in I}$ in a
metric space $Y$: there exists an integer bound $N \in \mathbb{N}$ such that for every piece $A_i$
with positive diameter $\varepsilon = \mathrm{diam}(A_i) > 0$, at most $N$ indices $j \in I$ yield
incomparable pieces $A_j$ ($A_i \not\subseteq A_j$ and $A_j \not\subseteq A_i$) satisfying
$\mathrm{diam}(A_j) \ge \varepsilon$ and $\mathrm{setInfDist}(A_i, A_j) < \varepsilon$. -/
def SatisfiesSchiefSeparation {Y : Type u} [PseudoMetricSpace Y] {I : Type v}
    (pieces : I → Set Y) : Prop :=
  ∃ N : ℕ, ∀ i : I,
    let ε := diam (pieces i)
    0 < ε →
      ∃ S : Finset I, S.card ≤ N ∧
        ∀ j : I,
          ¬ (pieces i ⊆ pieces j) →
          ¬ (pieces j ⊆ pieces i) →
          ε ≤ diam (pieces j) →
          setInfDist (pieces i) (pieces j) < ε →
          j ∈ S

/-- A chaotic dynamical system (CDS) $X \subseteq Y$ inside an ambient metric space $Y$ with
$n$-characteristic indefinite probes:
1. Self-similarity: an indexed family of nonempty compact pieces $A_i \subseteq X$ obtained from
   $X$ via contractive similarity maps $s_i : Y \to Y$ of scaling ratio $r_i \in (0, 1)$;
2. Open set condition (Schief metric separation) on $\{A_i\}_{i \in I}$;
3. Indefinite multi-stage probe family $\boldsymbol{\Phi} = (\Phi_k)_{k \in \mathbb{N}}$ on $Y$. -/
structure ChaoticDynamicalSystem (Y : Type u) [MetricSpace Y] [Nonempty Y]
    (I : Type v) [Nonempty I] (n : ℕ) where
  /-- Underlying nonempty invariant CDS subset $X \subseteq Y$. -/
  carrier : Set Y
  /-- Nonemptiness of $X$. -/
  carrier_nonempty : carrier.Nonempty
  /-- Dynamics map $f : Y \to Y$ leaving $X$ forward-invariant. -/
  evolve : Y → Y
  /-- Forward invariance $f(X) \subseteq X$. -/
  mapsTo_carrier : MapsTo evolve carrier carrier
  /-- Indexed family of self-similar pieces $A_i \subseteq X$. -/
  pieces : I → Set Y
  /-- Similarity maps $s_i : Y \to Y$ generating $A_i = s_i(X)$. -/
  simMap : I → Y → Y
  /-- Contractive similarity ratios $r_i \in (0, 1)$. -/
  simRatio : I → ℝ
  /-- Each ratio satisfies $0 < r_i < 1$. -/
  simRatio_mem_Ioo : ∀ i : I, simRatio i ∈ Ioo (0 : ℝ) 1
  /-- Each piece is the image $s_i(X)$. -/
  piece_eq_image : ∀ i : I, simMap i '' carrier = pieces i
  /-- Each piece lies inside $X$. -/
  piece_subset_carrier : ∀ i : I, pieces i ⊆ carrier
  /-- Each piece is compact. -/
  piece_isCompact : ∀ i : I, IsCompact (pieces i)
  /-- Exact scaling law $\mathrm{dist}(s_i(x), s_i(y)) = r_i\,\mathrm{dist}(x, y)$ on $X$. -/
  simMap_dist : ∀ i : I, ∀ x ∈ carrier, ∀ y ∈ carrier,
    dist (simMap i x) (simMap i y) = simRatio i * dist x y
  /-- Schief metric separation (open set condition) for the self-similar pieces. -/
  schief_osc : SatisfiesSchiefSeparation pieces
  /-- Multi-stage indefinite probe family $\boldsymbol{\Phi}$ on the ambient space $Y$. -/
  probes : IndefiniteProbeFamily Y n

/-- Underlying `PhysicalDynamicalSystem` on the subtype `↥C.carrier` associated to a
`ChaoticDynamicalSystem`. -/
def ChaoticDynamicalSystem.toPhysicalDynamicalSystem {Y : Type u} [MetricSpace Y] [Nonempty Y]
    {I : Type v} [Nonempty I] {n : ℕ} (C : ChaoticDynamicalSystem Y I n) :
    @PhysicalDynamicalSystem ↥C.carrier C.carrier_nonempty.to_subtype n :=
  let _ : Nonempty ↥C.carrier := C.carrier_nonempty.to_subtype
  { evolve := C.mapsTo_carrier.restrict C.evolve C.carrier C.carrier
    probes := ⟨fun k x ↦ C.probes.probeSeq k x.1⟩ }

/-- Description containment property: for every stage $k \in \mathbb{N}$ and every subset
$A \subseteq X$ (including all $A \subseteq X$ satisfying any Hausdorff proximity threshold
$d_H(A, B) < \varepsilon$), the complete description $\Phi_k(A)$ is contained in $\Phi_k(X)$. -/
theorem ChaoticDynamicalSystem.completeDescription_subset {Y : Type u} [MetricSpace Y] [Nonempty Y]
    {I : Type v} [Nonempty I] {n : ℕ} (C : ChaoticDynamicalSystem Y I n)
    (k : ℕ) {A : Set Y} (hA : A ⊆ C.carrier) :
    completeDescription (C.probes.probeSeq k) A ⊆
      completeDescription (C.probes.probeSeq k) C.carrier :=
  completeDescription_mono (C.probes.probeSeq k) hA

/-! ### Concrete self-similar biker-waveform CDS model -/

/-- Ternary self-similar piece $A_k = [3^{-(k+1)}, 2 \cdot 3^{-(k+1)}] \subseteq [0, 1]$ modeling
scale-$k$ motion waveform segments. -/
noncomputable def bikerWaveformPiece (k : ℕ) : Set ℝ :=
  Icc ((1 : ℝ) / (3 : ℝ) ^ (k + 1)) (2 / (3 : ℝ) ^ (k + 1))

private lemma diam_Icc_real {a b : ℝ} (hab : a ≤ b) : diam (Icc a b) = b - a := by
  apply le_antisymm
  · refine diam_le_of_forall_dist_le (sub_nonneg.2 hab) fun x hx y hy ↦ ?_
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · have ha : a ∈ Icc a b := left_mem_Icc.2 hab
    have hb : b ∈ Icc a b := right_mem_Icc.2 hab
    have hdist : dist a b = b - a := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
    rw [← hdist]
    exact dist_le_diam_of_mem isCompact_Icc.isBounded ha hb

private lemma bikerWaveformPiece_le (k : ℕ) :
    (1 : ℝ) / (3 : ℝ) ^ (k + 1) ≤ 2 / (3 : ℝ) ^ (k + 1) := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
  exact div_le_div_of_nonneg_right (by norm_num) hpos.le

private lemma diam_bikerWaveformPiece (k : ℕ) :
    diam (bikerWaveformPiece k) = 1 / (3 : ℝ) ^ (k + 1) := by
  rw [bikerWaveformPiece, diam_Icc_real (bikerWaveformPiece_le k)]
  ring

private lemma bikerWaveformPiece_schief :
    SatisfiesSchiefSeparation bikerWaveformPiece := by
  refine ⟨0, fun i _ ↦ ⟨∅, Nat.zero_le 0, fun j hnij _ hdiam hdist ↦ ?_⟩⟩
  change diam (bikerWaveformPiece i) ≤ diam (bikerWaveformPiece j) at hdiam
  change setInfDist (bikerWaveformPiece i) (bikerWaveformPiece j) <
      diam (bikerWaveformPiece i) at hdist
  rw [diam_bikerWaveformPiece, diam_bikerWaveformPiece] at hdiam
  rw [diam_bikerWaveformPiece] at hdist
  have hji : j ≤ i := by
    by_contra! hij
    have hpow : (3 : ℝ) ^ (i + 1) < (3 : ℝ) ^ (j + 1) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right hij 1)
    have hlt : (1 : ℝ) / (3 : ℝ) ^ (j + 1) < 1 / (3 : ℝ) ^ (i + 1) :=
      one_div_lt_one_div_of_lt (by positivity) hpow
    linarith
  rcases eq_or_lt_of_le hji with rfl | hjlt
  · exact (hnij Subset.rfl).elim
  · have hAne : (bikerWaveformPiece i).Nonempty := nonempty_Icc.2 (bikerWaveformPiece_le i)
    have hBne : (bikerWaveformPiece j).Nonempty := nonempty_Icc.2 (bikerWaveformPiece_le j)
    have hlow :
        1 / (3 : ℝ) ^ (i + 1) ≤ setInfDist (bikerWaveformPiece i) (bikerWaveformPiece j) := by
      rw [setInfDist]
      refine le_csInf ((hAne.prod hBne).image _) ?_
      rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hpow_le : (3 : ℝ) ^ (j + 1) * 3 ≤ (3 : ℝ) ^ (i + 1) := by
        have h1 : j + 2 ≤ i + 1 := by omega
        calc (3 : ℝ) ^ (j + 1) * 3 = (3 : ℝ) ^ (j + 2) := by ring
          _ ≤ (3 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) h1
      have hy_ge : 3 / (3 : ℝ) ^ (i + 1) ≤ 1 / (3 : ℝ) ^ (j + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hx2 : x ≤ 2 / (3 : ℝ) ^ (i + 1) := hx.2
      have hy1 : 1 / (3 : ℝ) ^ (j + 1) ≤ y := hy.1
      have hxy : 1 / (3 : ℝ) ^ (i + 1) ≤ y - x := by
        have h3 : (3 : ℝ) / (3 : ℝ) ^ (i + 1) - 2 / (3 : ℝ) ^ (i + 1) =
            1 / (3 : ℝ) ^ (i + 1) := by ring
        linarith
      dsimp only
      rw [Real.dist_eq, abs_sub_comm]
      exact hxy.trans (le_abs_self (y - x))
    linarith

/-- Concrete non-degenerate `ChaoticDynamicalSystem` modeling a self-similar vibrating motion
waveform on $X = [0, 1] \subseteq \mathbb{R}$ under the symmetric tent map
$T(y) = \max(0, \min(1, 1 - |2y - 1|))$ with infinitely many contractive self-similar pieces
$A_k = [3^{-(k+1)}, 2 \cdot 3^{-(k+1)}]$ and stagewise evolving feature probes
$\Phi_k(y) = ((1 + (k + 1)^{-1})\,y)$. -/
noncomputable def bikerWaveformCDS : ChaoticDynamicalSystem ℝ ℕ 1 where
  carrier := Icc 0 1
  carrier_nonempty := nonempty_Icc.2 zero_le_one
  evolve y := max 0 (min 1 (1 - |2 * y - 1|))
  mapsTo_carrier _ _ := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  pieces := bikerWaveformPiece
  simMap k y := (1 + y) / (3 : ℝ) ^ (k + 1)
  simRatio k := 1 / (3 : ℝ) ^ (k + 1)
  simRatio_mem_Ioo k := by
    refine ⟨by positivity, ?_⟩
    have hgt : (1 : ℝ) < (3 : ℝ) ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
    exact (div_lt_one (by positivity)).2 hgt
  piece_eq_image k := by
    ext z
    simp only [mem_image, mem_Icc, bikerWaveformPiece]
    constructor
    · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
      have hpos : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
      exact ⟨div_le_div_of_nonneg_right (by linarith) hpos.le,
        div_le_div_of_nonneg_right (by linarith) hpos.le⟩
    · rintro ⟨hz1, hz2⟩
      have hpos : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := by positivity
      refine ⟨z * (3 : ℝ) ^ (k + 1) - 1, ⟨?_, ?_⟩, ?_⟩
      · have := (div_le_iff₀ hpos).1 hz1; linarith
      · have := (le_div_iff₀ hpos).1 hz2; linarith
      · field_simp [hpos.ne']
        ring
  piece_subset_carrier k _ hz := by
    have hgt : (2 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
      calc (2 : ℝ) ≤ 3 ^ 1 := by norm_num
        _ ≤ (3 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le k))
    exact ⟨le_trans (by positivity) hz.1,
      hz.2.trans ((div_le_one (by positivity)).2 hgt)⟩
  piece_isCompact _ := isCompact_Icc
  simMap_dist k x _ y _ := by
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : (1 + x) / (3 : ℝ) ^ (k + 1) - (1 + y) / (3 : ℝ) ^ (k + 1) =
        (1 / (3 : ℝ) ^ (k + 1)) * (x - y) := by ring
    rw [hsub, abs_mul, abs_of_pos (by positivity)]
  schief_osc := bikerWaveformPiece_schief
  probes := ⟨fun k y ↦ EuclideanSpace.single 0 ((1 + 1 / ((k : ℝ) + 1)) * y)⟩

/-- Non-degeneracy of `bikerWaveformCDS`: the self-similar piece map $k \mapsto A_k$ is injective,
yielding infinitely many pairwise disjoint nonempty compact self-similar waveform pieces inside
$[0, 1]$. -/
theorem bikerWaveformCDS_infinite_pieces :
    Function.Injective bikerWaveformCDS.pieces ∧
      ∀ k : ℕ, (bikerWaveformCDS.pieces k).Nonempty := by
  refine ⟨fun i j hij ↦ ?_, fun k ↦ nonempty_Icc.2 (bikerWaveformPiece_le k)⟩
  have hdiam := congr_arg diam hij
  change diam (bikerWaveformPiece i) = diam (bikerWaveformPiece j) at hdiam
  rw [diam_bikerWaveformPiece, diam_bikerWaveformPiece] at hdiam
  have hpow : (3 : ℝ) ^ (i + 1) = (3 : ℝ) ^ (j + 1) :=
    inv_inj.1 (by simpa only [one_div] using hdiam)
  have hinj : i + 1 = j + 1 :=
    pow_right_injective₀ (by norm_num) (by norm_num) hpow
  omega

/-! ### Indefiniteness of descriptive proximity spaces on physical and dynamical systems -/

/-- Counterexample refuting the literal conflation of $d^\Phi(A, B)$ with the vanishing squeeze
limit $\lim_{d_H^\Phi(A', B') \to 0} d^\Phi(A', B') = 0$: on $\mathbb{T}^2$,
$d^\Phi(A, E) > 0 \neq 0$. -/
theorem exists_descriptiveDist_ne_zero_squeeze_limit :
    ∃ (S : DescriptiveProximitySpace TorusSurface 1) (A B : Set TorusSurface),
      A.Nonempty ∧ B.Nonempty ∧
        descriptiveDist S.probe A B ≠ 0 := by
  refine ⟨⟨torusWavelengthProbe⟩, torusPanelA, torusPanelE,
    torusPanelA_nonempty, torusPanelE_nonempty, fun h0 ↦ ?_⟩
  exact torusPanels_descriptiveProximity.1
    (descriptivelyProximal_iff.2 ⟨torusPanelA_nonempty, torusPanelE_nonempty, h0⟩)

/-- Whenever a multi-stage probe sequence $\Phi_k$ converges uniformly on $A \cup B$ to a probe
$\Phi$, stagewise descriptive distances converge to $d^\Phi(A, B)$:
$\lim_{k \to \infty} d^{\Phi_k}(A, B) = d^\Phi(A, B)$. -/
theorem tendsto_descriptiveDist_of_tendstoUniformlyOn {X : Type u} {n : ℕ}
    (P : IndefiniteProbeFamily X n) (Φ : X → EuclideanSpace ℝ (Fin n))
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (hunif : TendstoUniformlyOn P.probeSeq Φ atTop (A ∪ B)) :
    Tendsto (fun k ↦ descriptiveDist (P.probeSeq k) A B) atTop (𝓝 (descriptiveDist Φ A B)) ∧
      indefiniteDescriptiveDist P A B = descriptiveDist Φ A B ∧
      (IndefinitelyDescriptivelyNear P A B ↔ DescriptivelyProximal Φ A B) := by
  have htend : Tendsto (fun k ↦ descriptiveDist (P.probeSeq k) A B)
      atTop (𝓝 (descriptiveDist Φ A B)) := by
    rw [Metric.tendsto_nhds]
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    intro ε hε
    filter_upwards [hunif (ε / 3) (by linarith)] with k hk
    rw [Real.dist_eq, abs_lt]
    constructor
    · have hle : descriptiveDist Φ A B - 2 * (ε / 3) ≤ descriptiveDist (P.probeSeq k) A B := by
        refine (le_descriptiveDist_iff hA hB).2 fun a ha b hb ↦ ?_
        have ha' : dist (Φ a) (P.probeSeq k a) < ε / 3 := hk a (Or.inl ha)
        have hb' : dist (Φ b) (P.probeSeq k b) < ε / 3 := hk b (Or.inr hb)
        have htri : dist (Φ a) (Φ b) ≤
            dist (Φ a) (P.probeSeq k a) + dist (P.probeSeq k a) (P.probeSeq k b) +
              dist (P.probeSeq k b) (Φ b) :=
          dist_triangle4 (Φ a) (P.probeSeq k a) (P.probeSeq k b) (Φ b)
        have hd : descriptiveDist Φ A B ≤ dist (Φ a) (Φ b) :=
          descriptiveDist_le_dist_of_mem Φ ha hb
        rw [dist_comm (P.probeSeq k b) (Φ b)] at htri
        linarith
      linarith
    · have hle : descriptiveDist (P.probeSeq k) A B - 2 * (ε / 3) ≤ descriptiveDist Φ A B := by
        refine (le_descriptiveDist_iff hA hB).2 fun a ha b hb ↦ ?_
        have ha' : dist (Φ a) (P.probeSeq k a) < ε / 3 := hk a (Or.inl ha)
        have hb' : dist (Φ b) (P.probeSeq k b) < ε / 3 := hk b (Or.inr hb)
        have htri : dist (P.probeSeq k a) (P.probeSeq k b) ≤
            dist (P.probeSeq k a) (Φ a) + dist (Φ a) (Φ b) +
              dist (Φ b) (P.probeSeq k b) :=
          dist_triangle4 _ _ _ _
        have hd : descriptiveDist (P.probeSeq k) A B ≤ dist (P.probeSeq k a) (P.probeSeq k b) :=
          descriptiveDist_le_dist_of_mem (P.probeSeq k) ha hb
        rw [dist_comm (P.probeSeq k a) (Φ a)] at htri
        linarith
      linarith
  refine ⟨htend, ?_, ?_⟩
  · rw [indefiniteDescriptiveDist_def]
    exact htend.limUnder_eq
  · rw [indefinitelyDescriptivelyNear_iff, descriptivelyProximal_iff]
    simp only [hA, hB, true_and]
    exact ⟨fun h0 ↦ tendsto_nhds_unique htend h0, fun h0 ↦ h0 ▸ htend⟩

/-- Every descriptive proximity space $(2^X, \delta_\Phi)$ on a collection of physical objects
embeds canonically into an `IndefiniteProbeFamily` satisfying $d^{\lim\Phi}(A, B) = d^\Phi(A, B)$
and $A \mathrel{\delta_{\lim\Phi}} B \iff A \mathrel{\delta_\Phi} B$ for all $A, B \subseteq X$. -/
theorem descriptiveProximitySpace_isIndefinite {X : Type u} [Nonempty X] {n : ℕ}
    (S : DescriptiveProximitySpace X n) :
    ∃ P : IndefiniteProbeFamily X n,
      (∀ A B : Set X, indefiniteDescriptiveDist P A B = descriptiveDist S.probe A B) ∧
      (∀ A B : Set X, IndefinitelyDescriptivelyNear P A B ↔ S.near A B) :=
  ⟨IndefiniteProbeFamily.ofStatic S.probe,
    indefiniteDescriptiveDist_ofStatic S.probe,
    fun A B ↦ (indefinitelyDescriptivelyNear_ofStatic_iff S.probe A B).trans
      (S.near_iff A B).symm⟩

/-- Every descriptive proximity space on a dynamical system $D$ is indefinite: both every stage
probe $\Phi_k$ embeds with $d^{\lim\Phi_k} = d^{\Phi_k}$, and $D$ itself carries the native
indefinite proximity relation `IndefinitelyDescriptivelyNear D.probes`. -/
theorem dynamicalSystem_descriptiveProximity_isIndefinite {X : Type u} [Nonempty X] {n : ℕ}
    (D : PhysicalDynamicalSystem X n) (k : ℕ) :
    (∃ P : IndefiniteProbeFamily X n,
      (∀ A B : Set X,
        indefiniteDescriptiveDist P A B = descriptiveDist (D.probes.probeSeq k) A B) ∧
      (∀ A B : Set X,
        IndefinitelyDescriptivelyNear P A B ↔ DescriptivelyProximal (D.probes.probeSeq k) A B)) ∧
      (∀ A : Set X, A.Nonempty → IndefinitelyDescriptivelyNear D.probes A A) := by
  refine ⟨⟨IndefiniteProbeFamily.ofStatic (D.probes.probeSeq k),
    indefiniteDescriptiveDist_ofStatic (D.probes.probeSeq k),
    indefinitelyDescriptivelyNear_ofStatic_iff (D.probes.probeSeq k)⟩, fun A hA ↦ ?_⟩
  rw [indefinitelyDescriptivelyNear_iff]
  refine ⟨hA, hA, ?_⟩
  simp_rw [descriptiveDist_self_of_nonempty _ hA]
  exact tendsto_const_nhds

/-- Every descriptive proximity space on a chaotic dynamical system $C$ is indefinite
descriptively. -/
theorem chaoticDynamicalSystem_descriptiveProximity_isIndefinite
    {Y : Type u} [MetricSpace Y] [Nonempty Y] {I : Type v} [Nonempty I] {n : ℕ}
    (C : ChaoticDynamicalSystem Y I n) (k : ℕ) :
    let _ : Nonempty ↥C.carrier := C.carrier_nonempty.to_subtype
    (∃ P : IndefiniteProbeFamily ↥C.carrier n,
      (∀ A B : Set ↥C.carrier,
        indefiniteDescriptiveDist P A B =
          descriptiveDist (C.toPhysicalDynamicalSystem.probes.probeSeq k) A B) ∧
      (∀ A B : Set ↥C.carrier,
        IndefinitelyDescriptivelyNear P A B ↔
          DescriptivelyProximal (C.toPhysicalDynamicalSystem.probes.probeSeq k) A B)) ∧
      (∀ A : Set ↥C.carrier, A.Nonempty →
        IndefinitelyDescriptivelyNear C.toPhysicalDynamicalSystem.probes A A) := by
  let _ : Nonempty ↥C.carrier := C.carrier_nonempty.to_subtype
  exact dynamicalSystem_descriptiveProximity_isIndefinite C.toPhysicalDynamicalSystem k

/-! ### Indefinite descriptive Hausdorff topology on physical and dynamical systems -/

private lemma bikerWaveformCDS_singleton_hausdorffDist_ge_one (k : ℕ) :
    1 ≤ descriptiveHausdorffDist (bikerWaveformCDS.probes.probeSeq k) {0} {1} := by
  have h0 : completeDescription (bikerWaveformCDS.probes.probeSeq k) {0} =
      {EuclideanSpace.single 0 0} := by
    simp [bikerWaveformCDS, completeDescription_singleton]
  have h1 : completeDescription (bikerWaveformCDS.probes.probeSeq k) {1} =
      {EuclideanSpace.single 0 (1 + 1 / ((k : ℝ) + 1))} := by
    simp [bikerWaveformCDS, completeDescription_singleton]
  rw [← descriptiveDist_eq_descriptiveHausdorffDist_of_singleton_desc h0 h1,
    descriptiveDist_of_completeDescription_singletons h0 h1,
    PiLp.dist_single_same, Real.dist_eq]
  have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  linarith

/-- Counterexample refuting the intermediate proof assertion that all descriptive Hausdorff
distances $d_H(\Phi(A), \Phi(B))$ vanish on a dynamical system: on `bikerWaveformCDS`, singletons
$\{0\}$ and $\{1\}$ satisfy $d_H(\Phi_k(\{0\}), \Phi_k(\{1\})) \ge 1 > 0$ at every stage $k$ and
do not approach $0$. -/
theorem not_forall_descriptiveHausdorffDist_eq_zero :
    ∃ A B : Set ℝ,
      A ⊆ bikerWaveformCDS.carrier ∧ B ⊆ bikerWaveformCDS.carrier ∧
        (∀ k : ℕ, 1 ≤ descriptiveHausdorffDist (bikerWaveformCDS.probes.probeSeq k) A B) ∧
        ¬ Tendsto (fun k ↦ descriptiveHausdorffDist (bikerWaveformCDS.probes.probeSeq k) A B)
            atTop (𝓝 0) := by
  refine ⟨{0}, {1}, singleton_subset_iff.2 ⟨le_rfl, zero_le_one⟩,
    singleton_subset_iff.2 ⟨zero_le_one, le_rfl⟩,
    bikerWaveformCDS_singleton_hausdorffDist_ge_one, ?_⟩
  intro htend
  rw [Metric.tendsto_nhds] at htend
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend (1 / 2) (by norm_num))
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero] at hlt
  have hge := bikerWaveformCDS_singleton_hausdorffDist_ge_one N
  linarith [le_abs_self (descriptiveHausdorffDist (bikerWaveformCDS.probes.probeSeq N) {0} {1})]

/-- The carrier $\mathcal{K}_{\boldsymbol{\Phi}}^{\lim} =
\{A \subseteq X : \forall k \in \mathbb{N},\, \Phi_k(A) \text{ is compact}\}$ of subsets of $X$
possessing compact complete descriptions across all stages of an `IndefiniteProbeFamily`. -/
structure IndefiniteCompactDescribedSet {X : Type u} {n : ℕ}
    (P : IndefiniteProbeFamily X n) : Type u where
  /-- Underlying subset $A \subseteq X$. -/
  carrier : Set X
  /-- Stagewise compactness of $\Phi_k(A)$ in $\mathbb{R}^n$ for all $k \in \mathbb{N}$. -/
  isCompact_stage : ∀ k : ℕ, IsCompact (completeDescription (P.probeSeq k) carrier)

/-- Extended supremum Hausdorff pseudometric on `IndefiniteCompactDescribedSet P`, defined by
$\widehat{d}_H^{\,\boldsymbol{\Phi}}(A, B) = \sup_{k \in \mathbb{N}}
\mathrm{hausdorffEDist}(\Phi_k(A), \Phi_k(B))$. -/
noncomputable instance instPseudoEMetricSpaceIndefiniteCompactDescribedSet {X : Type u} {n : ℕ}
    (P : IndefiniteProbeFamily X n) :
    PseudoEMetricSpace (IndefiniteCompactDescribedSet P) where
  edist A B := ⨆ k : ℕ, descriptiveHausdorffEDist (P.probeSeq k) A.carrier B.carrier
  edist_self A := by
    simp
  edist_comm A B := by
    simp_rw [descriptiveHausdorffEDist_comm]
  edist_triangle A B C := by
    refine iSup_le fun k ↦ ?_
    calc descriptiveHausdorffEDist (P.probeSeq k) A.carrier C.carrier
        ≤ descriptiveHausdorffEDist (P.probeSeq k) A.carrier B.carrier +
            descriptiveHausdorffEDist (P.probeSeq k) B.carrier C.carrier :=
          descriptiveHausdorffEDist_triangle _ _ _ _
      _ ≤ (⨆ j : ℕ, descriptiveHausdorffEDist (P.probeSeq j) A.carrier B.carrier) +
            (⨆ j : ℕ, descriptiveHausdorffEDist (P.probeSeq j) B.carrier C.carrier) :=
          add_le_add
            (le_iSup (fun j ↦ descriptiveHausdorffEDist (P.probeSeq j) A.carrier B.carrier) k)
            (le_iSup (fun j ↦ descriptiveHausdorffEDist (P.probeSeq j) B.carrier C.carrier) k)

theorem IndefiniteCompactDescribedSet.edist_eq {X : Type u} {n : ℕ}
    {P : IndefiniteProbeFamily X n} (A B : IndefiniteCompactDescribedSet P) :
    edist A B = ⨆ k : ℕ, descriptiveHausdorffEDist (P.probeSeq k) A.carrier B.carrier := by
  rfl

/-- Every multi-stage physical probe family $P$ induces a canonical indefinite descriptive
Hausdorff topology $\tau_H^{\lim\boldsymbol{\Phi}}$ on `IndefiniteCompactDescribedSet P`
satisfying the open-set axioms ($1^\circ, 2^\circ, 3^\circ$), and agreeing with
$\widehat{d}_H^{\,\Phi}$ when $P$ is lifted from a static probe $\Phi$. -/
theorem indefiniteDescriptiveHausdorffTopology_physical {X : Type u} {n : ℕ}
    (P : IndefiniteProbeFamily X n) :
    DescriptiveHausdorffTopologyAxioms (IndefiniteCompactDescribedSet P) inferInstance ∧
      ∀ (Φ : X → EuclideanSpace ℝ (Fin n))
        (A B : IndefiniteCompactDescribedSet (IndefiniteProbeFamily.ofStatic Φ)),
        edist A B = descriptiveHausdorffEDist Φ A.carrier B.carrier := by
  refine ⟨descriptiveHausdorffTopologyAxioms_of_topologicalSpace _ _, fun Φ A B ↦ ?_⟩
  rw [IndefiniteCompactDescribedSet.edist_eq]
  simp

/-- Every `PhysicalDynamicalSystem` carries a canonical indefinite descriptive Hausdorff topology
$\tau_H^{\lim\boldsymbol{\Phi}}$ on `IndefiniteCompactDescribedSet D.probes` satisfying all three
open-set axioms. -/
theorem dynamicalSystem_has_indefiniteDescriptiveHausdorffTopology
    {X : Type u} [Nonempty X] {n : ℕ} (D : PhysicalDynamicalSystem X n) :
    DescriptiveHausdorffTopologyAxioms
      (IndefiniteCompactDescribedSet D.probes) inferInstance :=
  (indefiniteDescriptiveHausdorffTopology_physical D.probes).1

/-- Non-degeneracy and non-indiscreteness witness on `bikerWaveformCDS`: the induced indefinite
descriptive Hausdorff topology separates $\{0\}$ and $\{1\}$ by disjoint open balls in
`IndefiniteCompactDescribedSet bikerWaveformCDS.probes`. -/
theorem bikerWaveformCDS_indefiniteTopology_nontrivial :
    ∃ (U V : Set (IndefiniteCompactDescribedSet bikerWaveformCDS.probes))
      (A B : IndefiniteCompactDescribedSet bikerWaveformCDS.probes),
      IsOpen U ∧ IsOpen V ∧ A ∈ U ∧ B ∈ V ∧ Disjoint U V := by
  let A : IndefiniteCompactDescribedSet bikerWaveformCDS.probes :=
    ⟨{(0 : ℝ)}, fun k ↦ by rw [completeDescription_singleton]; exact isCompact_singleton⟩
  let B : IndefiniteCompactDescribedSet bikerWaveformCDS.probes :=
    ⟨{(1 : ℝ)}, fun k ↦ by rw [completeDescription_singleton]; exact isCompact_singleton⟩
  refine ⟨Metric.eball A (1 / 2), Metric.eball B (1 / 2), A, B,
    Metric.isOpen_eball, Metric.isOpen_eball,
    Metric.mem_eball_self (by norm_num), Metric.mem_eball_self (by norm_num), ?_⟩
  rw [Set.disjoint_left]
  intro C hCA hCB
  rw [Metric.mem_eball, edist_comm] at hCA
  rw [Metric.mem_eball] at hCB
  have htri : edist A B ≤ edist A C + edist C B := edist_triangle A C B
  have hlt1 : edist A B < (1 / 2 : ENNReal) + (1 / 2 : ENNReal) :=
    htri.trans_lt (ENNReal.add_lt_add hCA hCB)
  rw [ENNReal.add_halves 1] at hlt1
  have hge1 : (1 : ENNReal) ≤ edist A B := by
    rw [IndefiniteCompactDescribedSet.edist_eq]
    refine le_trans ?_ (le_iSup (fun k ↦
      descriptiveHausdorffEDist (bikerWaveformCDS.probes.probeSeq k) A.carrier B.carrier) 0)
    have h0 : completeDescription (bikerWaveformCDS.probes.probeSeq 0) A.carrier =
        {EuclideanSpace.single 0 0} := by
      simp [A, bikerWaveformCDS]
    have h2 : completeDescription (bikerWaveformCDS.probes.probeSeq 0) B.carrier =
        {EuclideanSpace.single 0 2} := by
      ext v
      simp only [B, bikerWaveformCDS, completeDescription_singleton, mem_singleton_iff]
      norm_num
    rw [descriptiveHausdorffEDist_def, h0, h2, hausdorffEDist_singleton, edist_dist,
      PiLp.dist_single_same, Real.dist_eq]
    norm_num
  exact (hlt1.not_ge hge1).elim

end Papers.arxiv_2501_02585

end
