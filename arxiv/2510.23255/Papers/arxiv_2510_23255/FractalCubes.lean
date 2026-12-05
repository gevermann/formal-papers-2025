module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nakajima, Takayuki Watanabe, "On the
   topology of the limit sets of non-autonomous iterated function systems", arXiv:2510.23255,
   https://arxiv.org/abs/2510.23255v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23255.PostCriticallyCountable
public import Papers.arxiv_2510_23255.SubcomplexExact

import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-Autonomous Fractal Cubes, Connectedness, Core Hyperplanes/Lines, and Axis Cuts

Formalization of Examples 1.2 & 1.5 and
Section 6.1–6.2 (`\label{sec:ex}`, `\label{ex:fracSq}` through `\label{cor:totDiscSq}`) of
`arXiv:2510.23255v2`, proved under standard Lean axioms:
- `UnitCube`, `CubeIndex`, `fractalCubeMap`, `fractalCubeNIFS`, `fractalSquareSimpleNIFS`:
  $d$-dimensional unit cube $[0, 1]^d$, grid index set $I = \prod_{k=1}^d \{0, \dots, n_k - 1\}$,
  affine grid contractions $f_{\mathbf{i}}$, and non-autonomous fractal cubes (`ex:fracSq`,
  `ex:fracSqSimple`), plus the Mandelbrot percolation retention model (`ex:percolation`).
- `exists_coreHyperplane_subset_fractalCubeLimitSet`: Lemma 6.2 (`lem:corePlane`).
- `exists_coreLine_subset_fractalCubeLimitSet`: Lemma 6.3 (`lem:coreLine`).
- `CubeAdjacent`, `StageWordCubeAdjacent`: Definition 6.4 (`def:adjascent`) and its $(d-1)$-face
  overlap characterization (`stageWordCubeAdjacent_stageWordSingle_iff`).
- `isConnected_locallyConnected_isPathConnected_fractalCubeLimitSet`: Theorem 6.5
  (`th:connectedSq`).
- `HasAxisCut`, `diam_coordProj_componentCarrier_le_of_hasAxisCut`,
  `isTotallyDisconnected_fractalCubeLimitSet_of_infinite_axisCut`: Definition 6.6 (`def:cut`),
  Lemma 6.7 (`lem:cut`), and Corollary 6.8 (`cor:totDiscSq`).

## Source correspondence

- `arXivVer2.tex` (`arXiv:2510.23255v2`):
  - `\label{ex:fracSqSimple}` (`L207–215`), `\label{ex:percolation}` (`L442–449`).
  - `\label{ex:fracSq}` (`L1464–1474`), `\label{lem:corePlane}` (`L1487–1518`),
    `\label{lem:coreLine}` (`L1522–1545`), `\label{def:adjascent}` (`L1550–1563`),
    `\label{th:connectedSq}` (`L1567–1599`), `\label{def:cut}` (`L1611–1616`),
    `\label{lem:cut}` (`L1618–1639`), `\label{cor:totDiscSq}` (`L1641–1649`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_23255

open Filter Topology PreAbstractSimplicialComplex
open scoped NNReal

/-! ### 1. Unit cube, grid contractions, and non-autonomous fractal cubes (`ex:fracSq`,
`ex:fracSqSimple`, `ex:percolation`) -/

/-- The $d$-dimensional unit cube $X = [0, 1]^d$ equipped with the product (`\ell^\infty`) metric
and compact topology (`ex:fracSq`). -/
abbrev UnitCube (d : ℕ) : Type :=
  Fin d → Set.Icc (0 : ℝ) 1

/-- Grid digit alphabet $I = \prod_{k=1}^d \{0, \dots, n_k - 1\}$ (`ex:fracSq`). -/
abbrev CubeIndex {d : ℕ} (n : Fin d → ℕ) : Type :=
  ∀ k : Fin d, Fin (n k)

/-- $k$-th real coordinate projection $\pi_k : [0, 1]^d \to \mathbb{R}$ (`lem:corePlane`,
`def:cut`). -/
def cubeCoordProj {d : ℕ} (k : Fin d) (x : UnitCube d) : ℝ :=
  (x k : ℝ)

@[simp] theorem cubeCoordProj_apply {d : ℕ} (k : Fin d) (x : UnitCube d) :
    cubeCoordProj k x = (x k : ℝ) := by
  rfl

/-- One-dimensional affine contraction $g_i(x) = (x + i) / m$ on `[0, 1]` for $m \ge 1$ and
$i \in \mathrm{Fin}\,m$. -/
def unitIntervalGridMap (m : ℕ) (i : Fin m) (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨((x : ℝ) + (i : ℝ)) / (m : ℝ), by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.2)
    have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    exact ⟨div_nonneg (add_nonneg x.2.1 (Nat.cast_nonneg _)) hm_pos.le,
      (div_le_one hm_pos).mpr (by linarith [x.2.2])⟩⟩

@[simp] theorem coe_unitIntervalGridMap (m : ℕ) (i : Fin m) (x : Set.Icc (0 : ℝ) 1) :
    (unitIntervalGridMap m i x : ℝ) = ((x : ℝ) + (i : ℝ)) / (m : ℝ) := by
  rfl

theorem unitIntervalGridMap_injective {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    Function.Injective (unitIntervalGridMap m i) := fun x y hxy ↦ by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval := congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ (z : ℝ)) hxy
  simp only [coe_unitIntervalGridMap, div_eq_div_iff hm0 hm0] at hval
  have hxy_r := mul_right_cancel₀ hm0 hval
  exact Subtype.ext (by linarith)

theorem isHyperbolicIFSWith_unitIntervalGridMap {m : ℕ} (hm : 2 ≤ m) :
    Dynamics.IsHyperbolicIFSWith (1 / 2) (unitIntervalGridMap m) := by
  refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change |((x : ℝ) + (i : ℝ)) / (m : ℝ) - ((y : ℝ) + (i : ℝ)) / (m : ℝ)| ≤
    (1 / 2 : ℝ) * |(x : ℝ) - (y : ℝ)|
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  rw [show ((x : ℝ) + (i : ℝ)) / (m : ℝ) - ((y : ℝ) + (i : ℝ)) / (m : ℝ) =
      ((x : ℝ) - (y : ℝ)) / (m : ℝ) by ring, abs_div, abs_of_pos hm0, div_eq_mul_inv]
  have hinv : ((m : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hm2
  nlinarith [abs_nonneg ((x : ℝ) - (y : ℝ))]

/-- **Definition 6.1 (`ex:fracSq`, `L1468–1470`)**: contractive map
$f_{\mathbf{i}}(x_1, \dots, x_d) = ((x_1 + i_1)/n_1, \dots, (x_d + i_d)/n_d)$ on $[0, 1]^d$. -/
def fractalCubeMap {d : ℕ} (n : Fin d → ℕ) (i : CubeIndex n) (x : UnitCube d) : UnitCube d :=
  fun k ↦ unitIntervalGridMap (n k) (i k) (x k)

@[simp] theorem fractalCubeMap_apply {d : ℕ} (n : Fin d → ℕ) (i : CubeIndex n)
    (x : UnitCube d) (k : Fin d) :
    fractalCubeMap n i x k = unitIntervalGridMap (n k) (i k) (x k) := by
  rfl

theorem coe_fractalCubeMap_apply {d : ℕ} (n : Fin d → ℕ) (i : CubeIndex n)
    (x : UnitCube d) (k : Fin d) :
    (fractalCubeMap n i x k : ℝ) = ((x k : ℝ) + (i k : ℝ)) / (n k : ℝ) := by
  rfl

theorem fractalCubeMap_injective {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k) (i : CubeIndex n) :
    Function.Injective (fractalCubeMap n i) := fun x y hxy ↦
  funext fun k ↦ unitIntervalGridMap_injective (by have := hn k; omega) (i k) (congrFun hxy k)

/-- For $n_k \ge 2$, `{fractalCubeMap n i}` is a hyperbolic IFS on `UnitCube d` with contraction
factor `1 / 2`. -/
theorem isHyperbolicIFSWith_fractalCubeMap {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k) :
    Dynamics.IsHyperbolicIFSWith (1 / 2) (fractalCubeMap n) := by
  refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, fun i ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (fractalCubeMap n i x) (fractalCubeMap n i y) ≤ (1 / 2 : ℝ) * dist x y
  refine (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr fun k ↦ ?_
  have hlip := (isHyperbolicIFSWith_unitIntervalGridMap (hn k)).dist_le_mul (i k) (x k) (y k)
  exact hlip.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y k) (by norm_num))

instance instNonemptyElemNonemptySubsets {α : Type*} (s : NonemptySubsets α) :
    Nonempty ↥s.1 :=
  s.2.to_subtype

/-- **Definition 6.1 (`ex:fracSq`, `L1471–1474`)**: the non-autonomous fractal cube IFS on
`UnitCube d` determined by grid sizes `n` (`n k ≥ 2`) and nonempty stage subsets `ω`. -/
def fractalCubeNIFS {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) :
    NonautonomousIFS (UnitCube d) (fun j ↦ ↥(ω j).1) :=
  NonautonomousIFS.subIFS (isHyperbolicIFSWith_fractalCubeMap hn) ω

@[simp] theorem fractalCubeNIFS_map {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) (j : ℕ) (i : ↥(ω j).1) :
    (fractalCubeNIFS hn ω).map j i = fractalCubeMap n i.1 := by
  rw [fractalCubeNIFS, NonautonomousIFS.subIFS_map]

/-- Limit set $J \subseteq [0, 1]^d$ of `fractalCubeNIFS hn ω` (`ex:fracSq`). -/
abbrev fractalCubeLimitSet {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) : Set (UnitCube d) :=
  (fractalCubeNIFS hn ω).limitSet

theorem fractalCubeLimitSet_def {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) :
    fractalCubeLimitSet hn ω = (fractalCubeNIFS hn ω).limitSet := by
  rfl

/-- **Example 1.2 (`ex:fracSqSimple`, `L207–215`)**: the $3 \times 3$ non-autonomous fractal square
on $[0, 1]^2$ with $f_{(i_1, i_2)}(x, y) = ((x + i_1)/3, (y + i_2)/3)$. -/
def fractalSquareSimpleNIFS (ω : ℕ → NonemptySubsets (CubeIndex ![3, 3])) :
    NonautonomousIFS (UnitCube 2) (fun j ↦ ↥(ω j).1) :=
  fractalCubeNIFS (n := ![3, 3]) (fun k ↦ by fin_cases k <;> decide) ω

/-- **Example 1.5 (`ex:percolation`, `L442–449`)**: cell-indexed retention tree for $m \times m$
Mandelbrot fractal percolation on $[0, 1]^2$ ($m = 3$ in Example 1.5), assigning to every depth
`k` and address `w : Fin k → CubeIndex ![m, m]` the subset of retained child subsquares. -/
abbrev MandelbrotPercolationConfig (m : ℕ) : Type :=
  ∀ k : ℕ, (Fin k → CubeIndex ![m, m]) → Set (CubeIndex ![m, m])

private def percolationWordMap (m : ℕ) :
    ∀ {k : ℕ}, (Fin k → CubeIndex ![m, m]) → UnitCube 2 → UnitCube 2
  | 0, _ => id
  | _ + 1, w => fractalCubeMap ![m, m] (w 0) ∘ percolationWordMap m (Fin.tail w)

private def isRetainedPercolationWord {m : ℕ} (cfg : MandelbrotPercolationConfig m) :
    ∀ {k : ℕ}, (Fin k → CubeIndex ![m, m]) → Prop
  | 0, _ => True
  | k + 1, w =>
    isRetainedPercolationWord cfg (Fin.init w) ∧ w (Fin.last k) ∈ cfg k (Fin.init w)

/-- Mandelbrot percolation fractal set (`ex:percolation`, `L447`): intersection across all stages
$k \ge 0$ of the union of retained $m^{-k} \times m^{-k}$ subsquares. -/
def mandelbrotPercolationSet (m : ℕ) (cfg : MandelbrotPercolationConfig m) : Set (UnitCube 2) :=
  ⋂ k : ℕ, ⋃ (w : Fin k → CubeIndex ![m, m]) (_ : isRetainedPercolationWord cfg w),
    percolationWordMap m w '' Set.univ

/-- **Contrast in Example 1.5 (`ex:percolation`, `L448`)**: there exists a $3 \times 3$ Mandelbrot
percolation configuration whose stage-1 retention patterns at distinct retained stage-0 cells are
non-identical (`{i00} ≠ Set.univ`). -/
theorem exists_inhomogeneous_mandelbrotPercolationConfig :
    ∃ cfg : MandelbrotPercolationConfig 3,
      let i00 : CubeIndex ![3, 3] := fun r ↦ ⟨0, by fin_cases r <;> decide⟩
      let i20 : CubeIndex ![3, 3] := fun r ↦ if r = 0 then ⟨2, by fin_cases r <;> decide⟩
        else ⟨0, by fin_cases r <;> decide⟩
      cfg 0 Fin.elim0 = {i00, i20} ∧
      cfg 1 ![i00] = {i00} ∧
      cfg 1 ![i20] = Set.univ ∧
      cfg 1 ![i00] ≠ cfg 1 ![i20] := by
  let i00 : CubeIndex ![3, 3] := fun r ↦ ⟨0, by fin_cases r <;> decide⟩
  let i20 : CubeIndex ![3, 3] := fun r ↦ if r = 0 then ⟨2, by fin_cases r <;> decide⟩
    else ⟨0, by fin_cases r <;> decide⟩
  have hne : i20 ≠ i00 := fun h ↦ by
    have h0 := congrFun h 0
    dsimp only [i20, i00] at h0
    exact absurd (Fin.ext_iff.mp h0) (by decide)
  let cfg₀ : MandelbrotPercolationConfig 3 := fun k w ↦
    match k with
    | 0 => {i00, i20}
    | 1 => if w 0 = i00 then {i00} else Set.univ
    | _ + 2 => Set.univ
  have h1 : cfg₀ 1 ![i00] = {i00} := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have h2 : cfg₀ 1 ![i20] = Set.univ := ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  refine ⟨cfg₀, rfl, h1, h2, fun heq ↦ ?_⟩
  rw [h1, h2] at heq
  have hmem : i20 ∈ ({i00} : Set (CubeIndex ![3, 3])) := heq.symm ▸ Set.mem_univ i20
  exact hne (Set.mem_singleton_iff.mp hmem)

/-! ### 2. Mixed-radix stage-word coordinates, coding projections, and Lemmas 6.2 & 6.3 -/

/-- Mixed-radix integer $0 \le \mathrm{idx}(w) < m^\ell$ associated with a word
`w : StageWord (fun _ ↦ Fin m) 0 ℓ`. -/
def wordCoordIndex (m : ℕ) : ∀ {ℓ : ℕ}, StageWord (fun _ ↦ Fin m) 0 ℓ → ℕ
  | 0, _ => 0
  | ℓ + 1, w =>
    m * wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w) + (lastCoord (Nat.zero_le ℓ) w).1

@[simp] theorem wordCoordIndex_zero (m : ℕ) (w : StageWord (fun _ ↦ Fin m) 0 0) :
    wordCoordIndex m w = 0 := by
  rfl

@[simp] theorem wordCoordIndex_succ (m ℓ : ℕ) (w : StageWord (fun _ ↦ Fin m) 0 (ℓ + 1)) :
    wordCoordIndex m w =
      m * wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w) + (lastCoord (Nat.zero_le ℓ) w).1 := by
  rfl

theorem wordCoordIndex_lt {m : ℕ} (hm : 1 ≤ m) :
    ∀ {ℓ : ℕ} (w : StageWord (fun _ ↦ Fin m) 0 ℓ), wordCoordIndex m w < m ^ ℓ
  | 0, _ => by simp
  | ℓ + 1, w => by
    rw [wordCoordIndex_succ, pow_succ']
    have hphi := wordCoordIndex_lt hm (phiVertex (Nat.zero_le ℓ) w)
    have hlast := (lastCoord (Nat.zero_le ℓ) w).2
    have hle : m * (wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w) + 1) ≤ m * m ^ ℓ :=
      Nat.mul_le_mul_left m (Nat.succ_le_of_lt hphi)
    nlinarith

theorem wordCoordIndex_injective {m : ℕ} (hm : 1 ≤ m) :
    ∀ {ℓ : ℕ}, Function.Injective (wordCoordIndex m (ℓ := ℓ))
  | 0, w₁, w₂, _ => Subsingleton.elim w₁ w₂
  | ℓ + 1, w₁, w₂, h => by
    rw [wordCoordIndex_succ, wordCoordIndex_succ] at h
    have hl₁ := (lastCoord (Nat.zero_le ℓ) w₁).2
    have hl₂ := (lastCoord (Nat.zero_le ℓ) w₂).2
    have hdiv : wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w₁) =
        wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w₂) := by
      have hd1 : (m * wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w₁) +
          (lastCoord (Nat.zero_le ℓ) w₁).1) / m =
          wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w₁) := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hl₁), add_zero]
      have hd2 : (m * wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w₂) +
          (lastCoord (Nat.zero_le ℓ) w₂).1) / m =
          wordCoordIndex m (phiVertex (Nat.zero_le ℓ) w₂) := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_zero_iff.mpr (Or.inr hl₂), add_zero]
      rw [← hd1, ← hd2, h]
    have hphi := wordCoordIndex_injective hm hdiv
    have hlast : lastCoord (Nat.zero_le ℓ) w₁ = lastCoord (Nat.zero_le ℓ) w₂ :=
      Fin.ext (by rw [hphi] at h; omega)
    rw [← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le ℓ) w₁,
      ← stageWordSnoc_phiVertex_lastCoord (Nat.zero_le ℓ) w₂, hphi, hlast]

/-- Project a cube stage word `u : StageWord (fun _ ↦ CubeIndex n) 0 ℓ` to its `k`-th coordinate
stage word in `StageWord (fun _ ↦ Fin (n k)) 0 ℓ`. -/
def projCubeStageWord {d : ℕ} {n : Fin d → ℕ} (k : Fin d) :
    ∀ {ℓ : ℕ}, StageWord (fun _ ↦ CubeIndex n) 0 ℓ → StageWord (fun _ ↦ Fin (n k)) 0 ℓ
  | 0, _ => stageWordNil (fun _ ↦ Fin (n k)) 0
  | ℓ + 1, u =>
    stageWordSnoc (Nat.zero_le ℓ)
      (projCubeStageWord k (phiVertex (Nat.zero_le ℓ) u))
      (lastCoord (Nat.zero_le ℓ) u k)

@[simp] theorem projCubeStageWord_succ {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (ℓ : ℕ)
    (u : StageWord (fun _ ↦ CubeIndex n) 0 (ℓ + 1)) :
    projCubeStageWord k u =
      stageWordSnoc (Nat.zero_le ℓ)
        (projCubeStageWord k (phiVertex (Nat.zero_le ℓ) u))
        (lastCoord (Nat.zero_le ℓ) u k) := by
  rfl

@[simp] theorem projCubeStageWord_prefixWord {d : ℕ} {n : Fin d → ℕ} (k : Fin d)
    (τ : ℕ → CubeIndex n) :
    ∀ ℓ : ℕ, projCubeStageWord k (prefixWord τ ℓ) = prefixWord (fun j ↦ τ j k) ℓ
  | 0 => Subsingleton.elim _ _
  | ℓ + 1 => by
    dsimp only [projCubeStageWord]
    rw [phiVertex_prefixWord, lastCoord_prefixWord, projCubeStageWord_prefixWord k τ ℓ,
      ← phiVertex_prefixWord (fun j ↦ τ j k) ℓ, ← lastCoord_prefixWord (fun j ↦ τ j k) ℓ,
      stageWordSnoc_phiVertex_lastCoord]

theorem coe_stageMap_unitIntervalGrid_apply {m : ℕ} (hm : 2 ≤ m) :
    ∀ {ℓ : ℕ} (w : StageWord (fun _ ↦ Fin m) 0 ℓ) (x : Set.Icc (0 : ℝ) 1),
      (((NonautonomousIFS.ofAutonomous
          (isHyperbolicIFSWith_unitIntervalGridMap hm)).stageMap w x : Set.Icc (0 : ℝ) 1) : ℝ) =
        ((x : ℝ) + (wordCoordIndex m w : ℝ)) / ((m : ℝ) ^ ℓ)
  | 0, w, x => by
    rw [(NonautonomousIFS.ofAutonomous _).stageMap_zero 0 w]
    simp [wordCoordIndex]
  | ℓ + 1, w, x => by
    let Ψ := NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap hm)
    have hstep := congrFun (Ψ.stageMap_succ_right (Nat.zero_le ℓ) w) x
    dsimp only [Function.comp_apply] at hstep
    rw [hstep, coe_stageMap_unitIntervalGrid_apply hm (phiVertex (Nat.zero_le ℓ) w)]
    dsimp only [Ψ]
    rw [NonautonomousIFS.ofAutonomous_map, coe_unitIntervalGridMap, wordCoordIndex_succ, pow_succ]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow0 : ((m : ℝ) ^ ℓ) ≠ 0 := pow_ne_zero ℓ hm0
    push_cast
    field_simp [hm0, hpow0]
    ring

theorem stageMap_ofAutonomous_fractalCubeMap_coord {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k) :
    ∀ {ℓ : ℕ} (u : StageWord (fun _ ↦ CubeIndex n) 0 ℓ) (x : UnitCube d) (k : Fin d),
      ((NonautonomousIFS.ofAutonomous
          (isHyperbolicIFSWith_fractalCubeMap hn)).stageMap u x) k =
        (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap (hn k))).stageMap
          (projCubeStageWord k u) (x k)
  | 0, u, x, k => by
    rw [(NonautonomousIFS.ofAutonomous _).stageMap_zero 0 u,
      (NonautonomousIFS.ofAutonomous _).stageMap_zero 0]
    rfl
  | ℓ + 1, u, x, k => by
    let Ψ := NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_fractalCubeMap hn)
    let Ψk := NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap (hn k))
    have h1 := congrFun (Ψ.stageMap_succ_right (Nat.zero_le ℓ) u) x
    have h2 := congrFun (Ψk.stageMap_succ_right (Nat.zero_le ℓ) (projCubeStageWord k u)) (x k)
    dsimp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
    dsimp only [projCubeStageWord, Ψ, Ψk]
    rw [phiVertex_stageWordSnoc, lastCoord_stageWordSnoc,
      stageMap_ofAutonomous_fractalCubeMap_coord hn (phiVertex (Nat.zero_le ℓ) u),
      NonautonomousIFS.ofAutonomous_map, NonautonomousIFS.ofAutonomous_map, fractalCubeMap_apply]

theorem stageMap_fractalCubeNIFS_coord {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) {ℓ : ℕ}
    (u : StageWord (fun j ↦ ↥(ω j).1) 0 ℓ) (x : UnitCube d) (k : Fin d) :
    ((fractalCubeNIFS hn ω).stageMap u x) k =
      (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap (hn k))).stageMap
        (projCubeStageWord k (liftSubStageWord ℓ u)) (x k) := by
  dsimp only [fractalCubeNIFS]
  rw [NonautonomousIFS.stageMap_subIFS_eq_ofAutonomous,
    stageMap_ofAutonomous_fractalCubeMap_coord hn]

/-- Coordinatewise coding identity for `fractalCubeNIFS`: the `k`-th coordinate of $\Pi(\tau)$
equals the 1D `n k`-ary coding map applied to `fun j ↦ (τ j).1 k`. -/
theorem codingMap_fractalCubeNIFS_coord {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) (τ : ∀ j : ℕ, ↥(ω j).1) (k : Fin d) :
    ((fractalCubeNIFS hn ω).codingMap τ) k =
      (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap (hn k))).codingMap
        (fun j ↦ (τ j).1 k) := by
  let Ψk := NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap (hn k))
  apply Ψk.eq_codingMap_iff.mpr
  intro m
  obtain ⟨z, -, hz⟩ := (fractalCubeNIFS hn ω).codingMap_mem_stageMap_univ τ m
  refine ⟨z k, Set.mem_univ _, ?_⟩
  rw [← hz, stageMap_fractalCubeNIFS_coord hn ω (prefixWord τ m) z k,
    liftSubStageWord_prefixWord, projCubeStageWord_prefixWord]

theorem codingMap_subIFS_eq_ofAutonomous {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {I : Type*} {r : ℝ≥0} {F : I → X → X}
    (hr : Dynamics.IsHyperbolicIFSWith r F) (ω : ℕ → NonemptySubsets I)
    (α : ∀ j : ℕ, ↥(ω j).1) :
    (NonautonomousIFS.subIFS hr ω).codingMap α =
      (NonautonomousIFS.ofAutonomous hr).codingMap (fun j ↦ (α j).1) := by
  apply (NonautonomousIFS.ofAutonomous hr).eq_codingMap_iff.mpr
  intro m
  obtain ⟨z, -, hz⟩ := (NonautonomousIFS.subIFS hr ω).codingMap_mem_stageMap_univ α m
  refine ⟨z, Set.mem_univ _, ?_⟩
  rw [← hz, NonautonomousIFS.stageMap_subIFS_eq_ofAutonomous, liftSubStageWord_prefixWord]

theorem shiftedLimitSet_subIFS_eq {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {I : Type*} {r : ℝ≥0} {F : I → X → X} (hr : Dynamics.IsHyperbolicIFSWith r F)
    (ω : ℕ → NonemptySubsets I) (s : ℕ) :
    (NonautonomousIFS.subIFS hr ω).shiftedLimitSet s =
      (NonautonomousIFS.subIFS hr (fun j ↦ ω (s + j))).limitSet := by
  let Φ₁ := ((NonautonomousIFS.subIFS hr ω).shift s)
  let Φ₂ := NonautonomousIFS.subIFS hr (fun j ↦ ω (s + j))
  have hstage : ∀ (m : ℕ) (τ : ∀ j : ℕ, ↥(ω (s + j)).1),
      Φ₁.stageMap (prefixWord τ m) = Φ₂.stageMap (prefixWord τ m) := by
    intro m τ
    induction m with
    | zero => rw [Φ₁.stageMap_zero 0, Φ₂.stageMap_zero 0]
    | succ m ih =>
      rw [Φ₁.stageMap_succ_right (Nat.zero_le m), Φ₂.stageMap_succ_right (Nat.zero_le m),
        phiVertex_prefixWord, lastCoord_prefixWord, ih]
      dsimp only [Φ₁, Φ₂]
      rw [NonautonomousIFS.shift_map, NonautonomousIFS.subIFS_map, NonautonomousIFS.subIFS_map]
  have hcod : ∀ τ : ∀ j : ℕ, ↥(ω (s + j)).1, Φ₁.codingMap τ = Φ₂.codingMap τ := fun τ ↦
    Φ₂.eq_codingMap_iff.mpr fun m ↦ by
      rw [← hstage m τ]; exact Φ₁.codingMap_mem_stageMap_univ τ m
  rw [NonautonomousIFS.shiftedLimitSet_def, NonautonomousIFS.limitSet_def,
    NonautonomousIFS.limitSet_def]
  ext x; simp [Φ₁, Φ₂, hcod]

theorem shiftedLimitSet_fractalCubeNIFS_eq {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    (ω : ℕ → NonemptySubsets (CubeIndex n)) (s : ℕ) :
    (fractalCubeNIFS hn ω).shiftedLimitSet s =
      fractalCubeLimitSet hn (fun j ↦ ω (s + j)) :=
  shiftedLimitSet_subIFS_eq (isHyperbolicIFSWith_fractalCubeMap hn) ω s

private lemma iUnion_unitIntervalGridMap_univ {m : ℕ} (hm : 2 ≤ m) :
    (⋃ i : Fin m, unitIntervalGridMap m i '' (Set.univ : Set (Set.Icc (0 : ℝ) 1))) = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, true_and, iff_true]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  by_cases hy1 : (y : ℝ) = 1
  · refine ⟨⟨m - 1, by omega⟩, ⟨1, by norm_num⟩, Subtype.ext ?_⟩
    rw [coe_unitIntervalGridMap, hy1]
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only; rw [hcast]; field_simp [hm_pos.ne']; ring
  · have hylt : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 hy1
    have hmul_lt : (y : ℝ) * (m : ℝ) < (m : ℝ) := by nlinarith
    have hmul_nn : 0 ≤ (y : ℝ) * (m : ℝ) := mul_nonneg y.2.1 hm_pos.le
    let q := ⌊(y : ℝ) * (m : ℝ)⌋₊
    have hq_lt : q < m := (Nat.floor_lt hmul_nn).mpr hmul_lt
    have hq_le : (q : ℝ) ≤ (y : ℝ) * (m : ℝ) := Nat.floor_le hmul_nn
    have hlt_succ : (y : ℝ) * (m : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    refine ⟨⟨q, hq_lt⟩, ⟨(y : ℝ) * (m : ℝ) - (q : ℝ), ⟨by linarith, by linarith⟩⟩, Subtype.ext ?_⟩
    rw [coe_unitIntervalGridMap]
    dsimp only; field_simp [hm_pos.ne']; ring

private lemma surjective_unitIntervalGridCodingMap {m : ℕ} (hm : 2 ≤ m) :
    Function.Surjective
      (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap hm)).codingMap := by
  have _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let hr := isHyperbolicIFSWith_unitIntervalGridMap hm
  let Ψ := NonautonomousIFS.ofAutonomous hr
  have hB_univ : (hr.attractor : Set (Set.Icc (0 : ℝ) 1)) = Set.univ := by
    let U : TopologicalSpace.NonemptyCompacts (Set.Icc (0 : ℝ) 1) :=
      ⟨⟨Set.univ, isCompact_univ⟩, Set.univ_nonempty⟩
    have hEq : U = hr.attractor := by
      rw [hr.attractor_eq]
      exact Dynamics.eq_attractor_of_iUnion_image_eq hr.isHyperbolicIFS
        (iUnion_unitIntervalGridMap_univ hm)
    exact (congrArg SetLike.coe hEq).symm
  rw [← Set.range_eq_univ, ← Ψ.limitSet_def, NonautonomousIFS.limitSet_ofAutonomous, hB_univ]

/-- **Lemma 6.2 (`lem:corePlane`, `L1487–1518`)**: if `#(I \ I^{(j)}) < n_k` for every stage `j`,
then there exists a nonempty subset `tildeJ ⊆ [0, 1]` such that
`{x ∈ [0, 1]^d | x_k ∈ tildeJ} ⊆ fractalCubeLimitSet hn ω`
(i.e. $[0, 1]^{k-1} \times \tilde{J} \times [0, 1]^{d-k} \subseteq J$). -/
theorem exists_coreHyperplane_subset_fractalCubeLimitSet {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)} (k : Fin d)
    (hcard : ∀ j : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω j).1).ncard < n k) :
    ∃ tildeJ : Set (Set.Icc (0 : ℝ) 1),
      tildeJ.Nonempty ∧ {x : UnitCube d | x k ∈ tildeJ} ⊆ fractalCubeLimitSet hn ω := by
  classical
  let proj : CubeIndex n → Fin (n k) := fun i ↦ i k
  have htilde_ne : ∀ j : ℕ,
      ((Set.univ : Set (Fin (n k))) \
        (proj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1))).Nonempty :=
    fun j ↦ by
      by_contra hempty
      have hsub : (Set.univ : Set (Fin (n k))) ⊆
          proj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1) :=
        fun y _ ↦ by by_contra hy; exact hempty ⟨y, Set.mem_univ y, hy⟩
      have hle1 : n k ≤ (proj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1)).ncard := by
        calc n k = (Set.univ : Set (Fin (n k))).ncard := by simp
          _ ≤ (proj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1)).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle2 := Set.ncard_image_le (Set.toFinite ((Set.univ : Set (CubeIndex n)) \ (ω j).1))
        (f := proj)
      have hlt := hcard j
      omega
  let ωk : ℕ → NonemptySubsets (Fin (n k)) := fun j ↦
    ⟨(Set.univ : Set (Fin (n k))) \ (proj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1)),
      htilde_ne j⟩
  let Φk := NonautonomousIFS.subIFS (isHyperbolicIFSWith_unitIntervalGridMap (hn k)) ωk
  have _ : ∀ j : ℕ, Nonempty ↥(ωk j).1 := fun j ↦ (ωk j).2.to_subtype
  refine ⟨Φk.limitSet, Φk.limitSet_nonempty, fun x hx ↦ ?_⟩
  obtain ⟨αk, hαk⟩ := Φk.mem_limitSet_iff.mp hx
  have hcoord_ex : ∀ ℓ : Fin d, ∃ σ : ℕ → Fin (n ℓ),
      (NonautonomousIFS.ofAutonomous
        (isHyperbolicIFSWith_unitIntervalGridMap (hn ℓ))).codingMap σ = x ℓ :=
    fun ℓ ↦ surjective_unitIntervalGridCodingMap (hn ℓ) (x ℓ)
  choose σ hσ using hcoord_ex
  let iseq : ℕ → CubeIndex n := fun j ℓ ↦
    if h : ℓ = k then h ▸ (αk j).1 else σ ℓ j
  have hiseq_mem : ∀ j : ℕ, iseq j ∈ (ω j).1 := fun j ↦ by
    by_contra hnot
    have hproj_mem : proj (iseq j) ∈ proj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1) :=
      ⟨iseq j, ⟨Set.mem_univ _, hnot⟩, rfl⟩
    have hproj_eq : proj (iseq j) = (αk j).1 := by simp [proj, iseq]
    exact (αk j).2.2 (hproj_eq ▸ hproj_mem)
  rw [fractalCubeLimitSet_def, NonautonomousIFS.mem_limitSet_iff]
  refine ⟨fun j ↦ ⟨iseq j, hiseq_mem j⟩, funext fun ℓ ↦ ?_⟩
  rw [codingMap_fractalCubeNIFS_coord]
  by_cases hℓk : ℓ = k
  · subst ℓ
    have hfun : (fun j : ℕ ↦ iseq j k) = fun j : ℕ ↦ (αk j).1 := by
      funext j; simp [iseq]
    rw [hfun, ← codingMap_subIFS_eq_ofAutonomous, hαk]
  · have hfun : (fun j : ℕ ↦ iseq j ℓ) = σ ℓ := by
      funext j; simp [iseq, hℓk]
    rw [hfun, hσ ℓ]

/-- **Lemma 6.3 (`lem:coreLine`, `L1522–1545`)**: if `#(I \ I^{(j)}) < ∏_{ℓ ≠ k} n_ℓ` for every
stage `j`, then there exists `xStar : UnitCube d` such that the entire axis-parallel line segment
`{x ∈ [0, 1]^d | ∀ ℓ ≠ k, x ℓ = xStar ℓ}` is contained in `fractalCubeLimitSet hn ω`. -/
theorem exists_coreLine_subset_fractalCubeLimitSet {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)} (k : Fin d)
    (hcard : ∀ j : ℕ,
      ((Set.univ : Set (CubeIndex n)) \ (ω j).1).ncard < ∏ ℓ ∈ Finset.univ.erase k, n ℓ) :
    ∃ xStar : UnitCube d,
      {x : UnitCube d | ∀ ℓ : Fin d, ℓ ≠ k → x ℓ = xStar ℓ} ⊆ fractalCubeLimitSet hn ω := by
  classical
  let Rest := {ℓ : Fin d // ℓ ≠ k}
  let HatIdx := ∀ r : Rest, Fin (n r.1)
  let hatProj : CubeIndex n → HatIdx := fun i r ↦ i r.1
  have hcard_hat : Nat.card HatIdx = ∏ ℓ ∈ Finset.univ.erase k, n ℓ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_fin]
    refine Finset.prod_bij (fun (r : Rest) _ ↦ r.1)
      (fun r _ ↦ Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ r.1⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun ℓ hℓ ↦ ⟨⟨ℓ, (Finset.mem_erase.mp hℓ).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hhat_ne : ∀ j : ℕ,
      ((Set.univ : Set HatIdx) \
        (hatProj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1))).Nonempty := fun j ↦ by
    by_contra hempty
    have hsub : (Set.univ : Set HatIdx) ⊆
        hatProj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1) :=
      fun y _ ↦ by by_contra hy; exact hempty ⟨y, Set.mem_univ y, hy⟩
    have hle1 : ∏ ℓ ∈ Finset.univ.erase k, n ℓ ≤
        (hatProj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1)).ncard := by
      calc ∏ ℓ ∈ Finset.univ.erase k, n ℓ = (Set.univ : Set HatIdx).ncard := by
            rw [Set.ncard_univ, hcard_hat]
        _ ≤ (hatProj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1)).ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle2 := Set.ncard_image_le (Set.toFinite ((Set.univ : Set (CubeIndex n)) \ (ω j).1))
      (f := hatProj)
    have hlt := hcard j
    omega
  choose β hβ using hhat_ne
  let xStar : UnitCube d := fun ℓ ↦
    if h : ℓ = k then ⟨0, by norm_num⟩
    else (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap (hn ℓ))).codingMap
      (fun j ↦ β j ⟨ℓ, h⟩)
  refine ⟨xStar, fun x hx ↦ ?_⟩
  obtain ⟨σk, hσk⟩ := surjective_unitIntervalGridCodingMap (hn k) (x k)
  let iseq : ℕ → CubeIndex n := fun j ℓ ↦
    if h : ℓ = k then h ▸ σk j else β j ⟨ℓ, h⟩
  have hiseq_mem : ∀ j : ℕ, iseq j ∈ (ω j).1 := fun j ↦ by
    by_contra hnot
    have hmem : hatProj (iseq j) ∈ hatProj '' ((Set.univ : Set (CubeIndex n)) \ (ω j).1) :=
      ⟨iseq j, ⟨Set.mem_univ _, hnot⟩, rfl⟩
    have heq : hatProj (iseq j) = β j := funext fun r ↦ by
      dsimp only [hatProj, iseq]; simp only [r.2, ↓reduceDIte]; rfl
    exact (hβ j).2 (heq ▸ hmem)
  rw [fractalCubeLimitSet_def, NonautonomousIFS.mem_limitSet_iff]
  refine ⟨fun j ↦ ⟨iseq j, hiseq_mem j⟩, funext fun ℓ ↦ ?_⟩
  rw [codingMap_fractalCubeNIFS_coord]
  by_cases hℓk : ℓ = k
  · subst ℓ
    have hfun : (fun j : ℕ ↦ iseq j k) = σk := by funext j; simp [iseq]
    rw [hfun, hσk]
  · have hfun : (fun j : ℕ ↦ iseq j ℓ) = fun j : ℕ ↦ β j ⟨ℓ, hℓk⟩ := by
      funext j; simp [iseq, hℓk]
    rw [hfun, hx ℓ hℓk]
    simp [xStar, hℓk]

/-! ### 3. Adjacency (`def:adjascent`) and connectedness (`th:connectedSq`) -/

/-- One-step grid adjacency on `CubeIndex n` (`L1555–1558`): two symbols `i` and `i'` differ by `1`
in one coordinate and coincide in all other coordinates. -/
abbrev CubeAdjacent {d : ℕ} {n : Fin d → ℕ} (i i' : CubeIndex n) : Prop :=
  ∃ k : Fin d, ((i k : ℕ) + 1 = (i' k : ℕ) ∨ (i' k : ℕ) + 1 = (i k : ℕ)) ∧
    ∀ r : Fin d, r ≠ k → i r = i' r

theorem CubeAdjacent.symm {d : ℕ} {n : Fin d → ℕ} {i i' : CubeIndex n} (h : CubeAdjacent i i') :
    CubeAdjacent i' i := by
  obtain ⟨k, hstep, heq⟩ := h
  exact ⟨k, hstep.symm, fun r hr ↦ (heq r hr).symm⟩

/-- **Definition 6.4 (`def:adjascent`, `L1550–1553`)**: length-`ℓ` cube words `u, v ∈ I^ℓ` are
adjacent when the intersection $f_u([0, 1]^d) \cap f_v([0, 1]^d)$ is a $(d-1)$-dimensional
axis-aligned facet (`{x | x_k = c ∧ ∀ r ≠ k, a_r ≤ x_r ≤ b_r}` with `a_r < b_r`). -/
def StageWordCubeAdjacent {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k) {ℓ : ℕ}
    (u v : StageWord (fun _ ↦ CubeIndex n) 0 ℓ) : Prop :=
  let Ψ := NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_fractalCubeMap hn)
  ∃ (k : Fin d) (c : ℝ) (a b : Fin d → ℝ),
    0 ≤ c ∧ c ≤ 1 ∧
    (∀ r : Fin d, r ≠ k → 0 ≤ a r ∧ a r < b r ∧ b r ≤ 1) ∧
    (Ψ.stageMap u '' (Set.univ : Set (UnitCube d))) ∩
      (Ψ.stageMap v '' (Set.univ : Set (UnitCube d))) =
        {x : UnitCube d | (x k : ℝ) = c ∧ ∀ r : Fin d, r ≠ k → a r ≤ (x r : ℝ) ∧ (x r : ℝ) ≤ b r}

theorem image_stageMap_unitIntervalGrid_univ {m : ℕ} (hm : 2 ≤ m) {ℓ : ℕ}
    (w : StageWord (fun _ ↦ Fin m) 0 ℓ) :
    (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_unitIntervalGridMap hm)).stageMap w ''
        (Set.univ : Set (Set.Icc (0 : ℝ) 1)) =
      {y : Set.Icc (0 : ℝ) 1 |
        (wordCoordIndex m w : ℝ) / ((m : ℝ) ^ ℓ) ≤ (y : ℝ) ∧
          (y : ℝ) ≤ ((wordCoordIndex m w : ℝ) + 1) / ((m : ℝ) ^ ℓ)} := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow : (0 : ℝ) < (m : ℝ) ^ ℓ := pow_pos hm0 ℓ
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩
    rw [coe_stageMap_unitIntervalGrid_apply hm w x]
    exact ⟨div_le_div_of_nonneg_right (by linarith [x.2.1]) hpow.le,
      div_le_div_of_nonneg_right (by linarith [x.2.2]) hpow.le⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : (wordCoordIndex m w : ℝ) ≤ (y : ℝ) * (m : ℝ) ^ ℓ := (div_le_iff₀ hpow).mp hlo
    have hhi' : (y : ℝ) * (m : ℝ) ^ ℓ ≤ (wordCoordIndex m w : ℝ) + 1 := (le_div_iff₀ hpow).mp hhi
    refine ⟨⟨(y : ℝ) * (m : ℝ) ^ ℓ - (wordCoordIndex m w : ℝ), ⟨by linarith, by linarith⟩⟩,
      Subtype.ext ?_⟩
    rw [coe_stageMap_unitIntervalGrid_apply hm w]
    dsimp only
    field_simp [hpow.ne']
    ring

theorem image_stageMap_fractalCubeMap_univ {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k) {ℓ : ℕ}
    (u : StageWord (fun _ ↦ CubeIndex n) 0 ℓ) :
    (NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_fractalCubeMap hn)).stageMap u ''
        (Set.univ : Set (UnitCube d)) =
      {y : UnitCube d | ∀ k : Fin d,
        (wordCoordIndex (n k) (projCubeStageWord k u) : ℝ) / ((n k : ℝ) ^ ℓ) ≤ (y k : ℝ) ∧
          (y k : ℝ) ≤
            ((wordCoordIndex (n k) (projCubeStageWord k u) : ℝ) + 1) / ((n k : ℝ) ^ ℓ)} := by
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, rfl⟩ k
    rw [stageMap_ofAutonomous_fractalCubeMap_coord hn u x k]
    have hmem : (NonautonomousIFS.ofAutonomous
        (isHyperbolicIFSWith_unitIntervalGridMap (hn k))).stageMap
          (projCubeStageWord k u) (x k) ∈
        (NonautonomousIFS.ofAutonomous
          (isHyperbolicIFSWith_unitIntervalGridMap (hn k))).stageMap
            (projCubeStageWord k u) '' Set.univ := ⟨x k, Set.mem_univ _, rfl⟩
    rwa [image_stageMap_unitIntervalGrid_univ (hn k)] at hmem
  · intro hy
    have hex : ∀ k : Fin d, ∃ xk : Set.Icc (0 : ℝ) 1,
        (NonautonomousIFS.ofAutonomous
          (isHyperbolicIFSWith_unitIntervalGridMap (hn k))).stageMap
            (projCubeStageWord k u) xk = y k := fun k ↦ by
      have hmem : y k ∈ {z : Set.Icc (0 : ℝ) 1 |
          (wordCoordIndex (n k) (projCubeStageWord k u) : ℝ) / ((n k : ℝ) ^ ℓ) ≤ (z : ℝ) ∧
          (z : ℝ) ≤ ((wordCoordIndex (n k) (projCubeStageWord k u) : ℝ) + 1) / ((n k : ℝ) ^ ℓ)} :=
        hy k
      rw [← image_stageMap_unitIntervalGrid_univ (hn k)] at hmem
      obtain ⟨xk, -, hxk⟩ := hmem
      exact ⟨xk, hxk⟩
    choose x hx using hex
    refine ⟨x, funext fun k ↦ ?_⟩
    rw [stageMap_ofAutonomous_fractalCubeMap_coord hn u x k, hx k]

/-- Characterization of `StageWordCubeAdjacent` via mixed-radix coordinates: `u` and `v` share a
`(d - 1)`-dimensional facet if and only if they differ by `1` in `wordCoordIndex` along a unique
coordinate `k` and agree in all other coordinates. -/
theorem stageWordCubeAdjacent_iff_wordCoordIndex {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    {ℓ : ℕ} (u v : StageWord (fun _ ↦ CubeIndex n) 0 ℓ) :
    StageWordCubeAdjacent hn u v ↔
      ∃ k : Fin d,
        ((wordCoordIndex (n k) (projCubeStageWord k u) + 1 =
            wordCoordIndex (n k) (projCubeStageWord k v)) ∨
          (wordCoordIndex (n k) (projCubeStageWord k v) + 1 =
            wordCoordIndex (n k) (projCubeStageWord k u))) ∧
        ∀ r : Fin d, r ≠ k →
          wordCoordIndex (n r) (projCubeStageWord r u) =
            wordCoordIndex (n r) (projCubeStageWord r v) := by
  let idx (r : Fin d) (w : StageWord (fun _ ↦ CubeIndex n) 0 ℓ) : ℕ :=
    wordCoordIndex (n r) (projCubeStageWord r w)
  have hN_pos : ∀ r : Fin d, (0 : ℝ) < (n r : ℝ) ^ ℓ := fun r ↦ by
    have := hn r; positivity
  have hidx_lt : ∀ (r : Fin d) (w : StageWord (fun _ ↦ CubeIndex n) 0 ℓ),
      idx r w < n r ^ ℓ := fun r w ↦ wordCoordIndex_lt (by have := hn r; omega) _
  constructor
  · rintro ⟨k, c, a, b, hc0, hc1, hab, hEq⟩
    have hnonempty : ({x : UnitCube d | (x k : ℝ) = c ∧
        ∀ r : Fin d, r ≠ k → a r ≤ (x r : ℝ) ∧ (x r : ℝ) ≤ b r}).Nonempty := by
      refine ⟨fun r ↦ if h : r = k then ⟨c, hc0, hc1⟩ else
        ⟨(a r + b r) / 2, by
          have := hab r h; constructor <;> linarith⟩, ?_⟩
      simp only [Set.mem_ofPred_eq]
      refine ⟨by simp, fun r hr ↦ ?_⟩
      have := hab r hr
      simp only [hr, ↓reduceDIte]
      constructor <;> linarith
    obtain ⟨x₀, hx₀⟩ := hnonempty
    let Ψ := NonautonomousIFS.ofAutonomous (isHyperbolicIFSWith_fractalCubeMap hn)
    have hx₀_inter : x₀ ∈ (Ψ.stageMap u '' Set.univ) ∩ (Ψ.stageMap v '' Set.univ) :=
      hEq.symm ▸ hx₀
    rw [image_stageMap_fractalCubeMap_univ hn u,
      image_stageMap_fractalCubeMap_univ hn v] at hx₀_inter
    have heq_other : ∀ r : Fin d, r ≠ k → idx r u = idx r v := fun r hr ↦ by
      obtain ⟨ha0, hab_lt, hb1⟩ := hab r hr
      let xL : UnitCube d := Function.update x₀ r ⟨a r, ha0, hab_lt.le.trans hb1⟩
      let xR : UnitCube d := Function.update x₀ r ⟨b r, ha0.trans hab_lt.le, hb1⟩
      have hxL_mem : xL ∈ {x : UnitCube d | (x k : ℝ) = c ∧
          ∀ s : Fin d, s ≠ k → a s ≤ (x s : ℝ) ∧ (x s : ℝ) ≤ b s} := by
        refine ⟨by simp [xL, Ne.symm hr, hx₀.1], fun s hs ↦ ?_⟩
        by_cases hsr : s = r
        · subst s; simp [xL, hab_lt.le]
        · simpa [xL, hsr] using hx₀.2 s hs
      have hxR_mem : xR ∈ {x : UnitCube d | (x k : ℝ) = c ∧
          ∀ s : Fin d, s ≠ k → a s ≤ (x s : ℝ) ∧ (x s : ℝ) ≤ b s} := by
        refine ⟨by simp [xR, Ne.symm hr, hx₀.1], fun s hs ↦ ?_⟩
        by_cases hsr : s = r
        · subst s; simp [xR, hab_lt.le]
        · simpa [xR, hsr] using hx₀.2 s hs
      have hL := hEq.symm ▸ hxL_mem
      have hR := hEq.symm ▸ hxR_mem
      rw [image_stageMap_fractalCubeMap_univ hn u,
        image_stageMap_fractalCubeMap_univ hn v] at hL hR
      have huL := (hL.1 r).1; have hvL := (hL.2 r).1
      have huR := (hR.1 r).2; have hvR := (hR.2 r).2
      simp only [xL, xR, Function.update_self] at huL hvL huR hvR
      have h1 : (idx r u : ℝ) / (n r : ℝ) ^ ℓ < ((idx r v : ℝ) + 1) / (n r : ℝ) ^ ℓ :=
        huL.trans_lt (hab_lt.trans_le hvR)
      have h2 : (idx r v : ℝ) / (n r : ℝ) ^ ℓ < ((idx r u : ℝ) + 1) / (n r : ℝ) ^ ℓ :=
        hvL.trans_lt (hab_lt.trans_le huR)
      rw [div_lt_div_iff_of_pos_right (hN_pos r)] at h1 h2
      have h1' : idx r u < idx r v + 1 := by exact_mod_cast h1
      have h2' : idx r v < idx r u + 1 := by exact_mod_cast h2
      omega
    have hk_step : idx k u + 1 = idx k v ∨ idx k v + 1 = idx k u := by
      have hku := hx₀_inter.1 k
      have hkv := hx₀_inter.2 k
      have hle1 : (idx k u : ℝ) ≤ ((idx k v : ℝ) + 1) :=
        (div_le_div_iff_of_pos_right (hN_pos k)).mp (hku.1.trans hkv.2)
      have hle2 : (idx k v : ℝ) ≤ ((idx k u : ℝ) + 1) :=
        (div_le_div_iff_of_pos_right (hN_pos k)).mp (hkv.1.trans hku.2)
      have hn1 : idx k u ≤ idx k v + 1 := by exact_mod_cast hle1
      have hn2 : idx k v ≤ idx k u + 1 := by exact_mod_cast hle2
      by_contra hnot
      have heq_k : idx k u = idx k v := by omega
      let t_lo : ℝ := (idx k u : ℝ) / (n k : ℝ) ^ ℓ
      let t_hi : ℝ := ((idx k u : ℝ) + 1) / (n k : ℝ) ^ ℓ
      have ht_lt : t_lo < t_hi := div_lt_div_of_pos_right (by linarith) (hN_pos k)
      have ht_0 : 0 ≤ t_lo := div_nonneg (Nat.cast_nonneg _) (hN_pos k).le
      have ht_1 : t_hi ≤ 1 := (div_le_one (hN_pos k)).mpr
        (by exact_mod_cast Nat.succ_le_of_lt (hidx_lt k u))
      let yL : UnitCube d := Function.update x₀ k ⟨t_lo, ht_0, ht_lt.le.trans ht_1⟩
      let yR : UnitCube d := Function.update x₀ k ⟨t_hi, ht_0.trans ht_lt.le, ht_1⟩
      have hyL : yL ∈ (Ψ.stageMap u '' Set.univ) ∩ (Ψ.stageMap v '' Set.univ) := by
        rw [image_stageMap_fractalCubeMap_univ hn u, image_stageMap_fractalCubeMap_univ hn v]
        refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
        · by_cases hrk : r = k
          · subst r; simp only [yL, Function.update_self]
            exact ⟨le_rfl, ht_lt.le⟩
          · simpa [yL, hrk] using hx₀_inter.1 r
        · by_cases hrk : r = k
          · subst r; simp only [yL, Function.update_self]
            change (idx k v : ℝ) / (n k : ℝ) ^ ℓ ≤ t_lo ∧
              t_lo ≤ ((idx k v : ℝ) + 1) / (n k : ℝ) ^ ℓ
            rw [← heq_k]; exact ⟨le_rfl, ht_lt.le⟩
          · simpa [yL, hrk] using hx₀_inter.2 r
      have hyR : yR ∈ (Ψ.stageMap u '' Set.univ) ∩ (Ψ.stageMap v '' Set.univ) := by
        rw [image_stageMap_fractalCubeMap_univ hn u, image_stageMap_fractalCubeMap_univ hn v]
        refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
        · by_cases hrk : r = k
          · subst r; simp only [yR, Function.update_self]
            exact ⟨ht_lt.le, le_rfl⟩
          · simpa [yR, hrk] using hx₀_inter.1 r
        · by_cases hrk : r = k
          · subst r; simp only [yR, Function.update_self]
            change (idx k v : ℝ) / (n k : ℝ) ^ ℓ ≤ t_hi ∧
              t_hi ≤ ((idx k v : ℝ) + 1) / (n k : ℝ) ^ ℓ
            rw [← heq_k]; exact ⟨ht_lt.le, le_rfl⟩
          · simpa [yR, hrk] using hx₀_inter.2 r
      rw [hEq] at hyL hyR
      have hcL : t_lo = c := by simpa [yL] using hyL.1
      have hcR : t_hi = c := by simpa [yR] using hyR.1
      linarith
    exact ⟨k, hk_step, heq_other⟩
  · rintro ⟨k, hk_step, heq_other⟩
    change (idx k u + 1 = idx k v ∨ idx k v + 1 = idx k u) at hk_step
    let m_max : ℕ := max (idx k u) (idx k v)
    let c : ℝ := (m_max : ℝ) / (n k : ℝ) ^ ℓ
    let a : Fin d → ℝ := fun r ↦ (idx r u : ℝ) / (n r : ℝ) ^ ℓ
    let b : Fin d → ℝ := fun r ↦ ((idx r u : ℝ) + 1) / (n r : ℝ) ^ ℓ
    have hm_le : m_max ≤ n k ^ ℓ := by
      rcases hk_step with h1 | h2
      · rw [show m_max = idx k v by dsimp only [m_max]; omega]; exact (hidx_lt k v).le
      · rw [show m_max = idx k u by dsimp only [m_max]; omega]; exact (hidx_lt k u).le
    refine ⟨k, c, a, b, div_nonneg (Nat.cast_nonneg _) (hN_pos k).le,
      (div_le_one (hN_pos k)).mpr (by exact_mod_cast hm_le),
      fun r _ ↦ ⟨div_nonneg (Nat.cast_nonneg _) (hN_pos r).le,
        div_lt_div_of_pos_right (by linarith) (hN_pos r),
        (div_le_one (hN_pos r)).mpr (by exact_mod_cast Nat.succ_le_of_lt (hidx_lt r u))⟩, ?_⟩
    rw [image_stageMap_fractalCubeMap_univ hn u, image_stageMap_fractalCubeMap_univ hn v]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hv⟩
      refine ⟨?_, fun r _ ↦ hu r⟩
      rcases hk_step with h1 | h2
      · have hm : (m_max : ℝ) = (idx k u : ℝ) + 1 := by
          exact_mod_cast (show m_max = idx k u + 1 by dsimp only [m_max]; omega)
        have hm2 : (m_max : ℝ) = (idx k v : ℝ) := by
          exact_mod_cast (show m_max = idx k v by dsimp only [m_max]; omega)
        have hhi := (hu k).2; have hlo := (hv k).1
        dsimp only [c, idx] at hm hm2 ⊢; rw [← hm] at hhi; rw [← hm2] at hlo; linarith
      · have hm : (m_max : ℝ) = (idx k v : ℝ) + 1 := by
          exact_mod_cast (show m_max = idx k v + 1 by dsimp only [m_max]; omega)
        have hm2 : (m_max : ℝ) = (idx k u : ℝ) := by
          exact_mod_cast (show m_max = idx k u by dsimp only [m_max]; omega)
        have hhi := (hv k).2; have hlo := (hu k).1
        dsimp only [c, idx] at hm hm2 ⊢; rw [← hm] at hhi; rw [← hm2] at hlo; linarith
    · rintro ⟨hxk, hxr⟩
      refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
      · by_cases hrk : r = k
        · subst r; rw [hxk]; dsimp only [c]
          rcases hk_step with h1 | h2
          · have hm : (m_max : ℝ) = (idx k u : ℝ) + 1 := by
              exact_mod_cast (show m_max = idx k u + 1 by dsimp only [m_max]; omega)
            dsimp only [idx] at hm; rw [hm]
            exact ⟨div_le_div_of_nonneg_right (by linarith) (hN_pos k).le, le_rfl⟩
          · have hm : (m_max : ℝ) = (idx k u : ℝ) := by
              exact_mod_cast (show m_max = idx k u by dsimp only [m_max]; omega)
            dsimp only [idx] at hm; rw [hm]
            exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (hN_pos k).le⟩
        · exact hxr r hrk
      · by_cases hrk : r = k
        · subst r; rw [hxk]; dsimp only [c]
          rcases hk_step with h1 | h2
          · have hm : (m_max : ℝ) = (idx k v : ℝ) := by
              exact_mod_cast (show m_max = idx k v by dsimp only [m_max]; omega)
            dsimp only [idx] at hm; rw [hm]
            exact ⟨le_rfl, div_le_div_of_nonneg_right (by linarith) (hN_pos k).le⟩
          · have hm : (m_max : ℝ) = (idx k v : ℝ) + 1 := by
              exact_mod_cast (show m_max = idx k v + 1 by dsimp only [m_max]; omega)
            dsimp only [idx] at hm; rw [hm]
            exact ⟨div_le_div_of_nonneg_right (by linarith) (hN_pos k).le, le_rfl⟩
        · have heq := heq_other r hrk
          dsimp only [a, b, idx] at hxr heq; rw [← heq]; exact hxr r hrk

/-- **Equivalence for $\ell = 1$ (`L1555–1558`)**: `stageWordSingle 0 i` and `stageWordSingle 0 i'`
satisfy `StageWordCubeAdjacent` if and only if `CubeAdjacent i i'`. -/
theorem stageWordCubeAdjacent_stageWordSingle_iff {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    (i i' : CubeIndex n) :
    StageWordCubeAdjacent hn (stageWordSingle 0 i) (stageWordSingle 0 i') ↔ CubeAdjacent i i' := by
  have hsingle_idx : ∀ (r : Fin d) (j : CubeIndex n),
      wordCoordIndex (n r) (projCubeStageWord r (stageWordSingle 0 j)) = (j r : ℕ) := fun r j ↦ by
    let z0 : UnitCube d := fun _ ↦ ⟨0, by norm_num⟩
    have h1 := congrArg (fun z : Set.Icc (0 : ℝ) 1 ↦ (z : ℝ))
      (stageMap_ofAutonomous_fractalCubeMap_coord hn (stageWordSingle 0 j) z0 r)
    rw [(NonautonomousIFS.ofAutonomous _).stageMap_stageWordSingle 0 j,
      NonautonomousIFS.ofAutonomous_map, coe_fractalCubeMap_apply,
      coe_stageMap_unitIntervalGrid_apply (hn r), pow_one] at h1
    dsimp only [z0] at h1
    have hnr0 : (n r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn r; omega)
    rw [div_eq_div_iff hnr0 hnr0] at h1
    have h2 := mul_right_cancel₀ hnr0 h1
    exact_mod_cast (show (wordCoordIndex (n r) (projCubeStageWord r (stageWordSingle 0 j)) : ℝ) =
      (j r : ℝ) by linarith)
  simp only [stageWordCubeAdjacent_iff_wordCoordIndex hn, CubeAdjacent, hsingle_idx, Fin.ext_iff]

/-- **Concrete examples in `L1558–1563`**: for $d \ge 2$ and $n_k \ge 2$, $(0, 0, \dots, 0)$ is
adjacent to $(1, 0, \dots, 0)$ and to $(0, 1, 0, \dots, 0)$, whereas $(1, 0, \dots, 0)$ and
$(0, 1, 0, \dots, 0)$ are not adjacent. -/
theorem cubeAdjacent_standard_examples {d : ℕ} (hd : 2 ≤ d) {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k) :
    let z : CubeIndex n := fun k ↦ ⟨0, by have := hn k; omega⟩
    let e0 : CubeIndex n := Function.update z ⟨0, by omega⟩ ⟨1, by have := hn ⟨0, by omega⟩; omega⟩
    let e1 : CubeIndex n := Function.update z ⟨1, by omega⟩ ⟨1, by have := hn ⟨1, by omega⟩; omega⟩
    CubeAdjacent z e0 ∧ CubeAdjacent z e1 ∧ ¬ CubeAdjacent e0 e1 := by
  intro z e0 e1
  have hk01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by simp
  refine ⟨⟨⟨0, by omega⟩, Or.inl (by simp [z, e0]), fun r hr ↦ by simp [e0, hr]⟩,
    ⟨⟨1, by omega⟩, Or.inl (by simp [z, e1]), fun r hr ↦ by simp [e1, hr]⟩, ?_⟩
  rintro ⟨k, _, heq⟩
  by_cases hk0 : k = ⟨0, by omega⟩
  · have h1 := heq ⟨1, by omega⟩ (hk0 ▸ hk01.symm)
    dsimp only [e0, e1, z] at h1
    rw [Function.update_of_ne hk01.symm, Function.update_self] at h1
    exact absurd (Fin.ext_iff.mp h1) (by norm_num)
  · have h0 := heq ⟨0, by omega⟩ (Ne.symm hk0)
    dsimp only [e0, e1, z] at h0
    rw [Function.update_self, Function.update_of_ne hk01] at h0
    exact absurd (Fin.ext_iff.mp h0) (by norm_num)

private lemma lastCases_eta {d : ℕ} {n : Fin (d + 1) → ℕ} (x : CubeIndex n) :
    Fin.lastCases (x (Fin.last d)) (fun r ↦ x r.castSucc) = x :=
  funext fun k ↦ Fin.lastCases Fin.lastCases_last (fun r ↦ Fin.lastCases_castSucc r) k

private lemma lastCases_inj {d : ℕ} {n : Fin (d + 1) → ℕ}
    {t₁ t₂ : Fin (n (Fin.last d))} {u₁ u₂ : CubeIndex (fun r : Fin d ↦ n r.castSucc)}
    (h : (Fin.lastCases t₁ u₁ : CubeIndex n) = Fin.lastCases t₂ u₂) :
    t₁ = t₂ ∧ u₁ = u₂ :=
  ⟨by simpa using congrFun h (Fin.last d),
   funext fun r ↦ by simpa using congrFun h r.castSucc⟩

private lemma cubeAdjacent_lastCases_slice {d : ℕ} {n : Fin (d + 1) → ℕ}
    (t : Fin (n (Fin.last d))) {u v : CubeIndex (fun r : Fin d ↦ n r.castSucc)}
    (h : CubeAdjacent u v) :
    CubeAdjacent (Fin.lastCases t u) (Fin.lastCases t v) := by
  obtain ⟨k, hstep, heq⟩ := h
  refine ⟨k.castSucc, ?_, fun r hr ↦ ?_⟩
  · simpa using hstep
  · revert hr
    refine Fin.lastCases ?_ (fun s ↦ ?_) r
    · intro _; simp
    · intro hs
      have hsk : s ≠ k := fun hEq ↦ hs (hEq ▸ rfl)
      simpa using heq s hsk

private lemma cubeAdjacent_lastCases_step {d : ℕ} {n : Fin (d + 1) → ℕ}
    {t₁ t₂ : Fin (n (Fin.last d))} (ht : (t₁ : ℕ) + 1 = (t₂ : ℕ) ∨ (t₂ : ℕ) + 1 = (t₁ : ℕ))
    (u : CubeIndex (fun r : Fin d ↦ n r.castSucc)) :
    CubeAdjacent (Fin.lastCases t₁ u) (Fin.lastCases t₂ u) := by
  refine ⟨Fin.last d, by simpa using ht, fun r hr ↦ ?_⟩
  revert hr
  refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun s _ ↦ by simp) r

private lemma reflTransGen_symm {α : Type*} {R : α → α → Prop}
    (hsymm : ∀ ⦃x y⦄, R x y → R y x) {a b : α}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact (Relation.ReflTransGen.single (hsymm hstep)).trans ih

private lemma fin_chain_in_univ {n : Fin 1 → ℕ} (hm : 2 ≤ n 0) {S : Set (CubeIndex n)}
    (hS : S = Set.univ) (i : CubeIndex n) :
    Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b)
      (fun r ↦ ⟨0, by rw [Subsingleton.elim r 0]; omega⟩) i := by
  let c (k : ℕ) (hk : k < n 0) : CubeIndex n :=
    fun r ↦ ⟨k, by rw [Subsingleton.elim r 0]; exact hk⟩
  have hchain : ∀ (k : ℕ) (hk : k < n 0),
      Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b)
        (fun r ↦ ⟨0, by rw [Subsingleton.elim r 0]; omega⟩) (c k hk) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail ⟨hS ▸ Set.mem_univ _, hS ▸ Set.mem_univ _, ?_⟩
      exact ⟨0, Or.inl rfl, fun r hr ↦ (hr (Subsingleton.elim r 0)).elim⟩
  have hi : i = c (i 0).1 (i 0).2 := funext fun r ↦ by
    cases Subsingleton.elim r 0; rfl
  rw [hi]
  exact hchain (i 0).1 (i 0).2

/-- Grid-connectivity under missing-point bound: if `n k ≥ 2` for all `k : Fin d` and
`#(I \ S) < d`, then every two elements of `S` are joined by a `CubeAdjacent` chain inside `S`. -/
theorem cubeAdjacent_connected_of_compl_ncard_lt :
    ∀ {d : ℕ} {n : Fin d → ℕ} (_ : ∀ k, 2 ≤ n k) {S : Set (CubeIndex n)},
      ((Set.univ : Set (CubeIndex n)) \ S).ncard < d →
      ∀ {i j : CubeIndex n}, i ∈ S → j ∈ S →
        Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b) i j
  | 0, _, _, _, hlt, _, _, _, _ => (Nat.not_lt_zero _ hlt).elim
  | 1, n, hn, S, hlt, i, j, _, _ => by
    have hempty : (Set.univ : Set (CubeIndex n)) \ S = ∅ :=
      (Set.ncard_eq_zero (hs := Set.toFinite _)).mp (Nat.lt_one_iff.mp hlt)
    have hS : S = Set.univ := Set.eq_univ_of_forall fun x ↦ by
      by_contra hx; exact Set.notMem_empty x (hempty ▸ ⟨Set.mem_univ x, hx⟩)
    have hi := fin_chain_in_univ (hn 0) hS i
    have hj := fin_chain_in_univ (hn 0) hS j
    exact (reflTransGen_symm (fun _ _ ⟨ha, hb, hab⟩ ↦ ⟨hb, ha, hab.symm⟩) hi).trans hj
  | d + 2, n, hn, S, hlt, i, j, hi, hj => by
    classical
    let d' := d + 1
    let n₀ : Fin d' → ℕ := fun r ↦ n r.castSucc
    have hn₀ : ∀ r : Fin d', 2 ≤ n₀ r := fun r ↦ hn r.castSucc
    let m := n (Fin.last d')
    have hm : 2 ≤ m := hn (Fin.last d')
    let slice (t : Fin m) : Set (CubeIndex n₀) := {u | Fin.lastCases t u ∈ S}
    let miss (t : Fin m) : Set (CubeIndex n₀) := (Set.univ : Set (CubeIndex n₀)) \ slice t
    have hcard_n₀ : d' < (Set.univ : Set (CubeIndex n₀)).ncard := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi]
      simp only [Fintype.card_fin]
      have hpow : 2 ^ d' ≤ ∏ r : Fin d', n₀ r := by
        calc 2 ^ d' = ∏ _ : Fin d', 2 := by rw [Finset.prod_const, Finset.card_fin]
          _ ≤ ∏ r : Fin d', n₀ r := Finset.prod_le_prod fun r _ ↦ hn₀ r
      exact Nat.lt_two_pow_self.trans_le hpow
    have hsum_miss : ∑ t : Fin m, (miss t).ncard = ((Set.univ : Set (CubeIndex n)) \ S).ncard := by
      let C := ((Set.univ : Set (CubeIndex n)) \ S).toFinset
      have hC_card : C.card = ((Set.univ : Set (CubeIndex n)) \ S).ncard :=
        (Set.ncard_eq_toFinset_card' _).symm
      rw [← hC_card]
      let Mfin (t : Fin m) : Finset (CubeIndex n₀) := (miss t).toFinset
      have hM_card : ∀ t, (miss t).ncard = (Mfin t).card := fun t ↦ Set.ncard_eq_toFinset_card' _
      simp_rw [hM_card, ← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ Fin.lastCases p.1 p.2)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun x hx ↦ ?_)
      · have hp' : p.2 ∈ miss p.1 := Set.mem_toFinset.mp (Finset.mem_sigma.mp hp).2
        exact Set.mem_toFinset.mpr ⟨Set.mem_univ _, hp'.2⟩
      · obtain ⟨ht, hu⟩ := lastCases_inj h
        exact Sigma.ext ht (heq_of_eq hu)
      · have hx' := Set.mem_toFinset.mp hx
        refine ⟨⟨x (Fin.last d'), fun r ↦ x r.castSucc⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Set.mem_toFinset.mpr ⟨Set.mem_univ _,
            fun hmem ↦ hx'.2 (lastCases_eta x ▸ hmem)⟩⟩, lastCases_eta x⟩
    have hsum_le : ∑ t : Fin m, (miss t).ncard ≤ d' := by omega
    have hlift : ∀ (t : Fin m), (miss t).ncard < d' →
        ∀ {u v : CubeIndex n₀}, u ∈ slice t → v ∈ slice t →
          Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b)
            (Fin.lastCases t u) (Fin.lastCases t v) := by
      intro t ht u v hu hv
      have hsub := cubeAdjacent_connected_of_compl_ncard_lt hn₀ ht hu hv
      clear hv
      induction hsub with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        exact ih.tail ⟨hstep.1, hstep.2.1, cubeAdjacent_lastCases_slice t hstep.2.2⟩
    by_cases hall_good : ∀ t : Fin m, (miss t).ncard < d'
    · have hslice_ne : ∀ t : Fin m, (slice t).Nonempty := fun t ↦ by
        by_contra hemp
        have hm_univ : miss t = Set.univ := by
          ext u; simp [miss, Set.not_nonempty_iff_eq_empty.mp hemp]
        have := hall_good t; rw [hm_univ] at this; omega
      obtain ⟨u₀, hu₀⟩ := hslice_ne ⟨0, by omega⟩
      let base : CubeIndex n := Fin.lastCases (⟨0, by omega⟩ : Fin m) u₀
      have hto_base : ∀ (k : ℕ) (hk : k < m) (u : CubeIndex n₀),
          u ∈ slice ⟨k, hk⟩ →
          Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b)
            base (Fin.lastCases (⟨k, hk⟩ : Fin m) u) := by
        intro k
        induction k with
        | zero => intro hk u hu; exact hlift ⟨0, hk⟩ (hall_good _) hu₀ hu
        | succ k ih =>
          intro hk u hu
          let tk : Fin m := ⟨k, by omega⟩
          let tk1 : Fin m := ⟨k + 1, hk⟩
          have htk_ne : tk ≠ tk1 := by simp [tk, tk1]
          have hpair_le : (miss tk ∪ miss tk1).ncard ≤ d' := by
            have h1 := Set.ncard_union_le (miss tk) (miss tk1)
            have h2 : (miss tk).ncard + (miss tk1).ncard ≤ ∑ t : Fin m, (miss t).ncard := by
              rw [← Finset.sum_pair (f := fun t : Fin m ↦ (miss t).ncard) htk_ne]
              exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            omega
          have hinter_ne : (slice tk ∩ slice tk1).Nonempty := by
            by_contra hemp
            have huniv : miss tk ∪ miss tk1 = Set.univ := by
              ext w
              simp only [miss, Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and, iff_true]
              by_contra hboth
              push Not at hboth
              exact hemp ⟨w, hboth⟩
            rw [huniv] at hpair_le; omega
          obtain ⟨umid, humid_k, humid_k1⟩ := hinter_ne
          have h1 := ih (by omega) umid humid_k
          have h2 : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b)
              (Fin.lastCases tk umid) (Fin.lastCases tk1 umid) :=
            Relation.ReflTransGen.single ⟨humid_k, humid_k1,
              cubeAdjacent_lastCases_step (Or.inl rfl) umid⟩
          have h3 := hlift tk1 (hall_good tk1) humid_k1 hu
          exact (h1.trans h2).trans h3
      have hi_eq : i = Fin.lastCases (i (Fin.last d')) (fun r ↦ i r.castSucc) :=
        (lastCases_eta i).symm
      have hj_eq : j = Fin.lastCases (j (Fin.last d')) (fun r ↦ j r.castSucc) :=
        (lastCases_eta j).symm
      have hi_c := hto_base (i (Fin.last d')).1 (i (Fin.last d')).2
        (fun r ↦ i r.castSucc) (by change _ ∈ S; rwa [← hi_eq])
      have hj_c := hto_base (j (Fin.last d')).1 (j (Fin.last d')).2
        (fun r ↦ j r.castSucc) (by change _ ∈ S; rwa [← hj_eq])
      rw [hi_eq, hj_eq]
      exact (reflTransGen_symm (fun _ _ ⟨ha, hb, hab⟩ ↦ ⟨hb, ha, hab.symm⟩) hi_c).trans hj_c
    · push Not at hall_good
      obtain ⟨t₀, ht₀_ge⟩ := hall_good
      have hother_zero : ∀ t : Fin m, t ≠ t₀ → (miss t).ncard = 0 := fun t ht ↦ by
        have hpair : (miss t₀).ncard + (miss t).ncard ≤ ∑ s : Fin m, (miss s).ncard := by
          rw [← Finset.sum_pair (f := fun s : Fin m ↦ (miss s).ncard) ht.symm]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      have hother_univ : ∀ t : Fin m, t ≠ t₀ → ∀ u : CubeIndex n₀, u ∈ slice t := fun t ht u ↦ by
        have hemp : miss t = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp (hother_zero t ht)
        by_contra hnot
        exact Set.notMem_empty u (hemp ▸ ⟨Set.mem_univ u, hnot⟩)
      have ht₀_ne : (slice t₀).Nonempty := by
        by_contra hemp
        have hm_univ : miss t₀ = Set.univ := by
          ext u; simp [miss, Set.not_nonempty_iff_eq_empty.mp hemp]
        have hle : (miss t₀).ncard ≤ ∑ s : Fin m, (miss s).ncard :=
          Finset.single_le_sum (f := fun s : Fin m ↦ (miss s).ncard)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t₀)
        rw [hm_univ] at hle; omega
      obtain ⟨u₀, hu₀⟩ := ht₀_ne
      have hu₀_all : ∀ t : Fin m, u₀ ∈ slice t := fun t ↦ by
        by_cases ht : t = t₀
        · exact ht ▸ hu₀
        · exact hother_univ t ht u₀
      let base : CubeIndex n := Fin.lastCases (⟨0, by omega⟩ : Fin m) u₀
      have hcol : ∀ (k : ℕ) (hk : k < m),
          Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b)
            base (Fin.lastCases (⟨k, hk⟩ : Fin m) u₀) := by
        intro k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ k ih =>
          intro hk
          exact (ih (by omega)).tail ⟨hu₀_all ⟨k, by omega⟩, hu₀_all ⟨k + 1, hk⟩,
            cubeAdjacent_lastCases_step (Or.inl rfl) u₀⟩
      have hto_base : ∀ x : CubeIndex n, x ∈ S →
          Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b) base x := by
        intro x hx
        let ux : CubeIndex n₀ := fun r ↦ x r.castSucc
        have hx_eq : x = Fin.lastCases (x (Fin.last d')) ux := (lastCases_eta x).symm
        rw [hx_eq]
        by_cases htx : x (Fin.last d') = t₀
        · rw [htx]
          have hux_mem : Fin.lastCases t₀ ux ∈ S := htx ▸ hx_eq ▸ hx
          by_cases hlt_m : t₀.1 + 1 < m
          · let t' : Fin m := ⟨t₀.1 + 1, hlt_m⟩
            have ht'_ne : t' ≠ t₀ := by
              intro h; have := Fin.ext_iff.mp h; dsimp [t'] at this; omega
            have h1 := hcol t'.1 t'.2
            have h2 := hlift t' (by rw [hother_zero t' ht'_ne]; omega)
              (hu₀_all t') (hother_univ t' ht'_ne ux)
            have h3 : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b)
                (Fin.lastCases t' ux) (Fin.lastCases t₀ ux) :=
              Relation.ReflTransGen.single
                ⟨hother_univ t' ht'_ne ux, hux_mem,
                  cubeAdjacent_lastCases_step (Or.inr rfl) ux⟩
            exact (h1.trans h2).trans h3
          · have hpos : 0 < t₀.1 := by omega
            let t' : Fin m := ⟨t₀.1 - 1, by omega⟩
            have ht'_ne : t' ≠ t₀ := by
              intro h; have := Fin.ext_iff.mp h; dsimp [t'] at this; omega
            have h1 := hcol t'.1 t'.2
            have h2 := hlift t' (by rw [hother_zero t' ht'_ne]; omega)
              (hu₀_all t') (hother_univ t' ht'_ne ux)
            have h3 : Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ CubeAdjacent a b)
                (Fin.lastCases t' ux) (Fin.lastCases t₀ ux) :=
              Relation.ReflTransGen.single
                ⟨hother_univ t' ht'_ne ux, hux_mem,
                  cubeAdjacent_lastCases_step (Or.inl (by dsimp [t']; omega)) ux⟩
            exact (h1.trans h2).trans h3
        · have h1 := hcol (x (Fin.last d')).1 (x (Fin.last d')).2
          have h2 := hlift (x (Fin.last d')) (by rw [hother_zero _ htx]; omega)
            (hu₀_all _) (hx_eq ▸ hx)
          exact h1.trans h2
      exact (reflTransGen_symm (fun _ _ ⟨ha, hb, hab⟩ ↦ ⟨hb, ha, hab.symm⟩)
        (hto_base i hi)).trans (hto_base j hj)

/-- Under `#(I \ I^{(j)}) < d` for all `j`, two `CubeAdjacent` indices at stage `s` have
nonempty intersection of their `stagePiece`s $f_i(J_{s+1}) \cap f_{i'}(J_{s+1})$. -/
theorem nonempty_inter_stagePiece_of_cubeAdjacent {d : ℕ} {n : Fin d → ℕ} (hn : ∀ k, 2 ≤ n k)
    {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hcard : ∀ j : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω j).1).ncard < d)
    (s : ℕ) {a b : ↥(ω s).1} (hab : CubeAdjacent a.1 b.1) :
    (((fractalCubeNIFS hn ω).map s a '' (fractalCubeNIFS hn ω).shiftedLimitSet (s + 1)) ∩
      ((fractalCubeNIFS hn ω).map s b ''
        (fractalCubeNIFS hn ω).shiftedLimitSet (s + 1))).Nonempty := by
  classical
  obtain ⟨k, hstep, heq_other⟩ := hab
  have hd_le_prod : d ≤ ∏ ℓ ∈ Finset.univ.erase k, n ℓ := by
    have hd_pos : 1 ≤ d := Nat.zero_lt_of_lt k.2
    have hcard_erase : (Finset.univ.erase k).card = d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    have hpow : 2 ^ (d - 1) ≤ ∏ ℓ ∈ Finset.univ.erase k, n ℓ := by
      calc 2 ^ (d - 1) = ∏ _ ∈ Finset.univ.erase k, 2 := by rw [Finset.prod_const, hcard_erase]
        _ ≤ ∏ ℓ ∈ Finset.univ.erase k, n ℓ := Finset.prod_le_prod fun ℓ _ ↦ hn ℓ
    have hlt2 : d - 1 < 2 ^ (d - 1) := Nat.lt_two_pow_self
    omega
  obtain ⟨xStar, hxStar⟩ := exists_coreLine_subset_fractalCubeLimitSet hn
    (ω := fun j ↦ ω (s + 1 + j)) k (fun j ↦ (hcard (s + 1 + j)).trans_le hd_le_prod)
  have hshift := shiftedLimitSet_fractalCubeNIFS_eq hn ω (s + 1)
  let x0 : UnitCube d := Function.update xStar k ⟨0, by norm_num⟩
  let x1 : UnitCube d := Function.update xStar k ⟨1, by norm_num⟩
  have hx0_mem : x0 ∈ (fractalCubeNIFS hn ω).shiftedLimitSet (s + 1) := by
    rw [hshift]; exact hxStar fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
  have hx1_mem : x1 ∈ (fractalCubeNIFS hn ω).shiftedLimitSet (s + 1) := by
    rw [hshift]; exact hxStar fun ℓ hℓ ↦ Function.update_of_ne hℓ _ _
  rw [fractalCubeNIFS_map hn ω s a, fractalCubeNIFS_map hn ω s b]
  rcases hstep with h1 | h2
  · refine ⟨fractalCubeMap n a.1 x1, ⟨x1, hx1_mem, rfl⟩, ⟨x0, hx0_mem, funext fun r ↦ ?_⟩⟩
    by_cases hrk : r = k
    · subst r; apply Subtype.ext
      simp only [coe_fractalCubeMap_apply, x1, x0, Function.update_self]
      have h1' : (b.1 k : ℝ) = (a.1 k : ℝ) + 1 := by exact_mod_cast h1.symm
      rw [h1']; ring
    · simp [fractalCubeMap, x1, x0, hrk, heq_other r hrk]
  · refine ⟨fractalCubeMap n b.1 x1, ⟨x0, hx0_mem, funext fun r ↦ ?_⟩, ⟨x1, hx1_mem, rfl⟩⟩
    by_cases hrk : r = k
    · subst r; apply Subtype.ext
      simp only [coe_fractalCubeMap_apply, x1, x0, Function.update_self]
      have h2' : (a.1 k : ℝ) = (b.1 k : ℝ) + 1 := by exact_mod_cast h2.symm
      rw [h2']; ring
    · simp [fractalCubeMap, x1, x0, hrk, heq_other r hrk]

/-- Under `#(I \ I^{(j)}) < d` for all `j`, every single-step nerve $\mathcal{N}_{s, s+1}$ of
`fractalCubeNIFS hn ω` is connected (`L1573–1597`). -/
theorem isConnectedComplex_nerveComplex_succ_fractalCubeNIFS {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ k, 2 ≤ n k) {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hcard : ∀ j : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω j).1).ncard < d) (s : ℕ) :
    ((fractalCubeNIFS hn ω).nerveComplex s (s + 1)).toPreAbstractSimplicialComplex
      |>.IsConnectedComplex := by
  classical
  let Φ := fractalCubeNIFS hn ω
  let a₀ : ↥(ω s).1 := Classical.arbitrary ↥(ω s).1
  rw [isConnectedComplex_iff]
  refine ⟨⟨⟨stageWordSingle s a₀, (Φ.nerveComplex s (s + 1)).singleton_mem _⟩⟩,
    ⟨fun c₁ c₂ ↦ ?_⟩⟩
  rcases Quot.exists_rep c₁ with ⟨⟨u, hu⟩, rfl⟩
  rcases Quot.exists_rep c₂ with ⟨⟨v, hv⟩, rfl⟩
  rw [simplicialComponents_mk_eq_iff]
  let ia : ↥(ω s).1 := stageWordOneEquiv (fun r ↦ ↥(ω r).1) s u
  let ib : ↥(ω s).1 := stageWordOneEquiv (fun r ↦ ↥(ω r).1) s v
  have hu_eq : u = stageWordSingle s ia :=
    ((stageWordOneEquiv (fun r ↦ ↥(ω r).1) s).symm_apply_apply u).symm.trans
      (stageWordOneEquiv_symm_apply (I := fun r ↦ ↥(ω r).1) s ia)
  have hv_eq : v = stageWordSingle s ib :=
    ((stageWordOneEquiv (fun r ↦ ↥(ω r).1) s).symm_apply_apply v).symm.trans
      (stageWordOneEquiv_symm_apply (I := fun r ↦ ↥(ω r).1) s ib)
  have hchain := cubeAdjacent_connected_of_compl_ncard_lt hn (hcard s) ia.2 ib.2
  have hlift : ∀ {x y : CubeIndex n} (hx : x ∈ (ω s).1) (hy : y ∈ (ω s).1),
      Relation.ReflTransGen (fun p q ↦ p ∈ (ω s).1 ∧ q ∈ (ω s).1 ∧ CubeAdjacent p q) x y →
      (Φ.nerveComplex s (s + 1)).toPreAbstractSimplicialComplex.EdgePathRel
        ⟨stageWordSingle s ⟨x, hx⟩, (Φ.nerveComplex s (s + 1)).singleton_mem _⟩
        ⟨stageWordSingle s ⟨y, hy⟩, (Φ.nerveComplex s (s + 1)).singleton_mem _⟩ := by
    intro x y hx hy hrel
    induction hrel with
    | refl => exact edgePathRel_refl _
    | tail _ hstep ih =>
      refine edgePathRel_trans (ih hstep.1) (edgePathRel_pair ?_)
      let wx := stageWordSingle (I := fun r ↦ ↥(ω r).1) s ⟨_, hstep.1⟩
      let wy := stageWordSingle (I := fun r ↦ ↥(ω r).1) s ⟨_, hstep.2.1⟩
      change ({wx, wy} : Finset _) ∈ Φ.nerveComplex s (s + 1)
      rw [Φ.mem_nerveComplex_iff]
      refine ⟨Finset.insert_nonempty _ _, ?_⟩
      have hinter : (⋂ w ∈ ({wx, wy} : Finset _), Φ.stagePiece s (s + 1) w) =
          Φ.stagePiece s (s + 1) wx ∩ Φ.stagePiece s (s + 1) wy := by
        ext z; simp
      rw [hinter, Φ.stagePiece_def, Φ.stagePiece_def, Φ.stageMap_stageWordSingle,
        Φ.stageMap_stageWordSingle]
      exact nonempty_inter_stagePiece_of_cubeAdjacent hn hcard s hstep.2.2
  have hed := hlift ia.2 ib.2 hchain
  have h1 : (⟨u, hu⟩ : (Φ.nerveComplex s (s + 1)).toPreAbstractSimplicialComplex.vertices) =
      ⟨stageWordSingle s ia, (Φ.nerveComplex s (s + 1)).singleton_mem _⟩ := Subtype.ext hu_eq
  have h2 : (⟨v, hv⟩ : (Φ.nerveComplex s (s + 1)).toPreAbstractSimplicialComplex.vertices) =
      ⟨stageWordSingle s ib, (Φ.nerveComplex s (s + 1)).singleton_mem _⟩ := Subtype.ext hv_eq
  rwa [h1, h2]

/-- **Theorem 6.5 (`th:connectedSq`, `L1567–1599`)**: if `#(I \ I^{(j)}) < d` for every stage `j`,
then the fractal cube limit set $J$ is connected, locally connected, and path-connected. -/
theorem isConnected_locallyConnected_isPathConnected_fractalCubeLimitSet {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ k, 2 ≤ n k) {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hcard : ∀ j : ℕ, ((Set.univ : Set (CubeIndex n)) \ (ω j).1).ncard < d) :
    _root_.IsConnected (fractalCubeLimitSet hn ω) ∧
      LocallyConnectedSpace ↥(fractalCubeLimitSet hn ω) ∧
      IsPathConnected (fractalCubeLimitSet hn ω) := by
  let Φ := fractalCubeNIFS hn ω
  have hsucc : ∀ s : ℕ,
      (Φ.nerveComplex s (s + 1)).toPreAbstractSimplicialComplex.IsConnectedComplex :=
    isConnectedComplex_nerveComplex_succ_fractalCubeNIFS hn hcard
  have hconn : _root_.IsConnected Φ.limitSet := Φ.isConnected_limitSet_of_forall_nerve_succ hsucc
  have hloc : LocallyConnectedSpace ↥Φ.limitSet :=
    (Φ.locallyConnected_and_components_pathConnected fun m ↦ hsucc (m + 1)).1
  have _ : CompactSpace ↥Φ.limitSet := isCompact_iff_compactSpace.mp Φ.isCompact_limitSet
  have _ : ConnectedSpace ↥Φ.limitSet := isConnected_iff_connectedSpace.mp hconn
  have _ : PathConnectedSpace ↥Φ.limitSet :=
    TopologicalSpace.pathConnectedSpace_of_compact_locallyConnected ↥Φ.limitSet
  have himg : Φ.limitSet = Subtype.val '' (Set.univ : Set ↥Φ.limitSet) := by
    rw [Set.image_univ, Subtype.range_coe]
  have hpath : IsPathConnected Φ.limitSet := by
    rw [himg]; exact isPathConnected_univ.image continuous_subtype_val
  exact ⟨hconn, hloc, hpath⟩

/-! ### 4. Axis cuts and total disconnectedness (`def:cut`, `lem:cut`, `cor:totDiscSq`) -/

/-- **Definition 6.6 (`def:cut`, `L1611–1616`)**: `S ⊆ I` has a cut normal to the $x_k$-axis when
some coordinate index `ik : Fin (n k)` does not appear in the `k`-th projection of `S`. -/
abbrev HasAxisCut {d : ℕ} {n : Fin d → ℕ} (k : Fin d) (S : Set (CubeIndex n)) : Prop :=
  ∃ ik : Fin (n k), ik ∉ (fun i : CubeIndex n ↦ i k) '' S

/-- **Lemma 6.7 (`lem:cut`, `L1618–1639`, general connected-subset form)**: if stage `j`
(corresponding to $I^{(j+1)}$) has a cut normal to the $x_k$-axis, then for every connected
subset `C ⊆ fractalCubeLimitSet hn ω`, $\mathrm{diam}(\pi_k(C)) \le (n_k - 1) / n_k^{j+1}$. -/
theorem diam_coordProj_le_of_hasAxisCut {d : ℕ} {n : Fin d → ℕ} (hn : ∀ r, 2 ≤ n r)
    {ω : ℕ → NonemptySubsets (CubeIndex n)} {j : ℕ} {k : Fin d}
    (hcut : HasAxisCut k (ω j).1) {C : Set (UnitCube d)}
    (hC_sub : C ⊆ fractalCubeLimitSet hn ω) (hC_conn : IsPreconnected C) :
    Metric.diam (cubeCoordProj k '' C) ≤ ((n k : ℝ) - 1) / ((n k : ℝ) ^ (j + 1)) := by
  have hnk2 : 2 ≤ n k := hn k
  have hnk_pos : (0 : ℝ) < (n k : ℝ) := by positivity
  have hpow_pos : (0 : ℝ) < (n k : ℝ) ^ (j + 1) := pow_pos hnk_pos (j + 1)
  have h1_le : (1 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (by omega : 1 ≤ n k)
  have hbound_nn : 0 ≤ ((n k : ℝ) - 1) / ((n k : ℝ) ^ (j + 1)) :=
    div_nonneg (by linarith) hpow_pos.le
  obtain ⟨ik, hik⟩ := hcut
  have hgap : ∀ (x : UnitCube d), x ∈ fractalCubeLimitSet hn ω →
      ∀ q : ℤ, ¬ ((n k : ℝ) * (q : ℝ) + (ik : ℝ) < (x k : ℝ) * (n k : ℝ) ^ (j + 1) ∧
        (x k : ℝ) * (n k : ℝ) ^ (j + 1) < (n k : ℝ) * (q : ℝ) + (ik : ℝ) + 1) := by
    intro x hx q ⟨hgt, hlt⟩
    rw [fractalCubeLimitSet_def, NonautonomousIFS.mem_limitSet_iff] at hx
    rcases hx with ⟨τ, rfl⟩
    let Φ := fractalCubeNIFS hn ω
    let y := ((Φ.shift (j + 1)).codingMap (tailCode τ (j + 1)))
    have hcod := Φ.codingMap_eq_stageMap_shift τ (j + 1)
    have hcoord := stageMap_fractalCubeNIFS_coord hn ω (prefixWord τ (j + 1)) y k
    rw [liftSubStageWord_prefixWord, projCubeStageWord_prefixWord] at hcoord
    have hval : ((Φ.codingMap τ) k : ℝ) =
        ((y k : ℝ) + (wordCoordIndex (n k) (prefixWord (fun r ↦ (τ r).1 k) (j + 1)) : ℝ)) /
          ((n k : ℝ) ^ (j + 1)) := by
      rw [hcod, hcoord, coe_stageMap_unitIntervalGrid_apply (hn k)]
    have hprod : ((Φ.codingMap τ) k : ℝ) * (n k : ℝ) ^ (j + 1) =
        (y k : ℝ) + (wordCoordIndex (n k) (prefixWord (fun r ↦ (τ r).1 k) (j + 1)) : ℝ) := by
      rw [hval, div_mul_cancel₀ _ hpow_pos.ne']
    rw [hprod] at hgt hlt
    let q' : ℕ := wordCoordIndex (n k) (prefixWord (fun r ↦ (τ r).1 k) j)
    let last : Fin (n k) := (τ j).1 k
    have hidx_eq : wordCoordIndex (n k) (prefixWord (fun r ↦ (τ r).1 k) (j + 1)) =
        n k * q' + last.1 := by
      rw [wordCoordIndex_succ, phiVertex_prefixWord, lastCoord_prefixWord]
    let A : ℤ := (n k : ℤ) * (q' : ℤ) + (last.1 : ℤ)
    let B : ℤ := (n k : ℤ) * q + (ik.1 : ℤ)
    have hA_real : ((wordCoordIndex (n k) (prefixWord (fun r ↦ (τ r).1 k) (j + 1)) : ℕ) : ℝ) =
        (A : ℝ) := by
      rw [hidx_eq]; dsimp only [A]; push_cast; rfl
    have hB_real : (n k : ℝ) * (q : ℝ) + (ik : ℝ) = (B : ℝ) := by dsimp only [B]; push_cast; rfl
    rw [hA_real, hB_real] at hgt hlt
    have hy0 : 0 ≤ (y k : ℝ) := (y k).2.1
    have hy1 : (y k : ℝ) ≤ 1 := (y k).2.2
    have hBA : (B : ℝ) < (A : ℝ) + 1 := by linarith
    have hAB : (A : ℝ) < (B : ℝ) + 1 := by linarith
    have hBA_z : B < A + 1 := by exact_mod_cast hBA
    have hAB_z : A < B + 1 := by exact_mod_cast hAB
    have hEq_z : A = B := by omega
    have hmodA : A % (n k : ℤ) = (last.1 : ℤ) := by
      dsimp only [A]
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast last.2)]
    have hmodB : B % (n k : ℤ) = (ik.1 : ℤ) := by
      dsimp only [B]
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast ik.2)]
    rw [hEq_z] at hmodA
    have hlast_eq : last = ik := Fin.ext (Int.ofNat.inj (hmodA.symm.trans hmodB))
    exact hik ⟨(τ j).1, (τ j).2, hlast_eq⟩
  have hproj_conn : IsPreconnected (cubeCoordProj k '' C) :=
    hC_conn.image _ (continuous_subtype_val.comp (continuous_apply k)).continuousOn
  refine Metric.diam_le_of_forall_dist_le hbound_nn ?_
  rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩
  let S' : Set ℝ := (fun t : ℝ ↦ t * (n k : ℝ) ^ (j + 1)) '' (cubeCoordProj k '' C)
  have hS'_conn : IsPreconnected S' :=
    hproj_conn.image _ (continuous_id.mul continuous_const).continuousOn
  let u : ℝ := cubeCoordProj k x * (n k : ℝ) ^ (j + 1)
  let v : ℝ := cubeCoordProj k y * (n k : ℝ) ^ (j + 1)
  have huS : u ∈ S' := ⟨cubeCoordProj k x, ⟨x, hxC, rfl⟩, rfl⟩
  have hvS : v ∈ S' := ⟨cubeCoordProj k y, ⟨y, hyC, rfl⟩, rfl⟩
  have hS'_gap : ∀ z ∈ S', ∀ q : ℤ,
      ¬ ((n k : ℝ) * (q : ℝ) + (ik : ℝ) < z ∧ z < (n k : ℝ) * (q : ℝ) + (ik : ℝ) + 1) := by
    rintro _ ⟨_, ⟨w, hwC, rfl⟩, rfl⟩ q
    exact hgap w (hC_sub hwC) q
  let q₀ : ℤ := ⌊(u - ((ik : ℝ) + 1)) / (n k : ℝ)⌋
  have hq₀_le : (q₀ : ℝ) ≤ (u - ((ik : ℝ) + 1)) / (n k : ℝ) := Int.floor_le _
  have hq₀_lt : (u - ((ik : ℝ) + 1)) / (n k : ℝ) < (q₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hu_lo : (n k : ℝ) * (q₀ : ℝ) + (ik : ℝ) + 1 ≤ u := by
    have := (le_div_iff₀ hnk_pos).mp hq₀_le; linarith
  have hu_lt_next : u < (n k : ℝ) * ((q₀ + 1 : ℤ) : ℝ) + (ik : ℝ) + 1 := by
    have := (div_lt_iff₀ hnk_pos).mp hq₀_lt; push_cast; linarith
  have hu_hi : u ≤ (n k : ℝ) * ((q₀ + 1 : ℤ) : ℝ) + (ik : ℝ) := by
    by_contra hgt
    exact hS'_gap u huS (q₀ + 1) ⟨by linarith, hu_lt_next⟩
  have hv_lo : (n k : ℝ) * (q₀ : ℝ) + (ik : ℝ) + 1 ≤ v := by
    by_contra hlt_v
    push Not at hlt_v
    have hv_le_B : v ≤ (n k : ℝ) * (q₀ : ℝ) + (ik : ℝ) := by
      by_contra hgt_v
      exact hS'_gap v hvS q₀ ⟨by linarith, hlt_v⟩
    let mid : ℝ := (n k : ℝ) * (q₀ : ℝ) + (ik : ℝ) + 1 / 2
    have hmid_mem : mid ∈ S' :=
      hS'_conn.ordConnected.out hvS huS ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    exact hS'_gap mid hmid_mem q₀ ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hv_hi : v ≤ (n k : ℝ) * ((q₀ + 1 : ℤ) : ℝ) + (ik : ℝ) := by
    by_contra hgt_v
    push Not at hgt_v
    have hv_ge : (n k : ℝ) * ((q₀ + 1 : ℤ) : ℝ) + (ik : ℝ) + 1 ≤ v := by
      by_contra hlt_v
      exact hS'_gap v hvS (q₀ + 1) ⟨hgt_v, by linarith⟩
    let mid : ℝ := (n k : ℝ) * ((q₀ + 1 : ℤ) : ℝ) + (ik : ℝ) + 1 / 2
    have hmid_mem : mid ∈ S' :=
      hS'_conn.ordConnected.out huS hvS ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    exact hS'_gap mid hmid_mem (q₀ + 1) ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have habs_uv : |u - v| ≤ (n k : ℝ) - 1 := by
    rw [abs_le]
    push_cast at hu_hi hv_hi
    constructor <;> linarith
  have hdiff : cubeCoordProj k x - cubeCoordProj k y = (u - v) / ((n k : ℝ) ^ (j + 1)) := by
    dsimp only [u, v]
    field_simp [hpow_pos.ne']
  rw [Real.dist_eq, hdiff, abs_div, abs_of_pos hpow_pos]
  exact div_le_div_of_nonneg_right habs_uv hpow_pos.le

/-- **Lemma 6.7 (`lem:cut`, `L1618–1622`, `ConnectedComponents` form)**: for every connected
component `C : ConnectedComponents ↥(fractalCubeLimitSet hn ω)`, if stage `j` has a cut normal to
the $x_k$-axis, then $\mathrm{diam}(\pi_k(C)) \le (n_k - 1) / n_k^{j+1}$. -/
theorem diam_coordProj_componentCarrier_le_of_hasAxisCut {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)} {j : ℕ} {k : Fin d}
    (hcut : HasAxisCut k (ω j).1) (C : ConnectedComponents ↥(fractalCubeLimitSet hn ω)) :
    Metric.diam (cubeCoordProj k '' (fractalCubeNIFS hn ω).componentCarrier C) ≤
      ((n k : ℝ) - 1) / ((n k : ℝ) ^ (j + 1)) :=
  diam_coordProj_le_of_hasAxisCut hn hcut
    ((fractalCubeNIFS hn ω).componentCarrier_subset_limitSet C)
    ((fractalCubeNIFS hn ω).isConnected_componentCarrier C).isPreconnected

/-- If stage `j` has a cut normal to the $x_k$-axis infinitely often, then every preconnected
subset `C ⊆ fractalCubeLimitSet hn ω` satisfies `diam (π_k(C)) = 0` (`L1647`). -/
theorem diam_coordProj_eq_zero_of_infinite_axisCut {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)} {k : Fin d}
    (hinf : {j : ℕ | HasAxisCut k (ω j).1}.Infinite) {C : Set (UnitCube d)}
    (hC_sub : C ⊆ fractalCubeLimitSet hn ω) (hC_conn : IsPreconnected C) :
    Metric.diam (cubeCoordProj k '' C) = 0 := by
  refine le_antisymm ?_ Metric.diam_nonneg
  by_contra hpos
  push Not at hpos
  have hinv_lt : (1 / (n k : ℝ)) < 1 := by
    rw [div_lt_one (by have := hn k; positivity)]
    exact_mod_cast (by have := hn k; omega : 1 < n k)
  have htend : Tendsto (fun j : ℕ ↦ ((n k : ℝ) - 1) * (1 / (n k : ℝ)) ^ (j + 1)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt).comp
        (tendsto_add_atTop_nat 1))
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hpos))
  obtain ⟨j, hj_cut, hj_gt⟩ := hinf.exists_gt M
  have hle := diam_coordProj_le_of_hasAxisCut hn hj_cut hC_sub hC_conn
  have hrw : ((n k : ℝ) - 1) / ((n k : ℝ) ^ (j + 1)) =
      ((n k : ℝ) - 1) * (1 / (n k : ℝ)) ^ (j + 1) := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hlt := hM j hj_gt.le
  linarith

/-- If stage `j` has a cut normal to the $x_k$-axis infinitely often, then every connected
component `C` of `fractalCubeLimitSet hn ω` satisfies `diam (π_k(C)) = 0` (`L1647`). -/
theorem diam_coordProj_componentCarrier_eq_zero_of_infinite_axisCut {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)} {k : Fin d}
    (hinf : {j : ℕ | HasAxisCut k (ω j).1}.Infinite)
    (C : ConnectedComponents ↥(fractalCubeLimitSet hn ω)) :
    Metric.diam (cubeCoordProj k '' (fractalCubeNIFS hn ω).componentCarrier C) = 0 :=
  diam_coordProj_eq_zero_of_infinite_axisCut hn hinf
    ((fractalCubeNIFS hn ω).componentCarrier_subset_limitSet C)
    ((fractalCubeNIFS hn ω).isConnected_componentCarrier C).isPreconnected

/-- **Corollary 6.8 (`cor:totDiscSq`, `L1641–1649`)**: if every coordinate `k : Fin d` has
infinitely many stages `j` with `HasAxisCut k (ω j).1`, then `fractalCubeLimitSet hn ω` is
totally disconnected. -/
theorem isTotallyDisconnected_fractalCubeLimitSet_of_infinite_axisCut {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ r, 2 ≤ n r) {ω : ℕ → NonemptySubsets (CubeIndex n)}
    (hinf : ∀ k : Fin d, {j : ℕ | HasAxisCut k (ω j).1}.Infinite) :
    IsTotallyDisconnected (fractalCubeLimitSet hn ω) := by
  intro C hC_sub hC_conn x hx y hy
  funext k
  apply Subtype.ext
  have hdiam0 := diam_coordProj_eq_zero_of_infinite_axisCut hn (hinf k) hC_sub hC_conn
  have hbdd : Bornology.IsBounded (cubeCoordProj k '' C) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨1, ?_⟩
    rintro _ ⟨z, -, rfl⟩
    rw [cubeCoordProj_apply, Real.norm_eq_abs, abs_of_nonneg (z k).2.1]
    exact (z k).2.2
  have hd := Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
  rw [hdiam0] at hd
  exact dist_le_zero.mp hd

end Papers.arxiv_2510_23255
