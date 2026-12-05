module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuaki Tsuruyama,
   "Kullback-Leibler Potential for Non-Ergodic Replication Dynamics:An Information-Theoretic Second
   Law", arXiv:2508.19894 (v2), https://arxiv.org/abs/2508.19894. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Papers.arxiv_2508_19894.DNAReplication
public import Papers.arxiv_2508_19894.SecondLaw

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Separable DNA Potential Landscape, Taylor Expansion, and Appendices C–D

Formalizes the parameterized nucleotide potential landscape $V(x,y)$ (`\label{fig:dna-landscape}`),
second-order local quadratic expansion, exact rational parameter verifications from Appendices C–D,
and an unconditional non-ergodic joint-hypothesis witness for the minimal second law
(`\label{thm:second-law-min-expanded}`) of Tatsuaki Tsuruyama (`arXiv:2508.19894v2`) under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.19894».dnaLandscapePotential`,
  `Papers.«arxiv-2508.19894».dnaLandscapePMF`,
  `Papers.«arxiv-2508.19894».dnaLandscapeMeasure`,
  `Papers.«arxiv-2508.19894».instIsProbabilityMeasureDnaLandscapeMeasure`,
  `Papers.«arxiv-2508.19894».blockMass_dnaLandscapeMeasure`:
  parameterized nucleotide distribution $p(x,y) = (w_1 x, w_1(1-x), w_2 y, w_2(1-y))$ and
  separable Bernoulli KL potential $V(x,y) = w_1 D_{\mathrm{KL}}([x,1-x]\|\pi_1^\ast) +
  w_2 D_{\mathrm{KL}}([y,1-y]\|\pi_2^\ast)$ via `InformationTheory.binaryKLDiv`.
* `Papers.«arxiv-2508.19894».toReal_kldPotential_dnaLandscapeMeasure_eq`,
  `Papers.«arxiv-2508.19894».dnaLandscapePotential_eq_zero_iff`:
  exact bridge from `(kldPotential ... (dnaLandscapeMeasure ...)).toReal` to
  `dnaLandscapePotential` and unique global minimum at $(x^\ast, y^\ast) = (\mu, \nu)$.
* `Papers.«arxiv-2508.19894».tendsto_binaryKLDiv_div_sq`,
  `Papers.«arxiv-2508.19894».tendsto_dnaLandscapePotential_sub_quad`:
  1D and 2D second-order Taylor expansions of `binaryKLDiv` and `dnaLandscapePotential` around
  interior equilibria $(\mu, \nu) \in (0, 1)^2$.
* `Papers.«arxiv-2508.19894».appendixB_exact_rates_and_invariants`,
  `Papers.«arxiv-2508.19894».appendixC_exact_rates_and_curvatures`,
  `Papers.«arxiv-2508.19894».exists_nontrivial_nonErgodic_secondLaw_witness`:
  Appendices C and D exact rate/curvature identities and an unconditional non-ergodic witness
  on `Nucleotide` and `BasePairBlock` exhibiting both strictly positive step production
  $\mathcal{S}_0 > 0$ on a non-stationary trajectory and $\mathcal{S}_0 = 0$ on a reachable
  steady state $\pi \in \Pi(p_0)$.

## Source correspondence

* `iopjournal-template.tex` (v2), Section 2.2 (`\label{fig:dna-landscape}` and second-order
  landscape expansion).
* `iopjournal-template.tex` (v2), Appendices C and D (parameter sets, landscape reduction,
  invariants, and basin curvatures).
-/

@[expose] public section

namespace Papers.arxiv_2508_19894

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter
open scoped ENNReal NNReal BigOperators Topology

section LandscapeAndSecondOrderTaylor

/-- Separable potential landscape
$V(x,y) = w_1 D_{\mathrm{KL}}([x, 1-x] \| [\mu, 1-\mu]) +
w_2 D_{\mathrm{KL}}([y, 1-y] \| [\nu, 1-\nu])$ on $[0,1]^2$ (`\label{fig:dna-landscape}`,
Appendix C.1). -/
noncomputable def dnaLandscapePotential (w₁ w₂ μ ν x y : ℝ) : ℝ :=
  w₁ * binaryKLDiv x μ + w₂ * binaryKLDiv y ν

/-- Definitional formula for `dnaLandscapePotential`. -/
theorem dnaLandscapePotential_def (w₁ w₂ μ ν x y : ℝ) :
    dnaLandscapePotential w₁ w₂ μ ν x y = w₁ * binaryKLDiv x μ + w₂ * binaryKLDiv y ν := rfl

/-- Parameterized nucleotide PMF $p(x,y) = (w_1 x, w_1(1-x), w_2 y, w_2(1-y))$ on
$\{\mathrm{A}, \mathrm{T}, \mathrm{C}, \mathrm{G}\}$ for $(x,y) \in [0,1]^2$ and block weights
$w_1 + w_2 = 1$. -/
noncomputable def dnaLandscapePMF {w₁ w₂ x y : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : PMF Nucleotide :=
  PMF.ofFintype
    (fun u : Nucleotide ↦ ENNReal.ofReal <| match u with
      | .A => w₁ * x
      | .T => w₁ * (1 - x)
      | .C => w₂ * y
      | .G => w₂ * (1 - y))
    (by
      have huniv : (Finset.univ : Finset Nucleotide) = {.A, .T, .C, .G} := rfl
      rw [huniv]
      simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
      have hA : 0 ≤ w₁ * x := mul_nonneg hw1 hx0
      have hT : 0 ≤ w₁ * (1 - x) := mul_nonneg hw1 (by linarith)
      have hC : 0 ≤ w₂ * y := mul_nonneg hw2 hy0
      have hG : 0 ≤ w₂ * (1 - y) := mul_nonneg hw2 (by linarith)
      rw [← ENNReal.ofReal_add hC hG, ← ENNReal.ofReal_add hT (by linarith),
        ← ENNReal.ofReal_add hA (by linarith)]
      have hsum : w₁ * x + (w₁ * (1 - x) + (w₂ * y + w₂ * (1 - y))) = 1 := by linarith
      rw [hsum, ENNReal.ofReal_one])

/-- Parameterized nucleotide probability measure $p(x,y)$ on `Nucleotide`. -/
noncomputable def dnaLandscapeMeasure {w₁ w₂ x y : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : Measure Nucleotide :=
  (dnaLandscapePMF hw1 hw2 hw hx0 hx1 hy0 hy1).toMeasure

/-- `dnaLandscapeMeasure` is a probability measure on `Nucleotide`. -/
instance instIsProbabilityMeasureDnaLandscapeMeasure {w₁ w₂ x y : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    IsProbabilityMeasure (dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1) := by
  unfold dnaLandscapeMeasure; infer_instance

private lemma blockSet_AT_eq : blockSet nucleotideBlock .AT = {.A, .T} := by
  ext x; cases x <;> simp [mem_blockSet_iff]

private lemma blockSet_GC_eq : blockSet nucleotideBlock .GC = {.C, .G} := by
  ext x; cases x <;> simp [mem_blockSet_iff]

private lemma dnaLandscapeMeasure_apply_singleton {w₁ w₂ x y : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (u : Nucleotide) :
    dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1 {u} =
      ENNReal.ofReal (match u with
        | .A => w₁ * x
        | .T => w₁ * (1 - x)
        | .C => w₂ * y
        | .G => w₂ * (1 - y)) := by
  simp only [dnaLandscapeMeasure, dnaLandscapePMF,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply]

/-- Block masses of `dnaLandscapeMeasure`: $w_{\mathrm{AT}}(p(x,y)) = w_1$ and
$w_{\mathrm{GC}}(p(x,y)) = w_2$. -/
theorem blockMass_dnaLandscapeMeasure {w₁ w₂ x y : ℝ}
    (hw1 : 0 ≤ w₁) (hw2 : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    blockMass nucleotideBlock (dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1) .AT =
      ENNReal.ofReal w₁ ∧
    blockMass nucleotideBlock (dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1) .GC =
      ENNReal.ofReal w₂ := by
  refine ⟨?_, ?_⟩
  · rw [blockMass_apply, blockSet_AT_eq, ← Set.singleton_union,
      measure_union (by simp) (measurableSet_singleton _),
      dnaLandscapeMeasure_apply_singleton, dnaLandscapeMeasure_apply_singleton,
      ← ENNReal.ofReal_add (mul_nonneg hw1 hx0) (mul_nonneg hw1 (by linarith))]
    congr 1; ring
  · rw [blockMass_apply, blockSet_GC_eq, ← Set.singleton_union,
      measure_union (by simp) (measurableSet_singleton _),
      dnaLandscapeMeasure_apply_singleton, dnaLandscapeMeasure_apply_singleton,
      ← ENNReal.ofReal_add (mul_nonneg hw2 hy0) (mul_nonneg hw2 (by linarith))]
    congr 1; ring

/-- Exact `ℝ≥0∞`-valued reduction of `kldPotential` on $p(x,y) : \mathrm{Measure\ Nucleotide}$
to `ENNReal.ofReal (dnaLandscapePotential ...)`. -/
theorem kldPotential_dnaLandscapeMeasure_eq {α β γ δ x y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (p₀ : Measure Nucleotide) [IsProbabilityMeasure p₀]
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let w₁ := blockMassReal nucleotideBlock p₀ .AT
    let w₂ := blockMassReal nucleotideBlock p₀ .GC
    have hw1 : 0 ≤ w₁ := blockMassReal_nonneg nucleotideBlock p₀ .AT
    have hw2 : 0 ≤ w₂ := blockMassReal_nonneg nucleotideBlock p₀ .GC
    have hw : w₁ + w₂ = 1 := by
      have h := sum_blockMassReal_eq_one nucleotideBlock p₀
      rw [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide,
        Finset.sum_pair (by decide : BasePairBlock.AT ≠ .GC)] at h
      exact h
    let κ := dnaBlockKernel hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
    kldPotential nucleotideBlock κ p₀
      (dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1) =
      ENNReal.ofReal (dnaLandscapePotential w₁ w₂ (β / (α + β)) (δ / (γ + δ)) x y) := by
  intro w₁ w₂ hw1 hw2 hw κ
  let p := dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1
  have hbm := blockMass_dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1
  have hw_eq : ∀ b : BasePairBlock,
      blockMass nucleotideBlock p b = blockMass nucleotideBlock p₀ b := by
    rintro (_ | _)
    · rw [hbm.1]; dsimp only [w₁]; exact ofReal_blockMassReal nucleotideBlock p₀ .AT
    · rw [hbm.2]; dsimp only [w₂]; exact ofReal_blockMassReal nucleotideBlock p₀ .GC
  rw [kldPotential_dnaBlockKernel_eq hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 hw_eq]
  let xA : BlockState nucleotideBlock .AT := ⟨.A, rfl⟩
  let xT : BlockState nucleotideBlock .AT := ⟨.T, rfl⟩
  let xC : BlockState nucleotideBlock .GC := ⟨.C, rfl⟩
  let xG : BlockState nucleotideBlock .GC := ⟨.G, rfl⟩
  have hunivAT : (Finset.univ : Finset (BlockState nucleotideBlock .AT)) = {xA, xT} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases u
    · left; rfl
    · right; rfl
    · exfalso; revert hu; decide
    · exfalso; revert hu; decide
  have hunivGC : (Finset.univ : Finset (BlockState nucleotideBlock .GC)) = {xC, xG} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases u
    · exfalso; revert hu; decide
    · exfalso; revert hu; decide
    · left; rfl
    · right; rfl
  let μ := β / (α + β)
  let ν := δ / (γ + δ)
  have hμ0 : 0 < μ := div_pos hβ0 (by linarith)
  have hμ1 : μ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1μ : 1 - μ = α / (α + β) := by dsimp only [μ]; field_simp [show α + β ≠ 0 by linarith]; ring
  have h1μ0 : 0 < 1 - μ := by linarith
  have hν0 : 0 < ν := div_pos hδ0 (by linarith)
  have hν1 : ν < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have h1ν : 1 - ν = γ / (γ + δ) := by dsimp only [ν]; field_simp [show γ + δ ≠ 0 by linarith]; ring
  have h1ν0 : 0 < 1 - ν := by linarith
  have hpiA : dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .AT {xA} = ENNReal.ofReal μ :=
    dnaBlockInvariantMeasure_AT_apply_A hα0 hβ0 hγ0 hδ0
  have hpiT : dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .AT {xT} = ENNReal.ofReal (1 - μ) := by
    rw [h1μ]
    exact dnaBlockInvariantMeasure_AT_apply_T hα0 hβ0 hγ0 hδ0
  have hpiC : dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .GC {xC} = ENNReal.ofReal ν :=
    dnaBlockInvariantMeasure_GC_apply_C hα0 hβ0 hγ0 hδ0
  have hpiG : dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .GC {xG} = ENNReal.ofReal (1 - ν) := by
    rw [h1ν]
    exact dnaBlockInvariantMeasure_GC_apply_G hα0 hβ0 hγ0 hδ0
  have hAT_term :
      (blockMass nucleotideBlock p₀ .AT *
        klDiv (condBlockMeasure nucleotideBlock p .AT)
          (dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .AT)) =
      ENNReal.ofReal (w₁ * binaryKLDiv x μ) := by
    by_cases hwAT : blockMass nucleotideBlock p₀ .AT = 0
    · have hw1_0 : w₁ = 0 := by dsimp only [w₁]; rw [blockMassReal_def, hwAT, ENNReal.toReal_zero]
      rw [hwAT, zero_mul, hw1_0, zero_mul, ENNReal.ofReal_zero]
    · have hw1_pos : 0 < w₁ := ENNReal.toReal_pos hwAT (blockMass_ne_top _ _ _)
      have hwAT_p : blockMass nucleotideBlock p .AT ≠ 0 := by rwa [hw_eq .AT]
      have : IsProbabilityMeasure (condBlockMeasure nucleotideBlock p .AT) :=
        isProbabilityMeasure_condBlockMeasure nucleotideBlock p hwAT_p
      have hneAT : ∀ u : BlockState nucleotideBlock .AT,
          dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .AT {u} ≠ 0 := by
        intro u hu0
        have : u ∈ ({xA, xT} : Finset _) := hunivAT ▸ Finset.mem_univ u
        rcases Finset.mem_insert.mp this with rfl | huT
        · rw [hpiA, ENNReal.ofReal_eq_zero] at hu0; linarith
        · rw [Finset.mem_singleton.mp huT, hpiT, ENNReal.ofReal_eq_zero] at hu0; linarith
      have hcA : condBlockMeasure nucleotideBlock p .AT {xA} = ENNReal.ofReal x := by
        rw [condBlockMeasure_apply_singleton nucleotideBlock p hwAT_p xA, hbm.1]
        simp only [p, xA, dnaLandscapeMeasure_apply_singleton]
        rw [← ENNReal.ofReal_div_of_pos hw1_pos, mul_div_cancel_left₀ x hw1_pos.ne']
      have hcT : condBlockMeasure nucleotideBlock p .AT {xT} = ENNReal.ofReal (1 - x) := by
        rw [condBlockMeasure_apply_singleton nucleotideBlock p hwAT_p xT, hbm.1]
        simp only [p, xT, dnaLandscapeMeasure_apply_singleton]
        rw [← ENNReal.ofReal_div_of_pos hw1_pos, mul_div_cancel_left₀ (1 - x) hw1_pos.ne']
      rw [TauCeti.klDiv_eq_sum_klFun_singleton hneAT, hunivAT,
        Finset.sum_pair (by decide : xA ≠ xT), hcA, hcT, hpiA, hpiT,
        ← ENNReal.ofReal_div_of_pos hμ0, ← ENNReal.ofReal_div_of_pos h1μ0,
        ENNReal.toReal_ofReal (div_nonneg hx0 hμ0.le),
        ENNReal.toReal_ofReal (div_nonneg (by linarith) h1μ0.le),
        ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg hx0 hμ0.le)),
        ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg (by linarith) h1μ0.le)),
        ← ENNReal.ofReal_add
          (mul_nonneg (klFun_nonneg (div_nonneg hx0 hμ0.le)) hμ0.le)
          (mul_nonneg (klFun_nonneg (div_nonneg (by linarith) h1μ0.le)) h1μ0.le)]
      have hbm0 : blockMass nucleotideBlock p₀ .AT = ENNReal.ofReal w₁ := by
        rw [← hw_eq .AT, hbm.1]
      rw [hbm0, ← ENNReal.ofReal_mul hw1]
      congr 2
      rw [binaryKLDiv_eq_add_mul_klFun x ⟨hμ0, hμ1⟩]
      ring
  have hGC_term :
      (blockMass nucleotideBlock p₀ .GC *
        klDiv (condBlockMeasure nucleotideBlock p .GC)
          (dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .GC)) =
      ENNReal.ofReal (w₂ * binaryKLDiv y ν) := by
    by_cases hwGC : blockMass nucleotideBlock p₀ .GC = 0
    · have hw2_0 : w₂ = 0 := by dsimp only [w₂]; rw [blockMassReal_def, hwGC, ENNReal.toReal_zero]
      rw [hwGC, zero_mul, hw2_0, zero_mul, ENNReal.ofReal_zero]
    · have hw2_pos : 0 < w₂ := ENNReal.toReal_pos hwGC (blockMass_ne_top _ _ _)
      have hwGC_p : blockMass nucleotideBlock p .GC ≠ 0 := by rwa [hw_eq .GC]
      have : IsProbabilityMeasure (condBlockMeasure nucleotideBlock p .GC) :=
        isProbabilityMeasure_condBlockMeasure nucleotideBlock p hwGC_p
      have hneGC : ∀ u : BlockState nucleotideBlock .GC,
          dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 .GC {u} ≠ 0 := by
        intro u hu0
        have : u ∈ ({xC, xG} : Finset _) := hunivGC ▸ Finset.mem_univ u
        rcases Finset.mem_insert.mp this with rfl | huG
        · rw [hpiC, ENNReal.ofReal_eq_zero] at hu0; linarith
        · rw [Finset.mem_singleton.mp huG, hpiG, ENNReal.ofReal_eq_zero] at hu0; linarith
      have hcC : condBlockMeasure nucleotideBlock p .GC {xC} = ENNReal.ofReal y := by
        rw [condBlockMeasure_apply_singleton nucleotideBlock p hwGC_p xC, hbm.2]
        simp only [p, xC, dnaLandscapeMeasure_apply_singleton]
        rw [← ENNReal.ofReal_div_of_pos hw2_pos, mul_div_cancel_left₀ y hw2_pos.ne']
      have hcG : condBlockMeasure nucleotideBlock p .GC {xG} = ENNReal.ofReal (1 - y) := by
        rw [condBlockMeasure_apply_singleton nucleotideBlock p hwGC_p xG, hbm.2]
        simp only [p, xG, dnaLandscapeMeasure_apply_singleton]
        rw [← ENNReal.ofReal_div_of_pos hw2_pos, mul_div_cancel_left₀ (1 - y) hw2_pos.ne']
      rw [TauCeti.klDiv_eq_sum_klFun_singleton hneGC, hunivGC,
        Finset.sum_pair (by decide : xC ≠ xG), hcC, hcG, hpiC, hpiG,
        ← ENNReal.ofReal_div_of_pos hν0, ← ENNReal.ofReal_div_of_pos h1ν0,
        ENNReal.toReal_ofReal (div_nonneg hy0 hν0.le),
        ENNReal.toReal_ofReal (div_nonneg (by linarith) h1ν0.le),
        ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg hy0 hν0.le)),
        ← ENNReal.ofReal_mul (klFun_nonneg (div_nonneg (by linarith) h1ν0.le)),
        ← ENNReal.ofReal_add
          (mul_nonneg (klFun_nonneg (div_nonneg hy0 hν0.le)) hν0.le)
          (mul_nonneg (klFun_nonneg (div_nonneg (by linarith) h1ν0.le)) h1ν0.le)]
      have hbm0 : blockMass nucleotideBlock p₀ .GC = ENNReal.ofReal w₂ := by
        rw [← hw_eq .GC, hbm.2]
      rw [hbm0, ← ENNReal.ofReal_mul hw2]
      congr 2
      rw [binaryKLDiv_eq_add_mul_klFun y ⟨hν0, hν1⟩]
      ring
  have hb1_nn : 0 ≤ binaryKLDiv x μ := binaryKLDiv_nonneg ⟨hx0, hx1⟩ ⟨hμ0, hμ1⟩
  have hb2_nn : 0 ≤ binaryKLDiv y ν := binaryKLDiv_nonneg ⟨hy0, hy1⟩ ⟨hν0, hν1⟩
  rw [hAT_term, hGC_term,
    ← ENNReal.ofReal_add (mul_nonneg hw1 hb1_nn) (mul_nonneg hw2 hb2_nn),
    dnaLandscapePotential]

/-- Exact reduction of the real-valued KLD potential `(kldPotential ...).toReal` on
$p(x,y) : \mathrm{Measure\ Nucleotide}$ to the separable Bernoulli landscape formula
`dnaLandscapePotential`:
$$V(p(x,y)) = w_1\, D_{\mathrm{KL}}\!\bigl([x,1-x] \,\|\, \pi_1^\ast\bigr) +
w_2\, D_{\mathrm{KL}}\!\bigl([y,1-y] \,\|\, \pi_2^\ast\bigr).$$ -/
theorem toReal_kldPotential_dnaLandscapeMeasure_eq {α β γ δ x y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (p₀ : Measure Nucleotide) [IsProbabilityMeasure p₀]
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    let w₁ := blockMassReal nucleotideBlock p₀ .AT
    let w₂ := blockMassReal nucleotideBlock p₀ .GC
    have hw1 : 0 ≤ w₁ := blockMassReal_nonneg nucleotideBlock p₀ .AT
    have hw2 : 0 ≤ w₂ := blockMassReal_nonneg nucleotideBlock p₀ .GC
    have hw : w₁ + w₂ = 1 := by
      have h := sum_blockMassReal_eq_one nucleotideBlock p₀
      rw [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide,
        Finset.sum_pair (by decide : BasePairBlock.AT ≠ .GC)] at h
      exact h
    let κ := dnaBlockKernel hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
    (kldPotential nucleotideBlock κ p₀
      (dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1)).toReal =
      dnaLandscapePotential w₁ w₂ (β / (α + β)) (δ / (γ + δ)) x y := by
  intro w₁ w₂ hw1 hw2 hw κ
  rw [kldPotential_dnaLandscapeMeasure_eq hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 p₀ hx0 hx1 hy0 hy1]
  have hμ0 : 0 < β / (α + β) := div_pos hβ0 (by linarith)
  have hμ1 : β / (α + β) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hν0 : 0 < δ / (γ + δ) := div_pos hδ0 (by linarith)
  have hν1 : δ / (γ + δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  exact ENNReal.toReal_ofReal (add_nonneg
    (mul_nonneg hw1 (binaryKLDiv_nonneg ⟨hx0, hx1⟩ ⟨hμ0, hμ1⟩))
    (mul_nonneg hw2 (binaryKLDiv_nonneg ⟨hy0, hy1⟩ ⟨hν0, hν1⟩)))

/-- Unique global minimum of the DNA potential landscape $V(x,y)$ on $[0,1]^2$ at
$(x^\ast, y^\ast) = (\mu, \nu) = (\pi_1^\ast(\mathrm{A}), \pi_2^\ast(\mathrm{C}))$. -/
theorem dnaLandscapePotential_eq_zero_iff {w₁ w₂ μ ν x y : ℝ}
    (hw1 : 0 < w₁) (hw2 : 0 < w₂)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hν0 : 0 < ν) (hν1 : ν < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    dnaLandscapePotential w₁ w₂ μ ν x y = 0 ↔ x = μ ∧ y = ν := by
  unfold dnaLandscapePotential
  have h1 : 0 ≤ w₁ * binaryKLDiv x μ :=
    mul_nonneg hw1.le (binaryKLDiv_nonneg ⟨hx0, hx1⟩ ⟨hμ0, hμ1⟩)
  have h2 : 0 ≤ w₂ * binaryKLDiv y ν :=
    mul_nonneg hw2.le (binaryKLDiv_nonneg ⟨hy0, hy1⟩ ⟨hν0, hν1⟩)
  refine ⟨fun h0 ↦ ?_, fun ⟨hx, hy⟩ ↦ by
    rw [hx, hy, binaryKLDiv_self μ, binaryKLDiv_self ν, mul_zero, mul_zero, add_zero]⟩
  have hb1 : binaryKLDiv x μ = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hw1.ne'
  have hb2 : binaryKLDiv y ν = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hw2.ne'
  exact ⟨(binaryKLDiv_eq_zero_iff ⟨hx0, hx1⟩ ⟨hμ0, hμ1⟩).mp hb1,
    (binaryKLDiv_eq_zero_iff ⟨hy0, hy1⟩ ⟨hν0, hν1⟩).mp hb2⟩

/-- 1D second-order Taylor expansion of `binaryKLDiv` around $\mu \in (0, 1)$:
$$\lim_{t \to 0} \frac{D_{\mathrm{KL}}([\mu + t, 1 - \mu - t] \| [\mu, 1 - \mu])}{t^2} =
\frac{1}{2\mu(1-\mu)}.$$ -/
theorem tendsto_binaryKLDiv_div_sq {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    Tendsto (fun t : ℝ ↦ binaryKLDiv (μ + t) μ / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / (2 * μ * (1 - μ)))) := by
  have h1μ : 0 < 1 - μ := by linarith
  let f : ℝ → ℝ := fun t ↦ binaryKLDiv (μ + t) μ
  let f' : ℝ → ℝ := fun t ↦ Real.log ((μ + t) / μ) - Real.log ((1 - μ - t) / (1 - μ))
  let f'' : ℝ → ℝ := fun t ↦ 1 / (μ + t) + 1 / (1 - μ - t)
  have hev_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < μ + t ∧ 0 < 1 - μ - t := by
    have hopen : IsOpen {t : ℝ | 0 < μ + t ∧ 0 < 1 - μ - t} :=
      (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
        (isOpen_lt continuous_const (continuous_const.sub continuous_id))
    exact hopen.mem_nhds ⟨by linarith, by linarith⟩
  have hf_deriv : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, HasDerivAt f (f' t) t := by
    refine hev_nhds.filter_mono nhdsWithin_le_nhds |>.mono fun t ⟨ht1, ht2⟩ ↦ ?_
    have hd1 : HasDerivAt (fun s ↦ (μ + s) * Real.log ((μ + s) / μ))
        (1 * Real.log ((μ + t) / μ) + (μ + t) * ((1 / μ) / ((μ + t) / μ))) t := by
      have hlin : HasDerivAt (fun s ↦ μ + s) 1 t := (hasDerivAt_id t).const_add μ
      have hdiv : HasDerivAt (fun s ↦ (μ + s) / μ) (1 / μ) t := hlin.div_const μ
      exact hlin.mul (hdiv.log (div_pos ht1 hμ0).ne')
    have hd2 : HasDerivAt (fun s ↦ (1 - (μ + s)) * Real.log ((1 - (μ + s)) / (1 - μ)))
        ((-1) * Real.log ((1 - (μ + t)) / (1 - μ)) +
          (1 - (μ + t)) * (((-1) / (1 - μ)) / ((1 - (μ + t)) / (1 - μ)))) t := by
      have hlin : HasDerivAt (fun s ↦ 1 - (μ + s)) (-1) t := by
        simpa using ((hasDerivAt_id t).const_add μ).const_sub 1
      have hdiv : HasDerivAt (fun s ↦ (1 - (μ + s)) / (1 - μ)) ((-1) / (1 - μ)) t :=
        hlin.div_const (1 - μ)
      exact hlin.mul (hdiv.log (div_pos (by linarith : 0 < 1 - (μ + t)) h1μ).ne')
    have hsum : HasDerivAt f
        (1 * Real.log ((μ + t) / μ) + (μ + t) * ((1 / μ) / ((μ + t) / μ)) +
          ((-1) * Real.log ((1 - (μ + t)) / (1 - μ)) +
            (1 - (μ + t)) * (((-1) / (1 - μ)) / ((1 - (μ + t)) / (1 - μ))))) t :=
      hd1.add hd2
    have hval : 1 * Real.log ((μ + t) / μ) + (μ + t) * ((1 / μ) / ((μ + t) / μ)) +
        ((-1) * Real.log ((1 - (μ + t)) / (1 - μ)) +
           (1 - (μ + t)) * (((-1) / (1 - μ)) / ((1 - (μ + t)) / (1 - μ)))) = f' t := by
      dsimp [f']
      have hsub : 1 - (μ + t) = 1 - μ - t := by ring
      rw [hsub]
      field_simp [hμ0.ne', h1μ.ne', ht1.ne', ht2.ne']
      ring
    exact hval ▸ hsum
  have hf'_deriv : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, HasDerivAt f' (f'' t) t := by
    refine hev_nhds.filter_mono nhdsWithin_le_nhds |>.mono fun t ⟨ht1, ht2⟩ ↦ ?_
    have hd1 : HasDerivAt (fun s ↦ Real.log ((μ + s) / μ)) ((1 / μ) / ((μ + t) / μ)) t :=
      (((hasDerivAt_id t).const_add μ).div_const μ).log (div_pos ht1 hμ0).ne'
    have hd2 : HasDerivAt (fun s ↦ Real.log ((1 - μ - s) / (1 - μ)))
        (((-1) / (1 - μ)) / ((1 - μ - t) / (1 - μ))) t := by
      have hlin : HasDerivAt (fun s ↦ 1 - μ - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 - μ)
      exact (hlin.div_const (1 - μ)).log (div_pos ht2 h1μ).ne'
    have hsub : HasDerivAt f'
        ((1 / μ) / ((μ + t) / μ) - ((-1) / (1 - μ)) / ((1 - μ - t) / (1 - μ))) t :=
      hd1.sub hd2
    have hval : (1 / μ) / ((μ + t) / μ) - ((-1) / (1 - μ)) / ((1 - μ - t) / (1 - μ)) = f'' t := by
      dsimp [f'']
      field_simp [hμ0.ne', h1μ.ne', ht1.ne', ht2.ne']
      ring
    exact hval ▸ hsub
  have hlim2 : Tendsto (fun t : ℝ ↦ f'' t / 2) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / (2 * μ * (1 - μ)))) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ f'' t / 2) 0 := by
      refine ContinuousAt.div_const (ContinuousAt.add ?_ ?_) 2
      · exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by linarith)
      · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by linarith)
    have hval : f'' 0 / 2 = 1 / (2 * μ * (1 - μ)) := by
      dsimp [f'']; field_simp [hμ0.ne', h1μ.ne']; ring
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto (fun t : ℝ ↦ f' t / (2 * t)) (nhdsWithin 0 {0}ᶜ)
      (nhds (1 / (2 * μ * (1 - μ)))) := by
    refine HasDerivAt.lhopital_zero_nhdsNE (g := fun x : ℝ ↦ 2 * x) (g' := fun _ : ℝ ↦ 2)
      hf'_deriv (Eventually.of_forall fun x ↦ by simpa using (hasDerivAt_id x).const_mul 2)
      (eventually_nhdsWithin_of_forall fun _ _ ↦ two_ne_zero) ?_ ?_ hlim2
    · have hc : ContinuousAt f' 0 := by
        refine ContinuousAt.sub ?_ ?_
        · exact ((continuousAt_const.add continuousAt_id).div_const μ).log
            (by simp [hμ0.ne'])
        · exact ((continuousAt_const.sub continuousAt_id).div_const (1 - μ)).log
            (by simp [h1μ.ne'])
      have h0 : f' 0 = 0 := by simp [f', div_self hμ0.ne', div_self h1μ.ne']
      simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · have hc : ContinuousAt (fun t : ℝ ↦ 2 * t) 0 := continuousAt_const.mul continuousAt_id
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE hf_deriv
    (Eventually.of_forall fun t ↦ by simpa using (hasDerivAt_pow 2 t))
    (eventually_nhdsWithin_of_forall fun t ht ↦ mul_ne_zero two_ne_zero ht) ?_ ?_ hlim1
  · have hc : ContinuousAt f 0 := by
      refine ContinuousAt.add ?_ ?_
      · exact (continuousAt_const.add continuousAt_id).mul
          (((continuousAt_const.add continuousAt_id).div_const μ).log (by simp [hμ0.ne']))
      · exact (continuousAt_const.sub (continuousAt_const.add continuousAt_id)).mul
          (((continuousAt_const.sub (continuousAt_const.add continuousAt_id)).div_const (1 - μ)).log
            (by simp [h1μ.ne']))
    have h0 : f 0 = 0 := by
      dsimp [f]; rw [add_zero]; exact binaryKLDiv_self μ
    simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hc : ContinuousAt (fun t : ℝ ↦ t ^ 2) 0 := continuousAt_id.pow 2
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_binaryKLDiv_sub_quad_div_sq {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    Tendsto
      (fun t : ℝ ↦
        if t = 0 then 0 else (binaryKLDiv (μ + t) μ - t ^ 2 / (2 * μ * (1 - μ))) / t ^ 2)
      (𝓝 0) (𝓝 0) := by
  let c := 1 / (2 * μ * (1 - μ))
  let g : ℝ → ℝ := fun t ↦ if t = 0 then 0 else (binaryKLDiv (μ + t) μ - c * t ^ 2) / t ^ 2
  have hg_rew : (fun t : ℝ ↦
      if t = 0 then 0 else (binaryKLDiv (μ + t) μ - t ^ 2 / (2 * μ * (1 - μ))) / t ^ 2) = g := by
    ext t; dsimp only [g, c]; ring_nf
  rw [hg_rew, Metric.tendsto_nhds_nhds]
  intro ε hε
  have hlim : Tendsto (fun t : ℝ ↦ binaryKLDiv (μ + t) μ / t ^ 2 - c)
      (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    simpa [c] using (tendsto_binaryKLDiv_div_sq hμ0 hμ1).sub_const c
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δ, hδ, hball⟩ := hlim ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · simp [g, ht0, hε]
  · have hmem : t ∈ ({0} : Set ℝ)ᶜ := ht0
    have hgt : g t = binaryKLDiv (μ + t) μ / t ^ 2 - c := by
      have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      dsimp only [g]
      rw [ite_eq_right ht0, sub_div, mul_div_cancel_right₀ c ht2]
    rw [hgt]
    exact hball hmem ht

/-- Second-order 2D Taylor expansion of `dnaLandscapePotential` around $(\mu, \nu) \in (0, 1)^2$:
$$V(\mu + \delta x, \nu + \delta y) = \frac{w_1}{2\mu(1-\mu)}\,\delta x^2 +
\frac{w_2}{2\nu(1-\nu)}\,\delta y^2 + o(\delta x^2 + \delta y^2)$$
as $(\delta x, \delta y) \to (0, 0)$ in $\mathbb{R}^2 \setminus \{(0,0)\}$. -/
theorem tendsto_dnaLandscapePotential_sub_quad (w₁ w₂ : ℝ) {μ ν : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hν0 : 0 < ν) (hν1 : ν < 1) :
    Tendsto
      (fun d : ℝ × ℝ ↦
        (dnaLandscapePotential w₁ w₂ μ ν (μ + d.1) (ν + d.2) -
          (w₁ / (2 * μ * (1 - μ)) * d.1 ^ 2 + w₂ / (2 * ν * (1 - ν)) * d.2 ^ 2)) /
          (d.1 ^ 2 + d.2 ^ 2))
      (nhdsWithin (0, 0) {(0, 0)}ᶜ) (𝓝 0) := by
  let rμ : ℝ → ℝ := fun t ↦
    if t = 0 then 0 else (binaryKLDiv (μ + t) μ - t ^ 2 / (2 * μ * (1 - μ))) / t ^ 2
  let rν : ℝ → ℝ := fun t ↦
    if t = 0 then 0 else (binaryKLDiv (ν + t) ν - t ^ 2 / (2 * ν * (1 - ν))) / t ^ 2
  have hrμ : Tendsto (fun d : ℝ × ℝ ↦ rμ d.1) (𝓝 (0, 0)) (𝓝 0) :=
    (tendsto_binaryKLDiv_sub_quad_div_sq hμ0 hμ1).comp continuous_fst.continuousAt.tendsto
  have hrν : Tendsto (fun d : ℝ × ℝ ↦ rν d.2) (𝓝 (0, 0)) (𝓝 0) :=
    (tendsto_binaryKLDiv_sub_quad_div_sq hν0 hν1).comp continuous_snd.continuousAt.tendsto
  have hsum0 : Tendsto (fun d : ℝ × ℝ ↦ |w₁| * |rμ d.1| + |w₂| * |rν d.2|)
      (nhdsWithin (0, 0) {(0, 0)}ᶜ) (𝓝 0) := by
    have h1 : Tendsto (fun d : ℝ × ℝ ↦ |w₁| * |rμ d.1| + |w₂| * |rν d.2|) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using (hrμ.abs.const_mul |w₁|).add (hrν.abs.const_mul |w₂|)
    exact h1.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hsum0
  refine eventually_nhdsWithin_of_forall fun ⟨dx, dy⟩ hd ↦ ?_
  have hd_pos : 0 < dx ^ 2 + dy ^ 2 := by
    by_contra hle
    have hdx0 : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hdy0 : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    exact hd (Prod.ext hdx0 hdy0)
  have hid_μ : binaryKLDiv (μ + dx) μ - dx ^ 2 / (2 * μ * (1 - μ)) = rμ dx * dx ^ 2 := by
    by_cases hdx : dx = 0
    · simp [rμ, hdx]
    · dsimp only [rμ]; rw [ite_eq_right hdx, div_mul_cancel₀ _ (pow_ne_zero 2 hdx)]
  have hid_ν : binaryKLDiv (ν + dy) ν - dy ^ 2 / (2 * ν * (1 - ν)) = rν dy * dy ^ 2 := by
    by_cases hdy : dy = 0
    · simp [rν, hdy]
    · dsimp only [rν]; rw [ite_eq_right hdy, div_mul_cancel₀ _ (pow_ne_zero 2 hdy)]
  have hnum :
      dnaLandscapePotential w₁ w₂ μ ν (μ + dx) (ν + dy) -
        (w₁ / (2 * μ * (1 - μ)) * dx ^ 2 + w₂ / (2 * ν * (1 - ν)) * dy ^ 2) =
      w₁ * (rμ dx * dx ^ 2) + w₂ * (rν dy * dy ^ 2) := by
    unfold dnaLandscapePotential
    rw [← hid_μ, ← hid_ν]
    ring
  rw [hnum, Real.norm_eq_abs, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
  have htri : |w₁ * (rμ dx * dx ^ 2) + w₂ * (rν dy * dy ^ 2)| ≤
      |w₁| * |rμ dx| * dx ^ 2 + |w₂| * |rν dy| * dy ^ 2 := by
    calc |w₁ * (rμ dx * dx ^ 2) + w₂ * (rν dy * dy ^ 2)|
        ≤ |w₁ * (rμ dx * dx ^ 2)| + |w₂ * (rν dy * dy ^ 2)| := abs_add_le _ _
      _ = |w₁| * |rμ dx| * dx ^ 2 + |w₂| * |rν dy| * dy ^ 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg dx),
            abs_of_nonneg (sq_nonneg dy)]
          ring
  have hdx_le : dx ^ 2 ≤ dx ^ 2 + dy ^ 2 := by linarith [sq_nonneg dy]
  have hdy_le : dy ^ 2 ≤ dx ^ 2 + dy ^ 2 := by linarith [sq_nonneg dx]
  calc |w₁ * (rμ dx * dx ^ 2) + w₂ * (rν dy * dy ^ 2)|
      ≤ |w₁| * |rμ dx| * dx ^ 2 + |w₂| * |rν dy| * dy ^ 2 := htri
    _ ≤ |w₁| * |rμ dx| * (dx ^ 2 + dy ^ 2) + |w₂| * |rν dy| * (dx ^ 2 + dy ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hdx_le (by positivity))
          (mul_le_mul_of_nonneg_left hdy_le (by positivity))
    _ = (|w₁| * |rμ dx| + |w₂| * |rν dy|) * (dx ^ 2 + dy ^ 2) := by ring

end LandscapeAndSecondOrderTaylor

section AppendicesBCParameterWitnesses

/-- Exact rational verification of the proofreading-mixed effective substitution rates and
stationary block frequencies for $\rho = 0.3$, $(\alpha, \beta, \gamma) = (0.02, 0.01, 0.015)$,
and $(\alpha', \beta', \gamma') = (0.005, 0.003, 0.004)$. -/
theorem appendixB_exact_rates_and_invariants :
    effRate (3 / 10) (2 / 100) (5 / 1000) = 31 / 2000 ∧
    effRate (3 / 10) (1 / 100) (3 / 1000) = 79 / 10000 ∧
    effRate (3 / 10) (15 / 1000) (4 / 1000) = 117 / 10000 ∧
    (79 / 10000 : ℝ) / (31 / 2000 + 79 / 10000) = 79 / 234 ∧
    (117 / 10000 : ℝ) / (117 / 10000 + 117 / 10000) = 1 / 2 := by
  simp only [effRate_def]
  norm_num

/-- Exact rational verification of the asymmetric GC effective rates, stationary frequency
$3/5$, and second-order basin curvatures $13689/12245$ and $25/24$ at $w_1 = w_2 = 1/2$. -/
theorem appendixC_exact_rates_and_curvatures :
    effRate (3 / 10) (14 / 1000) (4 / 1000) = 11 / 1000 ∧
    effRate (3 / 10) (21 / 1000) (6 / 1000) = 33 / 2000 ∧
    (33 / 2000 : ℝ) / (11 / 1000 + 33 / 2000) = 3 / 5 ∧
    (1 / 2 : ℝ) / (2 * (79 / 234) * (1 - 79 / 234)) = 13689 / 12245 ∧
    (1 / 2 : ℝ) / (2 * (3 / 5) * (1 - 3 / 5)) = 25 / 24 := by
  simp only [effRate_def]
  norm_num

/-- Unconditional joint-hypothesis witness for the minimal information-theoretic second law
(`\label{thm:second-law-min-expanded}`) on the nontrivial 4-state nucleotide space `Nucleotide`
partitioned
into two nontrivial base-pair blocks `BasePairBlock` (`AT` and `GC`), using the Appendix B
proofreading-mixed effective rates $(\alpha, \beta, \gamma, \delta) =
(31/2000, 79/10000, 117/10000, 117/10000)$ and the non-stationary initial state
$p_0 = (6/10, 1/10, 2/10, 1/10) = p(6/7, 2/3)$ with block weights $(w_1, w_2) = (7/10, 3/10)$.
This simultaneously witnesses positive step production $\mathcal{S}_0 > 0$ along a non-stationary
non-ergodic trajectory and $\mathcal{S}_0 = 0$ on a reachable steady state $\pi \in \Pi(p_0)$. -/
theorem exists_nontrivial_nonErgodic_secondLaw_witness :
    ∃ (X : Type) (_ : MeasurableSpace X) (_ : MeasurableSingletonClass X)
      (_ : Finite X) (_ : Nontrivial X)
      (J : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Nontrivial J)
      (block : X → J) (T : Kernel X X) (_ : IsMarkovKernel T)
      (p₀ : Measure X) (_ : IsProbabilityMeasure p₀),
      Function.Surjective block ∧
      IsBlockInvariant block T ∧
      (∀ j : J, 0 < blockMass block p₀ j) ∧
      kldPotential block T p₀ p₀ ≠ ⊤ ∧
      stepDivergence T p₀ 0 ≠ ⊤ ∧
      0 < stepProductionReal block T p₀ 0 ∧
      ∃ π : Measure X, IsProbabilityMeasure π ∧ π ∈ reachableSteadySet block T p₀ ∧
        stepProduction block T π 0 = 0 := by
  let : Nontrivial Nucleotide := ⟨⟨.A, .C, by decide⟩⟩
  let : Nontrivial BasePairBlock := ⟨⟨.AT, .GC, by decide⟩⟩
  have hα0 : (0 : ℝ) < 31 / 2000 := by norm_num
  have hα1 : (31 / 2000 : ℝ) < 1 := by norm_num
  have hβ0 : (0 : ℝ) < 79 / 10000 := by norm_num
  have hβ1 : (79 / 10000 : ℝ) < 1 := by norm_num
  have hγ0 : (0 : ℝ) < 117 / 10000 := by norm_num
  have hγ1 : (117 / 10000 : ℝ) < 1 := by norm_num
  have hδ0 : (0 : ℝ) < 117 / 10000 := by norm_num
  have hδ1 : (117 / 10000 : ℝ) < 1 := by norm_num
  let κ := dnaBlockKernel hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
  have hw1 : (0 : ℝ) ≤ 7 / 10 := by norm_num
  have hw2 : (0 : ℝ) ≤ 3 / 10 := by norm_num
  have hw : (7 / 10 : ℝ) + 3 / 10 = 1 := by norm_num
  have hx0 : (0 : ℝ) ≤ 6 / 7 := by norm_num
  have hx1 : (6 / 7 : ℝ) ≤ 1 := by norm_num
  have hy0 : (0 : ℝ) ≤ 2 / 3 := by norm_num
  have hy1 : (2 / 3 : ℝ) ≤ 1 := by norm_num
  let p₀ : Measure Nucleotide := dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1
  have hbm := blockMass_dnaLandscapeMeasure hw1 hw2 hw hx0 hx1 hy0 hy1
  have hbm_pos : ∀ j : BasePairBlock, 0 < blockMass nucleotideBlock p₀ j := by
    rintro (_ | _)
    · dsimp only [p₀]; rw [hbm.1, ENNReal.ofReal_pos]; norm_num
    · dsimp only [p₀]; rw [hbm.2, ENNReal.ofReal_pos]; norm_num
  have hw1_real : blockMassReal nucleotideBlock p₀ .AT = 7 / 10 := by
    dsimp only [p₀]; rw [blockMassReal_def, hbm.1, ENNReal.toReal_ofReal hw1]
  have hw2_real : blockMassReal nucleotideBlock p₀ .GC = 3 / 10 := by
    dsimp only [p₀]; rw [blockMassReal_def, hbm.2, ENNReal.toReal_ofReal hw2]
  have hV_fin : kldPotential nucleotideBlock κ p₀ p₀ ≠ ⊤ := by
    have hV_eq := kldPotential_dnaLandscapeMeasure_eq hα0 hα1 hβ0 hβ1 hγ0 hγ1 hδ0 hδ1 p₀
      hx0 hx1 hy0 hy1
    have hp_eq : dnaLandscapeMeasure
        (blockMassReal_nonneg nucleotideBlock p₀ .AT)
        (blockMassReal_nonneg nucleotideBlock p₀ .GC)
        (by
          have h := sum_blockMassReal_eq_one nucleotideBlock p₀
          rw [show (Finset.univ : Finset BasePairBlock) = {.AT, .GC} by decide,
            Finset.sum_pair (by decide : BasePairBlock.AT ≠ .GC)] at h
          exact h)
        hx0 hx1 hy0 hy1 = p₀ := by
      simp only [p₀, hw1_real, hw2_real]
    dsimp only at hV_eq
    rw [hp_eq] at hV_eq
    rw [hV_eq]
    exact ENNReal.ofReal_ne_top
  have hp₀_sing : ∀ u : Nucleotide,
      p₀ {u} = ENNReal.ofReal (match u with
        | .A => 6 / 10
        | .T => 1 / 10
        | .C => 2 / 10
        | .G => 1 / 10) := by
    intro u
    dsimp only [p₀]
    rw [dnaLandscapeMeasure_apply_singleton]
    cases u <;> norm_num
  have hκ_sing : ∀ x y : Nucleotide,
      κ x {y} = ENNReal.ofReal (dnaBlockMatrix (31 / 2000) (79 / 10000)
        (117 / 10000) (117 / 10000) x y) := fun x y ↦
    dnaBlockKernel_apply_singleton _ _ _ _ _ _ _ _ x y
  have hp₁_sing : ∀ y : Nucleotide,
      (κ ∘ₘ p₀) {y} = ENNReal.ofReal (match y with
        | .A => 59149 / 100000
        | .T => 10851 / 100000
        | .C => 19883 / 100000
        | .G => 10117 / 100000) := by
    intro y
    rw [Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable, lintegral_fintype,
      show (Finset.univ : Finset Nucleotide) = {.A, .T, .C, .G} by rfl]
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hκ_sing, hp₀_sing]
    simp_rw [dnaBlockMatrix_def]
    cases y <;>
      · simp only [ENNReal.ofReal_zero, zero_mul, add_zero, zero_add]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        congr 1
        norm_num
  have hp₁_ne_zero : ∀ y : Nucleotide, (κ ∘ₘ p₀) {y} ≠ 0 := by
    intro y
    rw [hp₁_sing y]
    exact (ENNReal.ofReal_pos.mpr (by cases y <;> norm_num)).ne'
  have hD_fin : stepDivergence κ p₀ 0 ≠ ⊤ := by
    rw [stepDivergence_def, trajectory_zero, trajectory_succ, trajectory_zero,
      TauCeti.klDiv_eq_ofReal_sum_log_singleton hp₁_ne_zero]
    exact ENNReal.ofReal_ne_top
  have hp₀_ne_p₁ : p₀ ≠ κ ∘ₘ p₀ := by
    intro heq
    have hA := congrArg (fun m : Measure Nucleotide ↦ m {.A}) heq
    rw [hp₀_sing .A, hp₁_sing .A, ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at hA
    norm_num at hA
  have hD_pos : 0 < stepDivergenceReal κ p₀ 0 := by
    rw [stepDivergenceReal_def, stepDivergence_def, trajectory_zero, trajectory_succ,
      trajectory_zero, ENNReal.toReal_pos_iff]
    refine ⟨pos_iff_ne_zero.mpr fun h0 ↦ hp₀_ne_p₁ (klDiv_eq_zero_iff.mp h0), ?_⟩
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hp₁_ne_zero]
    exact ENNReal.ofReal_lt_top
  have hκ_inv : IsBlockInvariant nucleotideBlock κ :=
    isBlockInvariant_dnaBlockKernel hα0.le hα1.le hβ0.le hβ1.le hγ0.le hγ1.le hδ0.le hδ1.le
  have hdV_nonneg : 0 ≤ deltaVReal nucleotideBlock κ p₀ 0 :=
    deltaVReal_nonneg nucleotideBlock hκ_inv p₀ (by simpa [trajectory_zero] using hV_fin)
  have hS_pos : 0 < stepProductionReal nucleotideBlock κ p₀ 0 := by
    rw [stepProductionReal_def]
    linarith
  let π : Measure Nucleotide :=
    ∑ j : BasePairBlock,
      blockMass nucleotideBlock p₀ j • (dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0 j).map Subtype.val
  have hπ_mem : π ∈ reachableSteadySet nucleotideBlock κ p₀ :=
    ⟨dnaBlockInvariantMeasure hα0 hβ0 hγ0 hδ0, fun j ↦
      ⟨inferInstance, invariant_dnaBlockInvariantMeasure
        hα0 hα1.le hβ0 hβ1.le hγ0 hγ1.le hδ0 hδ1.le j⟩, rfl⟩
  have hπ_prob : IsProbabilityMeasure π :=
    isProbabilityMeasure_of_mem_reachableSteadySet hπ_mem
  have hπ_inv : κ.Invariant π := invariant_of_mem_reachableSteadySet hκ_inv hπ_mem
  have hS_eq_zero : stepProduction nucleotideBlock κ π 0 = 0 := by
    have htraj1 : trajectory κ π 1 = π := by
      rw [trajectory_succ, trajectory_zero]
      exact hπ_inv.def
    rw [stepProduction_def, stepDivergence_def, deltaV_def, trajectory_zero, htraj1,
      klDiv_self, tsub_self, add_zero]
  exact ⟨Nucleotide, inferInstance, inferInstance, inferInstance, inferInstance,
    BasePairBlock, inferInstance, inferInstance, inferInstance,
    nucleotideBlock, κ, inferInstance, p₀, inferInstance,
    surjective_nucleotideBlock, hκ_inv, hbm_pos, hV_fin, hD_fin, hS_pos,
    π, hπ_prob, hπ_mem, hS_eq_zero⟩

end AppendicesBCParameterWitnesses

end Papers.arxiv_2508_19894
