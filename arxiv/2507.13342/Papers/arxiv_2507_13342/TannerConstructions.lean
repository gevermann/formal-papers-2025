module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Placke, Grace M. Sommers, Nikolas
   P. Breuckmann, Tibor Rakovszky, Vedika Khemani, "Expansion creates spin-glass order in
   finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes",
   arXiv:2507.13342 (v1), https://arxiv.org/abs/2507.13342. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import PaperLib.InformationTheory.Coding.ExpanderCode
public import PaperLib.InformationTheory.Coding.TannerCode

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Sipser--Spielman Tanner Codes and Dual-Code Redundancy Characterizations

Formalization of Appendix C.2 (`app:constructions`, Sipser--Spielman codes, including Appendix
C.2.1 expander graphs and Cheeger inequalities) and Appendix F (`app:redundancies`, redundancies in
Tanner codes on expander graphs) of Placke et al., "Expansion creates spin-glass order in
finite-connectivity models: a rigorous and intuitive approach from the theory of LDPC codes"
(`arXiv:2507.13342v1`), including a compiling counterexample and sharp repairs for
`thm:expansion_sipser_spielman`, proved under standard Lean axioms.

## Main declarations

- **Sipser--Spielman Tanner codes and expansion bounds**: `tanner_code_rate_bound`,
  `tanner_code_distance_bound`, `paperGammaOne`, `paperGammaOne_def`, `paperGammaTwo`,
  `paperGammaTwo_def`, `thm_expansion_sipser_spielman_repaired`,
  `thm_expansion_sipser_spielman_factored_repaired`, `adjEigenvalues_top_fin_eight_second`,
  `paperGammaOne_hammingK8_neg_one_eq`, `paperGammaTwo_hammingK8_neg_one_eq`,
  `paperGammaTwo_hammingK8_eq`, `errata_sipser_spielman_unbounded_delta`,
  `errata_sipser_spielman_unbounded_delta_abs`.
- **Dual-code characterization of Tanner redundancies**:
  `tanner_redundancy_iff_dual_local_codeword`, `tanner_redundancy_iff_exists_dual_codeword`,
  `tanner_exists_dual_tannerCode`, `tanner_redundancy_weight_lower_bound`,
  `hammingK8_redundancy_weight_lower_bound`.
- **Unnormalized Cheeger constant and two-sided Cheeger inequalities for regular graphs**:
  `unnormEdgeExpansion`, `unnormEdgeExpansion_def`, `unnormCheegerConstant`,
  `unnormCheegerConstant_def`, `unnormEdgeExpansion_eq_mul_edgeExpansion`,
  `unnormCheegerConstant_le_unnormEdgeExpansion`,
  `exists_unnormEdgeExpansion_eq_unnormCheegerConstant`,
  `normAdjEigenvalue_eq_adjEigenvalues_div_of_regular`,
  `normAdjEigenvalue_one_eq_adjEigenvalues_div_of_regular`,
  `cheeger_lower_bound_regular`, `cheeger_upper_bound_regular`.

## Source correspondence

Corresponds to `main_classical_ldpc_arXiv.tex`
(`arXiv:2507.13342v1`):
- Appendix C.2 and `\label{thm:expansion_sipser_spielman}`: `tanner_code_rate_bound`,
  `tanner_code_distance_bound`, `paperGammaOne`, `paperGammaTwo`,
  `thm_expansion_sipser_spielman_repaired`, `thm_expansion_sipser_spielman_factored_repaired`,
  `adjEigenvalues_top_fin_eight_second`, `paperGammaOne_hammingK8_neg_one_eq`,
  `paperGammaTwo_hammingK8_neg_one_eq`, `paperGammaTwo_hammingK8_eq`,
  `errata_sipser_spielman_unbounded_delta`, `errata_sipser_spielman_unbounded_delta_abs`.
- Appendix C.2.1 (`\label{eq:cheeger}`, `\label{eq:app:cheeger_bound}`): `unnormEdgeExpansion`,
  `unnormCheegerConstant`, `unnormEdgeExpansion_eq_mul_edgeExpansion`,
  `unnormCheegerConstant_le_unnormEdgeExpansion`,
  `exists_unnormEdgeExpansion_eq_unnormCheegerConstant`,
  `normAdjEigenvalue_eq_adjEigenvalues_div_of_regular`,
  `normAdjEigenvalue_one_eq_adjEigenvalues_div_of_regular`,
  `cheeger_lower_bound_regular`, `cheeger_upper_bound_regular`.
- Appendix F (`\label{app:redundancies}`, prose at L1989):
  `tanner_redundancy_iff_dual_local_codeword`, `tanner_redundancy_iff_exists_dual_codeword`,
  `tanner_exists_dual_tannerCode`, `tanner_redundancy_weight_lower_bound`,
  `hammingK8_redundancy_weight_lower_bound`.

## Formalization Notes

One statement discrepancy in Appendix C.2 (`thm:expansion_sipser_spielman` unbounded `δ` and
omitted `n_L^2` factor in `γ_2`) is proved false on `hammingK8` at the signed second-largest
eigenvalue `λ_2(K_8) = -1` via `errata_sipser_spielman_unbounded_delta` (and at `|λ_2(K_8)| = 1`
via `errata_sipser_spielman_unbounded_delta_abs`) and repaired in
`thm_expansion_sipser_spielman_repaired` and `thm_expansion_sipser_spielman_factored_repaired`; see
`Papers/arxiv-2507.13342/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2507_13342

open Finset Function
open scoped Matrix

/-! ### 1. Sipser--Spielman Tanner Codes and Expansion Erratum -/

section SipserSpielman

open InformationTheory.TannerCode

/-- **Tanner Code Rate Bound**: on an `s`-regular graph `G` (`0 < s`) with local code of dimension
`kL` (`mL + kL = s`), the global Tanner code dimension satisfies
`k ≥ |E(G)| * (2 * kL / s - 1)`. -/
theorem tanner_code_rate_bound {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype G.edgeSet] {s mL kL : ℕ} (T : InformationTheory.TannerCode G s mL)
    (hreg : G.IsRegularOfDegree s) (hs : 0 < s) (hk : mL + kL = s) :
    (Fintype.card G.edgeSet : ℝ) * (2 * (kL : ℝ) / (s : ℝ) - 1) ≤
      (Module.finrank (ZMod 2) T.parityCheckMatrix.checkedBy : ℝ) :=
  T.finrank_checkedBy_rate_ge hreg hs hk

/-- **Sipser--Spielman Minimum Distance Bound**: every nonzero codeword of a Tanner code `T` on an
`s`-regular finite simple graph `G` whose nontrivial real adjacency eigenvalues (`0 < i`) satisfy
`G.adjEigenvalues i ≤ μ`, with local distance at least `dL` (`1 ≤ dL ≤ s`, `μ < dL`), has Hamming
weight at least `(dL * (dL - μ) / (s * (s - μ))) * |E(G)|`. -/
theorem tanner_code_distance_bound {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {s mL dL : ℕ} {μ : ℝ}
    (T : InformationTheory.TannerCode G s mL) (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hdL1 : 1 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    {x : G.edgeSet → ZMod 2} (hx : x ∈ T.parityCheckMatrix.checkedBy) (hx0 : x ≠ 0) :
    ((dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) * (Fintype.card G.edgeSet : ℝ) ≤
      (hammingNorm x : ℝ) :=
  T.hammingNorm_ge_of_mem_checkedBy_of_adjEigenvalues_le hreg heig hdL1 hdLs hμ hlocal hx hx0

/-- First expansion factor `γ₁` as written in Appendix C (`thm:expansion_sipser_spielman`). -/
noncomputable def paperGammaOne (nL lam₂ δ : ℝ) : ℝ :=
  (Real.sqrt (lam₂ ^ 2 + 4 * nL * (nL - lam₂) * δ) - lam₂) / (nL * (nL - lam₂) * δ)

/-- Definitional equality for `paperGammaOne`. -/
theorem paperGammaOne_def (nL lam₂ δ : ℝ) :
    paperGammaOne nL lam₂ δ =
      (Real.sqrt (lam₂ ^ 2 + 4 * nL * (nL - lam₂) * δ) - lam₂) / (nL * (nL - lam₂) * δ) :=
  rfl

/-- Second expansion factor `γ₂` as printed in `arXiv:2507.13342v1` (missing `nL ^ 2` in the
`δ` term). -/
noncomputable def paperGammaTwo (nL dL lam₂ δ : ℝ) : ℝ :=
  (nL * (dL - lam₂) - 4 * δ * (nL - lam₂)) / (dL * nL)

/-- Definitional equality for `paperGammaTwo`. -/
theorem paperGammaTwo_def (nL dL lam₂ δ : ℝ) :
    paperGammaTwo nL dL lam₂ δ = (nL * (dL - lam₂) - 4 * δ * (nL - lam₂)) / (dL * nL) :=
  rfl

/-- **Repaired Sipser--Spielman Expansion Theorem**: on an `s`-regular finite simple graph `G`
whose nontrivial real adjacency eigenvalues (`0 < i`) satisfy `G.adjEigenvalues i ≤ μ`, with local
minimum distance at least `dL` (`2 ≤ dL ≤ s`, `μ < dL`), for every
`0 < δ < dL * (dL - μ) / (s * (s - μ))`, `T.parityCheckMatrix` is
`(δ, sipserSpielmanExpansionCoeff s μ dL δ)`-code-expanding. -/
theorem thm_expansion_sipser_spielman_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {s mL dL : ℕ} {μ δ : ℝ}
    (T : InformationTheory.TannerCode G s mL) (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hdL2 : 2 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < (dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    T.parityCheckMatrix.IsCodeExpanding δ (sipserSpielmanExpansionCoeff s μ dL δ) :=
  T.isCodeExpanding_of_adjEigenvalues_le hreg heig hdL2 hdLs hμ hlocal hδ_pos hδ_lt

/-- **Repaired Factored Expansion Theorem (Breuckmann--Eberhardt form)**: on an `s`-regular finite
simple graph `G` with `G.adjEigenvalues i ≤ μ` (`0 < i`) and local minimum distance at least `dL`
(`1 ≤ dL ≤ s`, `μ < dL`), for every `0 < δ < (dL - μ) / (s * (s - μ))`, `T.parityCheckMatrix` is
`(δ, paperGammaOne s μ δ * ((dL - μ - δ * s * (s - μ)) / dL))`-code-expanding. -/
theorem thm_expansion_sipser_spielman_factored_repaired {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {s mL dL : ℕ} {μ δ : ℝ}
    (T : InformationTheory.TannerCode G s mL) (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hdL1 : 1 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    T.parityCheckMatrix.IsCodeExpanding δ
      (paperGammaOne (s : ℝ) μ δ *
        (((dL : ℝ) - μ - δ * (s : ℝ) * ((s : ℝ) - μ)) / (dL : ℝ))) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hdL1 hdLs)
  have hsub_pos : (0 : ℝ) < (s : ℝ) - μ := by
    have : (dL : ℝ) ≤ (s : ℝ) := by exact_mod_cast hdLs
    linarith
  rw [paperGammaOne_def, ← sipserSpielmanGammaOne_eq (s := s) (μ := μ) (δ := δ) (by positivity)]
  exact T.isCodeExpanding_breuckmannEberhardt_of_adjEigenvalues_le hreg heig hdL1 hdLs hμ hlocal
    hδ_pos hδ_lt

/-- The signed second-largest real adjacency eigenvalue of `K_8` on `Fin 8` equals `-1`. -/
theorem adjEigenvalues_top_fin_eight_second :
    (⊤ : SimpleGraph (Fin 8)).adjEigenvalues ⟨1, by decide⟩ = -1 :=
  SimpleGraph.adjEigenvalues_top_fin_eight_of_pos (by decide)

/-- Explicit evaluation of `paperGammaOne` on `hammingK8` at its signed second-largest adjacency
eigenvalue `(nL, lam₂, δ) = (7, -1, 3 / 14)`. -/
theorem paperGammaOne_hammingK8_neg_one_eq : paperGammaOne 7 (-1) (3 / 14) = 2 / 3 := by
  rw [paperGammaOne_def,
    show (-1 : ℝ) ^ 2 + 4 * 7 * (7 - -1) * (3 / 14) = (7 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- Explicit evaluation of the printed `paperGammaTwo` on `hammingK8` at its signed second-largest
adjacency eigenvalue `(nL, dL, lam₂, δ) = (7, 3, -1, 3 / 14)`. -/
theorem paperGammaTwo_hammingK8_neg_one_eq : paperGammaTwo 7 3 (-1) (3 / 14) = 148 / 147 := by
  rw [paperGammaTwo_def]; norm_num

/-- Explicit evaluation of the printed `paperGammaTwo` at `(nL, dL, |lam₂|, δ) = (7, 3, 1, 3 / 14)`.
-/
theorem paperGammaTwo_hammingK8_eq : paperGammaTwo 7 3 1 (3 / 14) = 62 / 147 := by
  rw [paperGammaTwo_def]; norm_num

/-- **Compiling Counterexample for Unbounded `δ` and Printed `γ₂` at True `λ₂(K_8) = -1`**: on the
canonical Tanner code `hammingK8` (`K_8`, `s = 7`, signed second-largest adjacency eigenvalue
`lam₂ = (⊤ : SimpleGraph (Fin 8)).adjEigenvalues ⟨1, by decide⟩ = -1`, `[7, 4, 3]` Hamming local
code with `dL = 3 > lam₂`) at `δ = 3 / 14`, the printed product `paperGammaOne * paperGammaTwo`
equals `296 / 441 > 0`, yet `hammingK8.parityCheckMatrix` fails
`(3 / 14, paperGammaOne * paperGammaTwo)`-code-expansion (witnessed by `kFourCodeword` of weight
`6 = (3 / 14) * 28`). -/
theorem errata_sipser_spielman_unbounded_delta :
    let lam₂ : ℝ := (⊤ : SimpleGraph (Fin 8)).adjEigenvalues ⟨1, by decide⟩
    lam₂ = -1 ∧
    0 < paperGammaOne 7 lam₂ (3 / 14) * paperGammaTwo 7 3 lam₂ (3 / 14) ∧
    ¬ hammingK8.parityCheckMatrix.IsCodeExpanding (3 / 14)
        (paperGammaOne 7 lam₂ (3 / 14) * paperGammaTwo 7 3 lam₂ (3 / 14)) := by
  dsimp only
  refine ⟨adjEigenvalues_top_fin_eight_second, ?_, not_isCodeExpanding_hammingK8_three_fourteenth _⟩
  rw [adjEigenvalues_top_fin_eight_second, paperGammaOne_hammingK8_neg_one_eq,
    paperGammaTwo_hammingK8_neg_one_eq]
  norm_num

/-- Companion counterexample at the two-sided spectral bound `|λ₂(K_8)| = 1`. -/
theorem errata_sipser_spielman_unbounded_delta_abs :
    0 < paperGammaOne 7 1 (3 / 14) * paperGammaTwo 7 3 1 (3 / 14) ∧
    ¬ hammingK8.parityCheckMatrix.IsCodeExpanding (3 / 14)
        (paperGammaOne 7 1 (3 / 14) * paperGammaTwo 7 3 1 (3 / 14)) := by
  refine ⟨?_, not_isCodeExpanding_hammingK8_three_fourteenth _⟩
  have hγ₂ : 0 < paperGammaTwo 7 3 1 (3 / 14) := by rw [paperGammaTwo_hammingK8_eq]; norm_num
  have hγ₁ : 0 < paperGammaOne 7 1 (3 / 14) := by
    rw [paperGammaOne_def]
    have hrad : (1 : ℝ) < Real.sqrt (1 ^ 2 + 4 * 7 * (7 - 1) * (3 / 14)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact div_pos (by linarith) (by norm_num)
  exact mul_pos hγ₁ hγ₂

end SipserSpielman

/-! ### 2. Appendix F: Redundancies in Tanner Codes -/

section TannerRedundancies

open InformationTheory.TannerCode

private lemma portEdge_val {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s mL : ℕ} (T : InformationTheory.TannerCode G s mL) (v : V) (j : Fin s) :
    (T.portEdge v j).1 = s(v, (T.port v j).1) :=
  rfl

private lemma portEdge_inj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s mL : ℕ} (T : InformationTheory.TannerCode G s mL) (v : V) :
    Injective (T.portEdge v) := by
  intro j₁ j₂ hj
  have hsym : s(v, (T.port v j₁).1) = s(v, (T.port v j₂).1) := by
    rw [← portEdge_val, ← portEdge_val, hj]
  rcases Sym2.eq_iff.mp hsym with ⟨_, h12⟩ | ⟨hv2, _⟩
  · exact (T.port v).injective (Subtype.ext h12)
  · have hmem : (T.port v j₂).1 ∈ G.neighborFinset v := (T.port v j₂).2
    rw [← hv2] at hmem; exact absurd hmem (G.notMem_neighborFinset_self v)

private lemma mem_range_portEdge_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s mL : ℕ} (T : InformationTheory.TannerCode G s mL) (v : V)
    (e : G.edgeSet) :
    (∃ j : Fin s, T.portEdge v j = e) ↔ v ∈ e.1 := by
  constructor
  · rintro ⟨j, rfl⟩; rw [portEdge_val]; exact Sym2.mem_mk_left v _
  · intro hv
    have hsym : s(v, Sym2.Mem.other hv) = e.1 := Sym2.other_spec hv
    have hw : Sym2.Mem.other hv ∈ G.neighborFinset v :=
      (G.mem_neighborFinset v _).mpr (G.mem_edgeSet.mp (hsym.symm ▸ e.2))
    refine ⟨(T.port v).symm ⟨_, hw⟩, Subtype.ext ?_⟩
    rw [portEdge_val, Equiv.apply_symm_apply]; exact hsym

private lemma vecMul_parityCheckMatrix_apply {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s mL : ℕ} (T : InformationTheory.TannerCode G s mL)
    (y : V × Fin mL → ZMod 2) {e : G.edgeSet} {u w : V} {j₁ j₂ : Fin s} (huw : u ≠ w)
    (he₁ : T.portEdge u j₁ = e) (he₂ : T.portEdge w j₂ = e) :
    (y ᵥ* T.parityCheckMatrix) e =
      ((fun i ↦ y (u, i)) ᵥ* T.localMatrix) j₁ + ((fun i ↦ y (w, i)) ᵥ* T.localMatrix) j₂ := by
  classical
  let δe : G.edgeSet → ZMod 2 := Pi.single e (1 : ZMod 2)
  let g : V → ZMod 2 := fun v ↦
    ∑ j : Fin s, ((fun i ↦ y (v, i)) ᵥ* T.localMatrix) j * δe (T.portEdge v j)
  have hsingle : (y ᵥ* T.parityCheckMatrix) e = y ⬝ᵥ (T.parityCheckMatrix *ᵥ δe) := by
    rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one]
  rw [hsingle, dotProduct, Fintype.sum_prod_type]
  have hterm : ∀ v : V,
      (∑ i : Fin mL, y (v, i) * (T.parityCheckMatrix *ᵥ δe) (v, i)) = g v := fun v ↦ by
    calc ∑ i : Fin mL, y (v, i) * (T.parityCheckMatrix *ᵥ δe) (v, i)
        = (fun i ↦ y (v, i)) ⬝ᵥ (T.localMatrix *ᵥ T.localRestrict δe v) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [T.mulVec_parityCheckMatrix_apply]
      _ = ((fun i ↦ y (v, i)) ᵥ* T.localMatrix) ⬝ᵥ T.localRestrict δe v :=
          Matrix.dotProduct_mulVec ..
      _ = g v := Finset.sum_congr rfl fun j _ ↦ by rw [T.localRestrict_apply]
  simp_rw [hterm]
  have hu_mem : u ∈ e.1 := (mem_range_portEdge_iff T u e).mp ⟨j₁, he₁⟩
  have hw_mem : w ∈ e.1 := (mem_range_portEdge_iff T w e).mp ⟨j₂, he₂⟩
  have he_sym : e.1 = s(u, w) := by
    rcases e with ⟨e', he'⟩
    induction e' using Sym2.ind with | _ a b =>
    simp only [Sym2.mem_iff] at hu_mem hw_mem
    rcases hu_mem with rfl | rfl <;> rcases hw_mem with rfl | rfl <;>
      first | rfl | exact Sym2.eq_swap | exact absurd rfl huw
  have hpair : ∑ v : V, g v = g u + g w := by
    rw [← Finset.sum_pair huw]
    refine (Finset.sum_subset (Finset.subset_univ ({u, w} : Finset V)) fun v _ hv ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : T.portEdge v j ≠ e := fun hEq ↦ by
      have hv_mem : v ∈ e.1 := (mem_range_portEdge_iff T v e).mp ⟨j, hEq⟩
      rw [he_sym, Sym2.mem_iff] at hv_mem; exact hv_mem.elim hv.1 hv.2
    simp [δe, Pi.single_eq_of_ne hne]
  have hgv : ∀ (v : V) (j₀ : Fin s), T.portEdge v j₀ = e →
      g v = ((fun i ↦ y (v, i)) ᵥ* T.localMatrix) j₀ := fun v j₀ hj₀ ↦ by
    dsimp only [g]
    rw [Finset.sum_eq_single j₀]
    · simp [δe, hj₀]
    · intro j _ hj
      simp [δe, Pi.single_eq_of_ne fun hEq ↦ hj (portEdge_inj T v (hEq.trans hj₀.symm))]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  rw [hpair, hgv u j₁ he₁, hgv w j₂ he₂]

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b :=
  ⟨fun h ↦ by
    have h2 : a + b + b = b := by rw [h, zero_add]
    rwa [add_assoc, CharTwo.add_self_eq_zero, add_zero] at h2,
   fun h ↦ h ▸ CharTwo.add_self_eq_zero b⟩

private lemma edge_endpoints {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {s mL : ℕ} (T : InformationTheory.TannerCode G s mL) (e : G.edgeSet) :
    ∃ (u w : V) (j₁ j₂ : Fin s), u ≠ w ∧ T.portEdge u j₁ = e ∧ T.portEdge w j₂ = e := by
  rcases e with ⟨e', he'⟩
  induction e' using Sym2.ind with | _ u w =>
  obtain ⟨j₁, hj₁⟩ := (mem_range_portEdge_iff T u ⟨s(u, w), he'⟩).mpr (Sym2.mem_mk_left u w)
  obtain ⟨j₂, hj₂⟩ := (mem_range_portEdge_iff T w ⟨s(u, w), he'⟩).mpr (Sym2.mem_mk_right u w)
  exact ⟨u, w, j₁, j₂, (G.mem_edgeSet.mp he').ne, hj₁, hj₂⟩

/-- **Tanner Dual-Code Redundancy Characterization (Edge Agreement Form)**: a global check
combination `y : V × Fin mL → ZMod 2` is a redundancy (`y ᵥ* T.parityCheckMatrix = 0`) if and only
if the induced local dual-code words `y_v ᵥ* T.localMatrix` agree across both endpoints of every
graph edge. -/
theorem tanner_redundancy_iff_dual_local_codeword {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s mL : ℕ} (T : InformationTheory.TannerCode G s mL)
    (y : V × Fin mL → ZMod 2) :
    y ᵥ* T.parityCheckMatrix = 0 ↔
      ∀ (u w : V) (j₁ j₂ : Fin s), T.portEdge u j₁ = T.portEdge w j₂ →
        ((fun i ↦ y (u, i)) ᵥ* T.localMatrix) j₁ =
          ((fun i ↦ y (w, i)) ᵥ* T.localMatrix) j₂ := by
  constructor
  · intro hy u w j₁ j₂ hEq
    by_cases huw : u = w
    · subst huw; rw [portEdge_inj T u hEq]
    · have h0 : (y ᵥ* T.parityCheckMatrix) (T.portEdge u j₁) = 0 := congrFun hy _
      rwa [vecMul_parityCheckMatrix_apply T y huw rfl hEq.symm, zmod2_add_eq_zero_iff] at h0
  · intro hagree; ext e
    obtain ⟨u, w, j₁, j₂, huw, he₁, he₂⟩ := edge_endpoints T e
    rw [vecMul_parityCheckMatrix_apply T y huw he₁ he₂, Pi.zero_apply, zmod2_add_eq_zero_iff]
    exact hagree u w j₁ j₂ (he₁.trans he₂.symm)

/-- **Tanner Dual-Code Redundancy Characterization (Global Edge Word Form)**: a global check
combination `y` is a redundancy (`y ᵥ* T.parityCheckMatrix = 0`) if and only if there exists a
global edge vector `x : G.edgeSet → ZMod 2` whose local restriction at every vertex `v` equals
`(fun i ↦ y (v, i)) ᵥ* T.localMatrix` (and hence lies in the dual local code
`LinearMap.range T.localMatrixᵀ.mulVecLin`). -/
theorem tanner_redundancy_iff_exists_dual_codeword {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s mL : ℕ} (T : InformationTheory.TannerCode G s mL)
    (y : V × Fin mL → ZMod 2) :
    y ᵥ* T.parityCheckMatrix = 0 ↔
      ∃ x : G.edgeSet → ZMod 2,
        ∀ v : V, T.localRestrict x v = (fun i ↦ y (v, i)) ᵥ* T.localMatrix := by
  rw [tanner_redundancy_iff_dual_local_codeword]
  constructor
  · intro hagree
    have hex : ∀ e : G.edgeSet, ∃ p : V × Fin s, T.portEdge p.1 p.2 = e := fun e ↦ by
      obtain ⟨u, _, j₁, _, _, he₁, _⟩ := edge_endpoints T e; exact ⟨(u, j₁), he₁⟩
    refine ⟨fun e ↦ ((fun i ↦ y ((hex e).choose.1, i)) ᵥ* T.localMatrix) (hex e).choose.2,
      fun v ↦ funext fun j ↦ ?_⟩
    rw [T.localRestrict_apply]
    exact hagree (hex (T.portEdge v j)).choose.1 v (hex (T.portEdge v j)).choose.2 j
      (hex (T.portEdge v j)).choose_spec
  · rintro ⟨x, hx⟩ u w j₁ j₂ hEq
    have h1 := congrFun (hx u) j₁; have h2 := congrFun (hx w) j₂
    rw [T.localRestrict_apply] at h1 h2; rw [← h1, ← h2, hEq]

private lemma exists_dual_parityCheckMatrix {mL s : ℕ} (M : Matrix (Fin mL) (Fin s) (ZMod 2)) :
    ∃ H_dual : Matrix (Fin (Module.finrank (ZMod 2) M.checkedBy)) (Fin s) (ZMod 2),
      H_dual.checkedBy = LinearMap.range Mᵀ.mulVecLin ∧
      ∀ z : Fin s → ZMod 2, z ∈ H_dual.checkedBy ↔ ∀ c ∈ M.checkedBy, c ⬝ᵥ z = 0 := by
  let b := Module.finBasis (ZMod 2) M.checkedBy
  let H_dual : Matrix (Fin (Module.finrank (ZMod 2) M.checkedBy)) (Fin s) (ZMod 2) :=
    Matrix.of fun i j ↦ (b i : Fin s → ZMod 2) j
  have hmem : ∀ z : Fin s → ZMod 2, z ∈ H_dual.checkedBy ↔ ∀ c ∈ M.checkedBy, c ⬝ᵥ z = 0 := by
    intro z; rw [Matrix.mem_checkedBy_iff, funext_iff]
    refine ⟨fun hz c hc ↦ ?_, fun horth i ↦ by
      simpa [H_dual, Matrix.mulVec, dotProduct] using horth (b i) (b i).2⟩
    have hc_eq : c = ∑ i, b.repr ⟨c, hc⟩ i • (b i : Fin s → ZMod 2) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        congrArg Subtype.val (b.sum_repr ⟨c, hc⟩).symm
    rw [hc_eq, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_dotProduct,
      show (b i : Fin s → ZMod 2) ⬝ᵥ z = 0 by simpa [H_dual, Matrix.mulVec, dotProduct] using hz i,
      smul_zero]
  have hle : LinearMap.range Mᵀ.mulVecLin ≤ H_dual.checkedBy := by
    rintro z ⟨u, rfl⟩; rw [hmem]; intro c hc
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, dotProduct_comm,
      ← Matrix.dotProduct_mulVec, Matrix.mem_checkedBy_iff.mp hc, dotProduct_zero]
  have hrank_dual : H_dual.rank = Module.finrank (ZMod 2) M.checkedBy := by
    have hinj : Injective H_dualᵀ.mulVecLin := by
      rw [injective_iff_map_eq_zero]; intro u hu
      have hsum : ∑ i, u i • b i = 0 := Subtype.ext <| funext fun j ↦ by
        have huj : (u ᵥ* H_dual) j = 0 := by
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hu
          exact congrFun hu j
        simpa [H_dual, Matrix.vecMul, dotProduct, Submodule.coe_sum, SetLike.val_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using huj
      exact funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndependent u hsum i
    rw [← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun]
  have hfin_eq : Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) =
      Module.finrank (ZMod 2) H_dual.checkedBy := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
      rw [← Matrix.rank_transpose, Matrix.rank]
    have h2 : Module.finrank (ZMod 2) H_dual.checkedBy = s - H_dual.rank := by
      rw [Matrix.finrank_checkedBy, Fintype.card_fin]
    have h3 : Module.finrank (ZMod 2) M.checkedBy = s - M.rank := by
      rw [Matrix.finrank_checkedBy, Fintype.card_fin]
    have hrle : M.rank ≤ s := by simpa [Fintype.card_fin] using Matrix.rank_le_width M
    rw [h1, h2, hrank_dual, h3]; omega
  exact ⟨H_dual, (Submodule.eq_of_le_of_finrank_eq hle hfin_eq).symm, hmem⟩

/-- **Dual Tanner Code Realization of Global Redundancies**: for any Tanner code `T` on `G`, there
exists a Tanner code `T_dual` on the same graph and ports whose local code is the dual code
`LinearMap.range T.localMatrixᵀ.mulVecLin = (T.localMatrix.checkedBy)^⊥`, such that global
codewords of `T_dual` are precisely the edge vectors induced by global redundancies of `T`. -/
theorem tanner_exists_dual_tannerCode {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {s mL : ℕ}
    (T : InformationTheory.TannerCode G s mL) :
    ∃ T_dual : InformationTheory.TannerCode G s (Module.finrank (ZMod 2) T.localMatrix.checkedBy),
      T_dual.port = T.port ∧
      T_dual.localMatrix.checkedBy = LinearMap.range T.localMatrixᵀ.mulVecLin ∧
      (∀ z : Fin s → ZMod 2,
        z ∈ T_dual.localMatrix.checkedBy ↔ ∀ c ∈ T.localMatrix.checkedBy, c ⬝ᵥ z = 0) ∧
      (∀ x : G.edgeSet → ZMod 2,
        x ∈ T_dual.parityCheckMatrix.checkedBy ↔
          ∃ y : V × Fin mL → ZMod 2,
            y ᵥ* T.parityCheckMatrix = 0 ∧
            ∀ v : V, T.localRestrict x v = (fun i ↦ y (v, i)) ᵥ* T.localMatrix) := by
  obtain ⟨H_dual, hcheck_eq, horth⟩ := exists_dual_parityCheckMatrix T.localMatrix
  let T_dual : InformationTheory.TannerCode G s (Module.finrank (ZMod 2) T.localMatrix.checkedBy) :=
    ⟨T.port, H_dual⟩
  refine ⟨T_dual, rfl, hcheck_eq, horth, fun x ↦ ?_⟩
  rw [T_dual.mem_checkedBy_iff]
  constructor
  · intro hx
    have hex : ∀ v : V, ∃ u : Fin mL → ZMod 2, u ᵥ* T.localMatrix = T.localRestrict x v :=
      fun v ↦ by
        obtain ⟨u, hu⟩ : T.localRestrict x v ∈ LinearMap.range T.localMatrixᵀ.mulVecLin := by
          rw [← hcheck_eq]; exact hx v
        exact ⟨u, by simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hu⟩
    let y : V × Fin mL → ZMod 2 := fun p ↦ (hex p.1).choose p.2
    have hy_loc : ∀ v : V, T.localRestrict x v = (fun i ↦ y (v, i)) ᵥ* T.localMatrix := fun v ↦
      (hex v).choose_spec.symm
    exact ⟨y, (tanner_redundancy_iff_exists_dual_codeword T y).mpr ⟨x, hy_loc⟩, hy_loc⟩
  · rintro ⟨y, _, hy_loc⟩ v
    change T.localRestrict x v ∈ T_dual.localMatrix.checkedBy
    rw [hy_loc v, hcheck_eq]
    exact ⟨fun i ↦ y (v, i), by rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose]⟩

private lemma sum_hammingNorm_localRestrict_eq {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] {s mL : ℕ}
    (T : InformationTheory.TannerCode G s mL) (x : G.edgeSet → ZMod 2) :
    ∑ v : V, hammingNorm (T.localRestrict x v) = 2 * hammingNorm x := by
  classical
  have h1 : ∑ v : V, hammingNorm (T.localRestrict x v) =
      ∑ v : V, ∑ j : Fin s, (x (T.portEdge v j)).val :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [← TauCeti.sum_val_eq_hammingNorm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [T.localRestrict_apply]
  have h2 : ∀ v : V, (∑ j : Fin s, (x (T.portEdge v j)).val) =
      ∑ e : G.edgeSet, if v ∈ e.1 then (x e).val else 0 := fun v ↦ by
    have him : (Finset.univ.image (T.portEdge v)).sum (fun e : G.edgeSet ↦ (x e).val) =
        ∑ e : G.edgeSet, if v ∈ e.1 then (x e).val else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext e; simp [mem_range_portEdge_iff]) fun _ _ ↦ rfl
    rw [← him, Finset.sum_image (fun j₁ _ j₂ _ h ↦ portEdge_inj T v h)]
  simp_rw [h1, h2]; rw [Finset.sum_comm]
  have h3 : ∀ e : G.edgeSet, (∑ v : V, if v ∈ e.1 then (x e).val else 0) =
      2 * (x e).val := fun e ↦ by
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ e.1) = e.1.toFinset := by ext v; simp
    have hcard := Sym2.card_toFinset_of_not_isDiag e.1 (G.not_isDiag_of_mem_edgeSet e.2)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, hcard,
      smul_eq_mul]
  simp_rw [h3, ← Finset.mul_sum, TauCeti.sum_val_eq_hammingNorm]

/-- **Absence of Local Redundancies in Tanner Codes**: if `T.localMatrix` has full row rank `mL`,
`G` is an `s`-regular finite simple graph whose nontrivial real adjacency eigenvalues (`0 < i`)
satisfy `G.adjEigenvalues i ≤ μ`, and the dual local code (row space of `T.localMatrix`) has
minimum nonzero weight at least `d_dual` with `1 ≤ d_dual ≤ s` and `μ < d_dual`, then every
nonzero global redundancy `y` induces a nonzero edge word `x` of Hamming weight at least
`(d_dual * (d_dual - μ) / (s * (s - μ))) * |E(G)|` and involves at least
`(d_dual * (d_dual - μ) / (s * (s - μ))) * |E(G)| / s` vertices. -/
theorem tanner_redundancy_weight_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet] {s mL d_dual : ℕ} {μ : ℝ}
    (T : InformationTheory.TannerCode G s mL) (hrank : T.localMatrix.rank = mL)
    (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hd1 : 1 ≤ d_dual) (hds : d_dual ≤ s) (hμ : μ < d_dual)
    (hdual : ∀ z ∈ LinearMap.range T.localMatrixᵀ.mulVecLin, z ≠ 0 → d_dual ≤ hammingNorm z)
    {y : V × Fin mL → ZMod 2} (hy : y ᵥ* T.parityCheckMatrix = 0) (hy0 : y ≠ 0) :
    ∃ x : G.edgeSet → ZMod 2,
      (∀ v : V, T.localRestrict x v = (fun i ↦ y (v, i)) ᵥ* T.localMatrix) ∧
      x ≠ 0 ∧
      ((d_dual : ℝ) * ((d_dual : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) *
          (Fintype.card G.edgeSet : ℝ) ≤ (hammingNorm x : ℝ) ∧
      ((d_dual : ℝ) * ((d_dual : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) *
          (Fintype.card G.edgeSet : ℝ) / (s : ℝ) ≤
        (#(Finset.univ.filter fun v : V ↦ ∃ i : Fin mL, y (v, i) ≠ 0) : ℝ) := by
  classical
  obtain ⟨T_dual, _, hcheck_eq, _, hdual_iff⟩ := tanner_exists_dual_tannerCode T
  obtain ⟨x, hx⟩ := (tanner_redundancy_iff_exists_dual_codeword T y).mp hy
  have hx_mem : x ∈ T_dual.parityCheckMatrix.checkedBy := (hdual_iff x).mpr ⟨y, hy, hx⟩
  have hker_triv : ∀ u : Fin mL → ZMod 2, u ᵥ* T.localMatrix = 0 → u = 0 := fun u hu ↦ by
    have hrn := LinearMap.finrank_range_add_finrank_ker T.localMatrixᵀ.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    have hrg : Module.finrank (ZMod 2) (LinearMap.range T.localMatrixᵀ.mulVecLin) = mL := by
      rw [← Matrix.rank, Matrix.rank_transpose, hrank]
    have hker0 : LinearMap.ker T.localMatrixᵀ.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have humem : u ∈ LinearMap.ker T.localMatrixᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]; exact hu
    rwa [hker0, Submodule.mem_bot] at humem
  have hx0 : x ≠ 0 := fun hxzero ↦ hy0 <| funext fun ⟨v, i⟩ ↦
    congrFun (hker_triv _ (by rw [← hx v, hxzero]; ext j; rw [T.localRestrict_apply]; rfl)) i
  have hdist : ((d_dual : ℝ) * ((d_dual : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) *
      (Fintype.card G.edgeSet : ℝ) ≤ (hammingNorm x : ℝ) :=
    T_dual.hammingNorm_ge_of_mem_checkedBy_of_adjEigenvalues_le hreg heig hd1 hds hμ
      (fun z hz hz0 ↦ hdual z (hcheck_eq ▸ hz) hz0) hx_mem hx0
  let Vy : Finset V := Finset.univ.filter fun v : V ↦ ∃ i : Fin mL, y (v, i) ≠ 0
  have h2x_le : 2 * hammingNorm x ≤ s * #Vy := by
    rw [← sum_hammingNorm_localRestrict_eq T x]
    have hsplit : ∑ v : V, hammingNorm (T.localRestrict x v) =
        ∑ v ∈ Vy, hammingNorm (T.localRestrict x v) := by
      refine (Finset.sum_subset (Finset.subset_univ Vy) fun v _ hv ↦ ?_).symm
      have hy_v0 : (fun i ↦ y (v, i)) = 0 := funext fun i ↦ by
        by_contra hne; exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, i, hne⟩)
      rw [hx v, hy_v0, Matrix.zero_vecMul, hammingNorm_zero]
    rw [hsplit]
    calc ∑ v ∈ Vy, hammingNorm (T.localRestrict x v)
        ≤ ∑ _v ∈ Vy, s := Finset.sum_le_sum fun v _ ↦ by
            simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := T.localRestrict x v)
      _ = s * #Vy := by simp [mul_comm]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hd1 hds)
  have hVy_ge : (hammingNorm x : ℝ) / (s : ℝ) ≤ (#Vy : ℝ) := by
    rw [div_le_iff₀ hs_pos]
    have hreal : (2 : ℝ) * (hammingNorm x : ℝ) ≤ (s : ℝ) * (#Vy : ℝ) := by exact_mod_cast h2x_le
    linarith [Nat.cast_nonneg (α := ℝ) (hammingNorm x)]
  refine ⟨x, hx, hx0, hdist, (div_le_div_of_nonneg_right hdist hs_pos.le).trans hVy_ge⟩

/-- Intended-domain instantiation of `tanner_redundancy_weight_lower_bound` on `hammingK8` (`K_8`,
`s = 7`, signed second-largest adjacency eigenvalue `μ = -1`, `[7, 4, 3]` Hamming local code whose
dual is the `[7, 3, 4]` simplex code): every nonzero global redundancy induces a dual-Tanner
codeword of weight at least `10` and involves at least `10 / 7` vertices. -/
theorem hammingK8_redundancy_weight_lower_bound
    {y : Fin 8 × Fin 3 → ZMod 2} (hy : y ᵥ* hammingK8.parityCheckMatrix = 0) (hy0 : y ≠ 0) :
    ∃ x : (⊤ : SimpleGraph (Fin 8)).edgeSet → ZMod 2,
      (∀ v : Fin 8, hammingK8.localRestrict x v = (fun i ↦ y (v, i)) ᵥ* hammingK8.localMatrix) ∧
      x ≠ 0 ∧ (10 : ℝ) ≤ (hammingNorm x : ℝ) ∧
      (10 / 7 : ℝ) ≤ (#(Finset.univ.filter fun v : Fin 8 ↦ ∃ i : Fin 3, y (v, i) ≠ 0) : ℝ) := by
  have hloc : hammingK8.localMatrix = hamming743Matrix := rfl
  have hrank : hammingK8.localMatrix.rank = 3 := by
    rw [hloc]
    have hfin := finrank_checkedBy_hamming743Matrix
    rw [Matrix.finrank_checkedBy, Fintype.card_fin] at hfin
    have hle := hamming743Matrix.rank_le_card_height.trans_eq (Fintype.card_fin 3)
    omega
  have hdual : ∀ z ∈ LinearMap.range hammingK8.localMatrixᵀ.mulVecLin,
      z ≠ 0 → 4 ≤ hammingNorm z := by
    rw [hloc]; rintro z ⟨u, rfl⟩ hz0
    have hvec : ∀ v : Fin 3 → ZMod 2, v ᵥ* hamming743Matrix ≠ 0 →
        4 ≤ hammingNorm (v ᵥ* hamming743Matrix) := by decide
    have hu : u ᵥ* hamming743Matrix ≠ 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hz0
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hvec u hu
  obtain ⟨x, hx, hx0, hwt, hverts⟩ := tanner_redundancy_weight_lower_bound hammingK8 hrank
    SimpleGraph.IsRegularOfDegree.top
    (fun i hi ↦ (SimpleGraph.adjEigenvalues_top_fin_eight_of_pos hi).le)
    (d_dual := 4) (by decide) (by decide) (by norm_num) hdual hy hy0
  have hcardE : Fintype.card (⊤ : SimpleGraph (Fin 8)).edgeSet = 28 := by
    rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]; decide
  rw [hcardE] at hwt hverts
  refine ⟨x, hx, hx0, ?_, ?_⟩ <;> norm_num at hwt hverts ⊢ <;> linarith

end TannerRedundancies

/-! ### 3. Appendix C.2.1: Expander Graphs and Two-Sided Cheeger Inequalities -/

section CheegerInequalities

/-- Unnormalized edge expansion `|∂S| / min(|S|, |Sᶜ|)` of a vertex subset `S`. -/
noncomputable def unnormEdgeExpansion {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (S : Finset V) : ℝ :=
  (G.edgeCutCount S : ℝ) / min (#S : ℝ) (#Sᶜ : ℝ)

/-- Definitional equality for `unnormEdgeExpansion`. -/
theorem unnormEdgeExpansion_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) :
    unnormEdgeExpansion G S = (G.edgeCutCount S : ℝ) / min (#S : ℝ) (#Sᶜ : ℝ) := rfl

/-- Unnormalized Cheeger constant `h(G) = s · h_norm(G)` of an `s`-regular graph `G`. -/
noncomputable def unnormCheegerConstant {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq V] (s : ℕ) : ℝ := (s : ℝ) * G.cheegerConstant

/-- Definitional equality for `unnormCheegerConstant`. -/
theorem unnormCheegerConstant_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (s : ℕ) : unnormCheegerConstant G s = (s : ℝ) * G.cheegerConstant := rfl

private lemma vol_eq_of_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : ℕ} (hreg : G.IsRegularOfDegree s) (T : Finset V) :
    G.vol T = #T * s := by simp [SimpleGraph.vol_def, hreg.degree_eq]

private lemma degree_pos_of_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s : ℕ} (hreg : G.IsRegularOfDegree s) (hs : 1 ≤ s) (v : V) :
    0 < G.degree v := hreg.degree_eq v ▸ hs

/-- On an `s`-regular finite simple graph (`1 ≤ s`), multiplying `G.edgeExpansion S` by `s`
yields `unnormEdgeExpansion G S`. -/
theorem unnormEdgeExpansion_eq_mul_edgeExpansion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hreg : G.IsRegularOfDegree s)
    (hs : 1 ≤ s) (S : Finset V) :
    (s : ℝ) * G.edgeExpansion S = unnormEdgeExpansion G S := by
  rw [G.edgeExpansion_def, unnormEdgeExpansion_def, vol_eq_of_regular hreg S,
    vol_eq_of_regular hreg Sᶜ, Nat.cast_mul, Nat.cast_mul, mul_comm (#S : ℝ),
    mul_comm (#Sᶜ : ℝ), ← mul_min_of_nonneg _ _ (Nat.cast_nonneg s), ← mul_div_assoc,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega) : (s : ℝ) ≠ 0)]

/-- For every nontrivial vertex subset `S` (`S.Nonempty`, `S ≠ Finset.univ`) of an `s`-regular
graph (`1 ≤ s`), `unnormCheegerConstant G s ≤ unnormEdgeExpansion G S`. -/
theorem unnormCheegerConstant_le_unnormEdgeExpansion {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hreg : G.IsRegularOfDegree s)
    (hs : 1 ≤ s) {S : Finset V} (hS : S.Nonempty) (hSn : S ≠ Finset.univ) :
    unnormCheegerConstant G s ≤ unnormEdgeExpansion G S := by
  have hmem := (G.mem_cheegerCuts_iff_of_degree_pos (degree_pos_of_regular hreg hs) S).mpr ⟨hS, hSn⟩
  rw [unnormCheegerConstant_def, ← unnormEdgeExpansion_eq_mul_edgeExpansion hreg hs S]
  exact mul_le_mul_of_nonneg_left (G.cheegerConstant_le_edgeExpansion hmem) (Nat.cast_nonneg s)

/-- Attainment of `unnormCheegerConstant G s`: on an `s`-regular finite simple graph (`1 ≤ s`,
`2 ≤ Fintype.card V`), some nonempty `S` with `2 * #S ≤ Fintype.card V` attains `h(G)`. -/
theorem exists_unnormEdgeExpansion_eq_unnormCheegerConstant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hreg : G.IsRegularOfDegree s)
    (hs : 1 ≤ s) (hcard : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ 2 * #S ≤ Fintype.card V ∧
      unnormEdgeExpansion G S = unnormCheegerConstant G s := by
  have hdeg := degree_pos_of_regular hreg hs
  obtain ⟨S, hS_mem, hvol_le, heq⟩ :=
    G.exists_edgeExpansion_eq_cheegerConstant (G.cheegerCuts_nonempty_of_degree_pos hcard hdeg)
  rw [vol_eq_of_regular hreg S, vol_eq_of_regular hreg Sᶜ] at hvol_le
  have hcard_le := Nat.le_of_mul_le_mul_right hvol_le hs
  have hsum := Finset.card_add_card_compl S
  refine ⟨S, ((G.mem_cheegerCuts_iff_of_degree_pos hdeg S).mp hS_mem).1, by omega, ?_⟩
  rw [← unnormEdgeExpansion_eq_mul_edgeExpansion hreg hs S, heq, unnormCheegerConstant_def]

/-- On an `s`-regular graph (`1 ≤ s`), each sorted normalized adjacency eigenvalue equals the
corresponding sorted adjacency eigenvalue divided by `s`. -/
theorem normAdjEigenvalue_eq_adjEigenvalues_div_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hreg : G.IsRegularOfDegree s)
    (hs : 1 ≤ s) (i : Fin (Fintype.card V)) :
    G.normAdjEigenvalue i = G.adjEigenvalues i / (s : ℝ) := by
  rw [G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg hs i,
    G.eigenvalues₀_normAdjMatrix_eq (Nat.cast_pos.mpr hs) i, SimpleGraph.adjEigenvalues_def]

/-- Specialization of `normAdjEigenvalue_eq_adjEigenvalues_div_of_regular` to `i = ⟨1, hcard⟩`. -/
theorem normAdjEigenvalue_one_eq_adjEigenvalues_div_of_regular {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ}
    (hreg : G.IsRegularOfDegree s) (hs : 1 ≤ s) (hcard : 2 ≤ Fintype.card V) :
    G.normAdjEigenvalue ⟨1, hcard⟩ = G.adjEigenvalues ⟨1, hcard⟩ / (s : ℝ) :=
  normAdjEigenvalue_eq_adjEigenvalues_div_of_regular hreg hs ⟨1, hcard⟩

/-- **Cheeger Lower Bound for Regular Graphs**: `(1 / 2) * (s - λ₂) ≤ h(G)` on an `s`-regular
finite simple graph (`1 ≤ s`, `2 ≤ Fintype.card V`). -/
theorem cheeger_lower_bound_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hreg : G.IsRegularOfDegree s)
    (hs : 1 ≤ s) (hcard : 2 ≤ Fintype.card V) :
    (1 / 2 : ℝ) * ((s : ℝ) - G.adjEigenvalues ⟨1, hcard⟩) ≤ unnormCheegerConstant G s := by
  have h1 := G.one_sub_normAdjEigenvalue_one_le_two_mul_cheegerConstant hcard
  rw [normAdjEigenvalue_one_eq_adjEigenvalues_div_of_regular hreg hs hcard] at h1
  calc (1 / 2 : ℝ) * ((s : ℝ) - G.adjEigenvalues ⟨1, hcard⟩)
      = ((s : ℝ) / 2) * (1 - G.adjEigenvalues ⟨1, hcard⟩ / (s : ℝ)) := by
          field_simp [(Nat.cast_pos.mpr hs).ne']
    _ ≤ ((s : ℝ) / 2) * (2 * G.cheegerConstant) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = unnormCheegerConstant G s := by rw [unnormCheegerConstant_def]; ring

/-- **Cheeger Upper Bound for Regular Graphs**: `h(G) ≤ √(2 * s * (s - λ₂))` on an `s`-regular
finite simple graph (`1 ≤ s`, `2 ≤ Fintype.card V`). -/
theorem cheeger_upper_bound_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {s : ℕ} (hreg : G.IsRegularOfDegree s)
    (hs : 1 ≤ s) (hcard : 2 ≤ Fintype.card V) :
    unnormCheegerConstant G s ≤
      Real.sqrt (2 * (s : ℝ) * ((s : ℝ) - G.adjEigenvalues ⟨1, hcard⟩)) := by
  have h1 := G.cheegerConstant_sq_div_two_le hcard (degree_pos_of_regular hreg hs)
  rw [normAdjEigenvalue_one_eq_adjEigenvalues_div_of_regular hreg hs hcard] at h1
  refine Real.le_sqrt_of_sq_le ?_
  calc unnormCheegerConstant G s ^ 2
      = (2 * (s : ℝ) ^ 2) * (G.cheegerConstant ^ 2 / 2) := by rw [unnormCheegerConstant_def]; ring
    _ ≤ (2 * (s : ℝ) ^ 2) * (1 - G.adjEigenvalues ⟨1, hcard⟩ / (s : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (s : ℝ) * ((s : ℝ) - G.adjEigenvalues ⟨1, hcard⟩) := by
        field_simp [(Nat.cast_pos.mpr hs).ne']

end CheegerInequalities

end Papers.arxiv_2507_13342
