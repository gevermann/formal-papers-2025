module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halyun Jeong, Deanna Needell, Chi-Hao Wu,
   "A federated Kaczmarz algorithm", arXiv:2505.09061v1, https://arxiv.org/abs/2505.09061v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09061.Convergence

/-!
# Counterexamples for Compiled Source Discrepancies and Intended-Domain Witnesses

This module proves machine-checked counterexamples on genuine Euclidean and matrix carriers
satisfying the standing assumptions of *A federated Kaczmarz algorithm* (`arXiv:2505.09061`),
together with explicit non-degenerate intended-domain instantiations of the main convergence
theorems and hard-thresholding operators.

## Main declarations

* `FedKaczmarz.threePlaneNormals`, `FedKaczmarz.goodSphereSet_univ_empty_of_three_lines_in_plane`:
  witness for `\label{maincor1}` (`sn-article.tex` line 462) showing
  $\overset{*}{\mathcal{S}}_{[M],\varepsilon} = \emptyset$ for all $\varepsilon > 0$ on three
  hyperplanes in $\mathbb{R}^2$, alongside the valid conditional convergence conclusion and nonempty
  good sphere on linearly independent pairs.
* `FedKaczmarz.twoAxisMatrices`, `FedKaczmarz.fedRKAllSubsetAvg_gt_one_counterexample`,
  `FedKaczmarz.fourHyperplaneMatrices`, `FedKaczmarz.fedRKAllSubsetAvg_nonemptySubsets_gt_one`:
  witnesses for `\label{maineq7}` (`sn-article.tex` line 579) showing the unnormalized subset sum
  $g(x, y)$ exceeds $1$ both with and without the empty subset, contrasted with the normalized
  fixed-cardinality `fedRKCardAvg`.
* `FedKaczmarz.twoLineInR3Matrices`, `FedKaczmarz.fedRKCardAvg_offDiagonal_eq_one_counterexample`:
  witness for `\label{mainlem2}` (`sn-article.tex` lines 604–609) showing $g_N(x, y) = 1$ at an
  off-diagonal pair $(x, y) \in K_{0,\varepsilon} \times K_{0,\varepsilon}$ ($x \neq y$) for all
  $0 < \varepsilon \le \sqrt{2}$, contrasted with diagonal decay
  (`fedRKCardAvg_diagonal_lt_one_of_avoiding`).
* `FedKaczmarz.fedRK_condExpectation_ne_naive_uniform_counterexample`: witness for
  `\label{introeq1}`, `\label{maineq8}`, and `sn-article.tex` line 561 showing zero-delta client
  dropping alters the conditional expectation relative to the naive unweighted all-client average.
* `FedKaczmarz.weightedRowClient`, `FedKaczmarz.rkMarkovKernel_uniform_row_formula_counterexample`:
  witness for `\label{maineq9}` (`sn-article.tex` line 556) showing Strohmer–Vershynin row
  sampling differs from the uniform row-weight expectation formula.
* `FedKaczmarz.threeClient3x3`, `FedKaczmarz.fedRK_overdetermined_joint_witness`,
  `FedKaczmarz.underdet2x3`, `FedKaczmarz.fedRK_underdetermined_joint_witness`,
  `FedKaczmarz.hardThreshold_joint_witness`: non-degenerate intended-domain joint instantiations
  of Theorems 1–2, Corollary 1, and Algorithm 2 (`hardThreshold` and `fedRKThresholdKernel`).

## Source correspondence

`sn-article.tex`:
* `\label{maincor1}` (proof line 462):
  `FedKaczmarz.goodSphereSet_univ_empty_of_three_lines_in_plane`.
* `\label{maineq7}` (line 579): `FedKaczmarz.fedRKAllSubsetAvg_gt_one_counterexample`,
  `FedKaczmarz.fedRKAllSubsetAvg_nonemptySubsets_gt_one`.
* `\label{mainlem2}` (lines 604–609): `FedKaczmarz.fedRKCardAvg_offDiagonal_eq_one_counterexample`.
* `\label{introeq1}` (lines 225–227, echoed at lines 655–658), `\label{maineq8}`, `\label{maineq9}`
  (lines 549–563): `FedKaczmarz.fedRK_condExpectation_ne_naive_uniform_counterexample`,
  `FedKaczmarz.rkMarkovKernel_uniform_row_formula_counterexample`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_09061.FedKaczmarz

/-! ### Helper matrix constructors and Euclidean basis identities -/

section Helpers

/-- Single-row `1 × n` matrix with row vector `a`. -/
def oneRowMatrix {n : ℕ} (a : Fin n → ℝ) : Matrix (Fin 1) (Fin n) ℝ :=
  Matrix.of fun _ j ↦ a j

/-- Two-row `2 × n` matrix with rows `a` and `b`. -/
def twoRowMatrix {n : ℕ} (a b : Fin n → ℝ) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then a j else b j

private lemma oneRowMatrix_ne_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    oneRowMatrix a.ofLp ≠ 0 := by
  intro h0
  apply ha
  ext j
  have hij := congrFun (congrFun h0 0) j
  simpa [oneRowMatrix] using hij

private lemma twoRowMatrix_ne_zero_of_fst {n : ℕ} {a b : EuclideanSpace ℝ (Fin n)}
    (ha : a ≠ 0) : twoRowMatrix a.ofLp b.ofLp ≠ 0 := by
  intro h0
  apply ha
  ext j
  have hij := congrFun (congrFun h0 0) j
  simpa [twoRowMatrix] using hij

private lemma mem_clientSubspace_oneRowMatrix_iff {n : ℕ} (a x : EuclideanSpace ℝ (Fin n)) :
    x ∈ clientSubspace (oneRowMatrix a.ofLp) ↔ ⟪a, x⟫_ℝ = 0 := by
  rw [mem_clientSubspace_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_)⟩
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, oneRowMatrix, PiLp.inner_apply,
      mul_comm] using h0
  · fin_cases i
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, oneRowMatrix, PiLp.inner_apply,
      mul_comm] using h

private lemma clientSubspace_oneRowMatrix_eq_hyperplane {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) :
    clientSubspace (oneRowMatrix a.ofLp) = hyperplaneFromNormal a := by
  ext x
  rw [mem_clientSubspace_oneRowMatrix_iff, mem_hyperplaneFromNormal_iff]

private lemma mem_clientSubspace_twoRowMatrix_iff {n : ℕ}
    (a b x : EuclideanSpace ℝ (Fin n)) :
    x ∈ clientSubspace (twoRowMatrix a.ofLp b.ofLp) ↔ ⟪a, x⟫_ℝ = 0 ∧ ⟪b, x⟫_ℝ = 0 := by
  rw [mem_clientSubspace_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ WithLp.ofLp_injective 2 (funext fun i ↦ ?_)⟩
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, twoRowMatrix, PiLp.inner_apply,
      mul_comm] using h0
  · have h1 := congrFun (congrArg WithLp.ofLp h) 1
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, twoRowMatrix, PiLp.inner_apply,
      mul_comm] using h1
  · fin_cases i
    · simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, twoRowMatrix, PiLp.inner_apply,
        mul_comm] using ha
    · simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, twoRowMatrix, PiLp.inner_apply,
        mul_comm] using hb

private lemma starProjection_span_unit {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Submodule.span ℝ {u}).starProjection x = ⟪u, x⟫_ℝ • u := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((Submodule.span ℝ {u}).smul_mem ⟪u, x⟫_ℝ (Submodule.subset_span (Set.mem_singleton u)))
    fun z hz ↦ ?_
  rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    real_inner_comm x u]
  ring

private lemma single_apply_fin {n : ℕ} (i j : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by
  change (Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)) j = if j = i then 1 else 0
  simp [Pi.single_apply, eq_comm]

private lemma inner_single_one_left {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := by
  simp [EuclideanSpace.inner_single_left]

private lemma single_inner_self_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := by
  rw [inner_single_one_left, single_apply_fin, ite_eq_right hij]

private lemma single_norm_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp

private lemma single_ne_zero {n : ℕ} (i : Fin n) :
    EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
  intro h0
  have hn := single_norm_one i
  rw [h0, norm_zero] at hn
  norm_num at hn

private lemma isOverdeterminedZero_of_clientSubspace {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ)
    (hbot : ∀ x : EuclideanSpace ℝ (Fin n), (∀ i : Fin M, x ∈ clientSubspace (A i)) → x = 0) :
    isOverdeterminedZero A := by
  rw [isOverdeterminedZero_iff_iInf_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  exact hbot x hx

end Helpers

/-! ### 1. `\label{maincor1}` (`sn-article.tex` line 462): empty good sphere for `M > n` -/

section Cor1Counterexample

/-- Three unit normal vectors in `ℝ^2` determining an overdetermined hyperplane system (`M = 3 >
2 = n`). -/
def threePlaneNormals (s : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  match s with
  | ⟨0, _⟩ => EuclideanSpace.single 0 (1 : ℝ)
  | ⟨1, _⟩ => EuclideanSpace.single 1 (1 : ℝ)
  | ⟨2, _⟩ =>
      (Real.sqrt 2)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))

private lemma threePlaneNormals_norm (s : Fin 3) : ‖threePlaneNormals s‖ = 1 := by
  fin_cases s
  · exact single_norm_one 0
  · exact single_norm_one 1
  · dsimp only [threePlaneNormals]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
    have hadd : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, single_norm_one, single_norm_one,
        single_inner_self_ne (by decide)]
      norm_num
    rw [hadd, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']

private lemma threePlaneNormals_overdetermined (y : EuclideanSpace ℝ (Fin 2))
    (hy : ∀ s : Fin 3, ⟪threePlaneNormals s, y⟫_ℝ = 0) : y = 0 := by
  have h0 : y 0 = 0 := by
    simpa [threePlaneNormals, inner_single_one_left] using hy 0
  have h1 : y 1 = 0 := by
    simpa [threePlaneNormals, inner_single_one_left] using hy 1
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Counterexample on three overdetermined hyperplanes in `ℝ^2` (`M = 3 > 2 = n`):
`goodSphereSet C Finset.univ ε` is empty for every `ε > 0`, whereas
`classicalRK_converges_of_probMeasuresWithSupport` still holds and
`exists_pos_nonempty_goodSphereSet_of_linearIndependent` holds on the linearly independent pair
`{0, 1}`. -/
theorem goodSphereSet_univ_empty_of_three_lines_in_plane :
    let a : Fin 3 → EuclideanSpace ℝ (Fin 2) := threePlaneNormals
    let C : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun s ↦ hyperplaneFromNormal (a s)
    let p : PMF (Fin 3) := uniformFinsetPMF Finset.univ Finset.univ_nonempty
    (∀ ε : ℝ, 0 < ε → goodSphereSet C Finset.univ ε = ∅) ∧
      (∃ α : ℝ, 0 ≤ α ∧ α < 1 ∧
        ∀ (y₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
          ∫ w : ℕ → EuclideanSpace ℝ (Fin 2), ‖w k‖ ^ 2
              ∂(TauCeti.Probability.markovChainLaw (Measure.dirac y₀) (unitNormalRKKernel a p)) ≤
            α ^ k * ‖y₀‖ ^ 2) ∧
      (∃ ε > 0, (goodSphereSet C {0, 1} ε).Nonempty) := by
  dsimp only
  let C : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun s ↦ hyperplaneFromNormal (threePlaneNormals s)
  let p : PMF (Fin 3) := uniformFinsetPMF Finset.univ Finset.univ_nonempty
  refine ⟨fun ε hε ↦ goodSphereSet_eq_empty_of_lt_card C hε (by simp), ?_, ?_⟩
  · have hconv := classicalRK_converges_of_probMeasuresWithSupport threePlaneNormals_norm
      threePlaneNormals_overdetermined
      (uniformFinsetPMF_mem_probMeasuresWithSupport Finset.univ Finset.univ_nonempty)
    exact ⟨_, hconv.1, hconv.2.1, fun y₀ k ↦ (hconv.2.2.2 y₀ k).2⟩
  · have hli : LinearIndependent ℝ
        (fun s : ↥({0, 1} : Finset (Fin 3)) ↦ threePlaneNormals s.1) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc s
      have hev : ∀ j : Fin 2,
          (∑ t : ↥({0, 1} : Finset (Fin 3)), c t • threePlaneNormals t.1) j = 0 := fun j ↦ by
        rw [hc]
        simp
      have hs0 : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by simp
      have hs1 : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by simp
      have hne01 : (⟨0, hs0⟩ : ↥({0, 1} : Finset (Fin 3))) ≠ ⟨1, hs1⟩ := by
        intro h
        simp at h
      have hsum_j : ∀ j : Fin 2,
          c ⟨0, hs0⟩ * (threePlaneNormals 0) j + c ⟨1, hs1⟩ * (threePlaneNormals 1) j = 0 := by
        intro j
        have hsub :
            (∑ t : ↥({0, 1} : Finset (Fin 3)), (c t • threePlaneNormals t.1) j) = 0 := by
          simpa using hev j
        have hpair : (Finset.univ : Finset ↥({0, 1} : Finset (Fin 3))) =
            {⟨0, hs0⟩, ⟨1, hs1⟩} := by
          ext ⟨x, hx⟩
          fin_cases x <;> simp
        rw [hpair, Finset.sum_pair hne01] at hsub
        simpa [PiLp.smul_apply, smul_eq_mul] using hsub
      rcases s with ⟨x, hx⟩
      fin_cases x
      · have h0 := hsum_j 0
        simpa [threePlaneNormals, single_apply_fin] using h0
      · have h1 := hsum_j 1
        simpa [threePlaneNormals, single_apply_fin] using h1
      · simp at hx
    exact exists_pos_nonempty_goodSphereSet_of_linearIndependent threePlaneNormals_norm hli
      ⟨0, by simp⟩

end Cor1Counterexample

/-! ### 2. `\label{maineq7}` (`sn-article.tex` line 579): unnormalized subset sum exceeds `1` -/

section SubsetSumCounterexample

/-- Two-client `1 × 2` system in `ℝ^2` with coordinate-axis nullspaces `span {e₀}` and
`span {e₁}`. -/
def twoAxisMatrices (i : Fin 2) : Matrix (Fin 1) (Fin 2) ℝ :=
  match i with
  | ⟨0, _⟩ => oneRowMatrix (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp
  | ⟨1, _⟩ => oneRowMatrix (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp

private lemma twoAxisMatrices_ne_zero (i : Fin 2) : twoAxisMatrices i ≠ 0 := by
  fin_cases i
  · exact oneRowMatrix_ne_zero (single_ne_zero 1)
  · exact oneRowMatrix_ne_zero (single_ne_zero 0)

private lemma twoAxisMatrices_overdetermined : isOverdeterminedZero twoAxisMatrices := by
  refine isOverdeterminedZero_of_clientSubspace twoAxisMatrices fun x hx ↦ ?_
  have h0 : x 1 = 0 := by
    have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 0)
    simpa [twoAxisMatrices, inner_single_one_left] using hm
  have h1 : x 0 = 0 := by
    have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 1)
    simpa [twoAxisMatrices, inner_single_one_left] using hm
  ext i
  fin_cases i
  · exact h1
  · exact h0

private lemma twoAxis_subsetDecay_e0 (S : Finset (Fin 2)) :
    fedRKSubsetDecay (fun i ↦ clientSubspace (twoAxisMatrices i)) S
        (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      if (1 : Fin 2) ∈ S then 0 else 1 := by
  let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ clientSubspace (twoAxisMatrices i)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_C0 : e0 ∈ C 0 := by
    rw [show C 0 = clientSubspace (oneRowMatrix (EuclideanSpace.single (1 : Fin 2) 1).ofLp)
      from rfl, mem_clientSubspace_oneRowMatrix_iff]
    exact single_inner_self_ne (by decide)
  have he0_not_C1 : e0 ∉ C 1 := by
    rw [show C 1 = clientSubspace (oneRowMatrix e0.ofLp) from rfl,
      mem_clientSubspace_oneRowMatrix_iff, inner_single_one_left, single_apply_fin]
    norm_num
  have hact_eq : activeClientSet C S e0 = if (1 : Fin 2) ∈ S then {1} else ∅ := by
    ext i
    rw [mem_activeClientSet_iff]
    fin_cases i <;> split_ifs with h1 <;> simp [he0_C0, he0_not_C1, h1]
  by_cases h1 : (1 : Fin 2) ∈ S
  · have hact : activeClientSet C S e0 = {1} := by simp [hact_eq, h1]
    have hne : (activeClientSet C S e0).Nonempty := ⟨1, by simp [hact]⟩
    have hC1 : C 1 = hyperplaneFromNormal e0 := by
      rw [show C 1 = clientSubspace (oneRowMatrix e0.ofLp) from rfl,
        clientSubspace_oneRowMatrix_eq_hyperplane]
    have hproj0 : ‖orthHyperplaneProj (subspaceResidual (C 1) e0) e0‖ ^ 2 = 0 := by
      rw [hC1, subspaceResidual_hyperplaneFromNormal (single_norm_one 0) e0,
        real_inner_self_eq_norm_sq, single_norm_one, one_pow, one_smul, orthHyperplaneProj_def,
        real_inner_self_eq_norm_sq, single_norm_one, one_pow, div_one, one_smul, sub_self,
        norm_zero, zero_pow (by norm_num)]
    rw [ite_eq_left h1, fedRKSubsetDecay_of_nonempty C hne, fedRKAvg_def]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs1 : s = 1 := by
      rw [hact, Finset.mem_singleton] at hs
      exact hs
    rw [hs1, show (EuclideanSpace.single 0 (1 : ℝ)) = e0 from rfl, hproj0, mul_zero]
  · have hact : activeClientSet C S e0 = ∅ := by simp [hact_eq, h1]
    have hn : ¬ (activeClientSet C S e0).Nonempty := by simp [hact]
    rw [ite_eq_right h1, fedRKSubsetDecay_of_not_nonempty C hn, single_norm_one, one_pow]

/-- Counterexample showing unnormalized all-subset summation exceeds `1`: on an overdetermined
`2`-client system in `ℝ^2`, `fedRKAllSubsetAvg` evaluates to `3 / 2 > 1` at `(e₀, e₀)`, whereas
the fixed-cardinality averages satisfy `fedRKCardAvg C 1 e₀ e₀ = 1 / 2 < 1` and
`fedRKCardAvg C 2 e₀ e₀ = 0 < 1`. -/
theorem fedRKAllSubsetAvg_gt_one_counterexample :
    let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ clientSubspace (twoAxisMatrices i)
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    isOverdeterminedZero twoAxisMatrices ∧
      (∀ i : Fin 2, twoAxisMatrices i ≠ 0) ∧
      fedRKAllSubsetAvg C e0 e0 = 3 / 2 ∧
      1 < fedRKAllSubsetAvg C e0 e0 ∧
      fedRKCardAvg C 1 e0 e0 = 1 / 2 ∧
      fedRKCardAvg C 2 e0 e0 = 0 := by
  dsimp only
  let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ clientSubspace (twoAxisMatrices i)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hall : fedRKAllSubsetAvg C e0 e0 = 3 / 2 := by
    rw [fedRKAllSubsetAvg_def]
    have hterm : ∀ S : Finset (Fin 2),
        (Nat.choose 2 S.card : ℝ)⁻¹ * fedRKSubsetDecay C S e0 e0 =
          if (1 : Fin 2) ∈ S then 0 else (Nat.choose 2 S.card : ℝ)⁻¹ := fun S ↦ by
      rw [twoAxis_subsetDecay_e0 S]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hcard01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    simp only [Finset.card_empty, Finset.card_singleton, hcard01]
    have hm0 : ¬ (1 : Fin 2) ∈ (∅ : Finset (Fin 2)) := by decide
    have hm1 : ¬ (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := by decide
    have hm2 : (1 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by decide
    have hm3 : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
    rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_left hm2, ite_eq_left hm3]
    norm_num
  refine ⟨twoAxisMatrices_overdetermined, twoAxisMatrices_ne_zero, hall, by linarith, ?_, ?_⟩
  · rw [fedRKCardAvg_def, show (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} from by
      decide, Finset.sum_pair (by decide), twoAxis_subsetDecay_e0, twoAxis_subsetDecay_e0]
    norm_num
  · rw [fedRKCardAvg_def,
      show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} from by decide,
      Finset.sum_singleton, twoAxis_subsetDecay_e0]
    norm_num

/-- Four-client `1 × 3` hyperplane system in `ℝ^3` with trivial intersection. -/
def fourHyperplaneMatrices (i : Fin 4) : Matrix (Fin 1) (Fin 3) ℝ :=
  match i with
  | ⟨0, _⟩ => oneRowMatrix (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp
  | ⟨1, _⟩ => oneRowMatrix (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)).ofLp
  | ⟨2, _⟩ => oneRowMatrix (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp
  | ⟨3, _⟩ => oneRowMatrix (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp

private lemma fourHyperplaneMatrices_overdetermined :
    isOverdeterminedZero fourHyperplaneMatrices := by
  refine isOverdeterminedZero_of_clientSubspace fourHyperplaneMatrices fun x hx ↦ ?_
  have h0 : x 2 = 0 := by
    have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 0)
    simpa [fourHyperplaneMatrices, inner_single_one_left] using hm
  have h1 : x 1 = 0 := by
    have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 1)
    simpa [fourHyperplaneMatrices, inner_single_one_left] using hm
  have h3 : x 0 = 0 := by
    have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 3)
    simpa [fourHyperplaneMatrices, inner_single_one_left] using hm
  ext i
  fin_cases i
  · exact h3
  · exact h1
  · exact h0

/-- Even when excluding the empty subset `S = ∅`, summing `(choose M |S|)⁻¹ * g(S, x, y)` over
all nonempty `S ⊆ Fin M` still exceeds `1` on an overdetermined `4`-client hyperplane system in
`ℝ^3`. -/
theorem fedRKAllSubsetAvg_nonemptySubsets_gt_one :
    let C : Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      fun i ↦ clientSubspace (fourHyperplaneMatrices i)
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    isOverdeterminedZero fourHyperplaneMatrices ∧
      1 < ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).erase ∅,
        (Nat.choose 4 S.card : ℝ)⁻¹ * fedRKSubsetDecay C S e0 e0 := by
  dsimp only
  let C : Fin 4 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ clientSubspace (fourHyperplaneMatrices i)
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  refine ⟨fourHyperplaneMatrices_overdetermined, ?_⟩
  let P0 : Finset (Finset (Fin 4)) :=
    ({0, 1, 2} : Finset (Fin 4)).powerset.erase ∅
  have hsub : P0 ⊆ (Finset.univ : Finset (Finset (Fin 4))).erase ∅ := by
    intro S hS
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hS).1, Finset.mem_univ S⟩
  have hge : ∀ S ∈ P0, fedRKSubsetDecay C S e0 e0 = 1 := by
    intro S hS
    have hS012 : S ⊆ ({0, 1, 2} : Finset (Fin 4)) :=
      Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    have h3_not_S : (3 : Fin 4) ∉ S := fun h3 ↦ by
      have h := hS012 h3
      simp at h
    have hmem0 : e0 ∈ C 0 := by
      rw [show C 0 = clientSubspace (oneRowMatrix (EuclideanSpace.single (2 : Fin 3) 1).ofLp)
        from rfl, mem_clientSubspace_oneRowMatrix_iff]
      exact single_inner_self_ne (by decide)
    have hmem1 : e0 ∈ C 1 := by
      rw [show C 1 = clientSubspace (oneRowMatrix (EuclideanSpace.single (1 : Fin 3) 1).ofLp)
        from rfl, mem_clientSubspace_oneRowMatrix_iff]
      exact single_inner_self_ne (by decide)
    have hmem2 : e0 ∈ C 2 := by
      rw [show C 2 = clientSubspace (oneRowMatrix (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp) from rfl,
        mem_clientSubspace_oneRowMatrix_iff, inner_add_left,
        single_inner_self_ne (by decide), single_inner_self_ne (by decide), add_zero]
    have hact_empty : ¬ (activeClientSet C S e0).Nonempty := by
      rintro ⟨i, hi⟩
      rw [mem_activeClientSet_iff] at hi
      fin_cases i
      · exact hi.2 hmem0
      · exact hi.2 hmem1
      · exact hi.2 hmem2
      · exact h3_not_S hi.1
    rw [fedRKSubsetDecay_of_not_nonempty C hact_empty, single_norm_one, one_pow]
  have hc41 : Nat.choose 4 1 = 4 := by decide
  have hc42 : Nat.choose 4 2 = 6 := by decide
  have hc43 : Nat.choose 4 3 = 4 := by decide
  have hsum_P0 : ∑ S ∈ P0, (Nat.choose 4 S.card : ℝ)⁻¹ * fedRKSubsetDecay C S e0 e0 = 3 / 2 := by
    have hcongr : ∑ S ∈ P0, (Nat.choose 4 S.card : ℝ)⁻¹ * fedRKSubsetDecay C S e0 e0 =
        ∑ S ∈ P0, (Nat.choose 4 S.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun S hS ↦ by rw [hge S hS, mul_one]
    rw [hcongr]
    rw [show P0 = {{0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hcard_p1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
    have hcard_p2 : ({0, 2} : Finset (Fin 4)).card = 2 := by decide
    have hcard_p3 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    have hcard_t : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    simp only [Finset.card_singleton, hcard_p1, hcard_p2, hcard_p3, hcard_t, hc41, hc42, hc43]
    norm_num
  have hle : ∑ S ∈ P0, (Nat.choose 4 S.card : ℝ)⁻¹ * fedRKSubsetDecay C S e0 e0 ≤
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).erase ∅,
        (Nat.choose 4 S.card : ℝ)⁻¹ * fedRKSubsetDecay C S e0 e0 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (fedRKSubsetDecay_nonneg C S e0 e0)
  linarith

end SubsetSumCounterexample

/-! ### 3. `\label{mainlem2}` (`sn-article.tex` lines 604–609): off-diagonal counterexample -/

section Lemma2Counterexample

/-- Two-client locally underdetermined `2 × 3` system in `ℝ^3` with client nullspaces
`span {e₀}` and `span {e₁}`. -/
def twoLineInR3Matrices (i : Fin 2) : Matrix (Fin 2) (Fin 3) ℝ :=
  match i with
  | ⟨0, _⟩ => twoRowMatrix (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)).ofLp
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp
  | ⟨1, _⟩ => twoRowMatrix (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp

private lemma twoLineInR3Matrices_ne_zero (i : Fin 2) : twoLineInR3Matrices i ≠ 0 := by
  fin_cases i
  · exact twoRowMatrix_ne_zero_of_fst (single_ne_zero 1)
  · exact twoRowMatrix_ne_zero_of_fst (single_ne_zero 0)

private lemma twoLineInR3Matrices_overdetermined : isOverdeterminedZero twoLineInR3Matrices := by
  refine isOverdeterminedZero_of_clientSubspace twoLineInR3Matrices fun x hx ↦ ?_
  have h0 := (mem_clientSubspace_twoRowMatrix_iff _ _ x).mp (hx 0)
  have h1 := (mem_clientSubspace_twoRowMatrix_iff _ _ x).mp (hx 1)
  rw [inner_single_one_left, inner_single_one_left] at h0 h1
  ext i
  fin_cases i
  · exact h1.1
  · exact h0.1
  · exact h0.2

private lemma dist_twoLine_basis_of_mem_C0 {y z : EuclideanSpace ℝ (Fin 3)}
    (hy0 : y 0 = 0) (hy_norm : ‖y‖ = 1)
    (hzC : z ∈ clientSubspace (twoLineInR3Matrices 0)) (hz_norm : ‖z‖ = 1) :
    dist y z = Real.sqrt 2 := by
  have hz12 := (mem_clientSubspace_twoRowMatrix_iff _ _ z).mp hzC
  rw [inner_single_one_left, inner_single_one_left] at hz12
  have hin : ⟪y, z⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [hy0, hz12.1, hz12.2]
  rw [← Real.sqrt_sq dist_nonneg, dist_eq_norm, norm_sub_sq_real, hy_norm, hz_norm, hin]
  norm_num

private lemma starProjection_twoLine_C0_e1 :
    (clientSubspace (twoLineInR3Matrices 0)).starProjection (EuclideanSpace.single 1 1) = 0 := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (clientSubspace (twoLineInR3Matrices 0)).zero_mem fun z hz ↦ ?_
  have hz12 := (mem_clientSubspace_twoRowMatrix_iff _ _ z).mp hz
  rw [inner_single_one_left, inner_single_one_left] at hz12
  rw [sub_zero, inner_single_one_left, hz12.1]

/-- Off-diagonal counterexample on the overdetermined `2`-client system `twoLineInR3Matrices` of
locally underdetermined `2 × 3` matrices in `ℝ^3`: the pair `(e₁, e₂)` belongs to
`K_{0, ε} × K_{0, ε}` (`avoidingSubspaceSphereSet C 0 ε`) for all `0 < ε ≤ √2`, yet
`fedRKCardAvg C 1 e₁ e₂ = 1` and `fedRKCardAvg C 2 e₁ e₂ = 1`, whereas on the diagonal
`(e₁, e₁)`, `fedRKCardAvg C 1 e₁ e₁ = 1 / 2 < 1`. -/
theorem fedRKCardAvg_offDiagonal_eq_one_counterexample :
    let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      fun i ↦ clientSubspace (twoLineInR3Matrices i)
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    isOverdeterminedZero twoLineInR3Matrices ∧
      (∀ i : Fin 2, twoLineInR3Matrices i ≠ 0) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ Real.sqrt 2 →
        (e1, e2) ∈ avoidingSubspaceSphereSet C 0 ε ×ˢ avoidingSubspaceSphereSet C 0 ε) ∧
      fedRKCardAvg C 1 e1 e2 = 1 ∧
      fedRKCardAvg C 2 e1 e2 = 1 ∧
      fedRKCardAvg C 1 e1 e1 = 1 / 2 := by
  dsimp only
  let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ clientSubspace (twoLineInR3Matrices i)
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he1_not_C0 : e1 ∉ C 0 := by
    intro h
    have h1 := ((mem_clientSubspace_twoRowMatrix_iff _ _ e1).mp h).1
    rw [inner_single_one_left, single_apply_fin] at h1
    norm_num at h1
  have he1_C1 : e1 ∈ C 1 := by
    rw [show C 1 = clientSubspace (twoRowMatrix (EuclideanSpace.single (0 : Fin 3) 1).ofLp
      (EuclideanSpace.single (2 : Fin 3) 1).ofLp) from rfl, mem_clientSubspace_twoRowMatrix_iff]
    exact ⟨single_inner_self_ne (by decide), single_inner_self_ne (by decide)⟩
  have hact : ∀ S : Finset (Fin 2),
      activeClientSet C S e1 = if (0 : Fin 2) ∈ S then {0} else ∅ := fun S ↦ by
    ext i
    rw [mem_activeClientSet_iff]
    fin_cases i <;> split_ifs with h0 <;> simp [he1_not_C0, he1_C1, h0]
  have hres0 : subspaceResidual (C 0) e1 = e1 := by
    rw [subspaceResidual_def, starProjection_twoLine_C0_e1, sub_zero]
  have hdec_e1_e2 : ∀ S : Finset (Fin 2), fedRKSubsetDecay C S e1 e2 = 1 := fun S ↦ by
    by_cases h0 : (0 : Fin 2) ∈ S
    · have hactS : activeClientSet C S e1 = {0} := by simp [hact S, h0]
      have hne : (activeClientSet C S e1).Nonempty := ⟨0, by simp [hactS]⟩
      have hproj1 : ‖orthHyperplaneProj (subspaceResidual (C 0) e1) e2‖ ^ 2 = 1 := by
        rw [hres0, orthHyperplaneProj_def, single_inner_self_ne (by decide), zero_div, zero_smul,
          sub_zero, single_norm_one, one_pow]
      rw [fedRKSubsetDecay_of_nonempty C hne, fedRKAvg_def, Finset.sum_eq_single (0 : Fin 2)
        (fun s hs hne0 ↦ (hne0 (Finset.mem_singleton.mp (hactS ▸ hs))).elim)
        (fun h0n ↦ by simp [hactS] at h0n), hproj1, mul_one]
      have heq1 : (activeClientSet C S e1).card = 1 := by simp [hactS]
      rw [uniformFinsetPMF_toReal_of_mem hne (by simp [hactS] : (0 : Fin 2) ∈ _), heq1]
      norm_num
    · have hactS : activeClientSet C S e1 = ∅ := by simp [hact S, h0]
      have hn : ¬ (activeClientSet C S e1).Nonempty := by simp [hactS]
      rw [fedRKSubsetDecay_of_not_nonempty C hn, single_norm_one, one_pow]
  have hdec_e1_e1 : ∀ S : Finset (Fin 2),
      fedRKSubsetDecay C S e1 e1 = if (0 : Fin 2) ∈ S then 0 else 1 := fun S ↦ by
    by_cases h0 : (0 : Fin 2) ∈ S
    · have hactS : activeClientSet C S e1 = {0} := by simp [hact S, h0]
      have hne : (activeClientSet C S e1).Nonempty := ⟨0, by simp [hactS]⟩
      have hproj0 : ‖orthHyperplaneProj (subspaceResidual (C 0) e1) e1‖ ^ 2 = 0 := by
        rw [hres0, orthHyperplaneProj_def, real_inner_self_eq_norm_sq, single_norm_one, one_pow,
          div_one, one_smul, sub_self, norm_zero, zero_pow (by norm_num)]
      rw [ite_eq_left h0, fedRKSubsetDecay_of_nonempty C hne, fedRKAvg_def]
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hs0 : s = 0 := by
        rw [hactS, Finset.mem_singleton] at hs
        exact hs
      rw [hs0, hproj0, mul_zero]
    · have hactS : activeClientSet C S e1 = ∅ := by simp [hact S, h0]
      have hn : ¬ (activeClientSet C S e1).Nonempty := by simp [hactS]
      rw [ite_eq_right h0, fedRKSubsetDecay_of_not_nonempty C hn, single_norm_one, one_pow]
  refine ⟨twoLineInR3Matrices_overdetermined, twoLineInR3Matrices_ne_zero, ?_, ?_, ?_, ?_⟩
  · intro ε _ hε2
    refine ⟨mem_avoidingSubspaceSphereSet_iff.mpr ⟨single_norm_one 1, fun z hzC hz_norm ↦ ?_⟩,
      mem_avoidingSubspaceSphereSet_iff.mpr ⟨single_norm_one 2, fun z hzC hz_norm ↦ ?_⟩⟩
    · have h0 : e1 0 = 0 := by simp [e1]
      exact hε2.trans_eq (dist_twoLine_basis_of_mem_C0 h0 (single_norm_one 1) hzC hz_norm).symm
    · have h0 : e2 0 = 0 := by simp [e2]
      exact hε2.trans_eq (dist_twoLine_basis_of_mem_C0 h0 (single_norm_one 2) hzC hz_norm).symm
  · rw [fedRKCardAvg_def, show (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} from by
      decide, Finset.sum_pair (by decide), hdec_e1_e2, hdec_e1_e2]
    norm_num
  · rw [fedRKCardAvg_def,
      show (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} from by decide,
      Finset.sum_singleton, hdec_e1_e2]
    norm_num
  · rw [fedRKCardAvg_def, show (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} from by
      decide, Finset.sum_pair (by decide), hdec_e1_e1, hdec_e1_e1]
    norm_num

end Lemma2Counterexample

/-! ### 4. `\label{maineq8}` & `\label{maineq9}` (`sn-article.tex` lines 549–563) -/

section Theorem1ProofDiscrepancies

private lemma oneRow_rk_ae_eq_proj {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : ‖a‖ = 1)
    (hA0 : oneRowMatrix a.ofLp ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ z ∂(rkMarkovKernel (oneRowMatrix a.ofLp) 0
      (strohmerVershyninPMF (oneRowMatrix a.ofLp) hA0) x),
      z = (hyperplaneFromNormal a).starProjection x := by
  refine ae_rkMarkovKernel _ _ _ (isClosed_singleton.measurableSet) x fun j _ ↦ ?_
  rw [rkAffineStep_zero,
    show matrixRowVec (oneRowMatrix a.ofLp) j = a from by ext c; rw [matrixRowVec_apply]; rfl,
    ← orthHyperplaneProj_subspaceResidual_self (hyperplaneFromNormal a) x]
  by_cases hx : x ∈ hyperplaneFromNormal a
  · rw [(subspaceResidual_eq_zero_iff).mpr hx, orthHyperplaneProj_zero, orthHyperplaneProj_def,
      mem_hyperplaneFromNormal_iff.mp hx, zero_div, zero_smul, sub_zero]
  · exact (orthHyperplaneProj_subspaceResidual_hyperplaneFromNormal ha hx x).symm

private lemma twoAxis_kappa_ex_e1 :
    let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ clientSubspace (twoAxisMatrices i)
    let μS : PMF (Finset (Fin 2)) := PMF.pure Finset.univ
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    (∫ w, w ∂(fedRKKernel μS (exactProjKernels C) 1 e1) = 0) ∧
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2, (C i).starProjection e1 = (2 : ℝ)⁻¹ • e1) ∧
      ((2 : ℝ)⁻¹ • ∑ i : Fin 2, (C i).starProjection e1 ≠ 0) := by
  let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ clientSubspace (twoAxisMatrices i)
  let μS : PMF (Finset (Fin 2)) := PMF.pure Finset.univ
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hC0 : C 0 = hyperplaneFromNormal e1 := by
    rw [show C 0 = clientSubspace (oneRowMatrix e1.ofLp) from rfl,
      clientSubspace_oneRowMatrix_eq_hyperplane]
  have hC1 : C 1 = hyperplaneFromNormal e0 := by
    rw [show C 1 = clientSubspace (oneRowMatrix e0.ofLp) from rfl,
      clientSubspace_oneRowMatrix_eq_hyperplane]
  have hp0 : (C 0).starProjection e1 = 0 := by
    rw [← orthHyperplaneProj_subspaceResidual_self (C 0) e1, hC0,
      subspaceResidual_hyperplaneFromNormal (single_norm_one 1) e1,
      real_inner_self_eq_norm_sq, single_norm_one, one_pow, one_smul, orthHyperplaneProj_def,
      real_inner_self_eq_norm_sq, single_norm_one, one_pow, div_one, one_smul, sub_self]
  have hp1 : (C 1).starProjection e1 = e1 := by
    rw [Submodule.starProjection_eq_self_iff, hC1, mem_hyperplaneFromNormal_iff]
    exact single_inner_self_ne (by decide)
  have hex_int : ∫ w, w ∂(fedRKKernel μS (exactProjKernels C) 1 e1) = 0 := by
    rw [fedRKKernel_exactProj_one_integral]
    have hsum : ∀ S : Finset (Fin 2),
        (μS S).toReal • (if (activeClientSet C S e1).Nonempty then
          ((activeClientSet C S e1).card : ℝ)⁻¹ •
            ∑ s ∈ activeClientSet C S e1, orthHyperplaneProj (subspaceResidual (C s) e1) e1
          else e1) = 0 := fun S ↦ by
      by_cases hS : S = Finset.univ
      · subst hS
        have he1_not_C0 : e1 ∉ C 0 := by
          rw [hC0, mem_hyperplaneFromNormal_iff, real_inner_self_eq_norm_sq, single_norm_one]
          norm_num
        have he1_C1 : e1 ∈ C 1 := by
          rw [hC1, mem_hyperplaneFromNormal_iff]
          exact single_inner_self_ne (by decide)
        have hact : activeClientSet C Finset.univ e1 = {0} := by
          ext i
          rw [mem_activeClientSet_iff]
          fin_cases i <;> simp [he1_not_C0, he1_C1]
        have hne : (activeClientSet C Finset.univ e1).Nonempty := ⟨0, by simp [hact]⟩
        rw [ite_eq_left hne]
        simp [hact, orthHyperplaneProj_subspaceResidual_self, hp0]
      · have h0 : μS S = 0 := by simp [μS, PMF.pure_apply, hS]
        simp [h0]
    simp_rw [hsum, Finset.sum_const_zero]
  have hnaive_ex : (2 : ℝ)⁻¹ • ∑ i : Fin 2, (C i).starProjection e1 = (2 : ℝ)⁻¹ • e1 := by
    rw [Fin.sum_univ_two, hp0, hp1, zero_add]
  have hnaive_ne : (2 : ℝ)⁻¹ • e1 ≠ 0 := by
    intro h0
    rcases smul_eq_zero.mp h0 with h | h
    · norm_num at h
    · exact single_ne_zero 1 h
  exact ⟨hex_int, hnaive_ex, hnaive_ex.symm ▸ hnaive_ne⟩

private lemma twoAxis_kappa_sv_e1 :
    let μS : PMF (Finset (Fin 2)) := PMF.pure Finset.univ
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let κloc := clientSVRKKernels twoAxisMatrices 0 1
    let κsv := fedRKKernel μS κloc 1
    ∫ w, w ∂(κsv e1) = 0 ∧
      ∫ w, ‖w‖ ∂(κsv e1) = 0 ∧
      (2 : ℝ)⁻¹ • ∑ i : Fin 2, (∫ z, z ∂(κloc i e1)) ≠ 0 ∧
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, (∫ z, ‖z‖ ∂(κloc i e1)) ≠ 0 := by
  let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ clientSubspace (twoAxisMatrices i)
  let μS : PMF (Finset (Fin 2)) := PMF.pure Finset.univ
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let κloc := clientSVRKKernels twoAxisMatrices 0 1
  let κsv := fedRKKernel μS κloc 1
  have hC0 : C 0 = hyperplaneFromNormal e1 := by
    rw [show C 0 = clientSubspace (oneRowMatrix e1.ofLp) from rfl,
      clientSubspace_oneRowMatrix_eq_hyperplane]
  have hC1 : C 1 = hyperplaneFromNormal e0 := by
    rw [show C 1 = clientSubspace (oneRowMatrix e0.ofLp) from rfl,
      clientSubspace_oneRowMatrix_eq_hyperplane]
  have hp0 : (C 0).starProjection e1 = 0 := by
    rw [← orthHyperplaneProj_subspaceResidual_self (C 0) e1, hC0,
      subspaceResidual_hyperplaneFromNormal (single_norm_one 1) e1,
      real_inner_self_eq_norm_sq, single_norm_one, one_pow, one_smul, orthHyperplaneProj_def,
      real_inner_self_eq_norm_sq, single_norm_one, one_pow, div_one, one_smul, sub_self]
  have hp1 : (C 1).starProjection e1 = e1 := by
    rw [Submodule.starProjection_eq_self_iff, hC1, mem_hyperplaneFromNormal_iff]
    exact single_inner_self_ne (by decide)
  have he1_ne0 : e1 ≠ 0 := single_ne_zero 1
  have hloc_ae : ∀ i : Fin 2, ∀ᵐ z ∂(κloc i e1), z = (C i).starProjection e1 := fun i ↦ by
    fin_cases i
    · change ∀ᵐ z ∂(clientSVRKKernels twoAxisMatrices 0 1 0 e1), z = (C 0).starProjection e1
      rw [clientSVRKKernels_of_ne_zero twoAxisMatrices 0 1 (twoAxisMatrices_ne_zero 0), pow_one,
        hC0]
      exact oneRow_rk_ae_eq_proj (single_norm_one 1) (twoAxisMatrices_ne_zero 0) e1
    · change ∀ᵐ z ∂(clientSVRKKernels twoAxisMatrices 0 1 1 e1), z = (C 1).starProjection e1
      rw [clientSVRKKernels_of_ne_zero twoAxisMatrices 0 1 (twoAxisMatrices_ne_zero 1), pow_one,
        hC1]
      exact oneRow_rk_ae_eq_proj (single_norm_one 0) (twoAxisMatrices_ne_zero 1) e1
  have hpi_ae : ∀ᵐ y ∂(piKernel κloc e1), y 0 = 0 ∧ y 1 = e1 := by
    filter_upwards [ae_piKernel κloc e1 hloc_ae] with y hy
    exact ⟨(hy 0).trans hp0, (hy 1).trans hp1⟩
  have hae_norm_le : ∀ i : Fin 2, ∀ᵐ z ∂(κloc i e1), ‖z‖ ≤ ‖e1‖ :=
    fun i ↦ ae_norm_le_clientSVRKKernels twoAxisMatrices 1 i e1
  have hint_sv_vec : Integrable (fun w : EuclideanSpace ℝ (Fin 2) ↦ w) (κsv e1) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable continuous_id) ‖e1‖
      (ae_norm_le_fedRKKernel_one μS κloc e1 hae_norm_le)
  have hsv_vec : ∫ w, w ∂(κsv e1) = 0 := by
    rw [integral_fedRKKernel_one μS κloc e1 hint_sv_vec]
    have hsum : ∀ S : Finset (Fin 2),
        (μS S).toReal • ∫ y, (if (activeDeltaSet S e1 y).Nonempty then
            ((activeDeltaSet S e1 y).card : ℝ)⁻¹ • ∑ i ∈ activeDeltaSet S e1 y, y i
          else e1) ∂(piKernel κloc e1) = 0 := fun S ↦ by
      by_cases hS : S = Finset.univ
      · subst hS
        have hcongr : (fun y : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
            if (activeDeltaSet Finset.univ e1 y).Nonempty then
              ((activeDeltaSet Finset.univ e1 y).card : ℝ)⁻¹ •
                ∑ i ∈ activeDeltaSet Finset.univ e1 y, y i
            else e1) =ᵐ[piKernel κloc e1]
            fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) := by
          filter_upwards [hpi_ae] with y ⟨hy0, hy1⟩
          have hact : activeDeltaSet Finset.univ e1 y = {0} := by
            ext i
            rw [mem_activeDeltaSet_iff]
            fin_cases i <;> simp [hy0, hy1, he1_ne0.symm]
          have hne : (activeDeltaSet Finset.univ e1 y).Nonempty := ⟨0, by simp [hact]⟩
          rw [ite_eq_left hne]
          simp [hact, hy0]
        rw [integral_congr_ae hcongr, integral_const, smul_zero, smul_zero]
      · have h0 : μS S = 0 := by simp [μS, PMF.pure_apply, hS]
        simp [h0]
    simp_rw [hsum, Finset.sum_const_zero]
  have hsv_norm : ∫ w, ‖w‖ ∂(κsv e1) = 0 := by
    rw [integral_fedRKKernel_one μS κloc e1 hint_sv_vec.norm]
    have hsum : ∀ S : Finset (Fin 2),
        (μS S).toReal • ∫ y, (if (activeDeltaSet S e1 y).Nonempty then
            ((activeDeltaSet S e1 y).card : ℝ)⁻¹ • ∑ i ∈ activeDeltaSet S e1 y, ‖y i‖
          else ‖e1‖) ∂(piKernel κloc e1) = 0 := fun S ↦ by
      by_cases hS : S = Finset.univ
      · subst hS
        have hcongr : (fun y : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦
            if (activeDeltaSet Finset.univ e1 y).Nonempty then
              ((activeDeltaSet Finset.univ e1 y).card : ℝ)⁻¹ •
                ∑ i ∈ activeDeltaSet Finset.univ e1 y, ‖y i‖
            else ‖e1‖) =ᵐ[piKernel κloc e1] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hpi_ae] with y ⟨hy0, hy1⟩
          have hact : activeDeltaSet Finset.univ e1 y = {0} := by
            ext i
            rw [mem_activeDeltaSet_iff]
            fin_cases i <;> simp [hy0, hy1, he1_ne0.symm]
          have hne : (activeDeltaSet Finset.univ e1 y).Nonempty := ⟨0, by simp [hact]⟩
          rw [ite_eq_left hne]
          simp [hact, hy0]
        rw [integral_congr_ae hcongr, integral_const, smul_zero, smul_zero]
      · have h0 : μS S = 0 := by simp [μS, PMF.pure_apply, hS]
        simp [h0]
    simp_rw [hsum, Finset.sum_const_zero]
  have hloc_int_vec : ∀ i : Fin 2,
      ∫ z, z ∂(κloc i e1) = (C i).starProjection e1 := fun i ↦ by
    rw [integral_congr_ae (hloc_ae i), integral_const, probReal_univ, one_smul]
  have hloc_int_norm : ∀ i : Fin 2,
      ∫ z, ‖z‖ ∂(κloc i e1) = ‖(C i).starProjection e1‖ := fun i ↦ by
    have hcongr : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖) =ᵐ[κloc i e1]
        fun _ ↦ ‖(C i).starProjection e1‖ := by
      filter_upwards [hloc_ae i] with z hz
      rw [hz]
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hnaive_ne : (2 : ℝ)⁻¹ • e1 ≠ 0 := by
    intro h0
    rcases smul_eq_zero.mp h0 with h | h
    · norm_num at h
    · exact he1_ne0 h
  refine ⟨hsv_vec, hsv_norm, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hloc_int_vec 0, hloc_int_vec 1, hp0, hp1, zero_add]
    exact hnaive_ne
  · rw [Fin.sum_univ_two, hloc_int_norm 0, hloc_int_norm 1, hp0, hp1, norm_zero, zero_add,
      single_norm_one, mul_one]
    norm_num

/-- Counterexample showing zero-delta client dropping alters the conditional expectation: on
`twoAxisMatrices` (`M = 2, n = 2`) with `S = {0, 1}` (`μS = PMF.pure Finset.univ`) and
`x = e₁ ∈ C₁ \ C₀`, FedRK drops client `1` (`Δ₁ = 0`) so both the exact-projection and
finite-`τ` (`τ = 1`) expected global update and expected norm equal `0`, whereas the naive
uniform average over `s ∈ S` gives `(1 / 2) • e₁ ≠ 0` and norm `1 / 2 ≠ 0`. Meanwhile, the
repaired squared-norm inequality `integral_fedRKKernel_one_norm_sq_le` holds (`0 ≤ 1 / 2`). -/
theorem fedRK_condExpectation_ne_naive_uniform_counterexample :
    let C : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      fun i ↦ clientSubspace (twoAxisMatrices i)
    let μS : PMF (Finset (Fin 2)) := PMF.pure Finset.univ
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let κsv := fedRKKernel μS (clientSVRKKernels twoAxisMatrices 0 1) 1
    let κex := fedRKKernel μS (exactProjKernels C) 1
    isOverdeterminedZero twoAxisMatrices ∧
      (∀ i : Fin 2, twoAxisMatrices i ≠ 0) ∧
      (∫ w, w ∂(κex e1) = 0 ∧
        ∫ w, w ∂(κex e1) ≠ (2 : ℝ)⁻¹ • ∑ i : Fin 2, (C i).starProjection e1) ∧
      (∫ w, w ∂(κsv e1) = 0 ∧
        ∫ w, ‖w‖ ∂(κsv e1) = 0 ∧
        (2 : ℝ)⁻¹ • ∑ i : Fin 2, (∫ z, z ∂(clientSVRKKernels twoAxisMatrices 0 1 i e1)) ≠ 0 ∧
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, (∫ z, ‖z‖ ∂(clientSVRKKernels twoAxisMatrices 0 1 i e1)) ≠ 0 ∧
        ∫ w, ‖w‖ ^ 2 ∂(κsv e1) ≤
          ∑ S : Finset (Fin 2), (μS S).toReal * ((S.card : ℝ)⁻¹ * ∑ i ∈ S,
            (‖e1‖ ^ 2 -
              ‖(twoAxisMatrices i).toEuclideanLin e1‖ ^ 2 / ‖twoAxisMatrices i‖ ^ 2))) := by
  dsimp only
  let μS : PMF (Finset (Fin 2)) := PMF.pure Finset.univ
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hμS_ne : ∀ S ∈ μS.support, S.Nonempty := fun S hS ↦ by
    have heq : S = Finset.univ := by simpa [μS] using hS
    subst heq
    exact Finset.univ_nonempty
  obtain ⟨hex_int, _, hnaive_ne⟩ := twoAxis_kappa_ex_e1
  obtain ⟨hsv_vec, hsv_norm, hloc_vec, hloc_norm⟩ := twoAxis_kappa_sv_e1
  exact ⟨twoAxisMatrices_overdetermined, twoAxisMatrices_ne_zero,
    ⟨hex_int, hex_int.symm ▸ hnaive_ne.symm⟩, hsv_vec, hsv_norm, hloc_vec, hloc_norm,
    integral_fedRKKernel_one_norm_sq_le twoAxisMatrices twoAxisMatrices_ne_zero μS hμS_ne
      le_rfl e1⟩

/-- Locally underdetermined `2 × 3` client matrix with orthogonal rows `10 e₀` and `e₁`. -/
def weightedRowClient : Matrix (Fin 2) (Fin 3) ℝ :=
  twoRowMatrix ((10 : ℝ) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).ofLp
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)).ofLp

/-- `FedKaczmarz.weightedRowClient` is nonzero. -/
lemma weightedRowClient_ne_zero : weightedRowClient ≠ 0 := by
  refine twoRowMatrix_ne_zero_of_fst ?_
  intro h0
  have hs := congrFun (congrArg WithLp.ofLp h0) 0
  simp at hs

/-- Counterexample comparing exact Strohmer–Vershynin RK expectation with a uniform row average:
on the locally underdetermined `2 × 3` client matrix `weightedRowClient` with rows `10 e₀` and
`e₁`, one Strohmer–Vershynin RK step from `x = e₁` has expected norm `100 / 101`, whereas the
uniform row-average formula evaluates to `1 / 2`. The repaired squared-norm multi-step estimate
`integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq_zero` holds (`100 / 101 ≤ 100 / 101`). -/
theorem rkMarkovKernel_uniform_row_formula_counterexample :
    let A : Matrix (Fin 2) (Fin 3) ℝ := weightedRowClient
    let hA : A ≠ 0 := weightedRowClient_ne_zero
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let trueExp : ℝ := ∫ y, ‖y‖ ∂(rkMarkovKernel A 0 (strohmerVershyninPMF A hA) e1)
    let unifAvg : ℝ := (2 : ℝ)⁻¹ * ∑ j : Fin 2, ‖orthHyperplaneProj (matrixRowVec A j) e1‖
    trueExp = 100 / 101 ∧
      unifAvg = 1 / 2 ∧
      trueExp ≠ unifAvg ∧
      ∫ y, ‖y‖ ^ 2 ∂((rkMarkovKernel A 0 (strohmerVershyninPMF A hA) ^ 2) e1) ≤
        ‖e1‖ ^ 2 - ‖A.toEuclideanLin e1‖ ^ 2 / ‖A‖ ^ 2 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 3) ℝ := weightedRowClient
  let hA : A ≠ 0 := weightedRowClient_ne_zero
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hr0 : matrixRowVec A 0 = (10 : ℝ) • EuclideanSpace.single 0 1 := by
    ext c
    rw [matrixRowVec_apply]
    simp [A, weightedRowClient, twoRowMatrix]
  have hr1 : matrixRowVec A 1 = EuclideanSpace.single 1 1 := by
    ext c
    rw [matrixRowVec_apply]
    simp [A, weightedRowClient, twoRowMatrix]
  have hnorm0 : ‖matrixRowVec A 0‖ ^ 2 = 100 := by
    rw [hr0, norm_smul, Real.norm_of_nonneg (by norm_num), single_norm_one, mul_one]
    norm_num
  have hnorm1 : ‖matrixRowVec A 1‖ ^ 2 = 1 := by
    rw [hr1, single_norm_one, one_pow]
  have hFrob : ‖A‖ ^ 2 = 101 := by
    rw [frobenius_norm_sq_eq_sum_row A, Fin.sum_univ_two, hnorm0, hnorm1]
    norm_num
  have hstep0 : orthHyperplaneProj (matrixRowVec A 0) e1 = e1 := by
    rw [hr0, orthHyperplaneProj_def, inner_smul_left, RCLike.conj_to_real,
      single_inner_self_ne (by decide), mul_zero, zero_div, zero_smul, sub_zero]
  have hstep1 : orthHyperplaneProj (matrixRowVec A 1) e1 = 0 := by
    rw [hr1, orthHyperplaneProj_def, real_inner_self_eq_norm_sq, single_norm_one, one_pow,
      div_one, one_smul, sub_self]
  have htrue : ∫ y, ‖y‖ ∂(rkMarkovKernel A 0 (strohmerVershyninPMF A hA) e1) = 100 / 101 := by
    rw [integral_rkMarkovKernel, Fin.sum_univ_two, smul_eq_mul, smul_eq_mul,
      strohmerVershyninPMF_toReal hA 0, strohmerVershyninPMF_toReal hA 1, hnorm0, hnorm1, hFrob,
      rkAffineStep_zero, rkAffineStep_zero, hstep0, hstep1, single_norm_one, norm_zero]
    norm_num
  have hunif : (2 : ℝ)⁻¹ * ∑ j : Fin 2, ‖orthHyperplaneProj (matrixRowVec A j) e1‖ = 1 / 2 := by
    rw [Fin.sum_univ_two, hstep0, hstep1, single_norm_one, norm_zero]
    norm_num
  refine ⟨htrue, hunif, by rw [htrue, hunif]; norm_num,
    integral_rkMarkovKernel_strohmerVershynin_pow_norm_sq_zero hA e1 (by norm_num)⟩

end Theorem1ProofDiscrepancies

/-! ### 5. Non-degenerate intended-domain joint witnesses -/

section JointWitnesses

/-- Three-client `1 × 3` overdetermined system in `ℝ^3` with locally underdetermined client
blocks `e₀^T`, `e₁^T`, and `(e₀ + e₂)^T`. -/
def threeClient3x3 (i : Fin 3) : Matrix (Fin 1) (Fin 3) ℝ :=
  match i with
  | ⟨0, _⟩ => oneRowMatrix (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp
  | ⟨1, _⟩ => oneRowMatrix (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)).ofLp
  | ⟨2, _⟩ => oneRowMatrix (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ)).ofLp

private lemma threeClient3x3_ne_zero (i : Fin 3) : threeClient3x3 i ≠ 0 := by
  fin_cases i
  · exact oneRowMatrix_ne_zero (single_ne_zero 0)
  · exact oneRowMatrix_ne_zero (single_ne_zero 1)
  · refine oneRowMatrix_ne_zero fun h0 ↦ ?_
    have h2 := congrFun (congrArg WithLp.ofLp h0) 2
    simp at h2

private lemma threeClient3x3_overdetermined : isOverdeterminedZero threeClient3x3 := by
  refine isOverdeterminedZero_of_clientSubspace threeClient3x3 fun x hx ↦ ?_
  have h0 : x 0 = 0 := by
    have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 0)
    simpa [threeClient3x3, inner_single_one_left] using hm
  have h1 : x 1 = 0 := by
    have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 1)
    simpa [threeClient3x3, inner_single_one_left] using hm
  have h2 : x 0 + x 2 = 0 := by
    have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 2)
    simpa [threeClient3x3, inner_add_left, inner_single_one_left] using hm
  have hx2 : x 2 = 0 := by linarith
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact hx2

/-- Non-degenerate intended-domain witness jointly inhabiting finite-`τ` Strohmer–Vershynin and
exact-projection (`τ = ∞`) FedRK geometric convergence on a `3`-client system in `ℝ^3` with
locally underdetermined `1 × 3` client blocks, subset size `N = 2`, `τ = 3` local steps,
`τ_g = 2` global steps, and initial vector `x₀ = e₀ + e₁ + e₂` (`‖x₀‖^2 = 3`). -/
theorem fedRK_overdetermined_joint_witness :
    let x0 : EuclideanSpace ℝ (Fin 3) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
    let C : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      fun i ↦ clientSubspace (threeClient3x3 i)
    isOverdeterminedZero threeClient3x3 ∧
      (∀ i : Fin 3, threeClient3x3 i ≠ 0) ∧
      ‖x0‖ ^ 2 = 3 ∧
      (∃ β₁ : ℝ, 0 < β₁ ∧ β₁ < 1 ∧
        ∫ w : ℕ → EuclideanSpace ℝ (Fin 3), ‖w 5‖ ^ 2
            ∂(fedRKChainLaw (uniformCardSubsetPMF 3 2 (by norm_num))
              (clientSVRKKernels threeClient3x3 0 3) 1 x0) ≤ β₁ ^ 5 * 3) ∧
      (∃ β₂ : ℝ, 0 < β₂ ∧ β₂ < 1 ∧
        ∫ w : ℕ → EuclideanSpace ℝ (Fin 3), ‖w 5‖ ^ 2
            ∂(fedRKChainLaw (uniformCardSubsetPMF 3 2 (by norm_num))
              (exactProjKernels C) 2 x0) ≤ β₂ ^ 5 * 3) := by
  dsimp only
  let x0 : EuclideanSpace ℝ (Fin 3) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
  have hx0_sq : ‖x0‖ ^ 2 = 3 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [x0]
    norm_num
  obtain ⟨β₁, hβ₁_pos, hβ₁_lt, hconv1⟩ :=
    fedRK_strohmerVershynin_converges threeClient3x3 threeClient3x3_overdetermined
      threeClient3x3_ne_zero (N := 2) (τ := 3) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨β₂, hβ₂_pos, hβ₂_lt, hconv2⟩ :=
    fedRK_exactProj_converges_of_isOverdeterminedZero threeClient3x3 threeClient3x3_overdetermined
      (N := 2) (τ_g := 2) (by norm_num) (by norm_num) (by norm_num)
  have h1 := (hconv1 x0 5).2
  have h2 := (hconv2 x0 5).2
  rw [hx0_sq] at h1 h2
  exact ⟨threeClient3x3_overdetermined, threeClient3x3_ne_zero, hx0_sq,
    ⟨β₁, hβ₁_pos, hβ₁_lt, h1⟩, ⟨β₂, hβ₂_pos, hβ₂_lt, h2⟩⟩

/-- Globally underdetermined `2`-client `1 × 3` system in `ℝ^3` with intersection `span {e₂}`. -/
def underdet2x3 (i : Fin 2) : Matrix (Fin 1) (Fin 3) ℝ :=
  match i with
  | ⟨0, _⟩ => oneRowMatrix (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp
  | ⟨1, _⟩ => oneRowMatrix (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)).ofLp

private lemma ker_underdet2x3_eq_span_e2 :
    LinearMap.ker (blockStackMatrix underdet2x3).toEuclideanLin =
      Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) 1} := by
  rw [← iInf_clientSubspace_eq_ker_blockStackMatrix]
  ext x
  simp only [Submodule.mem_iInf, Submodule.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨x 2, ?_⟩, ?_⟩
  · have h0 : x 0 = 0 := by
      have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 0)
      simpa [underdet2x3, inner_single_one_left] using hm
    have h1 : x 1 = 0 := by
      have hm := (mem_clientSubspace_oneRowMatrix_iff _ x).mp (hx 1)
      simpa [underdet2x3, inner_single_one_left] using hm
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp
  · rintro ⟨c, rfl⟩ i
    fin_cases i
    · change c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ clientSubspace (underdet2x3 0)
      rw [show underdet2x3 0 = oneRowMatrix (EuclideanSpace.single (0 : Fin 3) 1).ofLp from rfl,
        mem_clientSubspace_oneRowMatrix_iff, inner_smul_right,
        single_inner_self_ne (by decide), mul_zero]
    · change c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ clientSubspace (underdet2x3 1)
      rw [show underdet2x3 1 = oneRowMatrix (EuclideanSpace.single (1 : Fin 3) 1).ofLp from rfl,
        mem_clientSubspace_oneRowMatrix_iff, inner_smul_right,
        single_inner_self_ne (by decide), mul_zero]

/-- Non-degenerate intended-domain witness for exact-projection underdetermined FedRK convergence
on a globally underdetermined `2`-client system in `ℝ^3` whose intersection subspace
`C = span {e₂}` is a proper nonzero line (`⊥ ≠ C ≠ ⊤`), with `x₀ = e₀ + e₁ + 2 e₂`,
`‖P_{C⊥} x₀‖^2 = 2 < 6 = ‖x₀‖^2`, `N = 1`, `τ_g = 2`, and round `t = 4`. -/
theorem fedRK_underdetermined_joint_witness :
    let C : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      LinearMap.ker (blockStackMatrix underdet2x3).toEuclideanLin
    let x0 : EuclideanSpace ℝ (Fin 3) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 +
        (2 : ℝ) • EuclideanSpace.single 2 1
    C ≠ ⊥ ∧ C ≠ ⊤ ∧
      C.starProjection x0 = (2 : ℝ) • EuclideanSpace.single 2 1 ∧
      ‖Cᗮ.starProjection x0‖ ^ 2 = 2 ∧
      ‖x0‖ ^ 2 = 6 ∧
      (∃ β : ℝ, 0 < β ∧ β < 1 ∧
        ∫ w : ℕ → EuclideanSpace ℝ (Fin 3), ‖w 4 - C.starProjection x0‖ ^ 2
            ∂(fedRKChainLaw (uniformCardSubsetPMF 2 1 (by norm_num))
              (exactProjKernels fun i ↦ clientSubspace (underdet2x3 i)) 2 x0) ≤ β ^ 4 * 2) := by
  dsimp only
  let C : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (blockStackMatrix underdet2x3).toEuclideanLin
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let x0 : EuclideanSpace ℝ (Fin 3) := e0 + e1 + (2 : ℝ) • e2
  have hC_ne_bot : C ≠ ⊥ := by
    intro hbot
    have he2 : e2 ∈ C := by
      rw [show C = LinearMap.ker (blockStackMatrix underdet2x3).toEuclideanLin from rfl,
        ker_underdet2x3_eq_span_e2]
      exact Submodule.subset_span (Set.mem_singleton e2)
    rw [hbot, Submodule.mem_bot] at he2
    exact single_ne_zero 2 he2
  have hC_ne_top : C ≠ ⊤ := by
    intro htop
    have he0 : e0 ∈ C := htop ▸ Submodule.mem_top
    rw [show C = LinearMap.ker (blockStackMatrix underdet2x3).toEuclideanLin from rfl,
      ker_underdet2x3_eq_span_e2, Submodule.mem_span_singleton] at he0
    rcases he0 with ⟨c, hc⟩
    have hc0 := congrFun (congrArg WithLp.ofLp hc) 0
    simp [e0] at hc0
  have hproj : C.starProjection x0 = (2 : ℝ) • e2 := by
    rw [show C = LinearMap.ker (blockStackMatrix underdet2x3).toEuclideanLin from rfl,
      ker_underdet2x3_eq_span_e2, starProjection_span_unit (single_norm_one 2)]
    have hin : ⟪e2, x0⟫_ℝ = 2 := by
      rw [show x0 = e0 + e1 + (2 : ℝ) • e2 from rfl, inner_add_right, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq, single_norm_one,
        single_inner_self_ne (by decide), single_inner_self_ne (by decide)]
      norm_num
    rw [hin]
  have hx0_sq : ‖x0‖ ^ 2 = 6 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [x0, e0, e1, e2]
    norm_num
  have hres_sq : ‖Cᗮ.starProjection x0‖ ^ 2 = 2 := by
    have hpyth := C.norm_sq_eq_add_norm_sq_starProjection x0
    rw [hproj, hx0_sq, norm_smul, Real.norm_of_nonneg (by norm_num),
      single_norm_one, mul_one] at hpyth
    linarith
  obtain ⟨β, hβ_pos, hβ_lt, hconv⟩ :=
    fedRK_exactProj_underdetermined_converges_matrix underdet2x3 (N := 1) (τ_g := 2)
      (by norm_num) (by norm_num) (by norm_num)
  have h4 := (hconv x0 4).2.1
  rw [hres_sq] at h4
  exact ⟨hC_ne_bot, hC_ne_top, hproj, hres_sq, hx0_sq, β, hβ_pos, hβ_lt, h4⟩

/-- Non-degenerate explicit evaluation of `hardThreshold 2` in `ℝ^4` together with a.e. `2`-sparse
and nonexpansive guarantees for `fedRKThresholdKernel` on `threeClient3x3`. -/
theorem hardThreshold_joint_witness :
    let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i : Fin 4 ↦
      match i with
      | ⟨0, _⟩ => 1
      | ⟨1, _⟩ => -3
      | ⟨2, _⟩ => 2
      | ⟨3, _⟩ => -4
    let vOut : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i : Fin 4 ↦
      match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => -3
      | ⟨2, _⟩ => 0
      | ⟨3, _⟩ => -4
    let C : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
      fun i ↦ clientSubspace (threeClient3x3 i)
    let x0 : EuclideanSpace ℝ (Fin 3) :=
      EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
    hardThreshold 2 v = vOut ∧
      (∀ᵐ z ∂(fedRKThresholdKernel (uniformCardSubsetPMF 3 2 (by norm_num))
          (exactProjKernels C) 2 2 x0),
        (Finset.univ.filter fun i : Fin 3 ↦ z i ≠ 0).card ≤ 2 ∧ ‖z‖ ≤ Real.sqrt 3) := by
  dsimp only
  let v : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i : Fin 4 ↦
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => -3
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => -4
  let vOut : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun i : Fin 4 ↦
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => -3
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => -4
  let C : Fin 3 → Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ clientSubspace (threeClient3x3 i)
  let x0 : EuclideanSpace ℝ (Fin 3) :=
    EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1
  refine ⟨?_, ?_⟩
  · let S := hardThresholdSupport 2 v
    have hcard : S.card = 2 := (card_hardThresholdSupport_eq 2 v).trans (by norm_num)
    have h0_not : (0 : Fin 4) ∉ S := by
      intro h0
      have hboth : ¬ ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := by
        rintro ⟨h1, h3⟩
        have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3le := Finset.card_le_card hsub
        have h3card : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
        omega
      rw [not_and_or] at hboth
      rcases hboth with h1 | h3
      · have hle := abs_le_of_mem_hardThresholdSupport h0 h1
        norm_num [v] at hle
      · have hle := abs_le_of_mem_hardThresholdSupport h0 h3
        norm_num [v] at hle
    have h2_not : (2 : Fin 4) ∉ S := by
      intro h2
      have hboth : ¬ ((1 : Fin 4) ∈ S ∧ (3 : Fin 4) ∈ S) := by
        rintro ⟨h1, h3⟩
        have hsub : ({1, 2, 3} : Finset (Fin 4)) ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3le := Finset.card_le_card hsub
        have h3card : ({1, 2, 3} : Finset (Fin 4)).card = 3 := by decide
        omega
      rw [not_and_or] at hboth
      rcases hboth with h1 | h3
      · have hle := abs_le_of_mem_hardThresholdSupport h2 h1
        norm_num [v] at hle
      · have hle := abs_le_of_mem_hardThresholdSupport h2 h3
        norm_num [v] at hle
    have hS_sub : S ⊆ {1, 3} := by
      intro i hi
      fin_cases i
      · exact (h0_not hi).elim
      · simp
      · exact (h2_not hi).elim
      · simp
    have hS_eq : S = {1, 3} :=
      Finset.eq_of_subset_of_card_le hS_sub (by rw [hcard]; decide)
    change hardThreshold 2 v = vOut
    ext i
    rw [hardThreshold_apply, show hardThresholdSupport 2 v = {1, 3} from hS_eq]
    fin_cases i <;> simp [v, vOut]
  · have hx0_norm : ‖x0‖ = Real.sqrt 3 := by
      have hsq : ‖x0‖ ^ 2 = 3 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp [x0]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg x0), hsq]
    filter_upwards [ae_supp_and_norm_le_fedRKThresholdKernel_exactProj
      (uniformCardSubsetPMF 3 2 (by norm_num)) C 2 2 x0] with z hz
    exact ⟨hz.1.trans (by norm_num), hz.2.trans_eq hx0_norm⟩

end JointWitnesses

end Papers.arxiv_2505_09061.FedKaczmarz

end
