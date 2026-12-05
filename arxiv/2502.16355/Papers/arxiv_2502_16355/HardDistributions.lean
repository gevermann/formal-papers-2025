module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeparnab Chakrabarty, Xi Chen,
   Simeon Ristic, C. Seshadhri, and Erik Waingarten, "Monotonicity Testing of High-Dimensional
   Distributions with Subcube Conditioning", arXiv:2502.16355 (v1),
   https://arxiv.org/abs/2502.16355v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2502_16355.MomentMatching
public import Papers.arxiv_2502_16355.SubcubeModel

import PaperLib.Order.Chain.SymmetricChain
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# Hard Product Distributions for Monotonicity Testing

This module formalizes Section 3.3 (`\label{sec:dist}`, Lemmas `\label{lem:mon-dist}` and
`\label{lem:far-mon-dist}`) of Deeparnab Chakrabarty, Xi Chen, Simeon Ristic, C. Seshadhri, and
Erik Waingarten, *Monotonicity Testing of High-Dimensional Distributions with Subcube Conditioning*
(`arXiv:2502.16355v1`), constructing the monotone and far-from-monotone product-distribution
ensembles $\mathcal{D}_{\mathrm{yes}}$ and $\mathcal{D}_{\mathrm{no}}$ over `Fin n → Bool` under
standard Lean axioms.

## Main declarations

- `momentDegreeParam`, `scaledBiasMean`, `scaledBiasMean_mem_Icc`, `yesIdxPriorPMF`,
  `noIdxPriorPMF`, `scaledBiasCoordPMF`, `scaledBiasProdPMF`,
  `scaledBiasProdPMF_eq_rademacherProdPMF`, `yesDistPriorPMF`, `noDistPriorPMF`.
- `isMonotonePMF_scaledBiasProdPMF_of_mem_support_yesIdxPrior`,
  `isMonotonePMF_of_mem_support_yesDistPrior`.
- `hypercubeBottomTopEquiv`, `card_boolSupport_hypercubeBottomTopEquiv`,
  `le_hypercubeBottomTopEquiv`, `half_sum_sub_le_distToMonotonePMF_of_disjoint_image`.
- `negCoordFinset`, `farNegIdxFinset`, `one_sub_div_le_sum_farNegIdxFinset_noIdxPrior`,
  `farFromMonotoneConst`, `farFromMonotoneMinDim`, `prob_farNegIdxFinset_ge_point99`,
  `isEpsFarFromMonotone_scaledBiasProdPMF_of_negCoordFinset`,
  `isEpsFarFromMonotone_scaledBiasProdPMF_of_mem_farNegIdxFinset`,
  `point99_le_toReal_toOuterMeasure_isEpsFarFromMonotone_noDistPrior`.
- `uniform_le_monotone_of_isUpperSet`, `fkgFarFromMonotoneConst`,
  `one_sub_div_sq_le_distToMonotonePMF_scaledBiasProdPMF`,
  `distToMonotonePMF_le_one_sub_inv_two_pow`.

## Source correspondence

- `lower-bound.tex`.

## Formalization notes

Lemmas `\label{lem:mon-dist}` and `\label{lem:far-mon-dist}` hold verbatim in `arXiv:2502.16355v1`.
In the proof display of Lemma `\label{lem:far-mon-dist}` (`lower-bound.tex`, lines 185--190), the
mean on $\mathbf{N}$ is $-\varepsilon / \sqrt{n}$ (line 159) rather than
$-c_0 \varepsilon / \sqrt{n}$, parity of $m = |\mathbf{N}|$ is unnecessary via symmetric chain
decomposition of $\{0, 1\}^m$, and $1 - (1 - u)^{2r} \ge 2 r u / (1 + 2 r u)$ on
$2r \ge \sqrt{m / 2}$ yields the stated $\Omega(\varepsilon)$ distance lower bound.
-/

public section

open scoped BigOperators ENNReal Finset

namespace Papers.arxiv_2502_16355

open ProbabilityTheory

/-! ### 1. Scaled Mean Vectors, Product Priors, and Monotonicity of `D_yes` -/

/-- Moment-matching degree parameter `⌊log n / log (log n)⌋` for dimension `n`. -/
noncomputable def momentDegreeParam (n : ℕ) : ℕ :=
  Nat.floor (Real.log n / Real.log (Real.log n))

lemma momentDegreeParam_def (n : ℕ) :
    momentDegreeParam n = Nat.floor (Real.log n / Real.log (Real.log n)) := by rfl

/-- Scaled coordinate mean `s * biasIdxVal ℓ a` associated with bias index `a : Fin (ℓ + 2)`. -/
def scaledBiasMean (ℓ : ℕ) (s : ℝ) (a : Fin (ℓ + 2)) : ℝ := s * (biasIdxVal ℓ a : ℝ)

lemma scaledBiasMean_def (ℓ : ℕ) (s : ℝ) :
    scaledBiasMean ℓ s = fun a ↦ s * (biasIdxVal ℓ a : ℝ) := by rfl

@[simp, grind =] lemma scaledBiasMean_apply (ℓ : ℕ) (s : ℝ) (a : Fin (ℓ + 2)) :
    scaledBiasMean ℓ s a = s * (biasIdxVal ℓ a : ℝ) := by rfl

@[grind =] lemma scaledBiasMean_zero (ℓ : ℕ) (s : ℝ) :
    scaledBiasMean ℓ s 0 = -s := by simp [scaledBiasMean]

@[grind =] lemma scaledBiasMean_one (ℓ : ℕ) (s : ℝ) :
    scaledBiasMean ℓ s 1 = 0 := by simp [scaledBiasMean]

/-- Every scaled bias mean `scaledBiasMean ℓ s a` lies in `[-1, 1]` whenever `0 ≤ s ≤ 1` and
`s * ℓ^3 ≤ 1`. -/
theorem scaledBiasMean_mem_Icc {ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (a : Fin (ℓ + 2)) :
    scaledBiasMean ℓ s a ∈ Set.Icc (-1 : ℝ) 1 := by
  have hlo : (-1 : ℝ) ≤ (biasIdxVal ℓ a : ℝ) := by exact_mod_cast neg_one_le_biasIdxVal ℓ a
  have hhi : (biasIdxVal ℓ a : ℝ) ≤ (ℓ : ℝ) ^ 3 := by exact_mod_cast biasIdxVal_le_cube ℓ a
  exact ⟨by rw [scaledBiasMean_apply]; nlinarith,
    by rw [scaledBiasMean_apply]; exact (mul_le_mul_of_nonneg_left hhi hs0).trans hsℓ⟩

/-- Prior over `Fin n → Fin (ℓ + 2)` with i.i.d. marginals `biasYesIdxPMF ℓ`. -/
noncomputable def yesIdxPriorPMF (n ℓ : ℕ) : PMF (Fin n → Fin (ℓ + 2)) :=
  prodPMF (fun _ : Fin n ↦ biasYesIdxPMF ℓ)

lemma yesIdxPriorPMF_def (n ℓ : ℕ) :
    yesIdxPriorPMF n ℓ = prodPMF (fun _ : Fin n ↦ biasYesIdxPMF ℓ) := by rfl

@[simp, grind =] lemma yesIdxPriorPMF_apply (n ℓ : ℕ) (θ : Fin n → Fin (ℓ + 2)) :
    yesIdxPriorPMF n ℓ θ = ∏ i : Fin n, biasYesIdxPMF ℓ (θ i) := prodPMF_apply _ θ

/-- Prior over `Fin n → Fin (ℓ + 2)` with i.i.d. marginals `biasNoIdxPMF ℓ`. -/
noncomputable def noIdxPriorPMF (n ℓ : ℕ) : PMF (Fin n → Fin (ℓ + 2)) :=
  prodPMF (fun _ : Fin n ↦ biasNoIdxPMF ℓ)

lemma noIdxPriorPMF_def (n ℓ : ℕ) :
    noIdxPriorPMF n ℓ = prodPMF (fun _ : Fin n ↦ biasNoIdxPMF ℓ) := by rfl

@[simp, grind =] lemma noIdxPriorPMF_apply (n ℓ : ℕ) (θ : Fin n → Fin (ℓ + 2)) :
    noIdxPriorPMF n ℓ θ = ∏ i : Fin n, biasNoIdxPMF ℓ (θ i) := prodPMF_apply _ θ

/-- Coordinate Rademacher `PMF Bool` at coordinate `i` induced by profile `θ` and scaling `s`. -/
noncomputable def scaledBiasCoordPMF {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2)) (i : Fin n) : PMF Bool :=
  rademacherBitPMF (scaledBiasMean ℓ s (θ i)) (scaledBiasMean_mem_Icc hs0 hs1 hsℓ (θ i))

lemma scaledBiasCoordPMF_def {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2)) :
    scaledBiasCoordPMF hs0 hs1 hsℓ θ = fun i ↦
      rademacherBitPMF (scaledBiasMean ℓ s (θ i)) (scaledBiasMean_mem_Icc hs0 hs1 hsℓ (θ i)) := by
  rfl

@[simp, grind =] lemma scaledBiasCoordPMF_apply {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2)) (i : Fin n) :
    scaledBiasCoordPMF hs0 hs1 hsℓ θ i =
      rademacherBitPMF (scaledBiasMean ℓ s (θ i)) (scaledBiasMean_mem_Icc hs0 hs1 hsℓ (θ i)) := by
  rfl

/-- Hypercube product distribution on `Fin n → Bool` with coordinate means
`scaledBiasMean ℓ s (θ i)`. -/
noncomputable def scaledBiasProdPMF {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2)) : PMF (Fin n → Bool) :=
  prodPMF (scaledBiasCoordPMF hs0 hs1 hsℓ θ)

lemma scaledBiasProdPMF_def {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2)) :
    scaledBiasProdPMF hs0 hs1 hsℓ θ = prodPMF (scaledBiasCoordPMF hs0 hs1 hsℓ θ) := by rfl

@[simp, grind =] lemma scaledBiasProdPMF_apply {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2)) (x : Fin n → Bool) :
    scaledBiasProdPMF hs0 hs1 hsℓ θ x = ∏ i : Fin n, scaledBiasCoordPMF hs0 hs1 hsℓ θ i (x i) :=
  prodPMF_apply _ x

/-- Bridge identifying `scaledBiasProdPMF` with `rademacherProdPMF`. -/
theorem scaledBiasProdPMF_eq_rademacherProdPMF {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2)) :
    scaledBiasProdPMF hs0 hs1 hsℓ θ = rademacherProdPMF (fun i ↦ scaledBiasMean ℓ s (θ i))
      (fun i ↦ scaledBiasMean_mem_Icc hs0 hs1 hsℓ (θ i)) := by
  rw [scaledBiasProdPMF_def, rademacherProdPMF_def]; rfl

@[grind =] theorem toProbDist_scaledBiasProdPMF {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2)) (x : Fin n → Bool) :
    (scaledBiasProdPMF hs0 hs1 hsℓ θ).toProbDist x =
      ∏ i : Fin n, (1 + SignCube.vertex x i * scaledBiasMean ℓ s (θ i)) / 2 := by
  rw [scaledBiasProdPMF_eq_rademacherProdPMF, toProbDist_rademacherProdPMF]

/-- Ensemble $\mathcal{D}_{\mathrm{yes}}$ of monotone product distributions on `Fin n → Bool`. -/
noncomputable def yesDistPriorPMF {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) : PMF (PMF (Fin n → Bool)) :=
  (yesIdxPriorPMF n ℓ).map (scaledBiasProdPMF hs0 hs1 hsℓ)

lemma yesDistPriorPMF_def {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) :
    yesDistPriorPMF (n := n) hs0 hs1 hsℓ =
      (yesIdxPriorPMF n ℓ).map (scaledBiasProdPMF hs0 hs1 hsℓ) := by rfl

/-- Ensemble $\mathcal{D}_{\mathrm{no}}$ of product distributions on `Fin n → Bool`. -/
noncomputable def noDistPriorPMF {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) : PMF (PMF (Fin n → Bool)) :=
  (noIdxPriorPMF n ℓ).map (scaledBiasProdPMF hs0 hs1 hsℓ)

lemma noDistPriorPMF_def {n ℓ : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) :
    noDistPriorPMF (n := n) hs0 hs1 hsℓ =
      (noIdxPriorPMF n ℓ).map (scaledBiasProdPMF hs0 hs1 hsℓ) := by rfl

/-- Every index profile `θ` in the support of `yesIdxPriorPMF n ℓ` induces a monotone product
distribution `scaledBiasProdPMF hs0 hs1 hsℓ θ`. -/
theorem isMonotonePMF_scaledBiasProdPMF_of_mem_support_yesIdxPrior {n ℓ : ℕ} {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) {θ : Fin n → Fin (ℓ + 2)}
    (hθ : θ ∈ (yesIdxPriorPMF n ℓ).support) :
    IsMonotonePMF (scaledBiasProdPMF hs0 hs1 hsℓ θ) := by
  rw [scaledBiasProdPMF_eq_rademacherProdPMF]
  refine isMonotonePMF_rademacherProdPMF _ fun i ↦ ?_
  have hprod : ∏ j : Fin n, biasYesIdxPMF ℓ (θ j) ≠ 0 := by
    simpa [yesIdxPriorPMF_apply] using (PMF.mem_support_iff _ _).mp hθ
  have hi : θ i ∈ (biasYesIdxPMF ℓ).support :=
    (PMF.mem_support_iff _ _).mpr fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  exact mul_nonneg hs0 (by exact_mod_cast biasIdxVal_nonneg_of_mem_support_biasYesIdxPMF hi)

/-- Every hypercube distribution in the support of `yesDistPriorPMF` is monotone. -/
theorem isMonotonePMF_of_mem_support_yesDistPrior {n ℓ : ℕ} {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) {p : PMF (Fin n → Bool)}
    (hp : p ∈ (yesDistPriorPMF (n := n) hs0 hs1 hsℓ).support) :
    IsMonotonePMF p := by
  rw [yesDistPriorPMF_def, PMF.support_map] at hp; rcases hp with ⟨θ, hθ, rfl⟩
  exact isMonotonePMF_scaledBiasProdPMF_of_mem_support_yesIdxPrior hs0 hs1 hsℓ hθ

/-! ### 2. FKG Upper-Set Inequality and Sharpness Upper Bound -/

/-- By the FKG inequality, every monotone hypercube distribution `q` assigns at least uniform mass
`#U / 2^n` to any upper set `U` in `Fin n → Bool`. -/
theorem uniform_le_monotone_of_isUpperSet {n : ℕ} {q : PMF (Fin n → Bool)}
    (hq : IsMonotonePMF q) {U : Finset (Fin n → Bool)}
    (hU : IsUpperSet (U : Set (Fin n → Bool))) :
    (U.card : ℝ) / (2 : ℝ) ^ n ≤ ∑ x ∈ U, q.toProbDist x := by
  classical
  let g : (Fin n → Bool) → ℝ := fun x ↦ if x ∈ U then 1 else 0
  have hg_mono : Monotone g := fun x y hxy ↦ by
    dsimp [g]; split_ifs with hx hy
    · exact le_rfl
    · exact absurd (hU hxy hx) hy
    · norm_num
    · exact le_rfl
  have hfkg := fkg (α := Fin n → Bool) (μ := fun _ ↦ (1 : ℝ)) (f := q.toProbDist) (g := g)
    (fun _ ↦ zero_le_one) (fun x ↦ q.toProbDist_nonneg x)
    (fun _ ↦ by dsimp [g]; split_ifs <;> norm_num) (isMonotonePMF_iff.mp hq) hg_mono
    (fun _ _ ↦ le_rfl)
  have hflt : Finset.univ.filter (· ∈ U) = U := by ext x; simp
  simp only [one_mul, g, Finset.sum_const, Finset.card_univ, BooleanFunction.card_boolCube,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one, q.isProbDist_toProbDist.sum_eq_one,
    Finset.sum_boole, mul_ite, mul_zero, ← Finset.sum_filter, hflt] at hfkg
  exact (div_le_iff₀' (by positivity)).mpr hfkg

/-- Every hypercube distribution has distance at most `1 - 1 / 2^n` to monotonicity. -/
theorem distToMonotonePMF_le_one_sub_inv_two_pow {n : ℕ} (p : PMF (Fin n → Bool)) :
    distToMonotonePMF p ≤ 1 - 1 / (2 : ℝ) ^ n := by
  refine (distToMonotonePMF_le_tvDistPMF p (isMonotonePMF_uniformCubePMF n)).trans ?_
  have hex : ∃ x₀ : Fin n → Bool, 1 / (2 : ℝ) ^ n ≤ p.toProbDist x₀ := by
    by_contra! hlt
    have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦ hlt x
    rw [p.isProbDist_toProbDist.sum_eq_one, Finset.sum_const, Finset.card_univ,
      BooleanFunction.card_boolCube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity)] at hsum
    linarith
  obtain ⟨x₀, hx₀⟩ := hex
  have h2div : (2 : ℝ) / (2 : ℝ) ^ n = 2 * (1 / (2 : ℝ) ^ n) := by ring
  have hterm : ∑ x : Fin n → Bool, |p.toProbDist x - (uniformCubePMF n).toProbDist x| ≤
      (∑ x : Fin n → Bool, (p.toProbDist x + 1 / (2 : ℝ) ^ n)) - 2 / (2 : ℝ) ^ n := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x₀),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ x₀)]
    have hrest : ∑ x ∈ Finset.univ.erase x₀,
        |p.toProbDist x - (uniformCubePMF n).toProbDist x| ≤
        ∑ x ∈ Finset.univ.erase x₀, (p.toProbDist x + 1 / (2 : ℝ) ^ n) :=
      Finset.sum_le_sum fun x _ ↦ by
        rw [toProbDist_uniformCubePMF]; exact (abs_sub _ _).trans (by
          rw [abs_of_nonneg (p.toProbDist_nonneg x), abs_of_nonneg (by positivity)])
    have hx₀_eq : |p.toProbDist x₀ - (uniformCubePMF n).toProbDist x₀| =
        p.toProbDist x₀ - 1 / (2 : ℝ) ^ n := by
      rw [toProbDist_uniformCubePMF, abs_of_nonneg (by linarith)]
    linarith
  have hsum_all : (∑ x : Fin n → Bool, (p.toProbDist x + 1 / (2 : ℝ) ^ n)) = 2 := by
    rw [Finset.sum_add_distrib, p.isProbDist_toProbDist.sum_eq_one, Finset.sum_const,
      Finset.card_univ, BooleanFunction.card_boolCube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity)]
    ring
  rw [tvDistPMF_def]; linarith

/-! ### 3. Symmetric-Chain Reflection Matching and Binomial Anti-Concentration -/

private def boolOrderIsoFinTwo : Bool ≃o Fin 2 :=
  ⟨⟨fun b ↦ if b then 1 else 0, fun k ↦ decide (k = 1),
    fun b ↦ by cases b <;> rfl, fun k ↦ by fin_cases k <;> rfl⟩,
    by intro a b; cases a <;> cases b <;> decide⟩

private def cubeOrderIsoChainProd (m : ℕ) : (Fin m → Bool) ≃o (Fin m → Fin (1 + 1)) :=
  ⟨⟨fun z i ↦ boolOrderIsoFinTwo (z i), fun y i ↦ boolOrderIsoFinTwo.symm (y i),
    fun z ↦ funext fun i ↦ boolOrderIsoFinTwo.left_inv (z i),
    fun y ↦ funext fun i ↦ boolOrderIsoFinTwo.right_inv (y i)⟩,
    ⟨fun h i ↦ boolOrderIsoFinTwo.map_rel_iff.mp (h i),
      fun h i ↦ boolOrderIsoFinTwo.map_rel_iff.mpr (h i)⟩⟩

private lemma exists_scd_reflect (m : ℕ) :
    ∃ f : (Fin m → Bool) → (Fin m → Bool), Function.Involutive f ∧
      (∀ z, #(BooleanFunction.boolSupport (f z)) = m - #(BooleanFunction.boolSupport z)) ∧
      (∀ z, 2 * #(BooleanFunction.boolSupport z) ≤ m → z ≤ f z) := by
  obtain ⟨𝒞₀, h𝒞₀⟩ := Order.exists_isSymmetricChainDecomp_chainProd (fun _ : Fin m ↦ 1)
  rw [show (∑ _ : Fin m, 1) = m by simp] at h𝒞₀
  have hrank : ∀ y : Fin m → Fin (1 + 1),
      #(BooleanFunction.boolSupport ((cubeOrderIsoChainProd m).symm y)) =
        Order.chainProdRank (fun _ : Fin m ↦ 1) y := fun y ↦ by
    rw [Order.chainProdRank_def, BooleanFunction.boolSupport_def, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (if decide (y i = 1) = true then 1 else 0) = (y i : ℕ)
    rcases y i with ⟨_ | _ | _, hlt⟩ <;> [rfl; rfl; omega]
  have h𝒞 := Order.OrderIso.isSymmetricChainDecomp_map (cubeOrderIsoChainProd m).symm
    (ρβ := fun z ↦ #(BooleanFunction.boolSupport z)) hrank h𝒞₀
  have hex : ∀ z : Fin m → Bool, ∃! w, w ∈ (h𝒞.existsUnique_mem z).choose ∧
      #(BooleanFunction.boolSupport w) = m - #(BooleanFunction.boolSupport z) := fun z ↦ by
    have hCz := (h𝒞.existsUnique_mem z).choose_spec.1
    have hC := h𝒞.isSymmetricChain hCz.1
    have hz_b := hC.mem_image_rank_iff.mp (Finset.mem_image_of_mem _ hCz.2)
    have h2 := hC.two_mul_chainMinRank_le
    exact hC.existsUnique_mem_rank (by omega) (by omega)
  let f : (Fin m → Bool) → (Fin m → Bool) := fun z ↦ (hex z).choose
  have hf_spec : ∀ z, f z ∈ (h𝒞.existsUnique_mem z).choose ∧
      #(BooleanFunction.boolSupport (f z)) = m - #(BooleanFunction.boolSupport z) :=
    fun z ↦ (hex z).choose_spec.1
  refine ⟨f, fun z ↦ ?_, fun z ↦ (hf_spec z).2, fun z hz ↦ ?_⟩
  · have hCz := (h𝒞.existsUnique_mem z).choose_spec.1
    have hwC : (h𝒞.existsUnique_mem (f z)).choose = (h𝒞.existsUnique_mem z).choose :=
      ((h𝒞.existsUnique_mem (f z)).choose_spec.2 _ ⟨hCz.1, (hf_spec z).1⟩).symm
    have hz_le : #(BooleanFunction.boolSupport z) ≤ m :=
      (Finset.card_le_univ (BooleanFunction.boolSupport z)).trans_eq (by simp)
    exact (h𝒞.isSymmetricChain hCz.1).injOn (hwC ▸ (hf_spec (f z)).1) hCz.2
      (by rw [(hf_spec (f z)).2, (hf_spec z).2]; omega)
  · have hCz := (h𝒞.existsUnique_mem z).choose_spec.1
    have hC := h𝒞.isSymmetricChain hCz.1
    rcases hC.isChain.total hCz.2 (hf_spec z).1 with hle | hle
    · exact hle
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq.symm.le
      · have hlt_r := hC.isSaturatedChain.lt_of_lt (hf_spec z).1 hCz.2 hlt
        rw [(hf_spec z).2] at hlt_r; omega

/-- Symmetric-chain reflection involution `(Fin m → Bool) ≃ (Fin m → Bool)` complementing Hamming
weight `|z| ↦ m - |z|` and mapping every bottom-half vertex `2 * |z| ≤ m` to a comparable top-half
vertex `z ≤ σ z`. -/
noncomputable def hypercubeBottomTopEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) :=
  let f := (exists_scd_reflect m).choose
  let hf := (exists_scd_reflect m).choose_spec.1
  ⟨f, f, hf, hf⟩

@[simp, grind =] theorem hypercubeBottomTopEquiv_apply_apply (m : ℕ) (z : Fin m → Bool) :
    hypercubeBottomTopEquiv m (hypercubeBottomTopEquiv m z) = z :=
  (hypercubeBottomTopEquiv m).left_inv z

/-- `hypercubeBottomTopEquiv m` maps weight `k` to weight `m - k` for every `z : Fin m → Bool`. -/
@[simp, grind =] theorem card_boolSupport_hypercubeBottomTopEquiv (m : ℕ) (z : Fin m → Bool) :
    #(BooleanFunction.boolSupport (hypercubeBottomTopEquiv m z)) =
      m - #(BooleanFunction.boolSupport z) :=
  (exists_scd_reflect m).choose_spec.2.1 z

/-- Whenever `2 * |z| ≤ m`, `z ≤ hypercubeBottomTopEquiv m z` in the coordinatewise order. -/
theorem le_hypercubeBottomTopEquiv {m : ℕ} {z : Fin m → Bool}
    (hz : 2 * #(BooleanFunction.boolSupport z) ≤ m) :
    z ≤ hypercubeBottomTopEquiv m z :=
  (exists_scd_reflect m).choose_spec.2.2 z hz

/-- Matching lower bound on `distToMonotonePMF`: if `σ` satisfies `x ≤ σ x` on `B` with
`Disjoint B (B.image σ)`, then `(1/2) * ∑ x ∈ B, (p x - p (σ x)) ≤ distToMonotonePMF p`. -/
theorem half_sum_sub_le_distToMonotonePMF_of_disjoint_image {n : ℕ}
    (p : PMF (Fin n → Bool)) (σ : (Fin n → Bool) ≃ (Fin n → Bool))
    {B : Finset (Fin n → Bool)} (hle : ∀ x ∈ B, x ≤ σ x) (hdisj : Disjoint B (B.image σ)) :
    (1 / 2 : ℝ) * ∑ x ∈ B, (p.toProbDist x - p.toProbDist (σ x)) ≤ distToMonotonePMF p := by
  rw [← isEpsFarFromMonotone_iff_le_distToMonotonePMF, isEpsFarFromMonotone_iff]
  intro q hq; rw [tvDistPMF_def]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ x ∈ B, (p.toProbDist x - p.toProbDist (σ x))
        ≤ ∑ x ∈ B, (|p.toProbDist x - q.toProbDist x| +
            |p.toProbDist (σ x) - q.toProbDist (σ x)|) :=
      Finset.sum_le_sum fun x hx ↦ by
        have hqx := (isMonotonePMF_iff.mp hq) (hle x hx)
        linarith [le_abs_self (p.toProbDist x - q.toProbDist x),
          neg_le_abs (p.toProbDist (σ x) - q.toProbDist (σ x))]
    _ = (∑ x ∈ B, |p.toProbDist x - q.toProbDist x|) +
          ∑ y ∈ B.image σ, |p.toProbDist y - q.toProbDist y| := by
      rw [Finset.sum_add_distrib, Finset.sum_image fun _ _ _ _ h ↦ σ.injective h]
    _ = ∑ z ∈ B ∪ B.image σ, |p.toProbDist z - q.toProbDist z| := (Finset.sum_union hdisj).symm
    _ ≤ ∑ z : Fin n → Bool, |p.toProbDist z - q.toProbDist z| :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

private noncomputable def finsetIndexEquiv {n : ℕ} (S : Finset (Fin n)) : S ≃ Fin #S :=
  (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))

private noncomputable def finsetIndexEmb {n : ℕ} (S : Finset (Fin n)) : Fin #S ↪ Fin n :=
  ⟨fun j ↦ ((finsetIndexEquiv S).symm j).1,
    fun _ _ h ↦ (finsetIndexEquiv S).symm.injective (Subtype.ext h)⟩

@[simp] private lemma finsetIndexEmb_equiv {n : ℕ} (S : Finset (Fin n)) {i : Fin n} (hi : i ∈ S) :
    finsetIndexEmb S (finsetIndexEquiv S ⟨i, hi⟩) = i := by
  change (((finsetIndexEquiv S).symm (finsetIndexEquiv S ⟨i, hi⟩)).1) = i
  rw [(finsetIndexEquiv S).symm_apply_apply]

private lemma card_boolSupport_comp_finsetIndexEmb {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → Bool) :
    #(BooleanFunction.boolSupport (fun j : Fin #S ↦ x (finsetIndexEmb S j))) =
      #(S ∩ BooleanFunction.boolSupport x) := by
  have hmap : (BooleanFunction.boolSupport (fun j : Fin #S ↦ x (finsetIndexEmb S j))).map
      (finsetIndexEmb S) = S ∩ BooleanFunction.boolSupport x := by
    ext i; simp only [Finset.mem_map, BooleanFunction.mem_boolSupport_iff, Finset.mem_inter]
    exact ⟨fun ⟨j, hxj, hij⟩ ↦ ⟨hij ▸ ((finsetIndexEquiv S).symm j).2, hij ▸ hxj⟩,
      fun ⟨hiS, hxi⟩ ↦ ⟨finsetIndexEquiv S ⟨i, hiS⟩,
        by rw [finsetIndexEmb_equiv]; exact hxi, finsetIndexEmb_equiv S hiS⟩⟩
  rw [← hmap, Finset.card_map]

private noncomputable def subsetReflectFun {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → Bool) : Fin n → Bool := fun i ↦
  if hi : i ∈ S then
    hypercubeBottomTopEquiv #S (fun j ↦ x (finsetIndexEmb S j)) (finsetIndexEquiv S ⟨i, hi⟩)
  else x i

private lemma subsetReflectFun_comp_emb {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    (fun j : Fin #S ↦ subsetReflectFun S x (finsetIndexEmb S j)) =
      hypercubeBottomTopEquiv #S (fun j ↦ x (finsetIndexEmb S j)) := by
  ext j; have hj : finsetIndexEmb S j ∈ S := ((finsetIndexEquiv S).symm j).2
  dsimp only [subsetReflectFun]; rw [dite_eq_left hj]
  have heq : (⟨finsetIndexEmb S j, hj⟩ : S) = (finsetIndexEquiv S).symm j := rfl
  rw [heq, (finsetIndexEquiv S).apply_symm_apply]

private lemma subsetReflectFun_involutive {n : ℕ} (S : Finset (Fin n)) :
    Function.Involutive (subsetReflectFun S) := fun x ↦ by
  ext i; by_cases hi : i ∈ S
  · change (if hi' : i ∈ S then hypercubeBottomTopEquiv #S
        (fun j ↦ subsetReflectFun S x (finsetIndexEmb S j))
        (finsetIndexEquiv S ⟨i, hi'⟩) else _) = x i
    rw [dite_eq_left hi, subsetReflectFun_comp_emb, hypercubeBottomTopEquiv_apply_apply]
    exact congrArg x (finsetIndexEmb_equiv S hi)
  · dsimp only [subsetReflectFun]; rw [dite_eq_right hi, dite_eq_right hi]

private noncomputable def subsetReflectEquiv {n : ℕ} (S : Finset (Fin n)) :
    (Fin n → Bool) ≃ (Fin n → Bool) :=
  ⟨subsetReflectFun S, subsetReflectFun S, subsetReflectFun_involutive S,
    subsetReflectFun_involutive S⟩

private lemma subsetReflectEquiv_of_notMem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool)
    {i : Fin n} (hi : i ∉ S) : subsetReflectEquiv S x i = x i := by
  change subsetReflectFun S x i = x i; dsimp only [subsetReflectFun]; rw [dite_eq_right hi]

private lemma card_inter_boolSupport_subsetReflectEquiv {n : ℕ} (S : Finset (Fin n))
    (x : Fin n → Bool) :
    #(S ∩ BooleanFunction.boolSupport (subsetReflectEquiv S x)) =
      #S - #(S ∩ BooleanFunction.boolSupport x) := by
  rw [← card_boolSupport_comp_finsetIndexEmb S, ← card_boolSupport_comp_finsetIndexEmb S x]
  change #(BooleanFunction.boolSupport (fun j ↦ subsetReflectFun S x (finsetIndexEmb S j))) = _
  rw [subsetReflectFun_comp_emb, card_boolSupport_hypercubeBottomTopEquiv]

private lemma le_subsetReflectEquiv {n : ℕ} (S : Finset (Fin n)) {x : Fin n → Bool}
    (hx : 2 * #(S ∩ BooleanFunction.boolSupport x) ≤ #S) : x ≤ subsetReflectEquiv S x := by
  have hz : 2 * #(BooleanFunction.boolSupport (fun j ↦ x (finsetIndexEmb S j))) ≤ #S := by
    rwa [card_boolSupport_comp_finsetIndexEmb]
  have hle := le_hypercubeBottomTopEquiv hz
  intro i; by_cases hi : i ∈ S
  · change x i ≤ subsetReflectFun S x i; dsimp only [subsetReflectFun]; rw [dite_eq_left hi]
    have hj := hle (finsetIndexEquiv S ⟨i, hi⟩)
    dsimp only at hj; rwa [finsetIndexEmb_equiv S hi] at hj
  · rw [subsetReflectEquiv_of_notMem S x hi]

private lemma map_proj_prodPMF {n m : ℕ} (P : Fin n → PMF Bool) (emb : Fin m ↪ Fin n) :
    (prodPMF P).map (fun x j ↦ x (emb j)) = prodPMF (fun j ↦ P (emb j)) := by
  ext z
  let h : Fin n → Bool → ℝ≥0∞ :=
    fun i b ↦ if ∀ j : Fin m, emb j = i → b = z j then P i b else 0
  have hpoint (x : Fin n → Bool) :
      @ite _ (z = fun j ↦ x (emb j)) (Classical.propDecidable _) (prodPMF P x) 0 =
        ∏ i : Fin n, h i (x i) := by
    split_ifs with hzx
    · rw [prodPMF_apply]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [h]; symm; refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ?_)
      rintro j rfl; exact (congr_fun hzx j).symm
    · obtain ⟨j, hj⟩ : ∃ j : Fin m, x (emb j) ≠ z j := by
        by_contra! hall; exact hzx (funext fun j ↦ (hall j).symm)
      refine (Finset.prod_eq_zero (Finset.mem_univ (emb j)) ?_).symm
      dsimp only [h]; exact ite_eq_right_iff.mpr fun hall ↦ False.elim (hj (hall j rfl))
  rw [PMF.map_apply, tsum_fintype, Finset.sum_congr rfl fun x _ ↦ hpoint x, ← Fintype.prod_sum,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Finset.univ.image emb)]
  have hnot_img : (∏ i ∈ Finset.univ.filter (· ∉ Finset.univ.image emb), ∑ b : Bool, h i b) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_exists] at hi
      have heq : ∀ b : Bool, h i b = P i b := fun b ↦ by
        dsimp only [h]
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot fun j hj ↦ (hi j hj).elim)
      simpa [heq] using (tsum_fintype _).symm.trans (P i).tsum_coe
  have himg_eq : Finset.univ.filter (· ∈ Finset.univ.image emb) = Finset.univ.image emb := by
    ext i; simp
  rw [hnot_img, mul_one, himg_eq, Finset.prod_image fun _ _ _ _ heq ↦ emb.injective heq,
    prodPMF_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hiff : ∀ b : Bool, (∀ j' : Fin m, emb j' = emb j → b = z j') ↔ b = z j := fun b ↦
    ⟨fun hall ↦ hall j rfl, fun hb j' hj' ↦ by rw [emb.injective hj', hb]⟩
  dsimp only [h]; simp_rw [hiff]; simp

private lemma rademacherBitPMF_congr {μ₁ μ₂ : ℝ} (h : μ₁ = μ₂) (h₁ : μ₁ ∈ Set.Icc (-1 : ℝ) 1)
    (h₂ : μ₂ ∈ Set.Icc (-1 : ℝ) 1) : rademacherBitPMF μ₁ h₁ = rademacherBitPMF μ₂ h₂ := by
  subst h; rfl

private lemma sum_filter_inter_rademacherProdPMF {n : ℕ} {μ : Fin n → ℝ}
    (hμ : ∀ i, μ i ∈ Set.Icc (-1 : ℝ) 1) (S : Finset (Fin n)) {μ₀ : ℝ}
    (hμ₀ : μ₀ ∈ Set.Icc (-1 : ℝ) 1) (hS : ∀ i ∈ S, μ i = μ₀)
    (B : Finset (Fin n → Bool)) (Bz : Finset (Fin #S → Bool))
    (hB : ∀ x, x ∈ B ↔ (fun j ↦ x (finsetIndexEmb S j)) ∈ Bz) :
    (∑ x ∈ B, (rademacherProdPMF μ hμ).toProbDist x) =
      ∑ z ∈ Bz, (prodPMF (fun _ : Fin #S ↦ rademacherBitPMF μ₀ hμ₀)).toProbDist z := by
  let P : Fin n → PMF Bool := fun i ↦ rademacherBitPMF (μ i) (hμ i)
  have hP_eq : (fun j : Fin #S ↦ P (finsetIndexEmb S j)) =
      fun _ : Fin #S ↦ rademacherBitPMF μ₀ hμ₀ := funext fun j ↦
    rademacherBitPMF_congr (hS _ ((finsetIndexEquiv S).symm j).2) _ _
  rw [rademacherProdPMF_def, ← hP_eq, ← map_proj_prodPMF P (finsetIndexEmb S)]
  simp_rw [toProbDist_map_eq_sum_filter]; symm
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr (by ext x; simp [hB]) fun _ _ ↦ rfl
  · intro z₁ _ z₂ _ hne; change Disjoint _ _
    rw [Finset.disjoint_filter]; rintro x _ rfl h2; exact hne h2

private def rademacherSum {m : ℕ} (z : Fin m → Bool) : ℝ := ∑ j : Fin m, SignCube.vertex z j

private def negCubeEquiv (m : ℕ) : (Fin m → Bool) ≃ (Fin m → Bool) :=
  ⟨fun z j ↦ !(z j), fun z j ↦ !(z j),
    fun z ↦ funext fun j ↦ Bool.not_not (z j), fun z ↦ funext fun j ↦ Bool.not_not (z j)⟩

@[simp] private lemma negCubeEquiv_apply (m : ℕ) (z : Fin m → Bool) (j : Fin m) :
    negCubeEquiv m z j = !(z j) := rfl

private lemma rademacherSum_eq_two_mul_card_sub {m : ℕ} (z : Fin m → Bool) :
    rademacherSum z = 2 * (#(BooleanFunction.boolSupport z) : ℝ) - (m : ℝ) := by
  have hpt : ∀ j : Fin m, SignCube.vertex z j = (if z j = true then (2 : ℝ) else 0) - 1 :=
    fun j ↦ by rw [SignCube.vertex_apply]; cases z j <;> norm_num
  simp_rw [rademacherSum, hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  congr 1; rw [BooleanFunction.boolSupport_def, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> norm_num

private lemma rademacherSum_negCubeEquiv {m : ℕ} (z : Fin m → Bool) :
    rademacherSum (negCubeEquiv m z) = -rademacherSum z := by
  simp only [rademacherSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [SignCube.vertex_apply, SignCube.vertex_apply, negCubeEquiv_apply]; cases z j <;> norm_num

private lemma sum_rademacherSum_sq_and_pow_four (m : ℕ) :
    (∑ z : Fin m → Bool, rademacherSum z ^ 2 = (m : ℝ) * (2 : ℝ) ^ m) ∧
      (∑ z : Fin m → Bool, rademacherSum z ^ 4 =
        (3 * (m : ℝ) ^ 2 - 2 * (m : ℝ)) * (2 : ℝ) ^ m) := by
  induction m with
  | zero => simp [rademacherSum]
  | succ m ih =>
    let e : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) := Fin.consEquiv (fun _ ↦ Bool)
    have hcons : ∀ (b : Bool) (z : Fin m → Bool),
        rademacherSum (Fin.cons b z) = (if b then 1 else -1) + rademacherSum z := fun b z ↦ by
      simp [rademacherSum, Fin.sum_univ_succ]
    have hcard : (∑ _ : Fin m → Bool, (1 : ℝ)) = (2 : ℝ) ^ m := by
      rw [Finset.sum_const, Finset.card_univ, BooleanFunction.card_boolCube]; simp
    refine ⟨?_, ?_⟩
    · rw [← e.sum_comp (fun w ↦ rademacherSum w ^ 2), Fintype.sum_prod_type]
      have h2 : ∀ p : Bool × (Fin m → Bool), rademacherSum (e p) ^ 2 =
          ((if p.1 then (1 : ℝ) else -1) + rademacherSum p.2) ^ 2 := fun p ↦ by
        simp [e, hcons]
      simp_rw [h2, Fintype.sum_bool]; rw [← Finset.sum_add_distrib]
      have h2' : ∀ z : Fin m → Bool, ((if True then (1 : ℝ) else -1) + rademacherSum z) ^ 2 +
          ((if false = true then (1 : ℝ) else -1) + rademacherSum z) ^ 2 =
            2 * rademacherSum z ^ 2 + 2 * (1 : ℝ) := fun _ ↦ by simp; ring
      rw [Finset.sum_congr rfl fun z _ ↦ h2' z, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ih.1, hcard]
      push_cast; ring
    · rw [← e.sum_comp (fun w ↦ rademacherSum w ^ 4), Fintype.sum_prod_type]
      have h4 : ∀ p : Bool × (Fin m → Bool), rademacherSum (e p) ^ 4 =
          ((if p.1 then (1 : ℝ) else -1) + rademacherSum p.2) ^ 4 := fun p ↦ by
        simp [e, hcons]
      simp_rw [h4, Fintype.sum_bool]; rw [← Finset.sum_add_distrib]
      have h4' : ∀ z : Fin m → Bool, ((if True then (1 : ℝ) else -1) + rademacherSum z) ^ 4 +
          ((if false = true then (1 : ℝ) else -1) + rademacherSum z) ^ 4 =
            2 * rademacherSum z ^ 4 + 12 * rademacherSum z ^ 2 + 2 * (1 : ℝ) :=
        fun _ ↦ by simp; ring
      rw [Finset.sum_congr rfl fun z _ ↦ h4' z, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ih.1, ih.2, hcard]
      push_cast; ring

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (A : Finset α) (f : α → ℝ) :
    (∑ x ∈ A, f x) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, f x ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ A, ∑ y ∈ A, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : (∑ x ∈ A, ∑ y ∈ A, (f x - f y) ^ 2) =
      2 * ((A.card : ℝ) * ∑ x ∈ A, f x ^ 2 - (∑ x ∈ A, f x) ^ 2) := by
    have hinner : ∀ x : α, (∑ y ∈ A, (f x - f y) ^ 2) =
        (A.card : ℝ) * f x ^ 2 - 2 * (f x * ∑ y ∈ A, f y) + ∑ y ∈ A, f y ^ 2 := fun x ↦ by
      have hsub : ∀ y : α, (f x - f y) ^ 2 = f x ^ 2 - 2 * (f x * f y) + f y ^ 2 := fun _ ↦ by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]; ring
  linarith

private lemma one_div_24_le_card_upperTail {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ m / 24 ≤ (#(Finset.univ.filter (fun z : Fin m → Bool ↦
      Real.sqrt ((m : ℝ) / 2) ≤ rademacherSum z)) : ℝ) := by
  let A := Finset.univ.filter (fun z : Fin m → Bool ↦ (m : ℝ) / 2 ≤ rademacherSum z ^ 2)
  let Apos := Finset.univ.filter (fun z : Fin m → Bool ↦ Real.sqrt ((m : ℝ) / 2) ≤ rademacherSum z)
  let Aneg := Finset.univ.filter (fun z : Fin m → Bool ↦ rademacherSum z ≤ -Real.sqrt ((m : ℝ) / 2))
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmom := sum_rademacherSum_sq_and_pow_four m
  have hAc : ∑ z ∈ Aᶜ, rademacherSum z ^ 2 ≤ ((m : ℝ) / 2) * (2 : ℝ) ^ m := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (m : ℝ) / 2) fun z hz ↦ ?_).trans ?_
    · simp only [A, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hz
      exact hz.le
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (#Aᶜ : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast (Finset.card_le_univ Aᶜ).trans_eq (BooleanFunction.card_boolCube m)
      nlinarith [show 0 ≤ (m : ℝ) / 2 by positivity]
  have hAsum : ((m : ℝ) / 2) * (2 : ℝ) ^ m ≤ ∑ z ∈ A, rademacherSum z ^ 2 := by
    linarith [Finset.sum_add_sum_compl A (fun z ↦ rademacherSum z ^ 2), hmom.1]
  have hA4 : ∑ z ∈ A, (rademacherSum z ^ 2) ^ 2 ≤ 3 * (m : ℝ) ^ 2 * (2 : ℝ) ^ m :=
    ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
      ((Finset.sum_congr rfl fun _ _ ↦ by ring).trans hmom.2)).trans
      (by nlinarith [show 0 < (2 : ℝ) ^ m by positivity])
  have hAcard : (2 : ℝ) ^ m / 12 ≤ (#A : ℝ) := by
    have hsq := (pow_le_pow_left₀ (by positivity) hAsum 2).trans
      ((sq_sum_le_card_mul_sum_sq A _).trans (mul_le_mul_of_nonneg_left hA4 (Nat.cast_nonneg _)))
    nlinarith [show 0 < (m : ℝ) ^ 2 * (2 : ℝ) ^ m by positivity]
  have hsub : A ⊆ Apos ∪ Aneg := fun z hz ↦ by
    simp only [A, Apos, Aneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hz ⊢
    have habs := (Real.sqrt_le_sqrt hz).trans_eq (Real.sqrt_sq_eq_abs _)
    rcases le_abs.mp habs with h1 | h2 <;> [exact Or.inl h1; exact Or.inr (by linarith)]
  have himg_neg : Apos.image (negCubeEquiv m) = Aneg := by
    ext z; simp only [Apos, Aneg, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ by rw [← hwz, rademacherSum_negCubeEquiv]; linarith,
      fun hz ↦ ⟨negCubeEquiv m z, by rw [rademacherSum_negCubeEquiv]; linarith,
        (negCubeEquiv m).left_inv z⟩⟩
  have hcard_eq : #Aneg = #Apos := by
    rw [← himg_neg, Finset.card_image_of_injective _ (negCubeEquiv m).injective]
  have hnat : #A ≤ 2 * #Apos := by
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _); omega
  have hle2 : (#A : ℝ) ≤ 2 * (#Apos : ℝ) := by exact_mod_cast hnat
  linarith

private lemma one_div_24_le_sum_negRademacher_lowerTail {m : ℕ} (hm : 1 ≤ m) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hns : -s ∈ Set.Icc (-1 : ℝ) 1) :
    (1 / 24 : ℝ) ≤ ∑ z ∈ Finset.univ.filter (fun z : Fin m → Bool ↦
        Real.sqrt ((m : ℝ) / 2) ≤ (m : ℝ) - 2 * (#(BooleanFunction.boolSupport z) : ℝ)),
      (prodPMF (fun _ : Fin m ↦ rademacherBitPMF (-s) hns)).toProbDist z := by
  let hs_pos : ∀ _ : Fin m, s ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨by linarith, hs1⟩
  let q := rademacherProdPMF (fun _ : Fin m ↦ s) hs_pos
  let U := Finset.univ.filter (fun w : Fin m → Bool ↦ Real.sqrt ((m : ℝ) / 2) ≤ rademacherSum w)
  have hU_upper : IsUpperSet (U : Set (Fin m → Bool)) := fun w₁ w₂ hw hw₁ ↦ by
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      rademacherSum_eq_two_mul_card_sub] at hw₁ ⊢
    have hc : (#(BooleanFunction.boolSupport w₁) : ℝ) ≤ #(BooleanFunction.boolSupport w₂) := by
      exact_mod_cast Finset.card_le_card ((BooleanFunction.boolSupportOrderIso (Fin m)).monotone hw)
    linarith
  have hfkg := uniform_le_monotone_of_isUpperSet
    (isMonotonePMF_rademacherProdPMF hs_pos fun _ ↦ hs0) hU_upper
  have hcard_lb : (1 / 24 : ℝ) ≤ (U.card : ℝ) / (2 : ℝ) ^ m := by
    rw [le_div_iff₀ (by positivity)]; linarith [one_div_24_le_card_upperTail hm]
  let L := Finset.univ.filter (fun z : Fin m → Bool ↦
    Real.sqrt ((m : ℝ) / 2) ≤ (m : ℝ) - 2 * (#(BooleanFunction.boolSupport z) : ℝ))
  have himg : L.image (negCubeEquiv m) = U := by
    ext w; simp only [L, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hw ↦ ⟨negCubeEquiv m w, ?_, (negCubeEquiv m).left_inv w⟩⟩
    · rintro ⟨z, hz, rfl⟩; rw [rademacherSum_negCubeEquiv, rademacherSum_eq_two_mul_card_sub]
      linarith
    · have h1 := rademacherSum_negCubeEquiv w
      rw [rademacherSum_eq_two_mul_card_sub] at h1; linarith
  have hprob_eq : ∀ z : Fin m → Bool, q.toProbDist (negCubeEquiv m z) =
      (prodPMF (fun _ : Fin m ↦ rademacherBitPMF (-s) hns)).toProbDist z := fun z ↦ by
    rw [← rademacherProdPMF_def (fun _ : Fin m ↦ -s) (fun _ ↦ hns),
      toProbDist_rademacherProdPMF, toProbDist_rademacherProdPMF]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [SignCube.vertex_apply, SignCube.vertex_apply, negCubeEquiv_apply]
    cases z j <;> (dsimp; ring)
  refine hcard_lb.trans (hfkg.trans ?_)
  rw [← himg, Finset.sum_image fun _ _ _ _ h ↦ (negCubeEquiv m).injective h]
  exact (Finset.sum_congr rfl fun z _ ↦ hprob_eq z).le

/-! ### 4. Negative-Coordinate Concentration, Lemma `lem:far-mon-dist`, and Full-`ε` FKG Bound -/

private lemma sum_prodPMF_centered_sq_eq {α : Type*} [Fintype α] (k : ℕ) (Q : PMF α)
    {g : α → ℝ} (hmean : ∑ a : α, Q.toProbDist a * g a = 0) :
    (∑ ω : Fin k → α, (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω * (∑ i : Fin k, g (ω i)) ^ 2) =
      (k : ℝ) * ∑ a : α, Q.toProbDist a * g a ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) := Fin.consEquiv (fun _ ↦ α)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hprod : ∀ (a : α) (ω : Fin k → α), (prodPMF (fun _ : Fin (k + 1) ↦ Q)).toProbDist
        (e (a, ω)) = Q.toProbDist a * (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω := fun _ _ ↦ by
      rw [toProbDist_prodPMF, toProbDist_prodPMF, prodTypeDist_apply, prodTypeDist_apply,
        Fin.prod_univ_succ]; rfl
    have hsum : ∀ (a : α) (ω : Fin k → α),
        (∑ i : Fin (k + 1), g (e (a, ω) i)) = g a + ∑ j : Fin k, g (ω j) :=
      fun _ _ ↦ Fin.sum_univ_succ _
    simp_rw [hprod, hsum]
    have hexp : ∀ a : α, (∑ ω : Fin k → α,
        Q.toProbDist a * (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω *
          (g a + ∑ j : Fin k, g (ω j)) ^ 2) =
        Q.toProbDist a * g a ^ 2 *
            (∑ ω : Fin k → α, (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω) +
          2 * (Q.toProbDist a * g a) *
            (∑ ω : Fin k → α, (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω * ∑ j : Fin k, g (ω j)) +
          Q.toProbDist a *
            (∑ ω : Fin k → α,
              (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω * (∑ j : Fin k, g (ω j)) ^ 2) :=
      fun a ↦ by
        have ht : ∀ ω : Fin k → α,
            Q.toProbDist a * (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω *
              (g a + ∑ j : Fin k, g (ω j)) ^ 2 =
            Q.toProbDist a * g a ^ 2 * (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω +
              2 * (Q.toProbDist a * g a) *
                ((prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω * ∑ j : Fin k, g (ω j)) +
              Q.toProbDist a *
                ((prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω * (∑ j : Fin k, g (ω j)) ^ 2) :=
          fun _ ↦ by ring
        simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [hexp, (prodPMF (fun _ : Fin k ↦ Q)).isProbDist_toProbDist.sum_eq_one, mul_one, ih]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hmid : (∑ a : α, 2 * (Q.toProbDist a * g a) *
        (∑ ω : Fin k → α, (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω *
          ∑ j : Fin k, g (ω j))) = 0 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hmean, mul_zero, zero_mul]
    rw [hmid, add_zero, ← Finset.sum_mul, Q.isProbDist_toProbDist.sum_eq_one, one_mul]
    push_cast; ring

private lemma prodPMF_indicator_chebyshev {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (Q : PMF α) (a₀ : α) {t : ℝ} (ht : 0 < t) (B : Finset (Fin k → α))
    (hB : ∀ ω ∈ B, t ≤ |(#(Finset.univ.filter (fun i : Fin k ↦ ω i = a₀)) : ℝ) -
        (k : ℝ) * Q.toProbDist a₀|) :
    (∑ ω ∈ B, (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω) ≤ (k : ℝ) / (4 * t ^ 2) := by
  let q := Q.toProbDist a₀
  let g : α → ℝ := fun a ↦ (if a = a₀ then 1 else 0) - q
  have hg_mean : ∑ a : α, Q.toProbDist a * g a = 0 := by
    simp_rw [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Q.isProbDist_toProbDist.sum_eq_one, one_mul, mul_ite, mul_one, mul_zero]; simp [q]
  have hg_sq : ∑ a : α, Q.toProbDist a * g a ^ 2 ≤ 1 / 4 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a₀)]
    have her : ∑ a ∈ Finset.univ.erase a₀, Q.toProbDist a * g a ^ 2 =
        (∑ a ∈ Finset.univ.erase a₀, Q.toProbDist a) * q ^ 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a ha ↦ ?_
      simp only [g, Finset.ne_of_mem_erase ha, ↓reduceIte]; ring
    have her_sum : ∑ a ∈ Finset.univ.erase a₀, Q.toProbDist a = 1 - q := by
      linarith [Finset.sum_erase_add Finset.univ Q.toProbDist (Finset.mem_univ a₀),
        Q.isProbDist_toProbDist.sum_eq_one]
    rw [her, her_sum, show Q.toProbDist a₀ * g a₀ ^ 2 = q * (1 - q) ^ 2 by simp [g, q]]
    nlinarith [sq_nonneg (2 * q - 1)]
  have hvar : (∑ ω : Fin k → α, (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω *
      (∑ i : Fin k, g (ω i)) ^ 2) ≤ (k : ℝ) / 4 := by
    rw [sum_prodPMF_centered_sq_eq k Q hg_mean]
    linarith [mul_le_mul_of_nonneg_left hg_sq (Nat.cast_nonneg k)]
  have hsum_g : ∀ ω : Fin k → α, (∑ i : Fin k, g (ω i)) =
      (#(Finset.univ.filter (fun i : Fin k ↦ ω i = a₀)) : ℝ) - (k : ℝ) * q := fun ω ↦ by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> norm_num
  have hcheb : (∑ ω ∈ B, (prodPMF (fun _ : Fin k ↦ Q)).toProbDist ω) * t ^ 2 ≤ (k : ℝ) / 4 := by
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum fun ω hω ↦ mul_le_mul_of_nonneg_left
      (by rw [hsum_g ω]; exact (pow_le_pow_left₀ ht.le (hB ω hω) 2).trans_eq (sq_abs _))
      ((prodPMF (fun _ : Fin k ↦ Q)).toProbDist_nonneg ω)).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun ω ↦
        mul_nonneg ((prodPMF (fun _ : Fin k ↦ Q)).toProbDist_nonneg ω) (sq_nonneg _)).trans hvar)
  rw [le_div_iff₀ (by positivity)]; linarith

/-- Subset of coordinates `i : Fin n` at which `θ i = 0` (corresponding to integer bias `-1`). -/
def negCoordFinset {n ℓ : ℕ} (θ : Fin n → Fin (ℓ + 2)) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ θ i = 0)

lemma negCoordFinset_def {n ℓ : ℕ} (θ : Fin n → Fin (ℓ + 2)) :
    negCoordFinset θ = Finset.univ.filter (fun i ↦ θ i = 0) := by rfl

@[simp, grind =] lemma mem_negCoordFinset_iff {n ℓ : ℕ} {θ : Fin n → Fin (ℓ + 2)} {i : Fin n} :
    i ∈ negCoordFinset θ ↔ θ i = 0 := by simp [negCoordFinset]

/-- High-probability event of bias profiles `θ` having at least `(c₀ / 2) * n` negative-bias
coordinates. -/
noncomputable def farNegIdxFinset (n ℓ : ℕ) : Finset (Fin n → Fin (ℓ + 2)) :=
  Finset.univ.filter (fun θ ↦ biasNegProbLowerBound * (n : ℝ) / 2 ≤ #(negCoordFinset θ))

lemma farNegIdxFinset_def (n ℓ : ℕ) :
    farNegIdxFinset n ℓ =
      Finset.univ.filter (fun θ ↦ biasNegProbLowerBound * (n : ℝ) / 2 ≤ #(negCoordFinset θ)) := by
  rfl

@[simp, grind =] lemma mem_farNegIdxFinset_iff {n ℓ : ℕ} {θ : Fin n → Fin (ℓ + 2)} :
    θ ∈ farNegIdxFinset n ℓ ↔ biasNegProbLowerBound * (n : ℝ) / 2 ≤ #(negCoordFinset θ) := by
  simp [farNegIdxFinset]

/-- Chebyshev concentration for `#(negCoordFinset θ)` under `noIdxPriorPMF n ℓ`. -/
theorem one_sub_div_le_sum_farNegIdxFinset_noIdxPrior (n ℓ : ℕ) :
    1 - 4 / (biasNegProbLowerBound ^ 2 * (n : ℝ)) ≤
      ∑ θ ∈ farNegIdxFinset n ℓ, (noIdxPriorPMF n ℓ).toProbDist θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : farNegIdxFinset 0 ℓ = Finset.univ := by
      ext θ; simp only [mem_farNegIdxFinset_iff, Finset.mem_univ, iff_true, Nat.cast_zero,
        mul_zero, zero_div]; positivity
    rw [huniv, (noIdxPriorPMF 0 ℓ).isProbDist_toProbDist.sum_eq_one]; simp
  · have hc0 : 0 < biasNegProbLowerBound := biasNegProbLowerBound_pos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hq₀ := biasNegProbLowerBound_lt_toProbDist_biasNoIdxPMF_zero ℓ
    have hbad := prodPMF_indicator_chebyshev n (biasNoIdxPMF ℓ) 0
      (t := biasNegProbLowerBound * (n : ℝ) / 2) (by positivity) (farNegIdxFinset n ℓ)ᶜ
      fun θ hθ ↦ by
        simp only [Finset.mem_compl, mem_farNegIdxFinset_iff, not_le] at hθ
        rw [← negCoordFinset_def]
        have hneg : (#(negCoordFinset θ) : ℝ) - (n : ℝ) * (biasNoIdxPMF ℓ).toProbDist 0 < 0 := by
          nlinarith
        rw [abs_of_neg hneg]; nlinarith
    have hle4 : (n : ℝ) / (4 * (biasNegProbLowerBound * (n : ℝ) / 2) ^ 2) ≤
        4 / (biasNegProbLowerBound ^ 2 * (n : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hcompl := Finset.sum_add_sum_compl (farNegIdxFinset n ℓ) (noIdxPriorPMF n ℓ).toProbDist
    rw [(noIdxPriorPMF n ℓ).isProbDist_toProbDist.sum_eq_one] at hcompl
    rw [← noIdxPriorPMF_def] at hbad; linarith

/-- Explicit minimum dimension `⌈400 / c₀^2⌉` above which `farNegIdxFinset n ℓ` holds with
probability at least `0.99`. -/
noncomputable def farFromMonotoneMinDim : ℕ := Nat.ceil (400 / biasNegProbLowerBound ^ 2)

lemma farFromMonotoneMinDim_def :
    farFromMonotoneMinDim = Nat.ceil (400 / biasNegProbLowerBound ^ 2) := by rfl

lemma one_le_farFromMonotoneMinDim : 1 ≤ farFromMonotoneMinDim := by
  rw [farFromMonotoneMinDim_def, Nat.one_le_iff_ne_zero]
  exact (Nat.ceil_pos.mpr (by have := biasNegProbLowerBound_pos; positivity)).ne'

/-- For all `n ≥ farFromMonotoneMinDim`, `farNegIdxFinset n ℓ` has probability at least `0.99`
under `noIdxPriorPMF n ℓ`. -/
theorem prob_farNegIdxFinset_ge_point99 {n : ℕ} (hn : farFromMonotoneMinDim ≤ n) (ℓ : ℕ) :
    0.99 ≤ ∑ θ ∈ farNegIdxFinset n ℓ, (noIdxPriorPMF n ℓ).toProbDist θ := by
  have hc0 : 0 < biasNegProbLowerBound := biasNegProbLowerBound_pos
  have hn_real : 400 / biasNegProbLowerBound ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h400 : 400 ≤ biasNegProbLowerBound ^ 2 * (n : ℝ) := by
    rwa [div_le_iff₀' (by positivity)] at hn_real
  have hdiv : 4 / (biasNegProbLowerBound ^ 2 * (n : ℝ)) ≤ 0.01 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith [one_sub_div_le_sum_farNegIdxFinset_noIdxPrior n ℓ]

private lemma one_sub_pow_mul_one_add_le_one {s : ℝ} (hs1 : s ≤ 1) (d : ℕ) :
    (1 - s) ^ d * (1 + (d : ℝ) * s) ≤ 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : (1 - s) * (1 + ((d + 1 : ℕ) : ℝ) * s) ≤ 1 + (d : ℝ) * s := by
      push_cast; nlinarith [sq_nonneg s]
    exact (by ring : (1 - s) ^ (d + 1) * (1 + ((d + 1 : ℕ) : ℝ) * s) =
      (1 - s) ^ d * ((1 - s) * (1 + ((d + 1 : ℕ) : ℝ) * s))).trans_le
      ((mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith) d)).trans ih)

private lemma div_one_add_le_one_sub_pow {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (d : ℕ) :
    ((d : ℝ) * s) / (1 + (d : ℝ) * s) ≤ 1 - (1 - s) ^ d := by
  have hpos : 0 < 1 + (d : ℝ) * s := by positivity
  have hle : (1 - s) ^ d ≤ 1 / (1 + (d : ℝ) * s) :=
    (le_div_iff₀ hpos).mpr (one_sub_pow_mul_one_add_le_one hs1 d)
  have heq : 1 - 1 / (1 + (d : ℝ) * s) = ((d : ℝ) * s) / (1 + (d : ℝ) * s) := by
    field_simp [hpos.ne']; ring
  linarith

private lemma prod_negCoordFinset_factor {n ℓ : ℕ} {s : ℝ} (θ : Fin n → Fin (ℓ + 2))
    (z : Fin n → Bool) :
    (∏ i ∈ negCoordFinset θ, (1 + SignCube.vertex z i * scaledBiasMean ℓ s (θ i)) / 2) =
      ((1 - s) / 2) ^ #(negCoordFinset θ ∩ BooleanFunction.boolSupport z) *
        ((1 + s) / 2) ^ (#(negCoordFinset θ) -
          #(negCoordFinset θ ∩ BooleanFunction.boolSupport z)) := by
  let S := negCoordFinset θ
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ BooleanFunction.boolSupport z)]
  have h1 : S.filter (· ∈ BooleanFunction.boolSupport z) = S ∩ BooleanFunction.boolSupport z := by
    ext i; simp
  have h2eq : S.filter (· ∉ BooleanFunction.boolSupport z) =
      S \ (S ∩ BooleanFunction.boolSupport z) := by ext i; simp
  have h2 : #(S.filter (· ∉ BooleanFunction.boolSupport z)) =
      #S - #(S ∩ BooleanFunction.boolSupport z) := by
    rw [h2eq, Finset.card_sdiff_of_subset Finset.inter_subset_left]
  congr 1
  · rw [h1, ← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_inter, mem_negCoordFinset_iff, BooleanFunction.mem_boolSupport_iff] at hi
    simp only [SignCube.vertex_apply, hi.1, hi.2, ↓reduceIte, scaledBiasMean_zero]; ring
  · rw [← h2, ← Finset.prod_const]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter, mem_negCoordFinset_iff, BooleanFunction.mem_boolSupport_iff,
      Bool.not_eq_true] at hi
    simp only [SignCube.vertex_apply, hi.1, hi.2, Bool.false_eq_true, ↓reduceIte,
      scaledBiasMean_zero]; ring

private lemma toProbDist_subsetReflect_le_mul_pow {n ℓ : ℕ} {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (θ : Fin n → Fin (ℓ + 2))
    {x : Fin n → Bool}
    (hx : 2 * #(negCoordFinset θ ∩ BooleanFunction.boolSupport x) ≤ #(negCoordFinset θ)) :
    (scaledBiasProdPMF hs0 hs1 hsℓ θ).toProbDist (subsetReflectEquiv (negCoordFinset θ) x) ≤
      (scaledBiasProdPMF hs0 hs1 hsℓ θ).toProbDist x *
        (1 - s) ^ (#(negCoordFinset θ) -
          2 * #(negCoordFinset θ ∩ BooleanFunction.boolSupport x)) := by
  set S := negCoordFinset θ
  set y := subsetReflectEquiv S x
  set k := #(S ∩ BooleanFunction.boolSupport x)
  set d := #S - 2 * k
  have hsub_k : #S - k = k + d := by omega
  have hy_card : #(S ∩ BooleanFunction.boolSupport y) = k + d := by
    rw [card_inter_boolSupport_subsetReflectEquiv]; exact hsub_k
  have hy_sub : #S - #(S ∩ BooleanFunction.boolSupport y) = k := by rw [hy_card]; omega
  have hfl : Finset.univ.filter (· ∈ S) = S := by ext i; simp
  have hsplit : ∀ z : Fin n → Bool, (scaledBiasProdPMF hs0 hs1 hsℓ θ).toProbDist z =
      (∏ i ∈ S, (1 + SignCube.vertex z i * scaledBiasMean ℓ s (θ i)) / 2) *
        ∏ i ∈ Finset.univ.filter (· ∉ S),
          (1 + SignCube.vertex z i * scaledBiasMean ℓ s (θ i)) / 2 := fun z ↦ by
    rw [toProbDist_scaledBiasProdPMF, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
      hfl]
  have hrest_eq : (∏ i ∈ Finset.univ.filter (· ∉ S),
        (1 + SignCube.vertex y i * scaledBiasMean ℓ s (θ i)) / 2) =
      ∏ i ∈ Finset.univ.filter (· ∉ S),
        (1 + SignCube.vertex x i * scaledBiasMean ℓ s (θ i)) / 2 :=
    Finset.prod_congr rfl fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hyi : y i = x i := subsetReflectEquiv_of_notMem S x hi
      rw [SignCube.vertex_apply, SignCube.vertex_apply, hyi]
  have hpow_eq : ((1 - s) / 2) ^ d * (1 + s) ^ d = ((1 + s) / 2) ^ d * (1 - s) ^ d := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  have hid : (scaledBiasProdPMF hs0 hs1 hsℓ θ).toProbDist y * (1 + s) ^ d =
      (scaledBiasProdPMF hs0 hs1 hsℓ θ).toProbDist x * (1 - s) ^ d := by
    rw [hsplit y, hsplit x, hrest_eq, prod_negCoordFinset_factor, prod_negCoordFinset_factor]
    change (((1 - s) / 2) ^ #(S ∩ BooleanFunction.boolSupport y) *
          ((1 + s) / 2) ^ (#S - #(S ∩ BooleanFunction.boolSupport y)) * _) * (1 + s) ^ d =
        (((1 - s) / 2) ^ k * ((1 + s) / 2) ^ (#S - k) * _) * (1 - s) ^ d
    rw [hy_sub, hy_card, hsub_k, pow_add, pow_add]
    linear_combination (((1 - s) / 2) ^ k * ((1 + s) / 2) ^ k *
      ∏ i ∈ Finset.univ.filter (· ∉ S),
        (1 + SignCube.vertex x i * scaledBiasMean ℓ s (θ i)) / 2) * hpow_eq
  exact (le_mul_of_one_le_right ((scaledBiasProdPMF hs0 hs1 hsℓ θ).toProbDist_nonneg y)
    (one_le_pow₀ (by linarith))).trans_eq hid

/-- Explicit positive constant `√c₀ / 192` in the monotonicity distance lower bound of Lemma
`lem:far-mon-dist`. -/
noncomputable def farFromMonotoneConst : ℝ := Real.sqrt biasNegProbLowerBound / 192

lemma farFromMonotoneConst_def :
    farFromMonotoneConst = Real.sqrt biasNegProbLowerBound / 192 := by rfl

/-- `farFromMonotoneConst` is strictly positive. -/
theorem farFromMonotoneConst_pos : 0 < farFromMonotoneConst := by
  rw [farFromMonotoneConst_def]; have := biasNegProbLowerBound_pos; positivity

/-- `farFromMonotoneConst` is strictly less than `1`. -/
theorem farFromMonotoneConst_lt_one : farFromMonotoneConst < 1 := by
  rw [farFromMonotoneConst_def]
  have h1 := one_le_momentSystemL1Bound
  have hc0_le : biasNegProbLowerBound ≤ 1 := by
    rw [biasNegProbLowerBound_def]; exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hsqrt : Real.sqrt biasNegProbLowerBound ≤ 1 := by simpa using Real.sqrt_le_sqrt hc0_le
  linarith

/-- Pointwise distance-to-monotonicity lower bound: whenever `1 ≤ n`, `θ` has at least
`(c₀ / 2) * n` negative coordinates, and `s * √n ≤ 1`, `scaledBiasProdPMF hs0 hs1 hsℓ θ` is
`farFromMonotoneConst * (s * √n)`-far from monotone. -/
theorem isEpsFarFromMonotone_scaledBiasProdPMF_of_negCoordFinset {n ℓ : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1)
    (hsn : s * Real.sqrt n ≤ 1) {θ : Fin n → Fin (ℓ + 2)}
    (hθ : biasNegProbLowerBound * (n : ℝ) / 2 ≤ #(negCoordFinset θ)) :
    IsEpsFarFromMonotone (farFromMonotoneConst * (s * Real.sqrt n))
      (scaledBiasProdPMF hs0 hs1 hsℓ θ) := by
  rw [isEpsFarFromMonotone_iff_le_distToMonotonePMF]
  let S := negCoordFinset θ
  let m := #S
  have hc0_pos : 0 < biasNegProbLowerBound := biasNegProbLowerBound_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos_real : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hθ
  have hm1 : 1 ≤ m := by
    have hm_ne : m ≠ 0 := fun h0 ↦ by simp [m, h0] at hm_pos_real
    omega
  have hm_le_n : (m : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  let σ := subsetReflectEquiv S
  let B := Finset.univ.filter (fun x : Fin n → Bool ↦
    2 * #(S ∩ BooleanFunction.boolSupport x) < m)
  have hB_le : ∀ x ∈ B, x ≤ σ x := fun x hx ↦
    le_subsetReflectEquiv S (Finset.mem_filter.mp hx).2.le
  have hB_disj : Disjoint B (B.image σ) := by
    rw [Finset.disjoint_left]; rintro y hyB hyImg
    rcases Finset.mem_image.mp hyImg with ⟨x, hxB, rfl⟩
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hxB hyB
    rw [card_inter_boolSupport_subsetReflectEquiv] at hyB
    have hkx : #(S ∩ BooleanFunction.boolSupport x) ≤ m :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  let p := scaledBiasProdPMF hs0 hs1 hsℓ θ
  have hmatch := half_sum_sub_le_distToMonotonePMF_of_disjoint_image p σ hB_le hB_disj
  have hB_nonneg : ∀ x ∈ B, 0 ≤ p.toProbDist x - p.toProbDist (σ x) := fun x hx ↦ by
    have hpow : (1 - s) ^ (m - 2 * #(S ∩ BooleanFunction.boolSupport x)) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hle := toProbDist_subsetReflect_le_mul_pow hs0 hs1 hsℓ θ (Finset.mem_filter.mp hx).2.le
    nlinarith [p.toProbDist_nonneg x]
  let E := Finset.univ.filter (fun x : Fin n → Bool ↦
    Real.sqrt ((m : ℝ) / 2) ≤ (m : ℝ) - 2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ))
  have hEB : E ⊆ B := fun x hx ↦ by
    simp only [E, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hsq_pos : 0 < Real.sqrt ((m : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
    exact_mod_cast (by linarith : 2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ) < (m : ℝ))
  have hE_term : ∀ x ∈ E, (Real.sqrt biasNegProbLowerBound / 4) * (s * Real.sqrt n) ≤
      1 - (1 - s) ^ (m - 2 * #(S ∩ BooleanFunction.boolSupport x)) := fun x hx ↦ by
    have hxB := (Finset.mem_filter.mp (hEB hx)).2.le
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let d : ℕ := m - 2 * #(S ∩ BooleanFunction.boolSupport x)
    have hd_real : Real.sqrt ((m : ℝ) / 2) ≤ (d : ℝ) := by
      have hc : (d : ℝ) = (m : ℝ) - 2 * (#(S ∩ BooleanFunction.boolSupport x) : ℝ) := by
        dsimp [d]; rw [Nat.cast_sub hxB, Nat.cast_mul, Nat.cast_ofNat]
      rwa [hc]
    have hfrac_mono : (s * Real.sqrt ((m : ℝ) / 2)) / (1 + s * Real.sqrt ((m : ℝ) / 2)) ≤
        ((d : ℝ) * s) / (1 + (d : ℝ) * s) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hm_half_le : Real.sqrt ((m : ℝ) / 2) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
    have hden_le : 1 + s * Real.sqrt ((m : ℝ) / 2) ≤ 2 := by
      have := mul_le_mul_of_nonneg_left hm_half_le hs0; linarith
    have hhalf : (1 / 2) * (s * Real.sqrt ((m : ℝ) / 2)) ≤
        (s * Real.sqrt ((m : ℝ) / 2)) / (1 + s * Real.sqrt ((m : ℝ) / 2)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [show 0 ≤ s * Real.sqrt ((m : ℝ) / 2) by positivity]
    have hsqrt_lb : (Real.sqrt biasNegProbLowerBound / 2) * Real.sqrt n ≤
        Real.sqrt ((m : ℝ) / 2) :=
      Real.le_sqrt_of_sq_le <| by
        rw [mul_pow, div_pow, Real.sq_sqrt hc0_pos.le, Real.sq_sqrt hn_pos.le]; linarith
    exact ((by nlinarith : (Real.sqrt biasNegProbLowerBound / 4) * (s * Real.sqrt n) ≤
      (1 / 2) * (s * Real.sqrt ((m : ℝ) / 2))).trans hhalf).trans
      (hfrac_mono.trans (div_one_add_le_one_sub_pow hs0 hs1 d))
  have hE_prob : (1 / 24 : ℝ) ≤ ∑ x ∈ E, p.toProbDist x := by
    have hns : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let Ez := Finset.univ.filter (fun z : Fin m → Bool ↦
      Real.sqrt ((m : ℝ) / 2) ≤ (m : ℝ) - 2 * (#(BooleanFunction.boolSupport z) : ℝ))
    have hsum_eq : ∑ x ∈ E, p.toProbDist x =
        ∑ z ∈ Ez, (prodPMF (fun _ : Fin m ↦ rademacherBitPMF (-s) hns)).toProbDist z := by
      dsimp only [p]; rw [scaledBiasProdPMF_eq_rademacherProdPMF]
      exact sum_filter_inter_rademacherProdPMF _ S hns
        (fun i hi ↦ by rw [mem_negCoordFinset_iff.mp hi, scaledBiasMean_zero]) E Ez
        fun x ↦ by simp only [E, Ez, m, Finset.mem_filter, Finset.mem_univ, true_and,
          card_boolSupport_comp_finsetIndexEmb]
    rw [hsum_eq]; exact one_div_24_le_sum_negRademacher_lowerTail hm1 hs0 hs1 hns
  have hsum_lb : (1 / 24) * ((Real.sqrt biasNegProbLowerBound / 4) * (s * Real.sqrt n)) ≤
      ∑ x ∈ B, (p.toProbDist x - p.toProbDist (σ x)) := by
    refine ((mul_le_mul_of_nonneg_right hE_prob (by positivity)).trans_eq
      (Finset.sum_mul _ _ _)).trans ((Finset.sum_le_sum fun x hx ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hEB fun x hx _ ↦ hB_nonneg x hx))
    have hle := toProbDist_subsetReflect_le_mul_pow hs0 hs1 hsℓ θ
      (Finset.mem_filter.mp (hEB hx)).2.le
    nlinarith [hE_term x hx, p.toProbDist_nonneg x]
  rw [farFromMonotoneConst_def]; linarith

/-- For all `n ≥ farFromMonotoneMinDim` and every `θ ∈ farNegIdxFinset n ℓ`,
`scaledBiasProdPMF hs0 hs1 hsℓ θ` is `farFromMonotoneConst * (s * √n)`-far from monotone. -/
theorem isEpsFarFromMonotone_scaledBiasProdPMF_of_mem_farNegIdxFinset {n ℓ : ℕ}
    (hn : farFromMonotoneMinDim ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (hsn : s * Real.sqrt n ≤ 1) {θ : Fin n → Fin (ℓ + 2)}
    (hθ : θ ∈ farNegIdxFinset n ℓ) :
    IsEpsFarFromMonotone (farFromMonotoneConst * (s * Real.sqrt n))
      (scaledBiasProdPMF hs0 hs1 hsℓ θ) :=
  isEpsFarFromMonotone_scaledBiasProdPMF_of_negCoordFinset
    (one_le_farFromMonotoneMinDim.trans hn) hs0 hs1 hsℓ hsn (mem_farNegIdxFinset_iff.mp hθ)

/-- Pushforward `noDistPriorPMF` formulation of Lemma `lem:far-mon-dist`: for
`n ≥ farFromMonotoneMinDim`, a random product distribution drawn from `noDistPriorPMF` is
`farFromMonotoneConst * (s * √n)`-far from monotone with outer-measure probability at least
`0.99`. -/
theorem point99_le_toReal_toOuterMeasure_isEpsFarFromMonotone_noDistPrior {n ℓ : ℕ}
    (hn : farFromMonotoneMinDim ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1) (hsn : s * Real.sqrt n ≤ 1) :
    0.99 ≤ ((noDistPriorPMF (n := n) hs0 hs1 hsℓ).toOuterMeasure
      {p : PMF (Fin n → Bool) |
        IsEpsFarFromMonotone (farFromMonotoneConst * (s * Real.sqrt n)) p}).toReal := by
  let Eset : Set (PMF (Fin n → Bool)) :=
    {p | IsEpsFarFromMonotone (farFromMonotoneConst * (s * Real.sqrt n)) p}
  rw [noDistPriorPMF_def, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum fun θ _ ↦ ne_top_of_le_ne_top ((noIdxPriorPMF n ℓ).apply_ne_top θ)
      (Set.indicator_le_self _ _ θ)]
  refine (prob_farNegIdxFinset_ge_point99 hn ℓ).trans ((Finset.sum_congr rfl fun θ hθ ↦ ?_).le.trans
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg))
  have hmem : θ ∈ scaledBiasProdPMF hs0 hs1 hsℓ ⁻¹' Eset :=
    isEpsFarFromMonotone_scaledBiasProdPMF_of_mem_farNegIdxFinset hn hs0 hs1 hsℓ hsn hθ
  rw [Set.indicator_of_mem hmem, PMF.toProbDist_apply]

/-- Universal positive constant `16 / c₀` in the large-bias FKG lower bound on distance to
monotonicity. -/
noncomputable def fkgFarFromMonotoneConst : ℝ := 16 / biasNegProbLowerBound

lemma fkgFarFromMonotoneConst_def :
    fkgFarFromMonotoneConst = 16 / biasNegProbLowerBound := by rfl

/-- `fkgFarFromMonotoneConst` is strictly positive. -/
theorem fkgFarFromMonotoneConst_pos : 0 < fkgFarFromMonotoneConst := by
  rw [fkgFarFromMonotoneConst_def]; have := biasNegProbLowerBound_pos; positivity

/-- Large-bias FKG + Chebyshev lower bound on `distToMonotonePMF`: whenever `1 ≤ n`,
`biasNegProbLowerBound * n / 2 ≤ #(negCoordFinset θ)`, and `0 < s * √n`, `scaledBiasProdPMF` has
distance at least `1 - fkgFarFromMonotoneConst / (s * √n)^2` to monotonicity. -/
theorem one_sub_div_sq_le_distToMonotonePMF_scaledBiasProdPMF {n ℓ : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsℓ : s * (ℓ : ℝ) ^ 3 ≤ 1)
    (hsn_pos : 0 < s * Real.sqrt n) {θ : Fin n → Fin (ℓ + 2)}
    (hθ : biasNegProbLowerBound * (n : ℝ) / 2 ≤ #(negCoordFinset θ)) :
    1 - fkgFarFromMonotoneConst / (s * Real.sqrt n) ^ 2 ≤
      distToMonotonePMF (scaledBiasProdPMF hs0 hs1 hsℓ θ) := by
  rw [← isEpsFarFromMonotone_iff_le_distToMonotonePMF, isEpsFarFromMonotone_iff]
  intro q hq
  let S := negCoordFinset θ
  let m := #S
  have hc0_pos : 0 < biasNegProbLowerBound := biasNegProbLowerBound_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : 0 < (m : ℝ) := lt_of_lt_of_le (by positivity) hθ
  have hs_pos : 0 < s := by
    by_contra! hs_le; have : s = 0 := le_antisymm hs_le hs0; simp [this] at hsn_pos
  let t : ℝ := (1 / 4) * s * (m : ℝ)
  have ht_pos : 0 < t := by positivity
  let U := Finset.univ.filter (fun x : Fin n → Bool ↦
    (m : ℝ) / 2 - t ≤ (#(S ∩ BooleanFunction.boolSupport x) : ℝ))
  have hU_upper : IsUpperSet (U : Set (Fin n → Bool)) := fun x₁ x₂ hx hx₁ ↦ by
    simp only [U, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ ⊢
    have hcard : (#(S ∩ BooleanFunction.boolSupport x₁) : ℝ) ≤
        #(S ∩ BooleanFunction.boolSupport x₂) := by
      exact_mod_cast Finset.card_le_card
        (Finset.inter_subset_inter_left ((BooleanFunction.boolSupportOrderIso (Fin n)).monotone hx))
    linarith
  have hq_lb := uniform_le_monotone_of_isUpperSet hq hU_upper
  have hunif_tail : (Uᶜ.card : ℝ) / (2 : ℝ) ^ n ≤ 4 / (s ^ 2 * (m : ℝ)) := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hunif_sum : (Uᶜ.card : ℝ) / (2 : ℝ) ^ n =
        ∑ x ∈ Uᶜ, (rademacherProdPMF (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ h0_mem)).toProbDist x := by
      rw [rademacherProdPMF_zero]; simp_rw [toProbDist_uniformCubePMF]
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    let Ucz := Finset.univ.filter (fun z : Fin m → Bool ↦
      (#(BooleanFunction.boolSupport z) : ℝ) < (m : ℝ) / 2 - t)
    have hsum_eq := sum_filter_inter_rademacherProdPMF (fun _ : Fin n ↦ h0_mem) S h0_mem
      (fun _ _ ↦ rfl) Uᶜ Ucz fun x ↦ by
        simp only [U, Ucz, m, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, card_boolSupport_comp_finsetIndexEmb]
    rw [hunif_sum, hsum_eq]
    refine (prodPMF_indicator_chebyshev m (rademacherBitPMF 0 h0_mem) true ht_pos Ucz
      fun z hz ↦ ?_).trans_eq (by dsimp [t]; field_simp [hs_pos.ne', hm_pos.ne'])
    simp only [Ucz, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [← BooleanFunction.boolSupport_def, toProbDist_rademacherBitPMF_true]
    have hneg : (#(BooleanFunction.boolSupport z) : ℝ) - (m : ℝ) * ((1 + 0) / 2) < 0 := by linarith
    rw [abs_of_neg hneg]; linarith
  have hunif_U : 1 - 4 / (s ^ 2 * (m : ℝ)) ≤ (U.card : ℝ) / (2 : ℝ) ^ n := by
    have hcard_add : (U.card : ℝ) + (Uᶜ.card : ℝ) = (2 : ℝ) ^ n := by
      have hnat := Finset.card_add_card_compl U
      rw [BooleanFunction.card_boolCube] at hnat; exact_mod_cast hnat
    have hdiv1 : (U.card : ℝ) / (2 : ℝ) ^ n + (Uᶜ.card : ℝ) / (2 : ℝ) ^ n = 1 := by
      rw [← add_div, hcard_add, div_self (by positivity)]
    linarith
  let p := scaledBiasProdPMF hs0 hs1 hsℓ θ
  have hp_U : ∑ x ∈ U, p.toProbDist x ≤ 4 / (s ^ 2 * (m : ℝ)) := by
    have hns : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let Uz := Finset.univ.filter (fun z : Fin m → Bool ↦
      (m : ℝ) / 2 - t ≤ (#(BooleanFunction.boolSupport z) : ℝ))
    have hsum_eq : ∑ x ∈ U, p.toProbDist x =
        ∑ z ∈ Uz, (prodPMF (fun _ : Fin m ↦ rademacherBitPMF (-s) hns)).toProbDist z := by
      dsimp only [p]; rw [scaledBiasProdPMF_eq_rademacherProdPMF]
      exact sum_filter_inter_rademacherProdPMF _ S hns
        (fun i hi ↦ by rw [mem_negCoordFinset_iff.mp hi, scaledBiasMean_zero]) U Uz
        fun x ↦ by simp only [U, Uz, m, Finset.mem_filter, Finset.mem_univ, true_and,
          card_boolSupport_comp_finsetIndexEmb]
    rw [hsum_eq]
    refine (prodPMF_indicator_chebyshev m (rademacherBitPMF (-s) hns) true ht_pos Uz
      fun z hz ↦ ?_).trans_eq (by dsimp [t]; field_simp [hs_pos.ne', hm_pos.ne'])
    simp only [Uz, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [← BooleanFunction.boolSupport_def, toProbDist_rademacherBitPMF_true]
    exact (by dsimp [t] at hz ⊢; linarith :
      t ≤ (#(BooleanFunction.boolSupport z) : ℝ) - (m : ℝ) * ((1 + -s) / 2)).trans (le_abs_self _)
  have htv : 1 - 8 / (s ^ 2 * (m : ℝ)) ≤ tvDistPMF p q := by
    have hv := sum_sub_le_tvDistPMF q p U
    have h8 : 8 / (s ^ 2 * (m : ℝ)) = 4 / (s ^ 2 * (m : ℝ)) + 4 / (s ^ 2 * (m : ℝ)) := by ring
    rw [Finset.sum_sub_distrib, tvDistPMF_comm q p] at hv; linarith
  have hdiv_le : 8 / (s ^ 2 * (m : ℝ)) ≤ fkgFarFromMonotoneConst / (s * Real.sqrt n) ^ 2 := by
    rw [fkgFarFromMonotoneConst_def, div_div, mul_pow, Real.sq_sqrt hn_pos.le,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hs_pos]
  linarith

end Papers.arxiv_2502_16355
