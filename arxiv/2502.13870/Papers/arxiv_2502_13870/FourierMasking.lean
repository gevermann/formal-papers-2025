module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Singh Kang, Landon Butler, Abhineet
   Agarwal, Yigit Efe Erginbas, Ramtin Pedarsani, Kannan Ramchandran, Bin Yu, "SPEX: Scaling
   Feature Interaction Explanations for LLMs", arXiv:2502.13870 (v1),
   https://arxiv.org/abs/2502.13870v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition
public import PaperLib.Combinatorics.BooleanFunction.BentFunction
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming

/-!
# SPEX Boolean Fourier Transform, Linear Hashing & BCH Shift Masking, and Evaluation Metrics

Boolean Fourier transform formulation of masking value functions, sparse surrogate and
$\ell_1$-penalized LASSO objectives, linear-code aliasing and shift modulation identities, combined
BCH-shifted subsampled observations, bipartite factor-variable graph structure, query-complexity
bounds, and explanation evaluation metrics from `arXiv:2502.13870v1` (*SPEX: Scaling Feature
Interaction Explanations for LLMs*) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_13870.maskCoalitionEquiv`, `Papers.arxiv_2502_13870.spexFourier`,
  `Papers.arxiv_2502_13870.spexInverseFourier`,
  `Papers.arxiv_2502_13870.spexFourierLinearEquiv`, `Papers.arxiv_2502_13870.coalitionFourier`:
  mask-to-coalition bijection, forward and inverse Boolean Fourier transforms, parity-basis
  orthonormality, Plancherel and Parseval identities, and coalition-level Fourier expansions.
- `Papers.arxiv_2502_13870.surrogateFun`, `Papers.arxiv_2502_13870.sum_sq_sub_surrogateFun`,
  `Papers.arxiv_2502_13870.lassoObjective`, `Papers.arxiv_2502_13870.degreeLassoObjective`:
  sparse Fourier surrogate, Parseval $L^2$ error decomposition, and full/degree-bounded LASSO.
- `Papers.arxiv_2502_13870.aliasBin`, `Papers.arxiv_2502_13870.aliasing_property_iff`,
  `Papers.arxiv_2502_13870.shift_property_iff`, `Papers.arxiv_2502_13870.subsampledFun`,
  `Papers.arxiv_2502_13870.unmodulatedObs`, `Papers.arxiv_2502_13870.bchSignature`,
  `Papers.arxiv_2502_13870.factorNodeObs`, `Papers.arxiv_2502_13870.inBipartiteFactorGraph`,
  `Papers.arxiv_2502_13870.spexQueryMasks`, `Papers.arxiv_2502_13870.clog_two_pow_sub_one`:
  aliasing/shift characterizations, combined subsampled Fourier transform, factor-node observations,
  bipartite incidence, query count bound $\le C(p+1)2^b$, and ceiling binary logarithm of $2^m - 1$.
- `Papers.arxiv_2502_13870.faithfulnessR2`, `Papers.arxiv_2502_13870.removalScore`,
  `Papers.arxiv_2502_13870.recoveryAtR`: faithfulness $R^2$, top-$r$ removal, and
  $\mathrm{Recovery}@r$.

## Source correspondence

- `\label{sec:fourier_background}`, `\label{eq:transform_def}`:
  `maskCoalitionEquiv`, `card_maskCoalitionEquiv`, `zmod2Sign_dotProduct_symm`, `spexFourier`,
  `spexInverseFourier`, `spexFourier_eq_walshFourier`, `spexInverseFourier_spexFourier`,
  `spexFourier_spexInverseFourier`, `spexFourierLinearEquiv`, `parityBasis`, `sum_parityBasis_mul`,
  `sum_mul_eq_two_pow_mul_sum_spexFourier_mul`, `sum_sq_eq_two_pow_mul_sum_spexFourier_sq`,
  `sum_sq_sub_eq_two_pow_mul_sum_spexFourier_sq`, `HasSpexFourierDegreeLE`,
  `hasSpexFourierDegreeLE_iff_hasFourierDegreeLE`, `maskValueFun`, `coalitionFourier`,
  `coalitionFourier_eq_sum`, `sum_coalitionFourier_eq`,
  `sum_sq_sub_eq_two_pow_mul_sum_coalitionFourier_sq`.
- `\label{eq:surrogate}`, `\label{eq:LASSO_apdx}`: `surrogateFun`, `spexFourier_surrogateFun`,
  `sum_sq_sub_surrogateFun`, `lassoObjective`, `lassoObjective_eq_fourier`, `softThreshold`,
  `lassoMinimizer`, `lassoObjective_lassoMinimizer_le`, `lassoObjective_eq_lassoMinimizer_iff`,
  `lowDegreeFreqs`, `degreeLassoObjective`, `degreeLassoObjective_eq_fourier`,
  `degreeLassoMinimizer`, `degreeLassoObjective_degreeLassoMinimizer_le`,
  `degreeLassoObjective_eq_degreeLassoMinimizer_iff`,
  `unmodulatedDegreeLassoObjective_fin3_counterexample`.
- `\label{sec:method}`,
  `\label{eq:factor_nodes}`: `aliasBin`, `aliasing_property_iff`, `shift_property_iff`,
  `subsampledFun`, `spexFourier_subsampledFun`, `unmodulatedObs`, `unmodulatedObs_eq_sum`,
  `bchSignature`, `factorNodeObs`, `factorNodeObs_eq_sum`, `unmodulatedObs_eq_of_singleton`,
  `factorNodeObs_eq_of_singleton`, `inBipartiteFactorGraph`, `spexShiftVec`, `spexQueryMasks`,
  `card_spexQueryMasks_le`, `clog_two_pow_sub_one`.
- `\label{sec:language}`, `\label{eq:recovery_k}`: `maskMean`,
  `faithfulnessR2`, `faithfulnessR2_eq_fourier`, `faithfulnessR2_le_one`,
  `faithfulnessR2_eq_one_iff`, `IsTopRRemovalMask`, `topRRemovalMask`, `removalScore`,
  `recoveryAtR`, `recoveryAtR_nonneg`, `recoveryAtR_le_one`, `recoveryAtR_eq_one_iff`,
  `recoveryAtR_eq_zero_iff`.

## Formalization Notes

- In `arXiv:2502.13870v1`, Appendix A.2 `\eqref{eq:LASSO_apdx}` (`appendix/algorithm_apdx.tex`,
  line 25) writes $\sum_{\mathbf{m}} |f(\mathbf{m}) - \sum_{|\mathbf{k}| \le d}
  \tilde{F}(\mathbf{k})|^2 + \lambda \|\tilde{F}\|_1$, omitting $(-1)^{\langle \mathbf{m},
  \mathbf{k} \rangle}$ from Equation `\eqref{eq:surrogate}`; `degreeLassoObjective` restores that
  factor, and `unmodulatedDegreeLassoObjective_fin3_counterexample` exhibits a 3-feature degree-1
  parity function on which the literal unmodulated objective collapses to $\tilde{F} = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2502_13870

open scoped BigOperators
local notation "F2[" n "]" => (Fin n → ZMod 2)

/-! ### Masking Patterns, Coalitions, and the Boolean Fourier Transform -/
private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
private lemma zmod2_eq_one_iff_ne_zero (z : ZMod 2) : z = 1 ↔ z ≠ 0 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> simp
private lemma add_eq_zero_iff_eq_zmod2 {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide
private lemma zmod2Sign_natCast (k : ℕ) :
    BooleanFunction.zmod2Sign (k : ZMod 2) = (-1 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, BooleanFunction.zmod2Sign_add, ih, BooleanFunction.zmod2Sign_one, pow_succ]
/-- Equivalence between binary masking patterns $m \in \mathbb{F}_2^n$ and feature coalitions
$S = \{i \in \mathrm{Fin}\,n \mid m_i = 1\}$. -/
def maskCoalitionEquiv (n : ℕ) : F2[n] ≃ Finset (Fin n) :=
  (BooleanFunction.boolVecEquivZMod2 n).symm.trans
    (BooleanFunction.boolSupportOrderIso (Fin n)).toEquiv
lemma maskCoalitionEquiv_def (n : ℕ) :
    maskCoalitionEquiv n = (BooleanFunction.boolVecEquivZMod2 n).symm.trans
      (BooleanFunction.boolSupportOrderIso (Fin n)).toEquiv := rfl
@[simp, grind =] lemma mem_maskCoalitionEquiv_iff {n : ℕ} (m : F2[n]) (i : Fin n) :
    i ∈ maskCoalitionEquiv n m ↔ m i = 1 := by simp [maskCoalitionEquiv_def]
@[simp, grind =] lemma maskCoalitionEquiv_symm_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (maskCoalitionEquiv n).symm S i = if i ∈ S then 1 else 0 := by simp [maskCoalitionEquiv_def]
@[simp, grind =] lemma maskCoalitionEquiv_zero (n : ℕ) : maskCoalitionEquiv n 0 = ∅ := by
  ext i; simp
@[simp, grind =] lemma maskCoalitionEquiv_one (n : ℕ) : maskCoalitionEquiv n 1 = Finset.univ := by
  ext i; simp
/-- The cardinality of the coalition of $m \in \mathbb{F}_2^n$ equals its Hamming weight $|m|$. -/
lemma card_maskCoalitionEquiv {n : ℕ} (m : F2[n]) :
    (maskCoalitionEquiv n m).card = hammingNorm m := by
  change (maskCoalitionEquiv n m).card = (Finset.univ.filter fun i : Fin n ↦ m i ≠ 0).card
  congr 1; ext i; simp [zmod2_eq_one_iff_ne_zero]
@[simp, grind =] lemma hammingNorm_maskCoalitionEquiv_symm {n : ℕ} (S : Finset (Fin n)) :
    hammingNorm ((maskCoalitionEquiv n).symm S) = S.card := by
  rw [← card_maskCoalitionEquiv, Equiv.apply_symm_apply]
/-- Evaluating `BooleanFunction.zmod2Sign` on the dot product of coalition indicator vectors yields
$(-1)^{|S \cap T|}$. -/
lemma zmod2Sign_dotProduct_symm {n : ℕ} (S T : Finset (Fin n)) :
    BooleanFunction.zmod2Sign
        (dotProduct ((maskCoalitionEquiv n).symm S) ((maskCoalitionEquiv n).symm T)) =
      (-1 : ℝ) ^ (S ∩ T).card := by
  have hdot : dotProduct ((maskCoalitionEquiv n).symm S) ((maskCoalitionEquiv n).symm T) =
      ((S ∩ T).card : ZMod 2) := by
    simp only [dotProduct, maskCoalitionEquiv_symm_apply]
    have hmul : ∀ i : Fin n,
        (if i ∈ S then (1 : ZMod 2) else 0) * (if i ∈ T then 1 else 0) =
          if i ∈ S ∩ T then 1 else 0 := fun i ↦ by
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]
    simp_rw [hmul, Finset.sum_boole]; congr 1; congr 1; ext i; simp
  rw [hdot, zmod2Sign_natCast]
/-- Forward Boolean Fourier transform
$F(k) = 2^{-n} \sum_{m \in \mathbb{F}_2^n} (-1)^{\langle k, m \rangle} f(m)$ on $\mathbb{F}_2^n$. -/
noncomputable def spexFourier {n : ℕ} (f : F2[n] → ℝ) (k : F2[n]) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ m : F2[n], BooleanFunction.zmod2Sign (dotProduct k m) * f m
lemma spexFourier_def {n : ℕ} (f : F2[n] → ℝ) (k : F2[n]) :
    spexFourier f k =
      ((2 : ℝ) ^ n)⁻¹ * ∑ m : F2[n], BooleanFunction.zmod2Sign (dotProduct k m) * f m := rfl
/-- Inverse Boolean Fourier synthesis
$f(m) = \sum_{k \in \mathbb{F}_2^n} (-1)^{\langle m, k \rangle} F(k)$ on $\mathbb{F}_2^n$. -/
noncomputable def spexInverseFourier {n : ℕ} (F : F2[n] → ℝ) (m : F2[n]) : ℝ :=
  ∑ k : F2[n], BooleanFunction.zmod2Sign (dotProduct m k) * F k
lemma spexInverseFourier_def {n : ℕ} (F : F2[n] → ℝ) (m : F2[n]) :
    spexInverseFourier F m = ∑ k : F2[n], BooleanFunction.zmod2Sign (dotProduct m k) * F k := rfl
@[simp, grind =] lemma spexFourier_zero {n : ℕ} (k : F2[n]) :
    spexFourier (0 : F2[n] → ℝ) k = 0 := by simp [spexFourier_def]
lemma spexFourier_add {n : ℕ} (f g : F2[n] → ℝ) (k : F2[n]) :
    spexFourier (f + g) k = spexFourier f k + spexFourier g k := by
  simp only [spexFourier_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma spexFourier_sub {n : ℕ} (f g : F2[n] → ℝ) (k : F2[n]) :
    spexFourier (f - g) k = spexFourier f k - spexFourier g k := by
  simp only [spexFourier_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
lemma spexFourier_smul {n : ℕ} (c : ℝ) (f : F2[n] → ℝ) (k : F2[n]) :
    spexFourier (c • f) k = c * spexFourier f k := by
  simp only [spexFourier_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c _, ← Finset.mul_sum]
@[simp, grind =] lemma spexFourier_neg {n : ℕ} (f : F2[n] → ℝ) (k : F2[n]) :
    spexFourier (-f) k = -spexFourier f k := by simp [spexFourier_def, Finset.sum_neg_distrib]
private lemma card_f2_vec_cast (n : ℕ) : (Fintype.card F2[n] : ℝ) = (2 : ℝ) ^ n := by
  simp [ZMod.card]
/-- Finite instance on the $\mathbb{F}_2$-linear dual of $\mathbb{F}_2^n$ via dot product. -/
local instance instFintypeDualF2 (n : ℕ) : Fintype (Module.Dual (ZMod 2) F2[n]) :=
  Fintype.ofEquiv F2[n] (BooleanFunction.dotProductDualEquiv n).toEquiv
/-- Agreement of `spexFourier` with `BooleanFunction.walshFourier` under
`BooleanFunction.dotProductDualEquiv`. -/
theorem spexFourier_eq_walshFourier {n : ℕ} (f : F2[n] → ℝ) (k : F2[n]) :
    spexFourier f k = BooleanFunction.walshFourier f (BooleanFunction.dotProductDualEquiv n k) := by
  rw [spexFourier_def, BooleanFunction.walshFourier_apply, card_f2_vec_cast]
  exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by
    rw [BooleanFunction.dotProductDualEquiv_apply, mul_comm])
lemma spexFourier_const {n : ℕ} (c : ℝ) (k : F2[n]) :
    spexFourier (fun _ : F2[n] ↦ c) k = if k = 0 then c else 0 := by
  rw [spexFourier_eq_walshFourier]; split_ifs with hk
  · subst hk; simp [BooleanFunction.walshFourier_const_zero]
  · exact BooleanFunction.walshFourier_const_of_ne c (by simpa using hk)
/-- Inverse Fourier synthesis of `spexFourier f` recovers $f$ pointwise on $\mathbb{F}_2^n$. -/
theorem spexInverseFourier_spexFourier {n : ℕ} (f : F2[n] → ℝ) (m : F2[n]) :
    spexInverseFourier (spexFourier f) m = f m := by
  rw [spexInverseFourier_def]
  have hcongr : (∑ k : F2[n], BooleanFunction.zmod2Sign (dotProduct m k) * spexFourier f k) =
      ∑ k : F2[n], BooleanFunction.walshFourier f (BooleanFunction.dotProductDualEquiv n k) *
        BooleanFunction.zmod2Sign (BooleanFunction.dotProductDualEquiv n k m) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [spexFourier_eq_walshFourier, BooleanFunction.dotProductDualEquiv_apply,
        dotProduct_comm m k, mul_comm]
  have hcomp := (BooleanFunction.dotProductDualEquiv n).toEquiv.sum_comp
    (fun γ ↦ BooleanFunction.walshFourier f γ * BooleanFunction.zmod2Sign (γ m))
  simp only [LinearEquiv.coe_toEquiv] at hcomp
  rw [hcongr, hcomp, BooleanFunction.sum_walshFourier_mul_zmod2Sign]
/-- Forward Fourier transform of `spexInverseFourier F` recovers $F$ pointwise. -/
theorem spexFourier_spexInverseFourier {n : ℕ} (F : F2[n] → ℝ) (k : F2[n]) :
    spexFourier (spexInverseFourier F) k = F k := by
  have hscale : spexInverseFourier F = (2 : ℝ) ^ n • spexFourier F := by
    ext m; rw [Pi.smul_apply, smul_eq_mul, spexInverseFourier_def, spexFourier_def, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), one_mul]
  have hinv := spexInverseFourier_spexFourier F k; rw [spexInverseFourier_def] at hinv
  rw [hscale, spexFourier_smul, spexFourier_def, ← mul_assoc,
    mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), one_mul, hinv]
/-- The SPEX Boolean Fourier transform as an $\mathbb{R}$-linear equivalence on
$(\mathrm{Fin}\,n \to \mathrm{ZMod}\,2) \to \mathbb{R}$ with inverse `spexInverseFourier`. -/
noncomputable def spexFourierLinearEquiv (n : ℕ) : (F2[n] → ℝ) ≃ₗ[ℝ] (F2[n] → ℝ) where
  toFun := spexFourier
  map_add' f g := funext fun k ↦ spexFourier_add f g k
  map_smul' c f := funext fun k ↦ spexFourier_smul c f k
  invFun := spexInverseFourier
  left_inv f := funext fun m ↦ spexInverseFourier_spexFourier f m
  right_inv F := funext fun k ↦ spexFourier_spexInverseFourier F k
lemma spexFourierLinearEquiv_def (n : ℕ) : (spexFourierLinearEquiv n).toFun = spexFourier := rfl
@[simp, grind =] lemma spexFourierLinearEquiv_apply {n : ℕ} (f : F2[n] → ℝ) (k : F2[n]) :
    spexFourierLinearEquiv n f k = spexFourier f k := rfl
@[simp, grind =] lemma spexFourierLinearEquiv_symm_apply {n : ℕ} (F : F2[n] → ℝ) (m : F2[n]) :
    (spexFourierLinearEquiv n).symm F m = spexInverseFourier F m := rfl
/-- Parity (XOR) character basis function $\chi_k(m) = (-1)^{\langle m, k \rangle}$. -/
def parityBasis {n : ℕ} (k m : F2[n]) : ℝ := BooleanFunction.zmod2Sign (dotProduct m k)
lemma parityBasis_def {n : ℕ} (k m : F2[n]) :
    parityBasis k m = BooleanFunction.zmod2Sign (dotProduct m k) := rfl
/-- Orthonormality of the parity basis functions $\chi_k$ under the normalized inner product. -/
theorem sum_parityBasis_mul {n : ℕ} (k k' : F2[n]) :
    ((2 : ℝ) ^ n)⁻¹ * (∑ m : F2[n], parityBasis k m * parityBasis k' m) =
      if k = k' then 1 else 0 := by
  have hrew : (∑ m : F2[n], parityBasis k m * parityBasis k' m) =
      ∑ m : F2[n], BooleanFunction.zmod2Sign (dotProduct (k + k') m) * 1 :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [parityBasis_def, parityBasis_def, mul_one, add_dotProduct, BooleanFunction.zmod2Sign_add,
        dotProduct_comm m k, dotProduct_comm m k']
  have heq : k + k' = 0 ↔ k = k' := by simp [funext_iff, add_eq_zero_iff_eq_zmod2]
  rw [hrew, ← spexFourier_def, spexFourier_const]; simp [heq]
@[simp, grind =] lemma spexFourier_parityBasis {n : ℕ} (k k' : F2[n]) :
    spexFourier (parityBasis k) k' = if k' = k then 1 else 0 := by
  simpa [spexFourier_def, parityBasis_def, dotProduct_comm] using sum_parityBasis_mul k' k
/-- Plancherel identity $\sum_m f(m)\,g(m) = 2^n \sum_k F(k)\,G(k)$ on $\mathbb{F}_2^n$. -/
theorem sum_mul_eq_two_pow_mul_sum_spexFourier_mul {n : ℕ} (f g : F2[n] → ℝ) :
    ∑ m : F2[n], f m * g m = (2 : ℝ) ^ n * ∑ k : F2[n], spexFourier f k * spexFourier g k := by
  have hpl := BooleanFunction.sum_walshFourier_mul_walshFourier f g
  rw [card_f2_vec_cast] at hpl
  have hcongr : (∑ k : F2[n], spexFourier f k * spexFourier g k) =
      ∑ k : F2[n], BooleanFunction.walshFourier f (BooleanFunction.dotProductDualEquiv n k) *
        BooleanFunction.walshFourier g (BooleanFunction.dotProductDualEquiv n k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [spexFourier_eq_walshFourier, spexFourier_eq_walshFourier]
  have hcomp := (BooleanFunction.dotProductDualEquiv n).toEquiv.sum_comp
    (fun γ ↦ BooleanFunction.walshFourier f γ * BooleanFunction.walshFourier g γ)
  simp only [LinearEquiv.coe_toEquiv] at hcomp
  rw [hcongr, hcomp, hpl, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0), one_mul]
/-- Parseval identity $\sum_m f(m)^2 = 2^n \sum_k F(k)^2$ on $\mathbb{F}_2^n$. -/
theorem sum_sq_eq_two_pow_mul_sum_spexFourier_sq {n : ℕ} (f : F2[n] → ℝ) :
    ∑ m : F2[n], (f m) ^ 2 = (2 : ℝ) ^ n * ∑ k : F2[n], (spexFourier f k) ^ 2 := by
  simpa [sq] using sum_mul_eq_two_pow_mul_sum_spexFourier_mul f f
/-- Difference Parseval identity $\sum_m (f(m) - g(m))^2 = 2^n \sum_k (F(k) - G(k))^2$. -/
theorem sum_sq_sub_eq_two_pow_mul_sum_spexFourier_sq {n : ℕ} (f g : F2[n] → ℝ) :
    ∑ m : F2[n], (f m - g m) ^ 2 =
      (2 : ℝ) ^ n * ∑ k : F2[n], (spexFourier f k - spexFourier g k) ^ 2 := by
  simpa only [Pi.sub_apply, spexFourier_sub] using sum_sq_eq_two_pow_mul_sum_spexFourier_sq (f - g)
/-- Bridge between `spexFourier` at `(maskCoalitionEquiv n).symm S` and
`BooleanFunction.fourierCoeff` on `Fin n → Bool`. -/
theorem spexFourier_symm_eq_fourierCoeff {n : ℕ} (f : F2[n] → ℝ) (S : Finset (Fin n)) :
    spexFourier f ((maskCoalitionEquiv n).symm S) =
      BooleanFunction.fourierCoeff (f ∘ BooleanFunction.boolVecEquivZMod2 n) S := by
  rw [spexFourier_def, BooleanFunction.fourierCoeff_def, BooleanFunction.cubeInner_def,
    BooleanFunction.cubeExpect_def, Fintype.card_fin, div_eq_inv_mul]; congr 1
  have heq : (@Finset.univ (Fin n → Bool) BooleanFunction.instFintypeBoolCube) =
      (@Finset.univ (Fin n → Bool) Pi.instFintype) := by
    ext x; simp [@Finset.mem_univ _ Pi.instFintype]
  rw [heq, ← Equiv.sum_comp (BooleanFunction.boolVecEquivZMod2 n)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx : BooleanFunction.boolVecEquivZMod2 n x =
      (maskCoalitionEquiv n).symm (BooleanFunction.boolSupportOrderIso (Fin n) x) := by
    ext i; cases hxi : x i <;> simp [hxi]
  have hprod : (∏ i ∈ S, CommunicationComplexity.boolSign (x i)) =
      ∏ i ∈ S, (if i ∈ BooleanFunction.boolSupportOrderIso (Fin n) x then (-1 : ℝ) else 1) :=
    Finset.prod_congr rfl fun i _ ↦ by
      cases hxi : x i <;> simp [hxi, CommunicationComplexity.boolSign_false,
        CommunicationComplexity.boolSign_true]
  rw [Function.comp_apply, hx, zmod2Sign_dotProduct_symm, BooleanFunction.walshChar_def, hprod,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_mem_eq_inter,
    mul_comm]
/-- Predicate asserting that $f : \mathbb{F}_2^n \to \mathbb{R}$ has Fourier degree at most $d$. -/
def HasSpexFourierDegreeLE {n : ℕ} (d : ℕ) (f : F2[n] → ℝ) : Prop :=
  ∀ k : F2[n], d < hammingNorm k → spexFourier f k = 0
/-- Equivalence between `HasSpexFourierDegreeLE` and `BooleanFunction.HasFourierDegreeLE`. -/
theorem hasSpexFourierDegreeLE_iff_hasFourierDegreeLE {n : ℕ} (d : ℕ) (f : F2[n] → ℝ) :
    HasSpexFourierDegreeLE d f ↔
      BooleanFunction.HasFourierDegreeLE d (f ∘ BooleanFunction.boolVecEquivZMod2 n) := by
  rw [BooleanFunction.hasFourierDegreeLE_iff]
  refine ⟨fun h S hS ↦ ?_, fun h k hk ↦ ?_⟩
  · rw [← spexFourier_symm_eq_fourierCoeff]; exact h _ (by simpa using hS)
  · rw [show k = (maskCoalitionEquiv n).symm (maskCoalitionEquiv n k) by simp,
      spexFourier_symm_eq_fourierCoeff]; exact h _ (by rwa [card_maskCoalitionEquiv])

/-! ### Coalition-Level Value Functions and Fourier Transform -/
/-- Value function on binary masks $m \in \mathbb{F}_2^n$ induced by
$v : \mathrm{Finset}(\mathrm{Fin}\,n) \to \mathbb{R}$. -/
def maskValueFun {n : ℕ} (v : Finset (Fin n) → ℝ) (m : F2[n]) : ℝ := v (maskCoalitionEquiv n m)
lemma maskValueFun_def {n : ℕ} (v : Finset (Fin n) → ℝ) (m : F2[n]) :
    maskValueFun v m = v (maskCoalitionEquiv n m) := rfl
@[simp, grind =] lemma maskValueFun_symm {n : ℕ} (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    maskValueFun v ((maskCoalitionEquiv n).symm S) = v S := by simp [maskValueFun_def]
/-- Coalition-indexed Fourier coefficient $F(S)$ of
$v : \mathrm{Finset}(\mathrm{Fin}\,n) \to \mathbb{R}$. -/
noncomputable def coalitionFourier {n : ℕ} (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) : ℝ :=
  spexFourier (maskValueFun v) ((maskCoalitionEquiv n).symm S)
lemma coalitionFourier_def {n : ℕ} (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    coalitionFourier v S = spexFourier (maskValueFun v) ((maskCoalitionEquiv n).symm S) := rfl
@[simp, grind =] lemma coalitionFourier_zero {n : ℕ} (S : Finset (Fin n)) :
    coalitionFourier (0 : Finset (Fin n) → ℝ) S = 0 := by
  simp [coalitionFourier_def, maskValueFun_def, spexFourier_def]
lemma coalitionFourier_add {n : ℕ} (v g : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    coalitionFourier (v + g) S = coalitionFourier v S + coalitionFourier g S :=
  spexFourier_add (maskValueFun v) (maskValueFun g) _
lemma coalitionFourier_sub {n : ℕ} (v g : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    coalitionFourier (v - g) S = coalitionFourier v S - coalitionFourier g S :=
  spexFourier_sub (maskValueFun v) (maskValueFun g) _
lemma coalitionFourier_smul {n : ℕ} (c : ℝ) (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    coalitionFourier (c • v) S = c * coalitionFourier v S :=
  spexFourier_smul c (maskValueFun v) _
/-- Subset-sum expansion $F(S) = 2^{-n} \sum_{T \subseteq [n]} (-1)^{|S \cap T|} v(T)$. -/
theorem coalitionFourier_eq_sum {n : ℕ} (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    coalitionFourier v S =
      ((2 : ℝ) ^ n)⁻¹ * ∑ T : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * v T := by
  rw [coalitionFourier_def, spexFourier_def]; congr 1
  rw [← Equiv.sum_comp (maskCoalitionEquiv n).symm]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [zmod2Sign_dotProduct_symm, maskValueFun_symm]
/-- Coalition Fourier inversion $\sum_{T \subseteq [n]} (-1)^{|S \cap T|} F(T) = v(S)$. -/
theorem sum_coalitionFourier_eq {n : ℕ} (v : Finset (Fin n) → ℝ) (S : Finset (Fin n)) :
    ∑ T : Finset (Fin n), (-1 : ℝ) ^ (S ∩ T).card * coalitionFourier v T = v S := by
  have hinv := spexInverseFourier_spexFourier (maskValueFun v) ((maskCoalitionEquiv n).symm S)
  rw [maskValueFun_symm, spexInverseFourier_def,
    ← Equiv.sum_comp (maskCoalitionEquiv n).symm] at hinv
  simpa only [zmod2Sign_dotProduct_symm, coalitionFourier_def] using hinv
/-- Plancherel identity $\sum_S v(S)\,g(S) = 2^n \sum_S F_v(S)\,F_g(S)$ for coalition games. -/
theorem sum_mul_eq_two_pow_mul_sum_coalitionFourier_mul {n : ℕ} (v g : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), v S * g S =
      (2 : ℝ) ^ n * ∑ S : Finset (Fin n), coalitionFourier v S * coalitionFourier g S := by
  have hpl := sum_mul_eq_two_pow_mul_sum_spexFourier_mul (maskValueFun v) (maskValueFun g)
  rw [← Equiv.sum_comp (maskCoalitionEquiv n).symm] at hpl
  conv_rhs at hpl => rw [← Equiv.sum_comp (maskCoalitionEquiv n).symm]
  simpa only [maskValueFun_symm, coalitionFourier_def] using hpl
/-- Difference Parseval identity $\sum_S (v(S) - g(S))^2 = 2^n \sum_S (F_v(S) - F_g(S))^2$. -/
theorem sum_sq_sub_eq_two_pow_mul_sum_coalitionFourier_sq {n : ℕ} (v g : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), (v S - g S) ^ 2 =
      (2 : ℝ) ^ n * ∑ S : Finset (Fin n), (coalitionFourier v S - coalitionFourier g S) ^ 2 := by
  have hpa := sum_sq_sub_eq_two_pow_mul_sum_spexFourier_sq (maskValueFun v) (maskValueFun g)
  rw [← Equiv.sum_comp (maskCoalitionEquiv n).symm] at hpa
  conv_rhs at hpa => rw [← Equiv.sum_comp (maskCoalitionEquiv n).symm]
  simpa only [maskValueFun_symm, coalitionFourier_def] using hpa

/-! ### Sparse Fourier Surrogates and LASSO Objectives -/
/-- Sparse Fourier surrogate
$\hat{f}(m) = \sum_{k \in \mathcal{K}} (-1)^{\langle m, k \rangle} \hat{F}(k)$. -/
noncomputable def surrogateFun {n : ℕ} (K : Finset F2[n]) (Fhat : F2[n] → ℝ) (m : F2[n]) : ℝ :=
  ∑ k ∈ K, BooleanFunction.zmod2Sign (dotProduct m k) * Fhat k
lemma surrogateFun_def {n : ℕ} (K : Finset F2[n]) (Fhat : F2[n] → ℝ) (m : F2[n]) :
    surrogateFun K Fhat m = ∑ k ∈ K, BooleanFunction.zmod2Sign (dotProduct m k) * Fhat k := rfl
lemma surrogateFun_eq_spexInverseFourier {n : ℕ} (K : Finset F2[n]) (Fhat : F2[n] → ℝ) :
    surrogateFun K Fhat = spexInverseFourier (fun k ↦ if k ∈ K then Fhat k else 0) := by
  ext m; simp [surrogateFun_def, spexInverseFourier_def, mul_ite]
/-- Fourier transform of `surrogateFun K Fhat` equals `Fhat k` on $\mathcal{K}$ and $0$ outside. -/
@[simp, grind =] theorem spexFourier_surrogateFun {n : ℕ} (K : Finset F2[n]) (Fhat : F2[n] → ℝ)
    (k : F2[n]) : spexFourier (surrogateFun K Fhat) k = if k ∈ K then Fhat k else 0 := by
  rw [surrogateFun_eq_spexInverseFourier, spexFourier_spexInverseFourier]
/-- Parseval $L^2$ error decomposition into estimation error on $\mathcal{K}$ and tail energy. -/
theorem sum_sq_sub_surrogateFun {n : ℕ} (f : F2[n] → ℝ) (K : Finset F2[n]) (Fhat : F2[n] → ℝ) :
    ∑ m : F2[n], (f m - surrogateFun K Fhat m) ^ 2 =
      (2 : ℝ) ^ n *
        ((∑ k ∈ K, (spexFourier f k - Fhat k) ^ 2) + ∑ k ∈ Kᶜ, (spexFourier f k) ^ 2) := by
  rw [sum_sq_sub_eq_two_pow_mul_sum_spexFourier_sq]; congr 1; rw [← Finset.sum_add_sum_compl K]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ by simp [hk])
    (Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_compl.mp hk])
/-- Full-cube $\ell_1$-penalized Fourier LASSO objective
$\sum_{m \in \mathbb{F}_2^n} (f(m) - \hat{f}(m))^2 + \lambda \|\hat{F}\|_1$. -/
noncomputable def lassoObjective {n : ℕ} (f : F2[n] → ℝ) (lam : ℝ) (Fhat : F2[n] → ℝ) : ℝ :=
  (∑ m : F2[n], (f m - spexInverseFourier Fhat m) ^ 2) + lam * ∑ k : F2[n], |Fhat k|
lemma lassoObjective_def {n : ℕ} (f : F2[n] → ℝ) (lam : ℝ) (Fhat : F2[n] → ℝ) :
    lassoObjective f lam Fhat =
      (∑ m : F2[n], (f m - spexInverseFourier Fhat m) ^ 2) + lam * ∑ k : F2[n], |Fhat k| := rfl
/-- Spectral separable form of `lassoObjective` via Parseval's identity. -/
theorem lassoObjective_eq_fourier {n : ℕ} (f : F2[n] → ℝ) (lam : ℝ) (Fhat : F2[n] → ℝ) :
    lassoObjective f lam Fhat =
      (2 : ℝ) ^ n * (∑ k : F2[n], (spexFourier f k - Fhat k) ^ 2) +
        lam * ∑ k : F2[n], |Fhat k| := by
  rw [lassoObjective_def, sum_sq_sub_eq_two_pow_mul_sum_spexFourier_sq]
  simp_rw [spexFourier_spexInverseFourier]
/-- Soft-thresholding proximal operator $\mathrm{sign}(y)\max(|y| - \tau, 0)$. -/
noncomputable def softThreshold (tau y : ℝ) : ℝ :=
  if tau ≤ y then y - tau else if y ≤ -tau then y + tau else 0
lemma softThreshold_def (tau y : ℝ) :
    softThreshold tau y = if tau ≤ y then y - tau else if y ≤ -tau then y + tau else 0 := rfl
private lemma sq_le_lasso_term {a lam : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam) (y x : ℝ) :
    a * (x - softThreshold (lam / (2 * a)) y) ^ 2 ≤
      (a * (y - x) ^ 2 + lam * |x|) -
        (a * (y - softThreshold (lam / (2 * a)) y) ^ 2 +
          lam * |softThreshold (lam / (2 * a)) y|) := by
  have htau : 0 ≤ lam / (2 * a) := div_nonneg hlam (by linarith)
  have h2a : 2 * a ≠ 0 := by linarith
  rw [softThreshold_def]
  split_ifs with h1 h2
  · have hnn : 0 ≤ y - lam / (2 * a) := sub_nonneg.mpr h1
    rw [abs_of_nonneg hnn]
    have hident : (a * (y - x) ^ 2 + lam * |x|) -
        (a * (y - (y - lam / (2 * a))) ^ 2 + lam * (y - lam / (2 * a))) =
        a * (x - (y - lam / (2 * a))) ^ 2 + lam * (|x| - x) := by
      field_simp [h2a]; ring
    rw [hident]; linarith [mul_nonneg hlam (sub_nonneg.mpr (le_abs_self x))]
  · have hnp : y + lam / (2 * a) ≤ 0 := by linarith
    rw [abs_of_nonpos hnp]
    have hident : (a * (y - x) ^ 2 + lam * |x|) -
        (a * (y - (y + lam / (2 * a))) ^ 2 + lam * -(y + lam / (2 * a))) =
        a * (x - (y + lam / (2 * a))) ^ 2 + lam * (|x| + x) := by
      field_simp [h2a]; ring
    rw [hident]; linarith [mul_nonneg hlam (by linarith [neg_le_abs x] : 0 ≤ |x| + x)]
  · push Not at h1 h2
    rw [abs_zero, mul_zero, add_zero, sub_zero]
    have hyabs : |y| ≤ lam / (2 * a) := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2ay : 2 * a * |y| ≤ lam := by
      have := mul_le_mul_of_nonneg_left hyabs (by linarith : 0 ≤ 2 * a)
      rwa [mul_div_cancel₀ _ h2a] at this
    have hprod : 2 * a * y * x ≤ lam * |x| := by
      calc 2 * a * y * x = 2 * a * (y * x) := by ring
        _ ≤ 2 * a * |y * x| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith : 0 ≤ 2 * a)
        _ = (2 * a * |y|) * |x| := by rw [abs_mul]; ring
        _ ≤ lam * |x| := mul_le_mul_of_nonneg_right h2ay (abs_nonneg x)
    nlinarith
/-- Closed-form coordinatewise soft-thresholding minimizer of `lassoObjective`. -/
noncomputable def lassoMinimizer {n : ℕ} (f : F2[n] → ℝ) (lam : ℝ) (k : F2[n]) : ℝ :=
  softThreshold (lam / (2 * (2 : ℝ) ^ n)) (spexFourier f k)
/-- Global optimality of `lassoMinimizer` for `lassoObjective` when $\lambda \ge 0$. -/
theorem lassoObjective_lassoMinimizer_le {n : ℕ} (f : F2[n] → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (Fhat : F2[n] → ℝ) :
    lassoObjective f lam (lassoMinimizer f lam) ≤ lassoObjective f lam Fhat := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [lassoObjective_eq_fourier, lassoObjective_eq_fourier, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  dsimp only [lassoMinimizer]
  have h := sq_le_lasso_term ha hlam (spexFourier f k) (Fhat k)
  have hsq : 0 ≤ (2 : ℝ) ^ n * (Fhat k -
      softThreshold (lam / (2 * (2 : ℝ) ^ n)) (spexFourier f k)) ^ 2 :=
    mul_nonneg ha.le (sq_nonneg _)
  linarith
/-- Uniqueness of `lassoMinimizer`: for $\lambda \ge 0$, `lassoObjective f lam Fhat` attains the
minimum value iff `Fhat = lassoMinimizer f lam`. -/
theorem lassoObjective_eq_lassoMinimizer_iff {n : ℕ} (f : F2[n] → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (Fhat : F2[n] → ℝ) :
    lassoObjective f lam Fhat = lassoObjective f lam (lassoMinimizer f lam) ↔
      Fhat = lassoMinimizer f lam := by
  refine ⟨fun hEq ↦ funext fun k ↦ ?_, fun hEq ↦ hEq ▸ rfl⟩
  have ha : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsum_eq : ∑ j : F2[n],
      (((2 : ℝ) ^ n * (spexFourier f j - Fhat j) ^ 2 + lam * |Fhat j|) -
        ((2 : ℝ) ^ n * (spexFourier f j - lassoMinimizer f lam j) ^ 2 +
          lam * |lassoMinimizer f lam j|)) = 0 := by
    rw [lassoObjective_eq_fourier, lassoObjective_eq_fourier] at hEq
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hle : ∀ j : F2[n], (2 : ℝ) ^ n * (Fhat j - lassoMinimizer f lam j) ^ 2 ≤
      ((2 : ℝ) ^ n * (spexFourier f j - Fhat j) ^ 2 + lam * |Fhat j|) -
        ((2 : ℝ) ^ n * (spexFourier f j - lassoMinimizer f lam j) ^ 2 +
          lam * |lassoMinimizer f lam j|) := fun j ↦
    sq_le_lasso_term ha hlam (spexFourier f j) (Fhat j)
  have hsq_sum : ∑ j : F2[n], (2 : ℝ) ^ n * (Fhat j - lassoMinimizer f lam j) ^ 2 ≤ 0 :=
    (Finset.sum_le_sum fun j _ ↦ hle j).trans_eq hsum_eq
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg ha.le (sq_nonneg _))).mp
    (le_antisymm hsq_sum (Finset.sum_nonneg fun j _ ↦ mul_nonneg ha.le (sq_nonneg _)))
    k (Finset.mem_univ k)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left ha.ne'))
/-- Set of Fourier frequencies $k \in \mathbb{F}_2^n$ of Hamming degree $|k| \le d$. -/
def lowDegreeFreqs (n d : ℕ) : Finset F2[n] := Finset.univ.filter fun k ↦ hammingNorm k ≤ d
@[simp, grind =] lemma mem_lowDegreeFreqs_iff {n d : ℕ} (k : F2[n]) :
    k ∈ lowDegreeFreqs n d ↔ hammingNorm k ≤ d := by simp [lowDegreeFreqs]
/-- Degree-bounded Fourier LASSO objective with parity characters $(-1)^{\langle m, k \rangle}$. -/
noncomputable def degreeLassoObjective {n : ℕ} (f : F2[n] → ℝ) (d : ℕ) (lam : ℝ)
    (Ftilde : F2[n] → ℝ) : ℝ :=
  (∑ m : F2[n], (f m - surrogateFun (lowDegreeFreqs n d) Ftilde m) ^ 2) +
    lam * ∑ k ∈ lowDegreeFreqs n d, |Ftilde k|
lemma degreeLassoObjective_def {n : ℕ} (f : F2[n] → ℝ) (d : ℕ) (lam : ℝ) (Ftilde : F2[n] → ℝ) :
    degreeLassoObjective f d lam Ftilde =
      (∑ m : F2[n], (f m - surrogateFun (lowDegreeFreqs n d) Ftilde m) ^ 2) +
        lam * ∑ k ∈ lowDegreeFreqs n d, |Ftilde k| := rfl
/-- Spectral decomposition of `degreeLassoObjective`. -/
theorem degreeLassoObjective_eq_fourier {n : ℕ} (f : F2[n] → ℝ) (d : ℕ) (lam : ℝ)
    (Ftilde : F2[n] → ℝ) :
    degreeLassoObjective f d lam Ftilde =
      (2 : ℝ) ^ n * ((∑ k ∈ lowDegreeFreqs n d, (spexFourier f k - Ftilde k) ^ 2) +
        ∑ k ∈ (lowDegreeFreqs n d)ᶜ, (spexFourier f k) ^ 2) +
          lam * ∑ k ∈ lowDegreeFreqs n d, |Ftilde k| := by
  rw [degreeLassoObjective_def, sum_sq_sub_surrogateFun]
/-- Closed-form low-degree soft-thresholding minimizer of `degreeLassoObjective`. -/
noncomputable def degreeLassoMinimizer {n : ℕ} (f : F2[n] → ℝ) (d : ℕ) (lam : ℝ)
    (k : F2[n]) : ℝ :=
  if k ∈ lowDegreeFreqs n d then lassoMinimizer f lam k else 0
/-- Global optimality of `degreeLassoMinimizer` for `degreeLassoObjective` when $\lambda \ge 0$. -/
theorem degreeLassoObjective_degreeLassoMinimizer_le {n : ℕ} (f : F2[n] → ℝ) (d : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (Ftilde : F2[n] → ℝ) :
    degreeLassoObjective f d lam (degreeLassoMinimizer f d lam) ≤
      degreeLassoObjective f d lam Ftilde := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [degreeLassoObjective_eq_fourier, degreeLassoObjective_eq_fourier]
  suffices h : (∑ k ∈ lowDegreeFreqs n d,
      ((2 : ℝ) ^ n * (spexFourier f k - degreeLassoMinimizer f d lam k) ^ 2 +
        lam * |degreeLassoMinimizer f d lam k|)) ≤
      ∑ k ∈ lowDegreeFreqs n d,
        ((2 : ℝ) ^ n * (spexFourier f k - Ftilde k) ^ 2 + lam * |Ftilde k|) by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum] at h
    linarith
  refine Finset.sum_le_sum fun k hk ↦ ?_
  simp only [degreeLassoMinimizer, hk, ↓reduceIte, lassoMinimizer]
  have h := sq_le_lasso_term ha hlam (spexFourier f k) (Ftilde k)
  have hsq : 0 ≤ (2 : ℝ) ^ n * (Ftilde k -
      softThreshold (lam / (2 * (2 : ℝ) ^ n)) (spexFourier f k)) ^ 2 :=
    mul_nonneg ha.le (sq_nonneg _)
  linarith
/-- Uniqueness of `degreeLassoMinimizer` on `lowDegreeFreqs n d` for $\lambda \ge 0$. -/
theorem degreeLassoObjective_eq_degreeLassoMinimizer_iff {n : ℕ} (f : F2[n] → ℝ) (d : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (Ftilde : F2[n] → ℝ) :
    degreeLassoObjective f d lam Ftilde =
        degreeLassoObjective f d lam (degreeLassoMinimizer f d lam) ↔
      ∀ k ∈ lowDegreeFreqs n d, Ftilde k = lassoMinimizer f lam k := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨fun hEq k hk ↦ ?_, fun hEq ↦ ?_⟩
  · have hsum_eq : ∑ j ∈ lowDegreeFreqs n d,
        (((2 : ℝ) ^ n * (spexFourier f j - Ftilde j) ^ 2 + lam * |Ftilde j|) -
          ((2 : ℝ) ^ n * (spexFourier f j - lassoMinimizer f lam j) ^ 2 +
            lam * |lassoMinimizer f lam j|)) = 0 := by
      rw [degreeLassoObjective_eq_fourier, degreeLassoObjective_eq_fourier] at hEq
      have h1 : ∑ j ∈ lowDegreeFreqs n d,
          (spexFourier f j - degreeLassoMinimizer f d lam j) ^ 2 =
          ∑ j ∈ lowDegreeFreqs n d, (spexFourier f j - lassoMinimizer f lam j) ^ 2 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [degreeLassoMinimizer, hj]
      have h2 : ∑ j ∈ lowDegreeFreqs n d, |degreeLassoMinimizer f d lam j| =
          ∑ j ∈ lowDegreeFreqs n d, |lassoMinimizer f lam j| :=
        Finset.sum_congr rfl fun j hj ↦ by simp [degreeLassoMinimizer, hj]
      rw [h1, h2] at hEq
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    have hle : ∀ j ∈ lowDegreeFreqs n d,
        (2 : ℝ) ^ n * (Ftilde j - lassoMinimizer f lam j) ^ 2 ≤
          ((2 : ℝ) ^ n * (spexFourier f j - Ftilde j) ^ 2 + lam * |Ftilde j|) -
            ((2 : ℝ) ^ n * (spexFourier f j - lassoMinimizer f lam j) ^ 2 +
              lam * |lassoMinimizer f lam j|) := fun j _ ↦
      sq_le_lasso_term ha hlam (spexFourier f j) (Ftilde j)
    have hsq_sum : ∑ j ∈ lowDegreeFreqs n d,
        (2 : ℝ) ^ n * (Ftilde j - lassoMinimizer f lam j) ^ 2 ≤ 0 :=
      (Finset.sum_le_sum hle).trans_eq hsum_eq
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg ha.le (sq_nonneg _))).mp
      (le_antisymm hsq_sum (Finset.sum_nonneg fun j _ ↦ mul_nonneg ha.le (sq_nonneg _))) k hk
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left ha.ne'))
  · rw [degreeLassoObjective_eq_fourier, degreeLassoObjective_eq_fourier]
    have h1 : ∑ j ∈ lowDegreeFreqs n d, (spexFourier f j - Ftilde j) ^ 2 =
        ∑ j ∈ lowDegreeFreqs n d, (spexFourier f j - degreeLassoMinimizer f d lam j) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by simp [degreeLassoMinimizer, hj, hEq j hj]
    have h2 : ∑ j ∈ lowDegreeFreqs n d, |Ftilde j| =
        ∑ j ∈ lowDegreeFreqs n d, |degreeLassoMinimizer f d lam j| :=
      Finset.sum_congr rfl fun j hj ↦ by simp [degreeLassoMinimizer, hj, hEq j hj]
    rw [h1, h2]
/-- On $n = 3$ features, for the degree-1 parity function $f = \chi_{e_0}$ ($e_0 = (1, 0, 0)$),
$d = 1$, and $\lambda = 1$, omitting the parity character $(-1)^{\langle m, k \rangle}$ from the
degree-bounded LASSO objective forces every minimizer to satisfy $\tilde{F}(e_0) = 0$, whereas
`degreeLassoMinimizer` recovers $\tilde{F}(e_0) = 15 / 16$. -/
theorem unmodulatedDegreeLassoObjective_fin3_counterexample :
    let e₀ : F2[3] := ![1, 0, 0]
    let f : F2[3] → ℝ := parityBasis e₀
    let unmodObj : (F2[3] → ℝ) → ℝ := fun Ftilde ↦
      (∑ m : F2[3], (f m - ∑ k ∈ lowDegreeFreqs 3 1, Ftilde k) ^ 2) +
        1 * ∑ k ∈ lowDegreeFreqs 3 1, |Ftilde k|
    degreeLassoMinimizer f 1 1 e₀ = 15 / 16 ∧
      ∀ Ftilde : F2[3] → ℝ,
        (∀ G : F2[3] → ℝ, unmodObj Ftilde ≤ unmodObj G) → Ftilde e₀ = 0 := by
  intro e₀ f unmodObj
  have he₀_deg : e₀ ∈ lowDegreeFreqs 3 1 := by
    rw [mem_lowDegreeFreqs_iff]
    change (Finset.univ.filter fun i : Fin 3 ↦ (![1, 0, 0] : F2[3]) i ≠ 0).card ≤ 1
    decide
  have hdeg_min : degreeLassoMinimizer f 1 1 e₀ = 15 / 16 := by
    simp only [degreeLassoMinimizer, he₀_deg, ↓reduceIte, lassoMinimizer, f,
      spexFourier_parityBasis, softThreshold_def]
    norm_num
  refine ⟨hdeg_min, fun Ftilde hmin ↦ ?_⟩
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have hsum_f : ∑ m : F2[3], f m = 0 := by
    have h0 := spexFourier_parityBasis e₀ (0 : F2[3])
    rw [ite_eq_right_iff.mpr fun h ↦ (he₀_ne.symm h).elim, spexFourier_def] at h0
    simp only [zero_dotProduct, BooleanFunction.zmod2Sign_zero, one_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hsum_sq : ∑ m : F2[3], (f m) ^ 2 = 8 := by
    have h1 := sum_parityBasis_mul e₀ e₀
    simp only [↓reduceIte, f, sq] at h1 ⊢
    linarith
  have hexpand : ∀ G : F2[3] → ℝ, unmodObj G =
      8 + 8 * (∑ k ∈ lowDegreeFreqs 3 1, G k) ^ 2 + ∑ k ∈ lowDegreeFreqs 3 1, |G k| := fun G ↦ by
    set S := ∑ k ∈ lowDegreeFreqs 3 1, G k
    have hsq : ∑ m : F2[3], (f m - S) ^ 2 =
        (∑ m : F2[3], (f m) ^ 2) - 2 * S * (∑ m : F2[3], f m) + ∑ _m : F2[3], S ^ 2 :=
      (Finset.sum_congr rfl fun m _ ↦
        show (f m - S) ^ 2 = (f m) ^ 2 - 2 * S * f m + S ^ 2 by ring).trans
        (by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum])
    have hcard : (∑ _m : F2[3], S ^ 2) = 8 * S ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      norm_num [nsmul_eq_mul]
    dsimp only [unmodObj]; rw [hsq, hsum_sq, hsum_f, hcard]; ring
  have hle0 := hmin 0
  rw [hexpand Ftilde, hexpand 0] at hle0
  simp only [Pi.zero_apply, Finset.sum_const_zero, abs_zero] at hle0
  have hsq_nn : 0 ≤ 8 * (∑ k ∈ lowDegreeFreqs 3 1, Ftilde k) ^ 2 := by positivity
  have habs_le : ∑ k ∈ lowDegreeFreqs 3 1, |Ftilde k| ≤ 0 := by linarith
  have habs_zero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
    (le_antisymm habs_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) e₀ he₀_deg
  exact abs_eq_zero.mp habs_zero

/-! ### Aliasing, Shift Modulation, Combined BCH Masking, and Bipartite Factor Graph -/
/-- Aliasing hash bin $\{k \in \mathbb{F}_2^n \mid M k = j\}$ for
$M \in \mathbb{F}_2^{b \times n}$. -/
def aliasBin {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2)) (j : F2[b]) : Finset F2[n] :=
  Finset.univ.filter fun k ↦ M.mulVec k = j
lemma aliasBin_def {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2)) (j : F2[b]) :
    aliasBin M j = Finset.univ.filter fun k ↦ M.mulVec k = j := rfl
@[simp, grind =] lemma mem_aliasBin_iff {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2))
    (j : F2[b]) (k : F2[n]) : k ∈ aliasBin M j ↔ M.mulVec k = j := by simp [aliasBin_def]
private lemma dotProduct_transpose_mulVec {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2))
    (ℓ : F2[b]) (k : F2[n]) : dotProduct (M.transpose.mulVec ℓ) k = dotProduct ℓ (M.mulVec k) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma apply_transpose_mulVec_eq_spexInverseFourier {b n : ℕ}
    (M : Matrix (Fin b) (Fin n) (ZMod 2)) (f : F2[n] → ℝ) (ℓ : F2[b]) :
    f (M.transpose.mulVec ℓ) =
      spexInverseFourier (fun j ↦ ∑ k ∈ aliasBin M j, spexFourier f k) ℓ := by
  conv_lhs => rw [← spexInverseFourier_spexFourier f (M.transpose.mulVec ℓ)]
  rw [spexInverseFourier_def, spexInverseFourier_def]
  simp_rw [dotProduct_transpose_mulVec, Finset.mul_sum, aliasBin_def]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := M.mulVec) (fun k _ ↦ Finset.mem_univ _)
    (fun k ↦ BooleanFunction.zmod2Sign (dotProduct ℓ (M.mulVec k)) * spexFourier f k)
  rw [← hfib]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ by
    rw [(Finset.mem_filter.mp hk).2]
/-- Two-way aliasing (coefficient collapse) characterization: $u(\ell) = f(M^\top \ell)$ for all
$\ell \in \mathbb{F}_2^b$ iff $U(j) = \sum_{M k = j} F(k)$ for all $j \in \mathbb{F}_2^b$. -/
theorem aliasing_property_iff {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2))
    (f : F2[n] → ℝ) (u : F2[b] → ℝ) :
    (∀ ℓ : F2[b], u ℓ = f (M.transpose.mulVec ℓ)) ↔
      (∀ j : F2[b], spexFourier u j = ∑ k ∈ aliasBin M j, spexFourier f k) := by
  let G : F2[b] → ℝ := fun j ↦ ∑ k ∈ aliasBin M j, spexFourier f k
  refine ⟨fun hu j ↦ ?_, fun hU ℓ ↦ ?_⟩
  · rw [show u = spexInverseFourier G from
      funext fun ℓ ↦ (hu ℓ).trans (apply_transpose_mulVec_eq_spexInverseFourier M f ℓ),
      spexFourier_spexInverseFourier]
  · rw [← spexInverseFourier_spexFourier u ℓ, show spexFourier u = G from funext hU,
      ← apply_transpose_mulVec_eq_spexInverseFourier M f ℓ]
/-- Two-way shift modulation characterization: $f_p(m) = f(m + p)$ for all $m \in \mathbb{F}_2^n$
iff $F_p(k) = (-1)^{\langle p, k \rangle} F(k)$ for all $k \in \mathbb{F}_2^n$. -/
theorem shift_property_iff {n : ℕ} (p : F2[n]) (f fp : F2[n] → ℝ) :
    (∀ m : F2[n], fp m = f (m + p)) ↔
      (∀ k : F2[n],
        spexFourier fp k = BooleanFunction.zmod2Sign (dotProduct p k) * spexFourier f k) := by
  let G : F2[n] → ℝ := fun k ↦ BooleanFunction.zmod2Sign (dotProduct p k) * spexFourier f k
  have hshift : ∀ m : F2[n], f (m + p) = spexInverseFourier G m := fun m ↦ by
    conv_lhs => rw [← spexInverseFourier_spexFourier f (m + p)]
    rw [spexInverseFourier_def, spexInverseFourier_def]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [add_dotProduct, BooleanFunction.zmod2Sign_add, mul_assoc]
  refine ⟨fun hfp k ↦ ?_, fun hFp m ↦ ?_⟩
  · rw [show fp = spexInverseFourier G from funext fun m ↦ (hfp m).trans (hshift m),
      spexFourier_spexInverseFourier]
  · rw [← spexInverseFourier_spexFourier fp m, show spexFourier fp = G from funext hFp, ← hshift m]
/-- Subsampled and shifted value function $u(\ell) = f(M^\top \ell + p)$ on $\mathbb{F}_2^b$. -/
def subsampledFun {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2)) (p : F2[n]) (f : F2[n] → ℝ)
    (ℓ : F2[b]) : ℝ := f (M.transpose.mulVec ℓ + p)
lemma subsampledFun_def {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2)) (p : F2[n])
    (f : F2[n] → ℝ) (ℓ : F2[b]) : subsampledFun M p f ℓ = f (M.transpose.mulVec ℓ + p) := rfl
/-- Combined aliasing and shift identity:
$U(j) = \sum_{M k = j} (-1)^{\langle p, k \rangle} F(k)$. -/
theorem spexFourier_subsampledFun {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2)) (p : F2[n])
    (f : F2[n] → ℝ) (j : F2[b]) :
    spexFourier (subsampledFun M p f) j =
      ∑ k ∈ aliasBin M j, BooleanFunction.zmod2Sign (dotProduct p k) * spexFourier f k := by
  rw [(aliasing_property_iff M (fun m ↦ f (m + p)) (subsampledFun M p f)).mp (fun _ ↦ rfl) j]
  exact Finset.sum_congr rfl fun k _ ↦
    (shift_property_iff p f (fun m ↦ f (m + p))).mp (fun _ ↦ rfl) k
/-- Unmodulated zero-shift Fourier observation $U_{c, 0}(j)$ for linear hash matrix $M$. -/
noncomputable def unmodulatedObs {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2)) (f : F2[n] → ℝ)
    (j : F2[b]) : ℝ := spexFourier (subsampledFun M 0 f) j
lemma unmodulatedObs_def {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2)) (f : F2[n] → ℝ)
    (j : F2[b]) : unmodulatedObs M f j = spexFourier (subsampledFun M 0 f) j := rfl
/-- Zero-shift observation identity $U_{c, 0}(j) = \sum_{M k = j} F(k)$. -/
theorem unmodulatedObs_eq_sum {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2)) (f : F2[n] → ℝ)
    (j : F2[b]) : unmodulatedObs M f j = ∑ k ∈ aliasBin M j, spexFourier f k := by
  rw [unmodulatedObs_def, spexFourier_subsampledFun]; simp
/-- BCH parity signature $(-1)^{P k} \in \{\pm 1\}^p$ of $k \in \mathbb{F}_2^n$. -/
def bchSignature {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2)) (k : F2[n]) (i : Fin p) : ℝ :=
  BooleanFunction.zmod2Sign ((P.mulVec k) i)
lemma bchSignature_def {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2)) (k : F2[n]) (i : Fin p) :
    bchSignature P k i = BooleanFunction.zmod2Sign ((P.mulVec k) i) := rfl
@[simp, grind =] lemma bchSignature_mul_self {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (k : F2[n]) (i : Fin p) : bchSignature P k i * bchSignature P k i = 1 :=
  BooleanFunction.zmod2Sign_mul_self _
@[simp, grind =] lemma bchSignature_sq {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (k : F2[n]) (i : Fin p) : bchSignature P k i ^ 2 = 1 := by rw [sq, bchSignature_mul_self]
lemma bchSignature_eq_zmod2Sign_dotProduct_row {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2))
    (k : F2[n]) (i : Fin p) :
    bchSignature P k i = BooleanFunction.zmod2Sign (dotProduct (P.row i) k) := rfl
lemma bchSignature_add {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2)) (k₁ k₂ : F2[n])
    (i : Fin p) : bchSignature P (k₁ + k₂) i = bchSignature P k₁ i * bchSignature P k₂ i := by
  rw [bchSignature_def, Matrix.mulVec_add, Pi.add_apply, BooleanFunction.zmod2Sign_add,
    ← bchSignature_def, ← bchSignature_def]
/-- Modulated factor-node Fourier observation $U_{c, i}(j)$ shifted by row $i$ of $P$. -/
noncomputable def factorNodeObs {b p n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) (f : F2[n] → ℝ) (j : F2[b]) (i : Fin p) : ℝ :=
  spexFourier (subsampledFun M (P.row i) f) j
lemma factorNodeObs_def {b p n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) (f : F2[n] → ℝ) (j : F2[b]) (i : Fin p) :
    factorNodeObs M P f j i = spexFourier (subsampledFun M (P.row i) f) j := rfl
/-- Vectorized factor-node observation expansion $U_c(j)_i = \sum_{M k = j} (-1)^{(P k)_i} F(k)$. -/
theorem factorNodeObs_eq_sum {b p n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) (f : F2[n] → ℝ) (j : F2[b]) (i : Fin p) :
    factorNodeObs M P f j i = ∑ k ∈ aliasBin M j, bchSignature P k i * spexFourier f k := by
  rw [factorNodeObs_def, spexFourier_subsampledFun]; rfl
/-- Exact singleton recovery for `unmodulatedObs` when $k_0$ is the sole active frequency in
bin $j$. -/
theorem unmodulatedObs_eq_of_singleton {b n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2))
    (f : F2[n] → ℝ) (j : F2[b]) {k₀ : F2[n]} (hk₀ : k₀ ∈ aliasBin M j)
    (hsingle : ∀ k ∈ aliasBin M j, k ≠ k₀ → spexFourier f k = 0) :
    unmodulatedObs M f j = spexFourier f k₀ := by
  rw [unmodulatedObs_eq_sum]
  exact Finset.sum_eq_single k₀ (fun k hk hne ↦ hsingle k hk hne) (fun hnot ↦ absurd hk₀ hnot)
/-- Exact singleton recovery for `factorNodeObs` when $k_0$ is the sole active frequency in
bin $j$. -/
theorem factorNodeObs_eq_of_singleton {b p n : ℕ} (M : Matrix (Fin b) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) (f : F2[n] → ℝ) (j : F2[b]) (i : Fin p) {k₀ : F2[n]}
    (hk₀ : k₀ ∈ aliasBin M j) (hsingle : ∀ k ∈ aliasBin M j, k ≠ k₀ → spexFourier f k = 0) :
    factorNodeObs M P f j i = bchSignature P k₀ i * spexFourier f k₀ := by
  rw [factorNodeObs_eq_sum]
  exact Finset.sum_eq_single k₀ (fun k hk hne ↦ by rw [hsingle k hk hne, mul_zero])
    (fun hnot ↦ absurd hk₀ hnot)
/-- Incidence predicate of the SPEX bipartite factor-variable graph: $M_c k = j$. -/
def inBipartiteFactorGraph {C b n : ℕ} (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2))
    (c : Fin C) (j : F2[b]) (k : F2[n]) : Prop := (M c).mulVec k = j
/-- Decidability of `inBipartiteFactorGraph`. -/
instance instDecidableInBipartiteFactorGraph {C b n : ℕ}
    (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2)) (c : Fin C) (j : F2[b]) (k : F2[n]) :
    Decidable (inBipartiteFactorGraph M c j k) := inferInstanceAs (Decidable ((M c).mulVec k = j))
@[simp, grind =] lemma inBipartiteFactorGraph_iff {C b n : ℕ}
    (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2)) (c : Fin C) (j : F2[b]) (k : F2[n]) :
    inBipartiteFactorGraph M c j k ↔ (M c).mulVec k = j := Iff.rfl
lemma inBipartiteFactorGraph_iff_mem_aliasBin {C b n : ℕ}
    (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2)) (c : Fin C) (j : F2[b]) (k : F2[n]) :
    inBipartiteFactorGraph M c j k ↔ k ∈ aliasBin (M c) j := by simp
/-- Every variable node $k \in \mathbb{F}_2^n$ has exact degree $C$ across the $C \cdot 2^b$ factor
nodes $(c, j)$. -/
theorem card_factorNeighbors_eq {C b n : ℕ} (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2))
    (k : F2[n]) :
    (Finset.univ.filter fun cj : Fin C × F2[b] ↦
        inBipartiteFactorGraph M cj.1 cj.2 k).card = C := by
  have himg : (Finset.univ.filter fun cj : Fin C × F2[b] ↦ inBipartiteFactorGraph M cj.1 cj.2 k) =
      Finset.univ.image (fun c : Fin C ↦ (c, (M c).mulVec k)) := by ext ⟨c, j⟩; simp [eq_comm]
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_fin]
/-- Combined shift vector table $[0, p_1, \dots, p_p]$ indexed by $\mathrm{Fin}(p + 1)$. -/
def spexShiftVec {p n : ℕ} (P : Matrix (Fin p) (Fin n) (ZMod 2)) : Fin (p + 1) → F2[n] :=
  Fin.cases 0 (fun i ↦ P.row i)
/-- Set of unique masking patterns $M_c^\top \ell + p_i$ queried across $C$ codes and $p + 1$
shifts. -/
def spexQueryMasks {C b p n : ℕ} (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) : Finset F2[n] :=
  Finset.univ.image fun q : Fin C × Fin (p + 1) × F2[b] ↦
    (M q.1).transpose.mulVec q.2.2 + spexShiftVec P q.2.1
lemma mem_spexQueryMasks_zero {C b p n : ℕ} (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) (c : Fin C) (ℓ : F2[b]) :
    (M c).transpose.mulVec ℓ + 0 ∈ spexQueryMasks M P :=
  Finset.mem_image.mpr ⟨(c, 0, ℓ), Finset.mem_univ _, by simp [spexShiftVec]⟩
lemma mem_spexQueryMasks_row {C b p n : ℕ} (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) (c : Fin C) (i : Fin p) (ℓ : F2[b]) :
    (M c).transpose.mulVec ℓ + P.row i ∈ spexQueryMasks M P :=
  Finset.mem_image.mpr ⟨(c, i.succ, ℓ), Finset.mem_univ _, by simp [spexShiftVec]⟩
/-- The total number of unique masking patterns queried by SPEX is at most $C (p + 1) 2^b$. -/
theorem card_spexQueryMasks_le {C b p n : ℕ} (M : Fin C → Matrix (Fin b) (Fin n) (ZMod 2))
    (P : Matrix (Fin p) (Fin n) (ZMod 2)) : (spexQueryMasks M P).card ≤ C * (p + 1) * 2 ^ b :=
  Finset.card_image_le.trans (by simp [ZMod.card, Nat.mul_assoc])
/-- For $m \ge 2$, a primitive BCH blocklength $n_c = 2^m - 1$ satisfies
$\lceil \log_2(2^m - 1) \rceil = m$. -/
theorem clog_two_pow_sub_one {m : ℕ} (hm : 2 ≤ m) : Nat.clog 2 (2 ^ m - 1) = m := by
  refine le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.sub_le _ _)) ?_
  have hlt : m - 1 < Nat.clog 2 (2 ^ m - 1) := by
    rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    have hpow : 2 ≤ 2 ^ (m - 1) :=
      by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m - 1 by omega)
    have hm_eq : 2 ^ m = 2 ^ (m - 1) * 2 := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.pow_succ]
    omega
  omega

/-! ### Explanation Evaluation Metrics: Faithfulness $R^2$, Top-$r$ Removal, and Recovery@$r$ -/
/-- Empirical mean $\bar{f} = 2^{-n} \sum_{m \in \mathbb{F}_2^n} f(m)$ over all binary masks. -/
noncomputable def maskMean {n : ℕ} (f : F2[n] → ℝ) : ℝ := ((2 : ℝ) ^ n)⁻¹ * ∑ m : F2[n], f m
@[simp, grind =] lemma spexFourier_zero_eq_maskMean {n : ℕ} (f : F2[n] → ℝ) :
    spexFourier f 0 = maskMean f := by simp [spexFourier_def, maskMean]
/-- Parseval variance identity $\sum_{m} (f(m) - \bar{f})^2 = 2^n \sum_{k \ne 0} F(k)^2$. -/
theorem sum_sq_sub_maskMean_eq_fourier {n : ℕ} (f : F2[n] → ℝ) :
    ∑ m : F2[n], (f m - maskMean f) ^ 2 =
      (2 : ℝ) ^ n * ∑ k ∈ Finset.univ.erase 0, (spexFourier f k) ^ 2 := by
  rw [sum_sq_sub_eq_two_pow_mul_sum_spexFourier_sq f (fun _ : F2[n] ↦ maskMean f)]; congr 1
  have h0 : (spexFourier f 0 - spexFourier (fun _ : F2[n] ↦ maskMean f) 0) ^ 2 = 0 := by
    rw [spexFourier_const]; simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F2[n])), h0, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [spexFourier_const]; split_ifs with hk0
  · exact absurd hk0 (Finset.ne_of_mem_erase hk)
  · rw [sub_zero]
/-- Faithfulness coefficient of determination
$R^2 = 1 - \frac{\sum_m (\hat{f}(m) - f(m))^2}{\sum_m (f(m) - \bar{f})^2}$. -/
noncomputable def faithfulnessR2 {n : ℕ} (f fhat : F2[n] → ℝ) : ℝ :=
  1 - (∑ m : F2[n], (fhat m - f m) ^ 2) / (∑ m : F2[n], (f m - maskMean f) ^ 2)
lemma faithfulnessR2_def {n : ℕ} (f fhat : F2[n] → ℝ) :
    faithfulnessR2 f fhat =
      1 - (∑ m : F2[n], (fhat m - f m) ^ 2) / (∑ m : F2[n], (f m - maskMean f) ^ 2) := rfl
/-- Fourier Parseval expression for `faithfulnessR2` via spectral residuals and variance energy. -/
theorem faithfulnessR2_eq_fourier {n : ℕ} (f fhat : F2[n] → ℝ) :
    faithfulnessR2 f fhat =
      1 - (∑ k : F2[n], (spexFourier fhat k - spexFourier f k) ^ 2) /
        (∑ k ∈ Finset.univ.erase 0, (spexFourier f k) ^ 2) := by
  rw [faithfulnessR2_def, sum_sq_sub_eq_two_pow_mul_sum_spexFourier_sq,
    sum_sq_sub_maskMean_eq_fourier, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
/-- For any value function $f$ with nonzero variance, `faithfulnessR2 f fhat ≤ 1`. -/
theorem faithfulnessR2_le_one {n : ℕ} (f fhat : F2[n] → ℝ)
    (hvar : ∑ m : F2[n], (f m - maskMean f) ^ 2 ≠ 0) : faithfulnessR2 f fhat ≤ 1 := by
  have hpos : 0 < ∑ m : F2[n], (f m - maskMean f) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hvar.symm
  have hdiv : 0 ≤ (∑ m : F2[n], (fhat m - f m) ^ 2) / (∑ m : F2[n], (f m - maskMean f) ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hpos.le
  linarith [faithfulnessR2_def f fhat]
/-- For $f$ with nonzero variance, `faithfulnessR2 f fhat = 1` iff $\hat{f} = f$. -/
theorem faithfulnessR2_eq_one_iff {n : ℕ} (f fhat : F2[n] → ℝ)
    (hvar : ∑ m : F2[n], (f m - maskMean f) ^ 2 ≠ 0) : faithfulnessR2 f fhat = 1 ↔ fhat = f := by
  rw [faithfulnessR2_def, sub_eq_self, div_eq_zero_iff]
  simp only [hvar, or_false, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero, funext_iff]
/-- Predicate characterizing a mask $m^* \in \mathbb{F}_2^n$ removing $r$ features ($|m^*| + r = n$)
that maximizes $|\hat{f}(\mathbf{1}) - \hat{f}(m)|$. -/
def IsTopRRemovalMask {n : ℕ} (fhat : F2[n] → ℝ) (r : ℕ) (mStar : F2[n]) : Prop :=
  hammingNorm mStar + r = n ∧
    ∀ m : F2[n], hammingNorm m + r = n → |fhat 1 - fhat m| ≤ |fhat 1 - fhat mStar|
/-- Existence of a maximizing top-$r$ removal mask whenever $r \le n$. -/
theorem exists_isTopRRemovalMask {n : ℕ} (fhat : F2[n] → ℝ) {r : ℕ} (hr : r ≤ n) :
    ∃ mStar : F2[n], IsTopRRemovalMask fhat r mStar := by
  let S : Finset F2[n] := Finset.univ.filter fun m ↦ hammingNorm m + r = n
  have hne : S.Nonempty :=
    ⟨(maskCoalitionEquiv n).symm (Finset.univ.map (Fin.castLEEmb (Nat.sub_le n r))),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Nat.sub_add_cancel hr]⟩⟩
  obtain ⟨mStar, hmStar, hmax⟩ := S.exists_max_image (fun m ↦ |fhat 1 - fhat m|) hne
  exact ⟨mStar, (Finset.mem_filter.mp hmStar).2,
    fun m hm ↦ hmax m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)⟩
/-- Chosen maximizing mask $m^* \in \arg\max_{|m| + r = n} |\hat{f}(\mathbf{1}) - \hat{f}(m)|$ for
$r \le n$ (defaulting to $\mathbf{1}$ if $r > n$). -/
noncomputable def topRRemovalMask {n : ℕ} (fhat : F2[n] → ℝ) (r : ℕ) : F2[n] :=
  if hr : r ≤ n then Classical.choose (exists_isTopRRemovalMask fhat hr) else 1
lemma isTopRRemovalMask_topRRemovalMask {n : ℕ} (fhat : F2[n] → ℝ) {r : ℕ} (hr : r ≤ n) :
    IsTopRRemovalMask fhat r (topRRemovalMask fhat r) := by
  rw [topRRemovalMask]; split_ifs; exact Classical.choose_spec (exists_isTopRRemovalMask fhat hr)
/-- Top-$r$ feature removal metric
$\mathrm{Rem}(r) = |f(\mathbf{1}) - f(m^*)| / |f(\mathbf{1})|$. -/
noncomputable def removalScore {n : ℕ} (f fhat : F2[n] → ℝ) (r : ℕ) : ℝ :=
  |f 1 - f (topRRemovalMask fhat r)| / |f 1|
lemma removalScore_def {n : ℕ} (f fhat : F2[n] → ℝ) (r : ℕ) :
    removalScore f fhat r = |f 1 - f (topRRemovalMask fhat r)| / |f 1| := rfl
lemma removalScore_nonneg {n : ℕ} (f fhat : F2[n] → ℝ) (r : ℕ) : 0 ≤ removalScore f fhat r :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)
/-- Removing zero features ($r = 0$) yields `removalScore f fhat 0 = 0`. -/
@[simp, grind =] theorem removalScore_zero {n : ℕ} (f fhat : F2[n] → ℝ) :
    removalScore f fhat 0 = 0 := by
  have hm := (isTopRRemovalMask_topRRemovalMask fhat (Nat.zero_le n)).1
  have hcard : (maskCoalitionEquiv n (topRRemovalMask fhat 0)).card = n := by
    rw [card_maskCoalitionEquiv]; omega
  have hone : topRRemovalMask fhat 0 = 1 :=
    (maskCoalitionEquiv n).injective
      ((Finset.eq_univ_of_card _ (by simpa using hcard)).trans (maskCoalitionEquiv_one n).symm)
  simp [removalScore_def, hone]
/-- Under an exact surrogate ($\hat{f} = f$) with $f(\mathbf{1}) \ne 0$ and $r \le n$,
`removalScore f f r` upper-bounds $|f(\mathbf{1}) - f(m)| / |f(\mathbf{1})|$ over $|m| = n - r$. -/
theorem le_removalScore_self {n : ℕ} (f : F2[n] → ℝ) {r : ℕ} (hr : r ≤ n) (hf1 : f 1 ≠ 0)
    {m : F2[n]} (hm : hammingNorm m = n - r) : |f 1 - f m| / |f 1| ≤ removalScore f f r := by
  rw [removalScore_def, div_le_div_iff_of_pos_right (abs_pos.mpr hf1)]
  exact (isTopRRemovalMask_topRRemovalMask f hr).2 m (by omega)
/-- Human-annotation interaction recovery score
$\mathrm{Recovery}@r = \frac{1}{r} \sum_{i=1}^r \frac{|S^* \cap S_i|}{|S_i|}$. -/
noncomputable def recoveryAtR {n r : ℕ} (Sstar : Finset (Fin n)) (S : Fin r → Finset (Fin n)) : ℝ :=
  (r : ℝ)⁻¹ * ∑ i : Fin r, ((Sstar ∩ S i).card : ℝ) / ((S i).card : ℝ)
lemma recoveryAtR_def {n r : ℕ} (Sstar : Finset (Fin n)) (S : Fin r → Finset (Fin n)) :
    recoveryAtR Sstar S = (r : ℝ)⁻¹ * ∑ i : Fin r, ((Sstar ∩ S i).card : ℝ) / ((S i).card : ℝ) :=
  rfl
/-- `recoveryAtR` is always non-negative. -/
theorem recoveryAtR_nonneg {n r : ℕ} (Sstar : Finset (Fin n)) (S : Fin r → Finset (Fin n)) :
    0 ≤ recoveryAtR Sstar S :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
/-- For $r > 0$ and nonempty interactions $S_i$, `recoveryAtR Sstar S ≤ 1`. -/
theorem recoveryAtR_le_one {n r : ℕ} (Sstar : Finset (Fin n)) (S : Fin r → Finset (Fin n))
    (hr : 0 < r) (hS : ∀ i : Fin r, (S i).Nonempty) : recoveryAtR Sstar S ≤ 1 := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hterm : ∀ i : Fin r, ((Sstar ∩ S i).card : ℝ) / ((S i).card : ℝ) ≤ 1 := fun i ↦
    (div_le_one (Nat.cast_pos.mpr (hS i).card_pos)).mpr
      (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
  calc recoveryAtR Sstar S
      ≤ (r : ℝ)⁻¹ * ∑ _i : Fin r, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) (inv_nonneg.mpr hr'.le)
    _ = 1 := by simp [hr'.ne']
/-- For $r > 0$ and nonempty $S_i$, `recoveryAtR Sstar S = 1` iff $\forall i, S_i \subseteq S^*$. -/
theorem recoveryAtR_eq_one_iff {n r : ℕ} (Sstar : Finset (Fin n)) (S : Fin r → Finset (Fin n))
    (hr : 0 < r) (hS : ∀ i : Fin r, (S i).Nonempty) :
    recoveryAtR Sstar S = 1 ↔ ∀ i : Fin r, S i ⊆ Sstar := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hterm_le : ∀ i : Fin r, 0 ≤ 1 - ((Sstar ∩ S i).card : ℝ) / ((S i).card : ℝ) := fun i ↦ by
    have hle : ((Sstar ∩ S i).card : ℝ) / ((S i).card : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (hS i).card_pos)).mpr
        (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right))
    linarith
  have hrew : recoveryAtR Sstar S = 1 ↔
      ∑ i : Fin r, (1 - ((Sstar ∩ S i).card : ℝ) / ((S i).card : ℝ)) = 0 := by
    rw [recoveryAtR_def, inv_mul_eq_iff_eq_mul₀ hr'.ne', mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, sub_eq_zero, eq_comm]
  rw [hrew, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hterm_le i)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := (sub_eq_zero.mp (h i (Finset.mem_univ i))).symm
    have hpos : ((S i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS i).card_pos.ne'
    have hcard : (Sstar ∩ S i).card = (S i).card :=
      Nat.cast_injective ((div_eq_one_iff_eq hpos).mp hi)
    exact Finset.inter_eq_right.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard.ge)
  · rw [Finset.inter_eq_right.mpr (h i),
      div_self (Nat.cast_ne_zero.mpr (hS i).card_pos.ne'), sub_self]
/-- For $r > 0$ and nonempty interactions $S_i$, `recoveryAtR Sstar S = 0` iff every $S_i$ is
disjoint from $S^*$. -/
theorem recoveryAtR_eq_zero_iff {n r : ℕ} (Sstar : Finset (Fin n)) (S : Fin r → Finset (Fin n))
    (hr : 0 < r) (hS : ∀ i : Fin r, (S i).Nonempty) :
    recoveryAtR Sstar S = 0 ↔ ∀ i : Fin r, Disjoint Sstar (S i) := by
  have hr' : (r : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hr.ne')
  rw [recoveryAtR_def, mul_eq_zero, or_iff_right hr',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi := h i (Finset.mem_univ i)
    rw [div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr (hS i).card_pos.ne'),
      Nat.cast_eq_zero, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty] at hi
    exact hi
  · rw [Finset.disjoint_iff_inter_eq_empty.mp (h i), Finset.card_empty, Nat.cast_zero, zero_div]

end Papers.arxiv_2502_13870
