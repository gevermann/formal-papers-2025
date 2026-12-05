module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruyi Teng, Dan Wang, Wei Chen, Yulong Gao,
   "Quadratic Truncated Random Return in Distributional LQR: Positive Definiteness, Density, and
   Log-Concavity", arXiv:2510.23332, https://arxiv.org/abs/2510.23332. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_23332.PosDefScalarAndExample1
public import PaperLib.Analysis.Convex.LogConcave
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Convex Sublevel Sets, CDF Log-Concavity, and Vehicle-Steering Example

This module formalizes Section 3.3 and Section 4 (`Sec/main-results.tex:294-391`,
`Sec/example.tex:1-13`) of `arXiv:2510.23332v1`:

* **Sublevel-set geometry (`Coro:convexlevelset`)**: convexity, closedness, boundedness, and
  compactness of the sublevel set $\mathcal{L}_g = \{z \in \mathbb{R}^{Nn} \mid S(z) \le g\}$ of
  `quadReturnForm`.
* **Log-concavity of the CDF (`The:logconcave`)**: log-concavity of the CDF $F_N(g)$ of
  $G_N^K(x)$ when the stacked noise vector $Z$ (and in particular an i.i.d. disturbance family
  $w_0, \dots, w_{N-1}$) has a log-concave probability density, established via Prékopa–Leindler on
  $\mathbb{R} \times \mathbb{R}^{Nn}$, together with concavity of $\log F_N(g)$ on $\{F_N > 0\}$.
* **Vehicle-steering example (`Exam:exam4`)**: verification of $\|A_K\| < 1$, positive definiteness
  of the discounted Lyapunov solution $P$ and block Hessian $H_N$ for all $N$, and CDF
  log-concavity at $N = 20$ with $x = 0$, $\gamma = 0.6$, and $K = [-2.11,\ -2.56]$.

## Main declarations

* `Papers.arxiv_2510_23332.sublevelSet`,
  `Papers.arxiv_2510_23332.convexOn_quadReturnForm`,
  `Papers.arxiv_2510_23332.convex_sublevelSet`,
  `Papers.arxiv_2510_23332.isClosed_sublevelSet`,
  `Papers.arxiv_2510_23332.isBounded_sublevelSet`,
  `Papers.arxiv_2510_23332.isCompact_sublevelSet`.
* `Papers.arxiv_2510_23332.epigraphQuadSet`,
  `Papers.arxiv_2510_23332.convex_epigraphQuadSet`,
  `Papers.arxiv_2510_23332.isClosed_epigraphQuadSet`,
  `Papers.arxiv_2510_23332.measurableSet_epigraphQuadSet`,
  `Papers.arxiv_2510_23332.logConcave_ofReal_cdf_truncatedReturn`,
  `Papers.arxiv_2510_23332.logConcaveOn_cdf_truncatedReturn`,
  `Papers.arxiv_2510_23332.concaveOn_log_cdf_truncatedReturn`,
  `Papers.arxiv_2510_23332.logConcave_ofReal_of_real`,
  `Papers.arxiv_2510_23332.logConcave_cdf_truncatedReturn_ofReal`,
  `Papers.arxiv_2510_23332.logConcave_stackProd`,
  `Papers.arxiv_2510_23332.hasLaw_stackVec_of_iIndepFun`,
  `Papers.arxiv_2510_23332.logConcave_cdf_truncatedReturn_of_iIndepFun`.
* `Papers.arxiv_2510_23332.exam4A`, `Papers.arxiv_2510_23332.exam4B`,
  `Papers.arxiv_2510_23332.exam4Q`, `Papers.arxiv_2510_23332.exam4R`,
  `Papers.arxiv_2510_23332.exam4K`, `Papers.arxiv_2510_23332.exam4Gamma`,
  `Papers.arxiv_2510_23332.exam4X`, `Papers.arxiv_2510_23332.exam4P`,
  `Papers.arxiv_2510_23332.exam4_closedLoopMat_l2_opNorm_lt_one`,
  `Papers.arxiv_2510_23332.exam4_isLyapunovSol`,
  `Papers.arxiv_2510_23332.exam4P_posDef`,
  `Papers.arxiv_2510_23332.exam4_blockH_posDef`,
  `Papers.arxiv_2510_23332.exam4_logConcave_cdf`,
  `Papers.arxiv_2510_23332.exam4_logConcave_cdf_witness`.

## Source correspondence

* `Sec/main-results.tex:298-307` (`Coro:convexlevelset`): `sublevelSet`,
  `convexOn_quadReturnForm`, `convex_sublevelSet`, `isClosed_sublevelSet`,
  `isBounded_sublevelSet`, `isCompact_sublevelSet`.
* `Sec/main-results.tex:309-375` (`The:logconcave`): `epigraphQuadSet`,
  `convex_epigraphQuadSet`, `isClosed_epigraphQuadSet`, `measurableSet_epigraphQuadSet`,
  `logConcave_ofReal_cdf_truncatedReturn`, `logConcaveOn_cdf_truncatedReturn`,
  `concaveOn_log_cdf_truncatedReturn`, `logConcave_ofReal_of_real`,
  `logConcave_cdf_truncatedReturn_ofReal`, `logConcave_stackProd`,
  `hasLaw_stackVec_of_iIndepFun`, `logConcave_cdf_truncatedReturn_of_iIndepFun`.
* `Sec/example.tex:1-13` (`Exam:exam4`): `exam4A`, `exam4B`, `exam4Q`, `exam4R`, `exam4K`,
  `exam4Gamma`, `exam4X`, `exam4P`, `exam4_closedLoopMat_l2_opNorm_lt_one`,
  `exam4_isLyapunovSol`, `exam4P_posDef`, `exam4_blockH_posDef`, `exam4_logConcave_cdf`,
  `exam4_logConcave_cdf_witness`.

## Formalization Notes

* `Sec/example.tex:9` references `Sec/logconcave.pdf`, which is absent from the arXiv source
  tarball; the empirical second-derivative plot in Fig. 2 cannot be inspected, while all analytical
  claims for `Exam:exam4` (`‖A_K‖ < 1`, $P \succ 0$, $H_N \succ 0$ for all $N$, and CDF
  log-concavity at $N = 20$) hold unconditionally and are proved here.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_23332

section SublevelSets

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]

/-- Sublevel set $\mathcal{L}_g = \{z \in \mathbb{R}^{Nn} \mid S(z) \le g\}$ of the quadratic
return form `quadReturnForm` (`Coro:convexlevelset`). -/
def sublevelSet (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (g : ℝ) :
    Set ((Σ _ : Fin N, n) → ℝ) :=
  {z | quadReturnForm A B K P γ N x z ≤ g}

/-- Definitional formula for `sublevelSet`. -/
theorem sublevelSet_def (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (g : ℝ) :
    sublevelSet A B K P γ N x g = {z | quadReturnForm A B K P γ N x z ≤ g} := by
  unfold sublevelSet; rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp]
theorem mem_sublevelSet {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ}
    {P : Matrix n n ℝ} {γ : ℝ} {N : ℕ} {x : n → ℝ} {g : ℝ}
    {z : (Σ _ : Fin N, n) → ℝ} :
    z ∈ sublevelSet A B K P γ N x g ↔ quadReturnForm A B K P γ N x z ≤ g := by
  unfold sublevelSet; exact Iff.rfl

/-- When $H_N \succeq 0$, the quadratic return form `quadReturnForm` is convex on all of
$\mathbb{R}^{Nn}$ (`Coro:convexlevelset`). -/
theorem convexOn_quadReturnForm (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ)
    (hH : (blockH A B K P γ N).PosSemidef) :
    ConvexOn ℝ Set.univ (quadReturnForm A B K P γ N x) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  let H := blockH A B K P γ N
  let L := linearCoeff A B K P γ N x
  let c := constCoeff P x
  have hHsymm : Hᵀ = H := hH.isHermitian.isSymm.eq
  have hcross : z₂ ⬝ᵥ (H *ᵥ z₁) = z₁ ⬝ᵥ (H *ᵥ z₂) := by
    rw [dotProduct_comm]
    nth_rewrite 1 [← hHsymm]
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hquad_combo :
      (a • z₁ + b • z₂) ⬝ᵥ (H *ᵥ (a • z₁ + b • z₂)) =
        a ^ 2 * (z₁ ⬝ᵥ (H *ᵥ z₁)) + 2 * (a * b) * (z₁ ⬝ᵥ (H *ᵥ z₂)) +
          b ^ 2 * (z₂ ⬝ᵥ (H *ᵥ z₂)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, add_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hcross]
    ring
  have hquad_diff :
      (z₁ - z₂) ⬝ᵥ (H *ᵥ (z₁ - z₂)) =
        z₁ ⬝ᵥ (H *ᵥ z₁) - 2 * (z₁ ⬝ᵥ (H *ᵥ z₂)) + z₂ ⬝ᵥ (H *ᵥ z₂) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hcross]
    ring
  have hpara :
      a * (z₁ ⬝ᵥ (H *ᵥ z₁)) + b * (z₂ ⬝ᵥ (H *ᵥ z₂)) -
          (a • z₁ + b • z₂) ⬝ᵥ (H *ᵥ (a • z₁ + b • z₂)) =
        (a * b) * ((z₁ - z₂) ⬝ᵥ (H *ᵥ (z₁ - z₂))) := by
    rw [hquad_combo, hquad_diff]
    calc a * (z₁ ⬝ᵥ (H *ᵥ z₁)) + b * (z₂ ⬝ᵥ (H *ᵥ z₂)) -
          (a ^ 2 * (z₁ ⬝ᵥ (H *ᵥ z₁)) + 2 * (a * b) * (z₁ ⬝ᵥ (H *ᵥ z₂)) +
            b ^ 2 * (z₂ ⬝ᵥ (H *ᵥ z₂)))
        = a * (a + b) * (z₁ ⬝ᵥ (H *ᵥ z₁)) + b * (a + b) * (z₂ ⬝ᵥ (H *ᵥ z₂)) -
            (a ^ 2 * (z₁ ⬝ᵥ (H *ᵥ z₁)) + 2 * (a * b) * (z₁ ⬝ᵥ (H *ᵥ z₂)) +
              b ^ 2 * (z₂ ⬝ᵥ (H *ᵥ z₂))) := by rw [hab, mul_one, mul_one]
      _ = (a * b) * (z₁ ⬝ᵥ (H *ᵥ z₁) - 2 * (z₁ ⬝ᵥ (H *ᵥ z₂)) + z₂ ⬝ᵥ (H *ᵥ z₂)) := by ring
  have hnonneg :
      0 ≤ a * (z₁ ⬝ᵥ (H *ᵥ z₁)) + b * (z₂ ⬝ᵥ (H *ᵥ z₂)) -
        (a • z₁ + b • z₂) ⬝ᵥ (H *ᵥ (a • z₁ + b • z₂)) := by
    rw [hpara]
    refine mul_nonneg (mul_nonneg ha hb) ?_
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (z₁ - z₂)
  have hquad_le :
      (a • z₁ + b • z₂) ⬝ᵥ (H *ᵥ (a • z₁ + b • z₂)) ≤
        a * (z₁ ⬝ᵥ (H *ᵥ z₁)) + b * (z₂ ⬝ᵥ (H *ᵥ z₂)) :=
    sub_nonneg.mp hnonneg
  have hlin :
      2 * (L ⬝ᵥ (a • z₁ + b • z₂)) + c =
        a * (2 * (L ⬝ᵥ z₁) + c) + b * (2 * (L ⬝ᵥ z₂) + c) := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hc_id : c = (a + b) * c := by rw [hab, one_mul]
    nth_rewrite 1 [hc_id]
    ring
  change quadReturnForm A B K P γ N x (a • z₁ + b • z₂) ≤
    a * quadReturnForm A B K P γ N x z₁ + b * quadReturnForm A B K P γ N x z₂
  rw [quadReturnForm_def, quadReturnForm_def, quadReturnForm_def]
  dsimp only [H, L, c] at hquad_le hlin
  linarith

/-- The sublevel set `sublevelSet A B K P γ N x g` is convex whenever $H_N \succeq 0$
(`Coro:convexlevelset`). -/
theorem convex_sublevelSet (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (g : ℝ)
    (hH : (blockH A B K P γ N).PosSemidef) :
    Convex ℝ (sublevelSet A B K P γ N x g) := by
  have heq : sublevelSet A B K P γ N x g =
      {z | z ∈ Set.univ ∧ quadReturnForm A B K P γ N x z ≤ g} := by
    ext z; simp
  rw [heq]
  exact (convexOn_quadReturnForm A B K P γ N x hH).convex_le g

/-- The sublevel set `sublevelSet A B K P γ N x g` is closed for every $g \in \mathbb{R}$
(`Coro:convexlevelset`). -/
theorem isClosed_sublevelSet (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (g : ℝ) :
    IsClosed (sublevelSet A B K P γ N x g) := by
  have heq : sublevelSet A B K P γ N x g =
      (quadReturnForm A B K P γ N x) ⁻¹' Set.Iic g := by
    ext z; simp
  rw [heq]
  exact isClosed_Iic.preimage (continuous_quadReturnForm A B K P γ N x)

/-- The sublevel set `sublevelSet A B K P γ N x g` is bounded whenever $H_N \succ 0$
(`Coro:convexlevelset`). -/
theorem isBounded_sublevelSet (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (g : ℝ)
    (hH : (blockH A B K P γ N).PosDef) :
    Bornology.IsBounded (sublevelSet A B K P γ N x g) := by
  by_cases hne : Nonempty (Σ _ : Fin N, n)
  · have : Nonempty (Σ _ : Fin N, n) := hne
    let H := blockH A B K P γ N
    let L := linearCoeff A B K P γ N x
    let c := constCoeff P x
    let lamMin := hH.isHermitian.minEigenvalue
    have hlam : 0 < lamMin := hH.minEigenvalue_pos
    let Rsq : ℝ := (2 / lamMin) * (g - c + (2 / lamMin) * (L ⬝ᵥ L))
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt Rsq, fun z hz ↦ ?_⟩
    rw [mem_sublevelSet, quadReturnForm_def] at hz
    have hquad_lo : lamMin * (z ⬝ᵥ z) ≤ z ⬝ᵥ (H *ᵥ z) :=
      hH.isHermitian.minEigenvalue_mul_dotProduct_le z
    have hcomp_sq : ∀ i : Σ _ : Fin N, n,
        0 ≤ (lamMin / 2) * (z i * z i) + 2 * (L i * z i) + (2 / lamMin) * (L i * L i) := by
      intro i
      have hsq : 0 ≤ (lamMin / 2) * (z i + (2 / lamMin) * L i) ^ 2 :=
        mul_nonneg (half_pos hlam).le (sq_nonneg _)
      have hid : (lamMin / 2) * (z i + (2 / lamMin) * L i) ^ 2 =
          (lamMin / 2) * (z i * z i) + 2 * (L i * z i) + (2 / lamMin) * (L i * L i) := by
        field_simp [hlam.ne']
        ring
      rwa [← hid]
    have hsum_sq :
        0 ≤ (lamMin / 2) * (z ⬝ᵥ z) + 2 * (L ⬝ᵥ z) + (2 / lamMin) * (L ⬝ᵥ L) := by
      simpa only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib] using
        Finset.sum_nonneg fun i _ ↦ hcomp_sq i
    have hdot_le : z ⬝ᵥ z ≤ Rsq := by
      have hmul : (lamMin / 2) * (z ⬝ᵥ z) ≤ g - c + (2 / lamMin) * (L ⬝ᵥ L) := by
        change z ⬝ᵥ (H *ᵥ z) + 2 * (L ⬝ᵥ z) + c ≤ g at hz
        linarith
      have hpos : 0 < 2 / lamMin := div_pos zero_lt_two hlam
      have h1 := mul_le_mul_of_nonneg_left hmul hpos.le
      have hleft : (2 / lamMin) * ((lamMin / 2) * (z ⬝ᵥ z)) = z ⬝ᵥ z := by
        field_simp [hlam.ne']
      rwa [hleft] at h1
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg Rsq)).mpr fun i ↦ ?_
    have hi_sq : ‖z i‖ ^ 2 ≤ Rsq := by
      have hi_le : z i * z i ≤ z ⬝ᵥ z := by
        simp only [dotProduct]
        exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i)
      rw [Real.norm_eq_abs, sq_abs, sq]
      exact hi_le.trans hdot_le
    exact Real.le_sqrt_of_sq_le hi_sq
  · have : IsEmpty (Σ _ : Fin N, n) := not_nonempty_iff.mp hne
    refine isBounded_iff_forall_norm_le.mpr ⟨0, fun z _ ↦ ?_⟩
    have hz0 : z = 0 := funext fun i ↦ isEmptyElim i
    rw [hz0, norm_zero]

/-- The sublevel set `sublevelSet A B K P γ N x g` is compact for every $g \in \mathbb{R}$
whenever $H_N \succ 0$ (`Coro:convexlevelset`). -/
theorem isCompact_sublevelSet (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) (g : ℝ)
    (hH : (blockH A B K P γ N).PosDef) :
    IsCompact (sublevelSet A B K P γ N x g) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_sublevelSet A B K P γ N x g)
    (isBounded_sublevelSet A B K P γ N x g hH)

end SublevelSets

section LogConcaveCdf

/-- Joint epigraph $\{(g, z) \in \mathbb{R} \times \mathbb{R}^{Nn} \mid S(z) \le g\}$ used in
the Prékopa–Leindler proof of Proposition `The:logconcave`. -/
def epigraphQuadSet {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    Set (ℝ × ((Σ _ : Fin N, n) → ℝ)) :=
  {p | quadReturnForm A B K P γ N x p.2 ≤ p.1}

/-- Definitional formula for `epigraphQuadSet`. -/
theorem epigraphQuadSet_def {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    epigraphQuadSet A B K P γ N x = {p | quadReturnForm A B K P γ N x p.2 ≤ p.1} := by
  unfold epigraphQuadSet; rfl

/-- Membership characterization for `epigraphQuadSet`. -/
@[simp]
theorem mem_epigraphQuadSet {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n p ℝ} {K : Matrix p n ℝ}
    {P : Matrix n n ℝ} {γ : ℝ} {N : ℕ} {x : n → ℝ}
    {q : ℝ × ((Σ _ : Fin N, n) → ℝ)} :
    q ∈ epigraphQuadSet A B K P γ N x ↔ quadReturnForm A B K P γ N x q.2 ≤ q.1 := by
  unfold epigraphQuadSet; exact Iff.rfl

/-- Convexity of `epigraphQuadSet` whenever $H_N \succeq 0$ (`The:logconcave`). -/
theorem convex_epigraphQuadSet {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ)
    (hH : (blockH A B K P γ N).PosSemidef) :
    Convex ℝ (epigraphQuadSet A B K P γ N x) := by
  have hconv := convexOn_quadReturnForm A B K P γ N x hH
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_epigraphQuadSet] at hp₁ hp₂ ⊢
  have hS := hconv.2 (x := p₁.2) trivial (y := p₂.2) trivial ha hb hab
  simp only [Prod.smul_snd, Prod.snd_add, Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hS ⊢
  exact hS.trans (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha)
    (mul_le_mul_of_nonneg_left hp₂ hb))

/-- Closedness of `epigraphQuadSet` (`The:logconcave`). -/
theorem isClosed_epigraphQuadSet {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    IsClosed (epigraphQuadSet A B K P γ N x) := by
  have heq : epigraphQuadSet A B K P γ N x =
      {q : ℝ × ((Σ _ : Fin N, n) → ℝ) | quadReturnForm A B K P γ N x q.2 ≤ q.1} := by
    ext q; simp
  rw [heq]
  exact isClosed_le ((continuous_quadReturnForm A B K P γ N x).comp continuous_snd) continuous_fst

/-- Measurability of `epigraphQuadSet` (`The:logconcave`). -/
theorem measurableSet_epigraphQuadSet {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ) :
    MeasurableSet (epigraphQuadSet A B K P γ N x) :=
  (isClosed_epigraphQuadSet A B K P γ N x).measurableSet

/-- **Proposition 3.4 (`The:logconcave`, `ℝ≥0∞` Prékopa–Leindler form)**: if $H_N \succeq 0$,
$P$ is symmetric, and the stacked disturbance vector $Z = \mathrm{stackVec}(w)$ has a measurable
log-concave density $f_Z : \mathbb{R}^{Nn} \to [0, \infty]$ with respect to Lebesgue measure,
then $g \mapsto \mathrm{ENNReal.ofReal}(F_N(g))$ is log-concave (`TauCeti.LogConcave`). -/
theorem logConcave_ofReal_cdf_truncatedReturn
    {n p Ω : Type*} [Fintype n] [DecidableEq n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ)
    (Q_prob : Measure Ω) [IsProbabilityMeasure Q_prob]
    {w : Fin N → Ω → n → ℝ} {fZ : ((Σ _ : Fin N, n) → ℝ) → ℝ≥0∞}
    (hH : (blockH A B K P γ N).PosSemidef) (hP : P.IsSymm)
    (hw : ProbabilityTheory.HasLaw (fun ω ↦ stackVec (fun k ↦ w k ω))
      ((volume : Measure ((Σ _ : Fin N, n) → ℝ)).withDensity fZ) Q_prob)
    (hfZ_meas : Measurable fZ) (hfZ_lc : TauCeti.LogConcave fZ) :
    TauCeti.LogConcave (fun g : ℝ ↦ ENNReal.ofReal
      (ProbabilityTheory.cdf
        (Q_prob.map (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))) g)) := by
  let Z : Ω → (Σ _ : Fin N, n) → ℝ := fun ω ↦ stackVec (fun k ↦ w k ω)
  let μG : Measure ℝ := Q_prob.map (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))
  have hret_eq : (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω)) =
      quadReturnForm A B K P γ N x ∘ Z := by
    ext ω
    exact truncatedReturn_eq_quadReturnForm A B K hP γ N x (fun k ↦ w k ω)
  have : IsProbabilityMeasure μG := inferInstance
  let F : ℝ × ((Σ _ : Fin N, n) → ℝ) → ℝ≥0∞ :=
    fun q ↦ fZ q.2 * (epigraphQuadSet A B K P γ N x).indicator (fun _ ↦ (1 : ℝ≥0∞)) q
  have hF_meas : Measurable F :=
    (hfZ_meas.comp measurable_snd).mul
      (measurable_const.indicator (measurableSet_epigraphQuadSet A B K P γ N x))
  have hfZ_snd_lc : TauCeti.LogConcave (fun q : ℝ × ((Σ _ : Fin N, n) → ℝ) ↦ fZ q.2) :=
    hfZ_lc.comp_linearMap (LinearMap.snd ℝ ℝ _)
  have hind_lc : TauCeti.LogConcave
      ((epigraphQuadSet A B K P γ N x).indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
    (convex_epigraphQuadSet A B K P γ N x hH).logConcave_indicator 1
  have hF_lc : TauCeti.LogConcave F := hfZ_snd_lc.mul hind_lc
  have hm_lc : TauCeti.LogConcave (fun g : ℝ ↦ ∫⁻ z, F (g, z) ∂volume) :=
    hF_lc.lintegral_prod_right
      (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume_pi (Σ _ : Fin N, n) h0 h1) hF_meas
  have hcdf_eq : (fun g : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.cdf μG g)) =
      fun g : ℝ ↦ ∫⁻ z, F (g, z) ∂volume := by
    ext g
    rw [ProbabilityTheory.ofReal_cdf μG g]
    have hμG_eq : μG = ((volume : Measure ((Σ _ : Fin N, n) → ℝ)).withDensity fZ).map
        (quadReturnForm A B K P γ N x) := by
      dsimp [μG]
      rw [hret_eq, ← AEMeasurable.map_map_of_aemeasurable
        (measurable_quadReturnForm A B K P γ N x).aemeasurable hw.aemeasurable, hw.map_eq]
    rw [hμG_eq, Measure.map_apply (measurable_quadReturnForm A B K P γ N x) measurableSet_Iic]
    have hpre : quadReturnForm A B K P γ N x ⁻¹' Set.Iic g =
        sublevelSet A B K P γ N x g := by
      ext z; simp
    rw [hpre, withDensity_apply fZ (isClosed_sublevelSet A B K P γ N x g).measurableSet,
      ← lintegral_indicator (isClosed_sublevelSet A B K P γ N x g).measurableSet]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ sublevelSet A B K P γ N x g
    · have hqz : (g, z) ∈ epigraphQuadSet A B K P γ N x :=
        mem_epigraphQuadSet.mpr (mem_sublevelSet.mp hz)
      simp [F, hz, hqz]
    · have hqz : (g, z) ∉ epigraphQuadSet A B K P γ N x :=
        fun h ↦ hz (mem_sublevelSet.mpr (mem_epigraphQuadSet.mp h))
      simp [F, hz, hqz]
  rw [hcdf_eq]
  exact hm_lc

/-- **Proposition 3.4 (`The:logconcave`, `Convex.LogConcaveOn` form)**: on the convex positivity
region $\{g \in \mathbb{R} \mid 0 < F_N(g)\}$, the CDF $F_N$ is log-concave in the sense of
`Convex.LogConcaveOn`. -/
theorem logConcaveOn_cdf_truncatedReturn
    {n p Ω : Type*} [Fintype n] [DecidableEq n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ)
    (Q_prob : Measure Ω) [IsProbabilityMeasure Q_prob]
    {w : Fin N → Ω → n → ℝ} {fZ : ((Σ _ : Fin N, n) → ℝ) → ℝ≥0∞}
    (hH : (blockH A B K P γ N).PosSemidef) (hP : P.IsSymm)
    (hw : ProbabilityTheory.HasLaw (fun ω ↦ stackVec (fun k ↦ w k ω))
      ((volume : Measure ((Σ _ : Fin N, n) → ℝ)).withDensity fZ) Q_prob)
    (hfZ_meas : Measurable fZ) (hfZ_lc : TauCeti.LogConcave fZ) :
    let μG := Q_prob.map (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))
    Convex.LogConcaveOn {g : ℝ | 0 < ProbabilityTheory.cdf μG g} (ProbabilityTheory.cdf μG) := by
  dsimp only
  let μG := Q_prob.map (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))
  have hlc := logConcave_ofReal_cdf_truncatedReturn A B K P γ N x Q_prob hH hP hw hfZ_meas hfZ_lc
  have hsupp : {g : ℝ | 0 < ProbabilityTheory.cdf μG g} =
      {g : ℝ | 0 < ENNReal.ofReal (ProbabilityTheory.cdf μG g)} := by
    ext g
    simp [ENNReal.ofReal_pos]
  refine ⟨?_, fun g hg ↦ hg, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
  · rw [hsupp]
    exact hlc.convex_gt 0
  · have hineq := hlc.rpow_mul_rpow_le (x := g₁) (y := g₂) ha hb hab
    rw [ENNReal.ofReal_rpow_of_nonneg (ProbabilityTheory.cdf_nonneg _ g₁) ha,
      ENNReal.ofReal_rpow_of_nonneg (ProbabilityTheory.cdf_nonneg _ g₂) hb,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (ProbabilityTheory.cdf_nonneg _ g₁) a),
      ENNReal.ofReal_le_ofReal_iff (ProbabilityTheory.cdf_nonneg _ _)] at hineq
    exact hineq

/-- **Proposition 3.4 (`The:logconcave`, `ConcaveOn` log-CDF form)**: the function
$g \mapsto \log F_N(g)$ is concave on the convex set $\{g \in \mathbb{R} \mid 0 < F_N(g)\}$. -/
theorem concaveOn_log_cdf_truncatedReturn
    {n p Ω : Type*} [Fintype n] [DecidableEq n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ)
    (Q_prob : Measure Ω) [IsProbabilityMeasure Q_prob]
    {w : Fin N → Ω → n → ℝ} {fZ : ((Σ _ : Fin N, n) → ℝ) → ℝ≥0∞}
    (hH : (blockH A B K P γ N).PosSemidef) (hP : P.IsSymm)
    (hw : ProbabilityTheory.HasLaw (fun ω ↦ stackVec (fun k ↦ w k ω))
      ((volume : Measure ((Σ _ : Fin N, n) → ℝ)).withDensity fZ) Q_prob)
    (hfZ_meas : Measurable fZ) (hfZ_lc : TauCeti.LogConcave fZ) :
    let μG := Q_prob.map (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))
    ConcaveOn ℝ {g : ℝ | 0 < ProbabilityTheory.cdf μG g}
      (fun g ↦ Real.log (ProbabilityTheory.cdf μG g)) :=
  (logConcaveOn_cdf_truncatedReturn A B K P γ N x Q_prob hH hP hw hfZ_meas hfZ_lc).concaveOn_log

/-- Lifting a nonnegative real-valued log-concave function to `TauCeti.LogConcave` via
`ENNReal.ofReal`. -/
theorem logConcave_ofReal_of_real {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf_nonneg : ∀ z, 0 ≤ f z)
    (hf_lc : ∀ ⦃x y : E⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f x ^ a * f y ^ b ≤ f (a • x + b • y)) :
    TauCeti.LogConcave (fun z ↦ ENNReal.ofReal (f z)) := by
  rw [TauCeti.logConcave_def]
  intro x y a b ha hb hab
  rw [ENNReal.ofReal_rpow_of_nonneg (hf_nonneg x) ha,
    ENNReal.ofReal_rpow_of_nonneg (hf_nonneg y) hb,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nonneg x) a)]
  exact ENNReal.ofReal_le_ofReal (hf_lc ha hb hab)

/-- **Proposition 3.4 (`The:logconcave`, real-valued density wrapper)**: if $f_Z : \mathbb{R}^{Nn}
\to \mathbb{R}$ is measurable, nonnegative, and satisfies $f_Z(z_1)^a f_Z(z_2)^b \le
f_Z(a z_1 + b z_2)$, then the CDF $F_N$ is log-concave (`TauCeti.LogConcave`,
`Convex.LogConcaveOn`, and `ConcaveOn` of $\log F_N$). -/
theorem logConcave_cdf_truncatedReturn_ofReal
    {n p Ω : Type*} [Fintype n] [DecidableEq n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ)
    (Q_prob : Measure Ω) [IsProbabilityMeasure Q_prob]
    {w : Fin N → Ω → n → ℝ} {fZ : ((Σ _ : Fin N, n) → ℝ) → ℝ}
    (hH : (blockH A B K P γ N).PosSemidef) (hP : P.IsSymm)
    (hw : ProbabilityTheory.HasLaw (fun ω ↦ stackVec (fun k ↦ w k ω))
      ((volume : Measure ((Σ _ : Fin N, n) → ℝ)).withDensity
        (fun z ↦ ENNReal.ofReal (fZ z))) Q_prob)
    (hfZ_meas : Measurable fZ) (hfZ_nonneg : ∀ z, 0 ≤ fZ z)
    (hfZ_lc : ∀ ⦃z₁ z₂ : (Σ _ : Fin N, n) → ℝ⦄ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      fZ z₁ ^ a * fZ z₂ ^ b ≤ fZ (a • z₁ + b • z₂)) :
    let μG := Q_prob.map (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))
    TauCeti.LogConcave (fun g : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.cdf μG g)) ∧
      Convex.LogConcaveOn {g : ℝ | 0 < ProbabilityTheory.cdf μG g} (ProbabilityTheory.cdf μG) ∧
      ConcaveOn ℝ {g : ℝ | 0 < ProbabilityTheory.cdf μG g}
        (fun g ↦ Real.log (ProbabilityTheory.cdf μG g)) := by
  have hmeas : Measurable (fun z ↦ ENNReal.ofReal (fZ z)) := hfZ_meas.ennreal_ofReal
  have hlc : TauCeti.LogConcave (fun z ↦ ENNReal.ofReal (fZ z)) :=
    logConcave_ofReal_of_real hfZ_nonneg hfZ_lc
  exact ⟨logConcave_ofReal_cdf_truncatedReturn A B K P γ N x Q_prob hH hP hw hmeas hlc,
    logConcaveOn_cdf_truncatedReturn A B K P γ N x Q_prob hH hP hw hmeas hlc,
    concaveOn_log_cdf_truncatedReturn A B K P γ N x Q_prob hH hP hw hmeas hlc⟩

private lemma logConcave_finset_prod {ι E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Finset ι) {F : ι → E → ℝ≥0∞} (hF : ∀ i ∈ s, TauCeti.LogConcave (F i)) :
    TauCeti.LogConcave (fun z ↦ ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using TauCeti.logConcave_const (1 : ℝ≥0∞)
  | @insert a s ha ih =>
    have h1 : TauCeti.LogConcave (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : TauCeti.LogConcave (fun z ↦ ∏ i ∈ s, F i z) :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hprod : (fun z ↦ ∏ i ∈ insert a s, F i z) = F a * fun z ↦ ∏ i ∈ s, F i z := by
      ext z
      exact Finset.prod_insert ha
    rw [hprod]
    exact h1.mul h2

/-- Finite product of a log-concave single-step noise density `fW : (n → ℝ) → ℝ≥0∞` over
`k : Fin N` is log-concave on the stacked disturbance space `(Σ _ : Fin N, n) → ℝ`. -/
theorem logConcave_stackProd {n : Type*} {N : ℕ} {fW : (n → ℝ) → ℝ≥0∞}
    (hfW : TauCeti.LogConcave fW) :
    TauCeti.LogConcave (fun z : (Σ _ : Fin N, n) → ℝ ↦ ∏ k : Fin N, fW (fun u ↦ z ⟨k, u⟩)) := by
  refine logConcave_finset_prod Finset.univ fun k _ ↦ ?_
  let proj : ((Σ _ : Fin N, n) → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := fun z u ↦ z ⟨k, u⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact hfW.comp_linearMap proj

private def stackMeasurableEquiv (n : Type*) (N : ℕ) :
    (Fin N → n → ℝ) ≃ᵐ ((Σ _ : Fin N, n) → ℝ) where
  toFun := stackVec
  invFun z k u := z ⟨k, u⟩
  left_inv w := by ext k u; dsimp only; rw [stackVec_apply]
  right_inv z := by ext ⟨k, u⟩; rw [stackVec_apply]
  measurable_toFun := measurable_stackVec
  measurable_invFun := measurable_pi_iff.mpr fun k ↦
    measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (⟨k, u⟩ : Σ _ : Fin N, n)

private lemma stackMeasurableEquiv_apply (n : Type*) (N : ℕ) (w : Fin N → n → ℝ) :
    stackMeasurableEquiv n N w = stackVec w :=
  rfl

private lemma volume_preserving_stackMeasurableEquiv (n : Type*) [Fintype n] (N : ℕ) :
    MeasurePreserving (stackMeasurableEquiv n N) volume volume where
  measurable := (stackMeasurableEquiv n N).measurable
  map_eq := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [MeasurableEquiv.map_apply]
    have hpre : (stackMeasurableEquiv n N) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun i : Fin N ↦ Set.univ.pi (fun u : n ↦ s ⟨i, u⟩)) := by
      ext w
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        stackMeasurableEquiv_apply]
      refine ⟨fun h i u ↦ ?_, fun h ⟨i, u⟩ ↦ ?_⟩
      · have hi := h ⟨i, u⟩
        rwa [stackVec_apply] at hi
      · rw [stackVec_apply]
        exact h i u
    rw [hpre, volume_pi_pi]
    simp_rw [volume_pi_pi]
    exact (Fintype.prod_sigma (fun p : Σ _ : Fin N, n ↦ volume (s p))).symm

private lemma lintegral_fin_nat_prod_eq_prod {m : ℕ} {α : Fin m → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    (g : ∀ i, α i → ℝ≥0∞) (hg : ∀ i, Measurable (g i)) :
    ∫⁻ x : (i : Fin m) → α i, ∏ i, g i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, g i x ∂μ i := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
    have hΦ : Measurable (fun x : (i : Fin (m + 1)) → α i ↦ ∏ i, g i (x i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i).comp (measurable_pi_apply i)
    rw [← hmp.lintegral_comp hΦ]
    have hrew :
        (fun p : α 0 × ((j : Fin m) → α (Fin.succAbove 0 j)) ↦
            ∏ i, g i ((MeasurableEquiv.piFinSuccAbove α 0).symm p i)) =
          fun p ↦ g 0 p.1 * ∏ j : Fin m, g (Fin.succAbove 0 j) (p.2 j) := by
      ext ⟨a, b⟩
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.insertNth_zero, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rfl
    rw [hrew, lintegral_prod]
    · have ih' := ih (fun j ↦ μ (Fin.succAbove 0 j)) (fun j ↦ g (Fin.succAbove 0 j))
        (fun j ↦ hg (Fin.succAbove 0 j))
      have hprod_meas :
          Measurable (fun b : (j : Fin m) → α (Fin.succAbove 0 j) ↦
            ∏ j, g (Fin.succAbove 0 j) (b j)) :=
        Finset.measurable_prod Finset.univ fun j _ ↦
          (hg (Fin.succAbove 0 j)).comp (measurable_pi_apply j)
      simp_rw [lintegral_const_mul _ hprod_meas, ih']
      rw [lintegral_mul_const _ (hg 0), Fin.prod_univ_succ]
      rfl
    · exact (((hg 0).comp measurable_fst).mul
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hg (Fin.succAbove 0 j)).comp
            ((measurable_pi_apply j).comp measurable_snd))).aemeasurable

private lemma pi_withDensity_eq_withDensity_prod {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (f : α → ℝ≥0∞) (hf : Measurable f)
    [IsProbabilityMeasure (μ.withDensity f)] :
    Measure.pi (fun _ : Fin N ↦ μ.withDensity f) =
      (Measure.pi (fun _ : Fin N ↦ μ)).withDensity (fun v ↦ ∏ k : Fin N, f (v k)) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hfprod : Measurable (fun v : Fin N → α ↦ ∏ k : Fin N, f (v k)) :=
    Finset.measurable_prod Finset.univ fun k _ ↦ hf.comp (measurable_pi_apply k)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind :
      (Set.univ.pi s).indicator (fun v : Fin N → α ↦ ∏ k : Fin N, f (v k)) =
        fun v ↦ ∏ k : Fin N, (s k).indicator f (v k) := by
    ext v
    by_cases hv : v ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hv]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      exact (Set.indicator_of_mem (hv k (Set.mem_univ k)) f).symm
    · rw [Set.indicator_of_notMem hv]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hv
      obtain ⟨k₀, hk₀⟩ := hv
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ f)
  rw [hind, lintegral_fin_nat_prod_eq_prod (fun _ : Fin N ↦ μ) (fun k ↦ (s k).indicator f)
    (fun k ↦ hf.indicator (hs k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [lintegral_indicator (hs k), withDensity_apply f (hs k)]

/-- For i.i.d. random disturbances $w_0, \dots, w_{N-1}$ with common log-concave density $f_W$ on
$\mathbb{R}^n$, the stacked vector $Z = \mathrm{stackVec}(w)$ has joint density
$z \mapsto \prod_{k=0}^{N-1} f_W(z_k)$ with respect to Lebesgue measure on $\mathbb{R}^{Nn}$. -/
theorem hasLaw_stackVec_of_iIndepFun
    {n Ω : Type*} [Fintype n] [MeasurableSpace Ω] {N : ℕ}
    {Q_prob : Measure Ω} [IsProbabilityMeasure Q_prob]
    {w : Fin N → Ω → n → ℝ} {fW : (n → ℝ) → ℝ≥0∞}
    (hiid : ProbabilityTheory.iIndepFun w Q_prob)
    (hW : ∀ k : Fin N, ProbabilityTheory.HasLaw (w k)
      ((volume : Measure (n → ℝ)).withDensity fW) Q_prob)
    (hfW_meas : Measurable fW) :
    ProbabilityTheory.HasLaw (fun ω ↦ stackVec (fun k ↦ w k ω))
      ((volume : Measure ((Σ _ : Fin N, n) → ℝ)).withDensity
        (fun z ↦ ∏ k : Fin N, fW (fun u ↦ z ⟨k, u⟩))) Q_prob := by
  have hw_ae : AEMeasurable (fun ω k ↦ w k ω) Q_prob :=
    aemeasurable_pi_iff.mpr fun k ↦ (hW k).aemeasurable
  refine ⟨measurable_stackVec.comp_aemeasurable hw_ae, ?_⟩
  have hmap_comp :
      Q_prob.map (fun ω ↦ stackVec (fun k ↦ w k ω)) =
        (Q_prob.map (fun ω k ↦ w k ω)).map (stackMeasurableEquiv n N) := by
    have hfun : (fun ω ↦ stackVec (fun k ↦ w k ω)) =
        (stackMeasurableEquiv n N) ∘ (fun ω k ↦ w k ω) := by
      funext ω
      exact (stackMeasurableEquiv_apply n N _).symm
    rw [hfun, AEMeasurable.map_map_of_aemeasurable
      (stackMeasurableEquiv n N).measurable.aemeasurable hw_ae]
  have hpi : Q_prob.map (fun ω k ↦ w k ω) =
      Measure.pi (fun _ : Fin N ↦ (volume : Measure (n → ℝ)).withDensity fW) := by
    rw [hiid.map_fun_eq_pi_map (fun k ↦ (hW k).aemeasurable)]
    congr 1
    funext k
    exact (hW k).map_eq
  rw [hmap_comp, hpi]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hpi0 : Measure.pi (fun _ : Fin 0 ↦ (volume : Measure (n → ℝ)).withDensity fW) =
        volume := by
      rw [Measure.pi_of_empty _ isEmptyElim, Measure.volume_pi_eq_dirac isEmptyElim]
    rw [hpi0, (volume_preserving_stackMeasurableEquiv n 0).map_eq]
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact withDensity_one.symm
  · have : IsProbabilityMeasure ((volume : Measure (n → ℝ)).withDensity fW) :=
      (hW ⟨0, hN⟩).map_eq ▸ inferInstance
    rw [pi_withDensity_eq_withDensity_prod volume fW hfW_meas]
    ext s hs
    rw [Measure.map_apply (stackMeasurableEquiv n N).measurable hs,
      withDensity_apply _ ((stackMeasurableEquiv n N).measurable hs),
      withDensity_apply _ hs,
      ← lintegral_indicator ((stackMeasurableEquiv n N).measurable hs),
      ← lintegral_indicator hs]
    have hind :
        ((stackMeasurableEquiv n N) ⁻¹' s).indicator (fun v : Fin N → n → ℝ ↦ ∏ k, fW (v k)) =
          fun v ↦ s.indicator (fun z ↦ ∏ k : Fin N, fW (fun u ↦ z ⟨k, u⟩))
            (stackMeasurableEquiv n N v) := by
      ext v
      by_cases hv : stackMeasurableEquiv n N v ∈ s
      · rw [Set.indicator_of_mem (Set.mem_preimage.mpr hv), Set.indicator_of_mem hv]
        refine Finset.prod_congr rfl fun k _ ↦ congrArg fW (funext fun u ↦ ?_)
        rw [stackMeasurableEquiv_apply, stackVec_apply]
      · rw [Set.indicator_of_notMem (fun h ↦ hv (Set.mem_preimage.mp h)),
          Set.indicator_of_notMem hv]
    rw [hind]
    exact (volume_preserving_stackMeasurableEquiv n N).lintegral_comp
      ((Finset.measurable_prod Finset.univ fun k _ ↦
        hfW_meas.comp (measurable_pi_iff.mpr fun u ↦
          measurable_pi_apply (⟨k, u⟩ : Σ _ : Fin N, n))).indicator hs)

/-- **Proposition 3.4 (`The:logconcave`, i.i.d. disturbance product corollary)**: if
$H_N \succeq 0$, $P$ is symmetric, and $w_0, \dots, w_{N-1}$ are i.i.d. disturbances with common
measurable log-concave density $f_W$ on $\mathbb{R}^n$, then the CDF $F_N$ of $G_N^K(x)$ is
log-concave (`TauCeti.LogConcave`, `Convex.LogConcaveOn`, and `ConcaveOn` of $\log F_N$). -/
theorem logConcave_cdf_truncatedReturn_of_iIndepFun
    {n p Ω : Type*} [Fintype n] [DecidableEq n] [Fintype p] [MeasurableSpace Ω]
    (A : Matrix n n ℝ) (B : Matrix n p ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (γ : ℝ) (N : ℕ) (x : n → ℝ)
    (Q_prob : Measure Ω) [IsProbabilityMeasure Q_prob]
    {w : Fin N → Ω → n → ℝ} {fW : (n → ℝ) → ℝ≥0∞}
    (hH : (blockH A B K P γ N).PosSemidef) (hP : P.IsSymm)
    (hiid : ProbabilityTheory.iIndepFun w Q_prob)
    (hW : ∀ k : Fin N, ProbabilityTheory.HasLaw (w k)
      ((volume : Measure (n → ℝ)).withDensity fW) Q_prob)
    (hfW_meas : Measurable fW) (hfW_lc : TauCeti.LogConcave fW) :
    let μG := Q_prob.map (fun ω ↦ truncatedReturn A B K P γ N x (fun k ↦ w k ω))
    TauCeti.LogConcave (fun g : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.cdf μG g)) ∧
      Convex.LogConcaveOn {g : ℝ | 0 < ProbabilityTheory.cdf μG g} (ProbabilityTheory.cdf μG) ∧
      ConcaveOn ℝ {g : ℝ | 0 < ProbabilityTheory.cdf μG g}
        (fun g ↦ Real.log (ProbabilityTheory.cdf μG g)) := by
  have hw := hasLaw_stackVec_of_iIndepFun hiid hW hfW_meas
  have hprod_meas :
      Measurable (fun z : (Σ _ : Fin N, n) → ℝ ↦ ∏ k : Fin N, fW (fun u ↦ z ⟨k, u⟩)) :=
    Finset.measurable_prod Finset.univ fun k _ ↦
      hfW_meas.comp (measurable_pi_iff.mpr fun u ↦
        measurable_pi_apply (⟨k, u⟩ : Σ _ : Fin N, n))
  have hprod_lc := logConcave_stackProd (N := N) hfW_lc
  exact ⟨logConcave_ofReal_cdf_truncatedReturn A B K P γ N x Q_prob hH hP hw hprod_meas hprod_lc,
    logConcaveOn_cdf_truncatedReturn A B K P γ N x Q_prob hH hP hw hprod_meas hprod_lc,
    concaveOn_log_cdf_truncatedReturn A B K P γ N x Q_prob hH hP hw hprod_meas hprod_lc⟩

end LogConcaveCdf

section Example4

/-- State transition matrix $A$ of the discretized vehicle-steering system (`Exam:exam4`). -/
def exam4A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 1 / 5], ![0, 1]]

/-- Input matrix $B$ of `Exam:exam4`. -/
def exam4B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![3 / 50], ![1 / 5]]

/-- State cost matrix $Q = 10 I_2$ of `Exam:exam4`. -/
def exam4Q : Matrix (Fin 2) (Fin 2) ℝ :=
  (10 : ℝ) • 1

/-- Control cost matrix $R = 1$ of `Exam:exam4`. -/
def exam4R : Matrix (Fin 1) (Fin 1) ℝ := 1

/-- Feedback gain matrix $K = [-2.11,\ -2.56]$ of `Exam:exam4`. -/
def exam4K : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![-211 / 100, -256 / 100]]

/-- Discount factor $\gamma = 0.6$ of `Exam:exam4`. -/
def exam4Gamma : ℝ := 3 / 5

/-- Initial state $x = [0, 0]^\top$ of `Exam:exam4`. -/
def exam4X : Fin 2 → ℝ := 0

/-- Verification that $\|A_K\| < 1$ for `Exam:exam4`, proved by certifying
$I_2 - A_K^\top A_K \succ 0$ via the $2 \times 2$ trace–determinant criterion
(`Matrix.IsHermitian.posDef_fin_two_iff_trace_pos_and_det_pos`). -/
theorem exam4_closedLoopMat_l2_opNorm_lt_one :
    ‖closedLoopMat exam4A exam4B exam4K‖ < 1 := by
  let AK := closedLoopMat exam4A exam4B exam4K
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1 - AKᵀ * AK
  have hM_symm : M.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hM_herm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_symm
  have hM_tr : 0 < M.trace := by
    simp only [M, AK, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.mul_apply, Matrix.transpose_apply, closedLoopMat_apply, exam4A, exam4B, exam4K,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hM_det : 0 < M.det := by
    simp only [M, AK, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
      Matrix.mul_apply, Matrix.transpose_apply, closedLoopMat_apply, exam4A, exam4B, exam4K,
      Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hM_pd : M.PosDef := hM_herm.posDef_fin_two_iff_trace_pos_and_det_pos.mpr ⟨hM_tr, hM_det⟩
  let B : Matrix (Fin 2) (Fin 2) ℝ := AKᴴ * AK
  have hB_psd : B.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self AK
  have hB_eq : B = AKᵀ * AK := by
    dsimp [B]; rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hnorm_sq : ‖AK‖ ^ 2 = hB_psd.isHermitian.maxEigenvalue := by
    have hstar : ‖B‖ = ‖AK‖ * ‖AK‖ := CStarRing.norm_star_mul_self
    rw [← hB_psd.l2_opNorm_eq_maxEigenvalue, hstar, sq]
  obtain ⟨kmax, hkmax⟩ := hB_psd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : Fin 2 → ℝ := (hB_psd.isHermitian.eigenvectorBasis kmax).ofLp
  have hv_dot : v ⬝ᵥ v = 1 := by
    have hn := hB_psd.isHermitian.eigenvectorBasis.norm_eq_one kmax
    rw [EuclideanSpace.norm_eq] at hn
    have hsq : ∑ i : Fin 2, ‖v i‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hn
      rwa [one_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
    simpa [dotProduct, v, Real.norm_eq_abs, sq] using hsq
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_dot
  have hv_B : v ⬝ᵥ (B *ᵥ v) = hB_psd.isHermitian.maxEigenvalue := by
    rw [hB_psd.isHermitian.mulVec_eigenvectorBasis kmax, hkmax, dotProduct_smul, smul_eq_mul,
      hv_dot, mul_one]
  have hv_M : 0 < v ⬝ᵥ (M *ᵥ v) := by
    simpa only [star_trivial] using hM_pd.dotProduct_mulVec_pos hv_ne
  have hM_val : v ⬝ᵥ (M *ᵥ v) = 1 - ‖AK‖ ^ 2 := by
    dsimp [M]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hv_dot, ← hB_eq, hv_B, hnorm_sq]
  rw [hM_val] at hv_M
  nlinarith [norm_nonneg AK]

/-- Unique Lyapunov solution `exam4P` for `Exam:exam4`, constructed as the convergent Stein series
$P = \sum_{k=0}^\infty \gamma^k (A_K^\top)^k Q_K A_K^k$. -/
def exam4P : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.steinSeries (Real.sqrt exam4Gamma • closedLoopMat exam4A exam4B exam4K)
    (closedLoopCost exam4Q exam4R exam4K)

private lemma exam4_stab :
    (Real.sqrt exam4Gamma • closedLoopMat exam4A exam4B exam4K).IsSchurStable :=
  isSchurStable_sqrt_smul_of_isSchurStable
    (isSchurStable_of_l2_opNorm_lt_one exam4_closedLoopMat_l2_opNorm_lt_one)
    (by rw [exam4Gamma]; norm_num)

/-- `exam4P` solves the discounted Lyapunov equation `IsLyapunovSol` for `Exam:exam4`. -/
theorem exam4_isLyapunovSol :
    IsLyapunovSol exam4A exam4B exam4K exam4Q exam4R exam4Gamma exam4P := by
  rw [isLyapunovSol_iff]
  have hst := exam4_stab.steinLinearMap_steinSeries (closedLoopCost exam4Q exam4R exam4K)
  change Matrix.steinLinearMap
      (Real.sqrt exam4Gamma • closedLoopMat exam4A exam4B exam4K) exam4P =
    closedLoopCost exam4Q exam4R exam4K at hst
  rw [Matrix.steinLinearMap_apply, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, Real.mul_self_sqrt (by rw [exam4Gamma]; norm_num)] at hst
  exact eq_add_of_sub_eq hst

/-- The Lyapunov solution `exam4P` is positive definite (`Exam:exam4`). -/
theorem exam4P_posDef : exam4P.PosDef :=
  exam4_isLyapunovSol.posDef
    (by rw [exam4Q]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10))
    (by rw [exam4R]; exact Matrix.PosDef.one.posSemidef)
    (by rw [exam4Gamma]; norm_num) exam4_stab

/-- The block Hessian $H_N$ of `Exam:exam4` is positive definite for every horizon `N : ℕ`
(using the unconditional trajectory-cost criterion `blockH_posDef_of_isLyapunovSol`). -/
theorem exam4_blockH_posDef (N : ℕ) :
    (blockH exam4A exam4B exam4K exam4P exam4Gamma N).PosDef :=
  blockH_posDef_of_isLyapunovSol exam4A exam4B exam4K exam4Q exam4R N
    (by rw [exam4Q]; exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 10))
    (by rw [exam4R]; exact Matrix.PosDef.one.posSemidef)
    exam4P_posDef exam4_isLyapunovSol (by rw [exam4Gamma]; norm_num)

/-- For `Exam:exam4` ($N = 20$, $x = 0$, $\gamma = 0.6$, $K = [-2.11,\ -2.56]$) and any i.i.d.
random disturbances $w_0, \dots, w_{19}$ with common measurable log-concave density $f_W$ on
$\mathbb{R}^2$, the CDF $F_{20}$ of $G_{20}^K(0)$ is log-concave (`TauCeti.LogConcave`,
`Convex.LogConcaveOn`, and `ConcaveOn` of $\log F_{20}$). Note: `Sec/logconcave.pdf` (Fig. 2)
is absent from the arXiv source tarball, so the numerical plot itself is not verified. -/
theorem exam4_logConcave_cdf
    {Ω : Type*} [MeasurableSpace Ω]
    (Q_prob : Measure Ω) [IsProbabilityMeasure Q_prob]
    {w : Fin 20 → Ω → Fin 2 → ℝ} {fW : (Fin 2 → ℝ) → ℝ≥0∞}
    (hiid : ProbabilityTheory.iIndepFun w Q_prob)
    (hW : ∀ k : Fin 20, ProbabilityTheory.HasLaw (w k)
      ((volume : Measure (Fin 2 → ℝ)).withDensity fW) Q_prob)
    (hfW_meas : Measurable fW) (hfW_lc : TauCeti.LogConcave fW) :
    let μG := Q_prob.map
      (fun ω ↦ truncatedReturn exam4A exam4B exam4K exam4P exam4Gamma 20 exam4X (fun k ↦ w k ω))
    TauCeti.LogConcave (fun g : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.cdf μG g)) ∧
      Convex.LogConcaveOn {g : ℝ | 0 < ProbabilityTheory.cdf μG g} (ProbabilityTheory.cdf μG) ∧
      ConcaveOn ℝ {g : ℝ | 0 < ProbabilityTheory.cdf μG g}
        (fun g ↦ Real.log (ProbabilityTheory.cdf μG g)) :=
  logConcave_cdf_truncatedReturn_of_iIndepFun exam4A exam4B exam4K exam4P exam4Gamma 20 exam4X
    Q_prob (exam4_blockH_posDef 20).posSemidef exam4P_posDef.isHermitian.isSymm
    hiid hW hfW_meas hfW_lc

/-- Concrete non-vacuity witness for `Exam:exam4` ($N = 20$): instantiating the 20 i.i.d.
disturbances on `Fin 20 → Fin 2 → ℝ` with uniform density on $[0, 1]^2$ yields a valid
log-concave CDF whose positivity locus $\{g \mid 0 < F_{20}(g)\}$ is nonempty. -/
theorem exam4_logConcave_cdf_witness :
    let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
    let fW : (Fin 2 → ℝ) → ℝ≥0∞ := box.indicator (fun _ ↦ (1 : ℝ≥0∞))
    let μW : Measure (Fin 2 → ℝ) := volume.withDensity fW
    let Q_prob : Measure (Fin 20 → Fin 2 → ℝ) := Measure.pi fun _ ↦ μW
    let μG : Measure ℝ := Q_prob.map
      (fun ω ↦ truncatedReturn exam4A exam4B exam4K exam4P exam4Gamma 20 exam4X (fun k ↦ ω k))
    TauCeti.LogConcave (fun g : ℝ ↦ ENNReal.ofReal (ProbabilityTheory.cdf μG g)) ∧
      ConcaveOn ℝ {g : ℝ | 0 < ProbabilityTheory.cdf μG g}
        (fun g ↦ Real.log (ProbabilityTheory.cdf μG g)) ∧
      ∃ g : ℝ, 0 < ProbabilityTheory.cdf μG g := by
  let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
  let fW : (Fin 2 → ℝ) → ℝ≥0∞ := box.indicator (fun _ ↦ (1 : ℝ≥0∞))
  let μW : Measure (Fin 2 → ℝ) := volume.withDensity fW
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hbox_conv : Convex ℝ box := convex_pi fun _ _ ↦ convex_Icc 0 1
  have hfW_meas : Measurable fW := measurable_const.indicator hbox_meas
  have hfW_lc : TauCeti.LogConcave fW := hbox_conv.logConcave_indicator 1
  have hμW_prob : IsProbabilityMeasure μW := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator hbox_meas, setLIntegral_one, volume_pi_pi]
    simp [Real.volume_Icc]
  let Q_prob : Measure (Fin 20 → Fin 2 → ℝ) := Measure.pi fun _ ↦ μW
  have hiid : ProbabilityTheory.iIndepFun (fun (k : Fin 20) (ω : Fin 20 → Fin 2 → ℝ) ↦ ω k)
      Q_prob :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ aemeasurable_id
  have hW : ∀ k : Fin 20, ProbabilityTheory.HasLaw
      (fun ω : Fin 20 → Fin 2 → ℝ ↦ ω k) μW Q_prob :=
    fun k ↦ (measurePreserving_eval (fun _ : Fin 20 ↦ μW) k).hasLaw
  have hres := exam4_logConcave_cdf Q_prob hiid hW hfW_meas hfW_lc
  let μG : Measure ℝ := Q_prob.map
    (fun ω ↦ truncatedReturn exam4A exam4B exam4K exam4P exam4Gamma 20 exam4X (fun k ↦ ω k))
  have hev : ∀ᶠ g in atTop, (0 : ℝ) < ProbabilityTheory.cdf μG g :=
    (ProbabilityTheory.tendsto_cdf_atTop μG).eventually (Ioi_mem_nhds zero_lt_one)
  obtain ⟨g, hg⟩ := hev.exists
  exact ⟨hres.1, hres.2.2, g, hg⟩

end Example4

end Papers.arxiv_2510_23332
