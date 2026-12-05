module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sun-Moon Yoon, Hyun-Young Park, Seung-Hyun
   Nam, Si-Hyeon Lee, "Fundamental Limit of Discrete Distribution Estimation under
   Utility-Optimized Local Differential Privacy", arXiv:2509.24173 (v1),
   https://arxiv.org/abs/2509.24173, DOI: https://doi.org/10.1109/TIFS.2026.3696567. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2509_24173.Defs
public import Papers.arxiv_2509_24173.ExtremalAndFisher
public import Papers.arxiv_2509_24173.InverseTrace
public import Papers.arxiv_2509_24173.SubspaceDecomp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Uniform Asymptotic Cramér-Rao Lower Bound via Multivariate Bayesian CRLB

This module formalizes Section V-A (Theorem 7), the Bayesian
Cramér-Rao lower bound (eq. 58), and Appendices C-B and C-C of
Yoon, Park, Nam, and Lee, *"Fundamental Limit of Discrete Distribution Estimation under
Utility-Optimized Local Differential Privacy"* (`arXiv:2509.24173v1`), under standard Lean axioms.

## Source correspondence & errata

- Section V-A (`\label{thm:unifAsympCRLB}`, eqs. (53)–(58)): `bayesianCRLB_cosSqPrior`,
  `regFisherTrInv`, `unifAsympCRLB`, `unifAsympCRLB_fin`.
- Appendix C-B (lines 1071–1085):
  `not_one_div_one_sub_le_one_add` refutes the literal $1 / (1 - z) \le 1 + z$ on $(0, 1)$ at
  $z = 1/2$; `one_div_one_sub_le_one_add_two_mul` proves the sharp bound $1 / (1 - z) \le 1 + 2 z$
  on $[0, 1/2]$, giving `fisherMatrix_le_const_mul_of_mem_box` with $C = 2(w - 1)/\min_x P_x$.
- Appendix C-C (lines 1089–1097):
  `liminf_iInf_regFisherTrInv_eq`.
-/

public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory

namespace Papers.arxiv_2509_24173

/-! ### Section 1: Appendix C-B Discrepancy, Sharp Repair, and Uniform Box Domination -/

/-- Counterexample to the literal inequality $\frac{1}{1 - z} \le 1 + z$ on $(0, 1)$ stated in
Appendix C-B (`main.tex` line 1076), witnessed by $z = 1 / 2$. -/
theorem not_one_div_one_sub_le_one_add :
    ∃ z ∈ Set.Ioo (0 : ℝ) 1, 1 + z < 1 / (1 - z) :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Repaired sharp bound from Appendix C-B: for $z \in [0, 1/2]$, $\frac{1}{1 - z} \le 1 + 2 z$. -/
theorem one_div_one_sub_le_one_add_two_mul {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    1 / (1 - z) ≤ 1 + 2 * z := by
  rcases hz with ⟨hz0, hz1⟩
  rw [div_le_iff₀ (by linarith : 0 < 1 - z)]; nlinarith

/-- Symmetrized parameter cube $[-\delta, \delta]^m \subseteq \mathbb{R}^m$. -/
def paramBox (m : ℕ) (δ : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ : Fin m ↦ Set.Icc (-δ) δ

/-- Definitional unfolding of `paramBox`. -/
lemma paramBox_def (m : ℕ) (δ : ℝ) :
    paramBox m δ = Set.univ.pi fun _ : Fin m ↦ Set.Icc (-δ) δ := by rfl

/-- Coordinatewise characterization of `paramBox m δ`. -/
@[simp, grind =]
lemma mem_paramBox_iff {m : ℕ} {δ : ℝ} {θ : Fin m → ℝ} :
    θ ∈ paramBox m δ ↔ ∀ i : Fin m, θ i ∈ Set.Icc (-δ) δ :=
  Set.mem_univ_pi

/-- Absolute-value characterization of `paramBox m δ`. -/
lemma mem_paramBox_iff_abs {m : ℕ} {δ : ℝ} {θ : Fin m → ℝ} :
    θ ∈ paramBox m δ ↔ ∀ i : Fin m, |θ i| ≤ δ := by
  simp_rw [mem_paramBox_iff, Set.mem_Icc, abs_le]

/-- Perturbed distribution $\tilde{P}^{(\theta)} = P + \sum_i \theta_i B_i$ around $P$ along
basis vectors $B : \mathrm{Fin}\,m \to \mathbb{R}^w$. -/
def perturbedDist {w m : ℕ} (P : Fin w → ℝ) (B : Fin m → Fin w → ℝ) (θ : Fin m → ℝ) :
    Fin w → ℝ :=
  P + ∑ i : Fin m, θ i • B i

/-- Definitional unfolding of `perturbedDist`. -/
lemma perturbedDist_def {w m : ℕ} (P : Fin w → ℝ) (B : Fin m → Fin w → ℝ) (θ : Fin m → ℝ) :
    perturbedDist P B θ = P + ∑ i : Fin m, θ i • B i := by rfl

/-- Coordinatewise evaluation of `perturbedDist`. -/
@[simp, grind =]
lemma perturbedDist_apply {w m : ℕ} (P : Fin w → ℝ) (B : Fin m → Fin w → ℝ) (θ : Fin m → ℝ)
    (x : Fin w) :
    perturbedDist P B θ x = P x + ∑ i : Fin m, θ i * B i x := by
  simp [perturbedDist, Finset.sum_apply, smul_eq_mul]

private lemma posSemidef_smul {m : Type*} [Finite m] {M : Matrix m m ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  cases nonempty_fintype m; rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  exact ⟨by ext i j; simpa using congrArg (c * ·) (congrFun (congrFun hM.1 i) j),
    fun x ↦ by simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_nonneg hc (hM.2 x)⟩

private lemma posDef_smul {m : Type*} [Finite m] {M : Matrix m m ℝ} (hM : M.PosDef) {c : ℝ}
    (hc : 0 < c) : (c • M).PosDef := by
  cases nonempty_fintype m; rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  exact ⟨by ext i j; simpa using congrArg (c * ·) (congrFun (congrFun hM.1 i) j),
    fun x hx ↦ by simpa [Matrix.smul_mulVec, dotProduct_smul] using mul_pos hc (hM.2 hx)⟩

private lemma posSemidef_smul_one {m : Type*} [Finite m] [DecidableEq m] {a : ℝ} (ha : 0 ≤ a) :
    (a • (1 : Matrix m m ℝ)).PosSemidef := by
  cases nonempty_fintype m; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.one_apply, eq_comm], fun x ↦ ?_⟩
  rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg ha (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))

private lemma posDef_add_smul_one {m : Type*} [Finite m] [DecidableEq m] {M : Matrix m m ℝ}
    (hM : M.PosSemidef) {a : ℝ} (ha : 0 < a) : (M + a • (1 : Matrix m m ℝ)).PosDef := by
  cases nonempty_fintype m; rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.1.add (posSemidef_smul_one ha.le).1, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxx : 0 < dotProduct x x :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  simpa [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul] using
    add_pos_of_nonneg_of_pos (by simpa using hM.dotProduct_mulVec_nonneg x) (mul_pos ha hxx)

/-- Uniform box interiority and Loewner domination of the Fisher information matrix (Appendix C-B
repaired with factor $2$): for $w \ge 2$, $P \in \Delta_w^\circ$, and any orthonormal basis $B$ of
$\vec{\Delta}_w$, there exist $N \ge 1$ and $C > 0$ depending only on $(w, P)$ such that for all
$n \ge N$, all $\theta \in [-n^{-1/4}, n^{-1/4}]^{w-1}$, and any mechanism $Q$,
$\tilde{P}^{(\theta)} \in \Delta_w^\circ$ and
$J_{\tilde{P}^{(\theta)}, Q; B} \preceq (1 + C n^{-1/4}) J_{P, Q; B}$. -/
theorem fisherMatrix_le_const_mul_of_mem_box {w : ℕ} (hw : 2 ≤ w) (Y : Type*) [Fintype Y]
    {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w) {B : Fin (w - 1) → Fin w → ℝ}
    (hB_mem : ∀ i, B i ∈ directionSubspace w)
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, N ≤ n → ∀ θ ∈ paramBox (w - 1) ((n : ℝ) ^ (-(1 / 4 : ℝ))),
        perturbedDist P B θ ∈ probSimplexInterior w ∧
          ∀ {Q : Fin w → Y → ℝ}, IsMechanism Q →
            ((1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ))) • fisherMatrix Q B P -
              fisherMatrix Q B (perturbedDist P B θ)).PosSemidef := by
  rcases mem_probSimplexInterior_iff.mp hP with ⟨hPs, hPpos⟩
  have hne : (Finset.univ : Finset (Fin w)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let pmin := Finset.univ.inf' hne P; let C := 2 * ((w - 1 : ℕ) : ℝ) / pmin
  have hpmin : 0 < pmin := (Finset.lt_inf'_iff hne).mpr fun x _ ↦ hPpos x
  have hC : 0 < C := div_pos (mul_pos two_pos (Nat.cast_pos.mpr (by omega))) hpmin
  have hB_abs i x : |B i x| ≤ 1 := abs_le.mpr <| by
    have : B i x ^ 2 ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ x)).trans_eq (by simpa [dotProduct, sq] using hB_orth i i)
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨Nat.ceil (C ^ 4) + 1, by omega, C, hC, fun n hn θ hθ ↦ ?_⟩
  let δ := (n : ℝ) ^ (-(1 / 4 : ℝ)); have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  have hCδ_le : C * δ ≤ 1 := by
    have h4 : (C * δ) ^ 4 < 1 := by
      rw [mul_pow, show δ ^ 4 = (n : ℝ)⁻¹ by
        dsimp [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        exact Real.rpow_neg_one _, ← div_eq_mul_inv]
      exact (div_lt_one hn_pos).mpr <| lt_of_le_of_lt (Nat.le_ceil _)
        (by exact_mod_cast (by omega : Nat.ceil (C ^ 4) < n))
    by_contra! hgt; exact absurd (one_lt_pow₀ hgt (by norm_num)) (not_lt.mpr h4.le)
  have hshift x : |∑ i, θ i * B i x| ≤ ((w - 1 : ℕ) : ℝ) * δ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum (g := fun _ ↦ δ) fun i _ ↦ by
      rw [abs_mul]; exact (mul_le_mul (mem_paramBox_iff_abs.mp hθ i) (hB_abs i x)
        (abs_nonneg _) hδ_pos.le).trans_eq (mul_one δ)).trans_eq (by simp)
  have hwδ : ((w - 1 : ℕ) : ℝ) * δ = (C * δ) * (pmin / 2) := by dsimp [C]; field_simp [hpmin.ne']
  have hPtilde_int : perturbedDist P B θ ∈ probSimplexInterior w := by
    have hpos x : 0 < perturbedDist P B θ x := by
      have := Finset.inf'_le P (Finset.mem_univ x)
      have := (abs_le.mp ((hshift x).trans_eq hwδ)).1; rw [perturbedDist_apply]; nlinarith
    refine mem_probSimplexInterior_iff.mpr
      ⟨mem_probSimplex_iff.mpr ⟨fun x ↦ (hpos x).le, ?_⟩, hpos⟩
    simp_rw [perturbedDist_apply, Finset.sum_add_distrib]
    rw [(mem_probSimplex_iff.mp hPs).2, Finset.sum_comm, Finset.sum_eq_zero fun i _ ↦ by
      rw [← Finset.mul_sum, mem_directionSubspace.mp (hB_mem i), mul_zero], add_zero]
  refine ⟨hPtilde_int, fun {Q} hQ ↦ ?_⟩
  have hratio_le x : P x / perturbedDist P B θ x ≤ 1 + C * δ := by
    have hPtx : 0 < perturbedDist P B θ x := (mem_probSimplexInterior_iff.mp hPtilde_int).2 x
    rw [perturbedDist_apply] at hPtx ⊢; set s := ∑ i, θ i * B i x
    by_cases hs : 0 ≤ s
    · exact ((div_le_one hPtx).mpr (by linarith)).trans (by linarith [mul_pos hC hδ_pos])
    · have habs : -s ≤ ((w - 1 : ℕ) : ℝ) * δ := by
        have h1 := hshift x; rwa [abs_of_neg (lt_of_not_ge hs)] at h1
      have hz : (-s) / P x ≤ (C * δ) / 2 := ((div_le_div_of_nonneg_left (by linarith) hpmin
        (Finset.inf'_le P (Finset.mem_univ x))).trans (div_le_div_of_nonneg_right habs
          hpmin.le)).trans_eq (by dsimp [C]; ring)
      have hrep : P x / (P x + s) = 1 / (1 - (-s) / P x) := by
        have : 1 - (-s) / P x ≠ 0 := by linarith
        field_simp [(hPpos x).ne', hPtx.ne']; ring
      exact hrep ▸ (one_div_one_sub_le_one_add_two_mul
        ⟨div_nonneg (by linarith) (hPpos x).le, by linarith⟩).trans (by linarith)
  let r := Finset.univ.sup' hne (fun x ↦ P x / perturbedDist P B θ x)
  rw [show ((1 + C * δ) • fisherMatrix Q B P - fisherMatrix Q B (perturbedDist P B θ)) =
      (1 + C * δ - r) • fisherMatrix Q B P +
        (r • fisherMatrix Q B P - fisherMatrix Q B (perturbedDist P B θ)) by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring]
  exact (posSemidef_smul (posSemidef_fisherMatrix hQ B hPs)
    (sub_nonneg.mpr (Finset.sup'_le hne _ fun x _ ↦ hratio_le x))).add
    (posSemidef_smul_fisherMatrix_sub hw hQ hP hPtilde_int B)

/-! ### Section 2: Smooth Cosine-Squared Prior and 1D Integral Identities -/

/-- The 1D cosine-squared prior probability density on $[-\delta, \delta]$:
$f_\delta(z) = \frac{1}{\delta} \cos^2\!\left(\frac{\pi z}{2 \delta}\right)$. -/
noncomputable def cosSqDensity (δ z : ℝ) : ℝ :=
  (1 / δ) * (Real.cos (Real.pi * z / (2 * δ))) ^ 2

/-- Definitional unfolding of `cosSqDensity`. -/
lemma cosSqDensity_def (δ z : ℝ) :
    cosSqDensity δ z = (1 / δ) * (Real.cos (Real.pi * z / (2 * δ))) ^ 2 := by rfl

/-- Derivative of `cosSqDensity δ` with respect to $z$:
$f'_\delta(z) = -\frac{\pi}{\delta^2} \cos\!\left(\frac{\pi z}{2 \delta}\right)
\sin\!\left(\frac{\pi z}{2 \delta}\right)$. -/
noncomputable def cosSqDensityDeriv (δ z : ℝ) : ℝ :=
  -(Real.pi / δ ^ 2) * Real.cos (Real.pi * z / (2 * δ)) * Real.sin (Real.pi * z / (2 * δ))

/-- Definitional unfolding of `cosSqDensityDeriv`. -/
lemma cosSqDensityDeriv_def (δ z : ℝ) : cosSqDensityDeriv δ z =
    -(Real.pi / δ ^ 2) * Real.cos (Real.pi * z / (2 * δ)) * Real.sin (Real.pi * z / (2 * δ)) := by
  rfl

/-- Score function $f'_\delta(z) / f_\delta(z)$ of the 1D cosine-squared prior density. -/
noncomputable def cosSqScore (δ z : ℝ) : ℝ := cosSqDensityDeriv δ z / cosSqDensity δ z

/-- Definitional unfolding of `cosSqScore`. -/
lemma cosSqScore_def (δ z : ℝ) :
    cosSqScore δ z = cosSqDensityDeriv δ z / cosSqDensity δ z := by rfl

/-- Product cosine-squared prior density $\phi_\delta(\theta) = \prod_{i=1}^m f_\delta(\theta_i)$
on $[-\delta, \delta]^m$. -/
noncomputable def cosSqProdDensity {m : ℕ} (δ : ℝ) (θ : Fin m → ℝ) : ℝ :=
  ∏ i : Fin m, cosSqDensity δ (θ i)

/-- Definitional unfolding of `cosSqProdDensity`. -/
lemma cosSqProdDensity_def {m : ℕ} (δ : ℝ) (θ : Fin m → ℝ) :
    cosSqProdDensity δ θ = ∏ i : Fin m, cosSqDensity δ (θ i) := by rfl

lemma cosSqDensity_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (z : ℝ) : 0 ≤ cosSqDensity δ z :=
  mul_nonneg (one_div_nonneg.mpr hδ) (sq_nonneg _)

lemma cosSqProdDensity_nonneg {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (θ : Fin m → ℝ) :
    0 ≤ cosSqProdDensity δ θ := Finset.prod_nonneg fun i _ ↦ cosSqDensity_nonneg hδ (θ i)

@[simp] lemma cosSqDensity_at_pos (δ : ℝ) (hδ : δ ≠ 0) : cosSqDensity δ δ = 0 := by
  rw [cosSqDensity_def, show Real.pi * δ / (2 * δ) = Real.pi / 2 by field_simp [hδ],
    Real.cos_pi_div_two]; simp

@[simp] lemma cosSqDensity_at_neg (δ : ℝ) (hδ : δ ≠ 0) : cosSqDensity δ (-δ) = 0 := by
  rw [cosSqDensity_def, show Real.pi * (-δ) / (2 * δ) = -(Real.pi / 2) by field_simp [hδ],
    Real.cos_neg, Real.cos_pi_div_two]; simp

lemma continuous_cosSqDensity (δ : ℝ) : Continuous (cosSqDensity δ) := by
  unfold cosSqDensity; fun_prop

lemma continuous_cosSqDensityDeriv (δ : ℝ) : Continuous (cosSqDensityDeriv δ) := by
  unfold cosSqDensityDeriv; fun_prop

lemma continuous_cosSqProdDensity {m : ℕ} (δ : ℝ) : Continuous (cosSqProdDensity (m := m) δ) := by
  unfold cosSqProdDensity; have := continuous_cosSqDensity δ; fun_prop

lemma hasDerivAt_cosSqDensity {δ : ℝ} (hδ : δ ≠ 0) (z : ℝ) :
    HasDerivAt (cosSqDensity δ) (cosSqDensityDeriv δ z) z := by
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * t / (2 * δ)))
      (-Real.sin (Real.pi * z / (2 * δ)) * (Real.pi / (2 * δ))) z :=
    (Real.hasDerivAt_cos _).comp z <| by
      simpa [div_eq_mul_inv, mul_comm, mul_assoc] using
        (hasDerivAt_id z).const_mul (Real.pi / (2 * δ))
  refine ((hcos.pow 2).const_mul (1 / δ)).congr_deriv ?_
  rw [cosSqDensityDeriv_def]; field_simp [hδ]; ring

lemma cosSqDensity_mul_cosSqScore {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    cosSqDensity δ z * cosSqScore δ z = cosSqDensityDeriv δ z := by
  rw [cosSqScore_def]; by_cases hc : Real.cos (Real.pi * z / (2 * δ)) = 0
  · simp [cosSqDensity_def, cosSqDensityDeriv_def, hc]
  · exact mul_div_cancel₀ _ (mul_ne_zero (one_div_ne_zero hδ.ne') (pow_ne_zero 2 hc))

private lemma cosSqDensity_mul_cosSqScore_sq_of_cos_ne_zero {δ z : ℝ} (hδ : 0 < δ)
    (hc : Real.cos (Real.pi * z / (2 * δ)) ≠ 0) : cosSqDensity δ z * (cosSqScore δ z) ^ 2 =
      (Real.pi ^ 2 / δ ^ 3) * (Real.sin (Real.pi * z / (2 * δ))) ^ 2 := by
  rw [cosSqScore_def, cosSqDensity_def, cosSqDensityDeriv_def]
  have hc' : Real.cos (Real.pi * z / (δ * 2)) ≠ 0 := by rwa [mul_comm δ 2]
  field_simp [hδ.ne', hc']

lemma cosSqDensity_mul_cosSqScore_sq_eq_of_mem_Ioo {δ z : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Set.Ioo (-δ) δ) : cosSqDensity δ z * (cosSqScore δ z) ^ 2 =
      (Real.pi ^ 2 / δ ^ 3) * (Real.sin (Real.pi * z / (2 * δ))) ^ 2 :=
  cosSqDensity_mul_cosSqScore_sq_of_cos_ne_zero hδ (Real.cos_pos_of_mem_Ioo
    ⟨by rw [lt_div_iff₀ (by positivity)]; nlinarith [hz.1, Real.pi_pos],
     by rw [div_lt_iff₀ (by positivity)]; nlinarith [hz.2, Real.pi_pos]⟩).ne'

lemma cosSqDensity_mul_cosSqScore_sq_le {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    0 ≤ cosSqDensity δ z * (cosSqScore δ z) ^ 2 ∧
      cosSqDensity δ z * (cosSqScore δ z) ^ 2 ≤ Real.pi ^ 2 / δ ^ 3 := by
  refine ⟨mul_nonneg (cosSqDensity_nonneg hδ.le z) (sq_nonneg _), ?_⟩
  by_cases hc : Real.cos (Real.pi * z / (2 * δ)) = 0
  · simp only [cosSqScore_def, cosSqDensity_def, cosSqDensityDeriv_def, hc, zero_pow two_ne_zero,
      mul_zero, zero_mul, zero_div]; positivity
  · exact (cosSqDensity_mul_cosSqScore_sq_of_cos_ne_zero hδ hc).symm ▸
      mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)

private lemma hasDerivAt_sin_pi_div (δ z : ℝ) : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t / δ))
    (Real.cos (Real.pi * z / δ) * (Real.pi / δ)) z := (Real.hasDerivAt_sin _).comp z <| by
  simpa [div_eq_mul_inv, mul_comm, mul_assoc] using (hasDerivAt_id z).const_mul (Real.pi / δ)

lemma intervalIntegral_cosSqDensity {δ : ℝ} (hδ : 0 < δ) :
    ∫ z in (-δ)..δ, cosSqDensity δ z = 1 := by
  let F z := z / (2 * δ) + Real.sin (Real.pi * z / δ) / (2 * Real.pi)
  have hderiv : ∀ z ∈ Set.uIcc (-δ) δ, HasDerivAt F (cosSqDensity δ z) z := fun z _ ↦ by
    refine (((hasDerivAt_id z).div_const (2 * δ)).add
      ((hasDerivAt_sin_pi_div δ z).div_const (2 * Real.pi))).congr_deriv ?_
    rw [show Real.pi * z / δ = 2 * (Real.pi * z / (2 * δ)) by ring, Real.cos_two_mul,
      cosSqDensity_def]; field_simp [hδ.ne', Real.pi_ne_zero]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_cosSqDensity δ).intervalIntegrable (-δ) δ)]
  simp only [F, show Real.pi * δ / δ = Real.pi by field_simp [hδ.ne'],
    show Real.pi * (-δ) / δ = -Real.pi by field_simp [hδ.ne'],
    Real.sin_pi, Real.sin_neg, zero_div, add_zero]; field_simp [hδ.ne']; ring

lemma intervalIntegral_cosSqDensityDeriv {δ : ℝ} (hδ : 0 < δ) :
    ∫ z in (-δ)..δ, cosSqDensityDeriv δ z = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hasDerivAt_cosSqDensity hδ.ne' z)
    ((continuous_cosSqDensityDeriv δ).intervalIntegrable (-δ) δ),
    cosSqDensity_at_pos δ hδ.ne', cosSqDensity_at_neg δ hδ.ne', sub_self]

lemma intervalIntegral_cosSqDensity_mul_cosSqScore_sq {δ : ℝ} (hδ : 0 < δ) :
    ∫ z in (-δ)..δ, cosSqDensity δ z * (cosSqScore δ z) ^ 2 = Real.pi ^ 2 / δ ^ 2 := by
  let g z := (Real.pi ^ 2 / δ ^ 3) * (Real.sin (Real.pi * z / (2 * δ))) ^ 2
  have hne : ∀ᵐ z ∂volume, z ≠ δ := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton, measure_singleton]
  have hcongr : ∫ z in (-δ)..δ, cosSqDensity δ z * (cosSqScore δ z) ^ 2 = ∫ z in (-δ)..δ, g z :=
    intervalIntegral.integral_congr_ae <| hne.mono fun z hz_ne hz_mem ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hz_mem
      exact cosSqDensity_mul_cosSqScore_sq_eq_of_mem_Ioo hδ
        ⟨hz_mem.1, lt_of_le_of_ne hz_mem.2 hz_ne⟩
  let G z := (Real.pi ^ 2 / δ ^ 3) * (z / 2 - (δ / (2 * Real.pi)) * Real.sin (Real.pi * z / δ))
  have hG : ∀ z ∈ Set.uIcc (-δ) δ, HasDerivAt G (g z) z := fun z _ ↦ by
    refine ((((hasDerivAt_id z).div_const 2).sub ((hasDerivAt_sin_pi_div δ z).const_mul
      (δ / (2 * Real.pi)))).const_mul (Real.pi ^ 2 / δ ^ 3)).congr_deriv ?_
    have hid := Real.cos_sq_add_sin_sq (Real.pi * z / (2 * δ))
    dsimp [g]; rw [show Real.pi * z / δ = 2 * (Real.pi * z / (2 * δ)) by ring, Real.cos_two_mul,
      show Real.cos (Real.pi * z / (2 * δ)) ^ 2 = 1 - Real.sin (Real.pi * z / (2 * δ)) ^ 2 by
        linarith]; field_simp [hδ.ne', Real.pi_ne_zero]; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by dsimp [g]; fun_prop : Continuous g).intervalIntegrable (-δ) δ)]
  simp only [G, show Real.pi * δ / δ = Real.pi by field_simp [hδ.ne'],
    show Real.pi * (-δ) / δ = -Real.pi by field_simp [hδ.ne'],
    Real.sin_pi, Real.sin_neg, mul_zero, sub_zero]; field_simp [hδ.ne']; ring

/-! ### Section 2B: Multivariate Box Integrals and Bayesian Cramér-Rao Bound -/

private lemma measurableSet_paramBox (m : ℕ) (δ : ℝ) : MeasurableSet (paramBox m δ) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

private lemma integrableOn_paramBox_of_continuousOn {m : ℕ} {δ : ℝ} {F : (Fin m → ℝ) → ℝ}
    (hF : ContinuousOn F (paramBox m δ)) : IntegrableOn F (paramBox m δ) volume :=
  hF.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)

private lemma cosSqProdDensity_insertNth {m : ℕ} (δ : ℝ) (j : Fin (m + 1)) (z : ℝ)
    (θ' : Fin m → ℝ) :
    cosSqProdDensity δ (j.insertNth z θ') = cosSqDensity δ z * cosSqProdDensity δ θ' := by
  rw [cosSqProdDensity_def, Fin.prod_univ_succAbove _ j]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, cosSqProdDensity_def]

lemma setIntegral_cosSqProdDensity {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∫ θ in paramBox m δ, cosSqProdDensity δ θ = 1 := by
  rw [paramBox_def]; simp_rw [cosSqProdDensity_def]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fin_nat_prod_eq_prod (fun (_ : Fin m) (z : ℝ) ↦ cosSqDensity δ z),
    show (∫ z in Set.Icc (-δ) δ, cosSqDensity δ z) = 1 from by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      exact intervalIntegral_cosSqDensity hδ]; simp

private lemma setIntegral_paramBox_succAbove {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin (m + 1))
    {F : (Fin (m + 1) → ℝ) → ℝ} (hF : IntegrableOn F (paramBox (m + 1) δ) volume) :
    ∫ θ in paramBox (m + 1) δ, F θ =
      ∫ θ' in paramBox m δ, ∫ z in (-δ)..δ, F (j.insertNth z θ') := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
  have hpre : e ⁻¹' (Set.Icc (-δ) δ ×ˢ paramBox m δ) = paramBox (m + 1) δ := by
    ext θ; simp only [Set.mem_preimage, Set.mem_prod, mem_paramBox_iff, e,
      MeasurableEquiv.piFinSuccAbove_apply]
    exact (Fin.forall_iff_succAbove j (P := fun i ↦ θ i ∈ Set.Icc (-δ) δ)).symm
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
  have hint : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ F (e.symm p))
      ((volume.restrict (Set.Icc (-δ) δ)).prod (volume.restrict (paramBox m δ))) := by
    rw [Measure.prod_restrict]; change IntegrableOn (F ∘ e.symm) _ (volume.prod volume)
    rw [show Set.Icc (-δ) δ ×ˢ paramBox m δ = e.symm ⁻¹' paramBox (m + 1) δ by ext p; simp [← hpre]]
    exact (hmp.symm.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hF
  rw [← hpre, setIntegral_congr_fun ((measurableSet_Icc.prod (measurableSet_paramBox m δ)).preimage
      e.measurable) fun θ _ ↦ show F θ = (F ∘ e.symm) (e θ) by simp,
    hmp.setIntegral_preimage_emb e.measurableEmbedding (F ∘ e.symm) _,
    show ∫ p in Set.Icc (-δ) δ ×ˢ paramBox m δ, (F ∘ e.symm) p = ∫ p, F (e.symm p) ∂
      ((volume.restrict (Set.Icc (-δ) δ)).prod (volume.restrict (paramBox m δ))) by
      rw [Measure.prod_restrict]; rfl, integral_prod_symm _ hint]
  exact setIntegral_congr_fun (measurableSet_paramBox m δ) fun θ' _ ↦ by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]; rfl

private lemma bessel_le_sum_sq {w d : ℕ} {B : Fin d → Fin w → ℝ}
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0) (u : Fin w → ℝ) :
    ∑ k : Fin d, (dotProduct u (B k)) ^ 2 ≤ ∑ x : Fin w, (u x) ^ 2 := by
  let c k := dotProduct u (B k)
  have hnonneg : 0 ≤ ∑ x, (u x - ∑ k, c k * B k x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcross : ∑ x, 2 * u x * (∑ k, c k * B k x) = 2 * ∑ k, c k ^ 2 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ∑ x, 2 * u x * (c k * B k x) = 2 * c k * dotProduct u (B k) by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    change 2 * c k * c k = 2 * c k ^ 2; ring
  have hsq : ∑ x, (∑ k, c k * B k x) * (∑ l, c l * B l x) = ∑ k, c k ^ 2 := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_comm]
    simp_rw [show ∀ l, ∑ x, c k * B k x * (c l * B l x) = c k * c l * dotProduct (B k) (B l)
      from fun l ↦ by rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hB_orth]; simp [sq]
  simp_rw [show ∀ x, (u x - ∑ k, c k * B k x) ^ 2 = (u x) ^ 2 -
      2 * u x * (∑ k, c k * B k x) + (∑ k, c k * B k x) * (∑ l, c l * B l x) from fun _ ↦ by ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hcross, hsq] at hnonneg; linarith

/-- Expected Fisher information matrix
$\mathbb{E}_{\Theta \sim \phi_\delta}[J_{\tilde{P}^{(\Theta)}, Q; B}]$ over the cosine-squared
prior on $[-\delta, \delta]^m$. -/
noncomputable def expectFisherMatrix {w m : ℕ} {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) (B : Fin m → Fin w → ℝ) (P : Fin w → ℝ) (δ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
  ∫ θ in paramBox m δ, cosSqProdDensity δ θ * fisherMatrix Q B (perturbedDist P B θ) i j

/-- Definitional unfolding of `expectFisherMatrix`. -/
lemma expectFisherMatrix_def {w m : ℕ} {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) (B : Fin m → Fin w → ℝ) (P : Fin w → ℝ) (δ : ℝ) :
    expectFisherMatrix Q B P δ = Matrix.of fun i j ↦
      ∫ θ in paramBox m δ,
        cosSqProdDensity δ θ * fisherMatrix Q B (perturbedDist P B θ) i j := by rfl

/-- Entrywise evaluation of `expectFisherMatrix`. -/
@[simp, grind =]
lemma expectFisherMatrix_apply {w m : ℕ} {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) (B : Fin m → Fin w → ℝ) (P : Fin w → ℝ) (δ : ℝ) (i j : Fin m) :
    expectFisherMatrix Q B P δ i j =
      ∫ θ in paramBox m δ,
        cosSqProdDensity δ θ * fisherMatrix Q B (perturbedDist P B θ) i j := by rfl

private lemma continuousOn_sum_finset {α ι : Type*} [TopologicalSpace α] {s : Set α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun a ↦ ∑ i ∈ t, f i a) s := by
  induction t using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | @cons i t hi ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma integrable_sum_finset {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ t, f i a) μ := by
  induction t using Finset.cons_induction with
  | empty => simp
  | @cons i t hi ih =>
    simp_rw [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma integral_sum_finset {α ι : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ t, f i a) ∂μ = ∑ i ∈ t, ∫ a, f i a ∂μ := by
  induction t using Finset.cons_induction with
  | empty => simp
  | @cons i t hi ih =>
    simp_rw [Finset.sum_cons]; exact (integral_add (hf i (Finset.mem_cons_self i t))
      (integrable_sum_finset t fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))).trans
      (congrArg _ (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj)))

private lemma sum_integral_const_mul {α ι : Type*} [Fintype ι] {m : MeasurableSpace α}
    {μ : Measure α} {s : Set α} {c : ι → ℝ} {f : ι → α → ℝ} (hf : ∀ i, IntegrableOn (f i) s μ) :
    ∫ a in s, (∑ i : ι, c i * f i a) ∂μ = ∑ i : ι, c i * ∫ a in s, f i a ∂μ :=
  (integral_sum_finset _ fun i _ ↦ (hf i).const_mul (c i)).trans
    (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _)

private lemma continuous_perturbedDist {w m : ℕ} (P : Fin w → ℝ) (B : Fin m → Fin w → ℝ) :
    Continuous (perturbedDist P B) :=
  continuous_pi fun _ ↦ by simp_rw [perturbedDist_apply]; fun_prop

private lemma continuous_outputMarginal_dist {w : ℕ} {Y : Type*} (Q : Fin w → Y → ℝ) (y : Y) :
    Continuous (fun P₀ : Fin w → ℝ ↦ outputMarginal Q P₀ y) := by
  simp_rw [outputMarginal_apply]; fun_prop

private lemma continuousOn_scoreDir_dist {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) (h : Fin w → ℝ) {y : Y} (hy : y ∈ mechSupport Q) :
    ContinuousOn (fun P' : Fin w → ℝ ↦ scoreDir Q P' h y) (probSimplexInterior w) := fun _ hP' ↦ by
  simp_rw [scoreDir_eq_sum_div]
  exact (continuousAt_const.div (continuous_outputMarginal_dist Q y).continuousAt
    (outputMarginal_pos_of_mem_mechSupport hQ hP' hy).ne').continuousWithinAt

private lemma integrableOn_cosSqProd_fisherMatrix {w m : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (B : Fin m → Fin w → ℝ) {P : Fin w → ℝ} {δ : ℝ}
    (hbox : ∀ θ ∈ paramBox m δ, perturbedDist P B θ ∈ probSimplexInterior w) (i j : Fin m) :
    IntegrableOn (fun θ ↦ cosSqProdDensity δ θ * fisherMatrix Q B (perturbedDist P B θ) i j)
      (paramBox m δ) volume := by
  classical
  have hfi : ContinuousOn (fun P' : Fin w → ℝ ↦ fisherInfo Q P' (B i) (B j))
      (probSimplexInterior w) := by
    simp_rw [fisherInfo_apply]; refine continuousOn_sum_finset Finset.univ fun y _ ↦ ?_
    by_cases hy : y ∈ mechSupport Q
    · exact (continuous_outputMarginal_dist Q y).continuousOn.mul
        ((continuousOn_scoreDir_dist hQ (B i) hy).mul (continuousOn_scoreDir_dist hQ (B j) hy))
    · exact continuousOn_const.congr (f := fun _ ↦ (0 : ℝ)) fun P' _ ↦ by
        dsimp only; rw [outputMarginal_eq_zero_of_notMem_mechSupport hQ P' hy, zero_mul]
  simp_rw [fisherMatrix_apply]
  exact integrableOn_paramBox_of_continuousOn <| (continuous_cosSqProdDensity δ).continuousOn.mul <|
    hfi.comp (continuous_perturbedDist P B).continuousOn fun θ hθ ↦ hbox θ hθ

private lemma integrableOn_cosSqProd_quadForm {w m : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (B : Fin m → Fin w → ℝ) {P : Fin w → ℝ} {δ : ℝ}
    (hbox : ∀ θ ∈ paramBox m δ, perturbedDist P B θ ∈ probSimplexInterior w) (c : Fin m → ℝ) :
    IntegrableOn (fun θ ↦ cosSqProdDensity δ θ *
        dotProduct c (fisherMatrix Q B (perturbedDist P B θ) *ᵥ c)) (paramBox m δ) volume := by
  rw [show (fun θ ↦ cosSqProdDensity δ θ * dotProduct c (fisherMatrix Q B (perturbedDist P B θ)
      *ᵥ c)) = fun θ ↦ ∑ i, ∑ j, c i * c j * (cosSqProdDensity δ θ *
        fisherMatrix Q B (perturbedDist P B θ) i j) from funext fun θ ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact integrable_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
    (integrableOn_cosSqProd_fisherMatrix hQ B hbox i j).const_mul _

private lemma dotProduct_mulVec_expectFisherMatrix {w m : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (B : Fin m → Fin w → ℝ) {P : Fin w → ℝ} {δ : ℝ}
    (hbox : ∀ θ ∈ paramBox m δ, perturbedDist P B θ ∈ probSimplexInterior w) (c : Fin m → ℝ) :
    dotProduct c (expectFisherMatrix Q B P δ *ᵥ c) = ∫ θ in paramBox m δ,
      cosSqProdDensity δ θ * dotProduct c (fisherMatrix Q B (perturbedDist P B θ) *ᵥ c) := by
  have hint i j := integrableOn_cosSqProd_fisherMatrix hQ B hbox i j
  rw [show dotProduct c (expectFisherMatrix Q B P δ *ᵥ c) = ∑ i, c i * ∫ θ in paramBox m δ,
      ∑ j, c j * (cosSqProdDensity δ θ * fisherMatrix Q B (perturbedDist P B θ) i j) from by
    simp only [dotProduct, Matrix.mulVec, expectFisherMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_integral_const_mul (hint i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← sum_integral_const_mul fun i ↦ integrable_sum_finset _ fun j _ ↦ (hint i j).const_mul _]
  refine setIntegral_congr_fun (measurableSet_paramBox m δ) fun θ _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma isHermitian_expectFisherMatrix {w m : ℕ} {Y : Type*} [Fintype Y]
    (Q : Fin w → Y → ℝ) (B : Fin m → Fin w → ℝ) (P : Fin w → ℝ) (δ : ℝ) :
    (expectFisherMatrix Q B P δ).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, expectFisherMatrix_apply, fisherMatrix_apply,
    star_trivial]; simp_rw [fisherInfo_comm Q _ (B j) (B i)]

private lemma expectFisherMatrix_posSemidef {w m : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (B : Fin m → Fin w → ℝ) {P : Fin w → ℝ}
    {δ : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ ∈ paramBox m δ, perturbedDist P B θ ∈ probSimplexInterior w) :
    (expectFisherMatrix Q B P δ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_expectFisherMatrix Q B P δ,
    fun c ↦ ?_⟩
  rw [star_trivial, dotProduct_mulVec_expectFisherMatrix hQ B hbox c]
  exact setIntegral_nonneg (measurableSet_paramBox m δ) fun θ hθ ↦ mul_nonneg
    (cosSqProdDensity_nonneg hδ.le θ) ((posSemidef_fisherMatrix hQ B
      (probSimplexInterior_subset_probSimplex (hbox θ hθ))).dotProduct_mulVec_nonneg c)

private lemma expectFisherMatrix_sub_posSemidef_of_degrades {w m : ℕ} {Y Ytilde : Type*}
    [Fintype Y] [Fintype Ytilde] {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q)
    {Qtilde : Fin w → Ytilde → ℝ} (hdeg : Degrades Q Qtilde) (B : Fin m → Fin w → ℝ)
    {P : Fin w → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ ∈ paramBox m δ, perturbedDist P B θ ∈ probSimplexInterior w) :
    (expectFisherMatrix Q B P δ - expectFisherMatrix Qtilde B P δ).PosSemidef := by
  have hQt := isMechanism_of_degrades hQ hdeg
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨(isHermitian_expectFisherMatrix Q B P δ).sub
    (isHermitian_expectFisherMatrix Qtilde B P δ), fun c ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    dotProduct_mulVec_expectFisherMatrix hQ B hbox c,
    dotProduct_mulVec_expectFisherMatrix hQt B hbox c, ← integral_sub
      (integrableOn_cosSqProd_quadForm hQ B hbox c) (integrableOn_cosSqProd_quadForm hQt B hbox c)]
  refine setIntegral_nonneg (measurableSet_paramBox m δ) fun θ hθ ↦ ?_
  have hnn :=
    (posSemidef_fisherMatrix_sub_of_degrades hQ (hbox θ hθ) hdeg B).dotProduct_mulVec_nonneg c
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at hnn
  simpa [mul_sub] using mul_nonneg (cosSqProdDensity_nonneg hδ.le θ) hnn

private lemma smul_fisherMatrix_sub_expectFisherMatrix_posSemidef {w m : ℕ} {Y : Type*}
    [Fintype Y] {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) (B : Fin m → Fin w → ℝ)
    {P : Fin w → ℝ} {δ α : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ ∈ paramBox m δ, perturbedDist P B θ ∈ probSimplexInterior w)
    (hdom : ∀ θ ∈ paramBox m δ,
      (α • fisherMatrix Q B P - fisherMatrix Q B (perturbedDist P B θ)).PosSemidef) :
    (α • fisherMatrix Q B P - expectFisherMatrix Q B P δ).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨((isHermitian_fisherMatrix Q B P).smul
    (IsSelfAdjoint.all α)).sub (isHermitian_expectFisherMatrix Q B P δ), fun c ↦ ?_⟩
  let qP := dotProduct c (fisherMatrix Q B P *ᵥ c)
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  rw [show dotProduct c ((α • fisherMatrix Q B P) *ᵥ c) = ∫ θ in paramBox m δ,
      cosSqProdDensity δ θ * (α * qP) from by
    rw [integral_mul_const, setIntegral_cosSqProdDensity hδ, one_mul]
    simp [qP, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul],
    dotProduct_mulVec_expectFisherMatrix hQ B hbox c, ← integral_sub
    ((integrableOn_paramBox_of_continuousOn (continuous_cosSqProdDensity δ).continuousOn).mul_const
      _) (integrableOn_cosSqProd_quadForm hQ B hbox c)]
  refine setIntegral_nonneg (measurableSet_paramBox m δ) fun θ hθ ↦ ?_
  have hnn := (hdom θ hθ).dotProduct_mulVec_nonneg c
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at hnn
  simpa [qP, mul_sub] using mul_nonneg (cosSqProdDensity_nonneg hδ.le θ) hnn

private lemma sum_sampleProb_mul_coord {w n : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {P : Fin w → ℝ} (hP : P ∈ probSimplex w)
    (f : Y → ℝ) (j : Fin n) :
    ∑ yn : Fin n → Y, sampleProb Q P n yn * f (yn j) = ∑ y : Y, outputMarginal Q P y * f y := by
  simp_rw [show ∀ yn : Fin n → Y, sampleProb Q P n yn * f (yn j) =
      ∏ i, outputMarginal Q P (yn i) * if i = j then f (yn i) else 1 from fun yn ↦ by
    rw [sampleProb_apply, Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp]
  rw [← Fintype.prod_sum (fun i y ↦ outputMarginal Q P y * if i = j then f y else 1),
    Finset.prod_eq_single j
      (fun i _ hij ↦ by simp only [hij, ite_false, mul_one, sum_outputMarginal_eq_one hQ hP])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp only [ite_true]

private lemma sum_sampleProb_mul_coord_ne_eq_zero {w n : ℕ} {Y : Type*} [Fintype Y]
    {Q : Fin w → Y → ℝ} {P : Fin w → ℝ} {f g : Y → ℝ}
    (hf : ∑ y : Y, outputMarginal Q P y * f y = 0) {j k : Fin n} (hjk : j ≠ k) :
    ∑ yn : Fin n → Y, sampleProb Q P n yn * (f (yn j) * g (yn k)) = 0 := by
  simp_rw [show ∀ yn : Fin n → Y, sampleProb Q P n yn * (f (yn j) * g (yn k)) =
      ∏ i, outputMarginal Q P (yn i) * (if i = j then f (yn i) else 1) *
        (if i = k then g (yn i) else 1) from fun yn ↦ by
    rw [sampleProb_apply, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.prod_ite_eq']; simp [mul_assoc]]
  rw [← Fintype.prod_sum (fun i y ↦
    outputMarginal Q P y * (if i = j then f y else 1) * (if i = k then g y else 1))]
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (by simp only [ite_true, hjk, ite_false, mul_one, hf])

private noncomputable def dataScore {w d n : ℕ} {Ytilde : Type*}
    (Qtilde : Fin w → Ytilde → ℝ) (P : Fin w → ℝ) (B : Fin d → Fin w → ℝ)
    (θ : Fin d → ℝ) (yn : Fin n → Ytilde) (j : Fin d) : ℝ :=
  ∑ t : Fin n, scoreDir Qtilde (perturbedDist P B θ) (B j) (yn t)

private noncomputable def totalScore {w d n : ℕ} {Ytilde : Type*} (δ : ℝ)
    (Qtilde : Fin w → Ytilde → ℝ) (P : Fin w → ℝ) (B : Fin d → Fin w → ℝ)
    (θ : Fin d → ℝ) (yn : Fin n → Ytilde) (j : Fin d) : ℝ :=
  dataScore Qtilde P B θ yn j + cosSqScore δ (θ j)

private noncomputable def sampleProbDerivCoord {w d n : ℕ} {Ytilde : Type*}
    (Qtilde : Fin w → Ytilde → ℝ) (P : Fin w → ℝ) (B : Fin d → Fin w → ℝ)
    (θ : Fin d → ℝ) (yn : Fin n → Ytilde) (j : Fin d) : ℝ :=
  ∑ t : Fin n, (∑ x : Fin w, B j x * Qtilde x (yn t)) *
    ∏ s ∈ Finset.univ.erase t, outputMarginal Qtilde (perturbedDist P B θ) (yn s)

private lemma continuous_sampleProb_perturbed {w d n : ℕ} {Ytilde : Type*}
    (Qtilde : Fin w → Ytilde → ℝ) (P : Fin w → ℝ) (B : Fin d → Fin w → ℝ) (yn : Fin n → Ytilde) :
    Continuous (fun θ : Fin d → ℝ ↦ sampleProb Qtilde (perturbedDist P B θ) n yn) := by
  simp_rw [sampleProb_apply, outputMarginal_apply]; have := continuous_perturbedDist P B; fun_prop

private lemma continuous_mseAt_perturbed {w d n : ℕ} {Ytilde : Type*} [Fintype Ytilde]
    (Qtilde : Fin w → Ytilde → ℝ) (P : Fin w → ℝ) (B : Fin d → Fin w → ℝ)
    (Phat_n : (Fin n → Ytilde) → Fin w → ℝ) :
    Continuous (fun θ : Fin d → ℝ ↦ mseAt Qtilde Phat_n (perturbedDist P B θ)) := by
  simp_rw [mseAt_def]
  have (yn : Fin n → Ytilde) := continuous_sampleProb_perturbed Qtilde P B yn
  have := continuous_perturbedDist P B; fun_prop

private lemma continuous_sampleProbDerivCoord {w d n : ℕ} {Ytilde : Type*}
    (Qtilde : Fin w → Ytilde → ℝ) (P : Fin w → ℝ) (B : Fin d → Fin w → ℝ)
    (yn : Fin n → Ytilde) (j : Fin d) :
    Continuous (fun θ : Fin d → ℝ ↦ sampleProbDerivCoord Qtilde P B θ yn j) := by
  unfold sampleProbDerivCoord; simp_rw [outputMarginal_apply]
  have := continuous_perturbedDist P B; fun_prop

private lemma sampleProbDerivCoord_eq {w d n : ℕ} {Ytilde : Type*} [Fintype Ytilde]
    {Qtilde : Fin w → Ytilde → ℝ} (hQt : IsMechanism Qtilde) (P : Fin w → ℝ)
    (B : Fin d → Fin w → ℝ) {θ : Fin d → ℝ}
    (hPθ : perturbedDist P B θ ∈ probSimplexInterior w) (yn : Fin n → Ytilde) (j : Fin d) :
    sampleProbDerivCoord Qtilde P B θ yn j =
      sampleProb Qtilde (perturbedDist P B θ) n yn * dataScore Qtilde P B θ yn j := by
  classical
  rw [sampleProbDerivCoord, dataScore, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hmul : outputMarginal Qtilde (perturbedDist P B θ) (yn t) *
      scoreDir Qtilde (perturbedDist P B θ) (B j) (yn t) =
      ∑ x : Fin w, B j x * Qtilde x (yn t) := by
    by_cases hy : yn t ∈ mechSupport Qtilde
    · rw [scoreDir_eq_sum_div,
        mul_div_cancel₀ _ (outputMarginal_pos_of_mem_mechSupport hQt hPθ hy).ne']
    · rw [outputMarginal_eq_zero_of_notMem_mechSupport hQt _ hy, zero_mul]
      exact (Finset.sum_eq_zero fun x _ ↦
        by rw [eq_zero_of_notMem_mechSupport hQt hy x, mul_zero]).symm
  rw [← hmul, mul_right_comm, Finset.mul_prod_erase Finset.univ
    (fun s ↦ outputMarginal Qtilde (perturbedDist P B θ) (yn s)) (Finset.mem_univ t),
    ← sampleProb_apply]

private abbrev insCoord {m : ℕ} (j : Fin (m + 1)) (z : ℝ) (θ' : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  @Fin.insertNth m (fun _ ↦ ℝ) j z θ'

private lemma continuous_insCoord {m : ℕ} (j : Fin (m + 1)) (θ' : Fin m → ℝ) :
    Continuous (fun z : ℝ ↦ insCoord j z θ') := continuous_pi fun i ↦ by
  by_cases hij : i = j
  · subst hij; simpa [insCoord] using continuous_id'
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij; simpa [insCoord] using continuous_const

private lemma hasDerivAt_sampleProb_insertNth {w m n : ℕ} {Ytilde : Type*}
    (Qtilde : Fin w → Ytilde → ℝ) (P : Fin w → ℝ) (B : Fin (m + 1) → Fin w → ℝ)
    (j : Fin (m + 1)) (θ' : Fin m → ℝ) (yn : Fin n → Ytilde) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ sampleProb Qtilde (perturbedDist P B (insCoord j t θ')) n yn)
      (sampleProbDerivCoord Qtilde P B (insCoord j z θ') yn j) z := by
  have hfactor t (_ : t ∈ Finset.univ) : HasDerivAt
      (fun r ↦ outputMarginal Qtilde (perturbedDist P B (insCoord j r θ')) (yn t))
      (∑ x, B j x * Qtilde x (yn t)) z := by
    simp only [outputMarginal_apply, perturbedDist_apply, Fin.sum_univ_succAbove _ j, insCoord,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact HasDerivAt.fun_sum fun x _ ↦ by
      simpa using ((((hasDerivAt_id z).mul_const (B j x)).add_const _).const_add (P x)).mul_const
        (Qtilde x (yn t))
  simp_rw [sampleProb_apply]
  exact (HasDerivAt.fun_finsetProd hfactor).congr_deriv <|
    Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, mul_comm]

private lemma estErrProj_eq {w d : ℕ} (P Phat : Fin w → ℝ) {B : Fin d → Fin w → ℝ}
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0)
    (θ : Fin d → ℝ) (k : Fin d) :
    dotProduct (Phat - perturbedDist P B θ) (B k) = dotProduct (Phat - P) (B k) - θ k := by
  rw [show Phat - perturbedDist P B θ = (Phat - P) - ∑ i, θ i • B i from
    funext fun x ↦ by simp [perturbedDist_apply]; ring, sub_dotProduct, sum_dotProduct]
  simp [smul_dotProduct, hB_orth]

private noncomputable def jointDensityDerivCoord {w m n : ℕ} {Ytilde : Type*} (δ : ℝ)
    (Qtilde : Fin w → Ytilde → ℝ) (P : Fin w → ℝ) (B : Fin (m + 1) → Fin w → ℝ)
    (θ : Fin (m + 1) → ℝ) (yn : Fin n → Ytilde) (j : Fin (m + 1)) : ℝ :=
  (∏ i ∈ Finset.univ.erase j, cosSqDensity δ (θ i)) * cosSqDensityDeriv δ (θ j) *
      sampleProb Qtilde (perturbedDist P B θ) n yn +
    cosSqProdDensity δ θ * sampleProbDerivCoord Qtilde P B θ yn j

private lemma sum_integral_err_mul_totalScore {w m n : ℕ} {Ytilde : Type*} [Fintype Ytilde]
    {δ : ℝ} (hδ : 0 < δ) {Qtilde : Fin w → Ytilde → ℝ} (hQt : IsMechanism Qtilde)
    (P : Fin w → ℝ) {B : Fin (m + 1) → Fin w → ℝ}
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0)
    (hbox : ∀ θ ∈ paramBox (m + 1) δ, perturbedDist P B θ ∈ probSimplexInterior w)
    (Phat_n : (Fin n → Ytilde) → Fin w → ℝ) (k j : Fin (m + 1)) :
    (∀ yn : Fin n → Ytilde, IntegrableOn (fun θ ↦ cosSqProdDensity δ θ *
      sampleProb Qtilde (perturbedDist P B θ) n yn *
        dotProduct (Phat_n yn - perturbedDist P B θ) (B k) *
          totalScore δ Qtilde P B θ yn j) (paramBox (m + 1) δ) volume) ∧
      ∑ yn : Fin n → Ytilde, ∫ θ in paramBox (m + 1) δ, cosSqProdDensity δ θ *
        sampleProb Qtilde (perturbedDist P B θ) n yn *
          dotProduct (Phat_n yn - perturbedDist P B θ) (B k) *
            totalScore δ Qtilde P B θ yn j = if k = j then 1 else 0 := by
  let wt θ yn := cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn
  let err θ yn := dotProduct (Phat_n yn - perturbedDist P B θ) (B k); let box := paramBox (m + 1) δ
  have hEq yn : Set.EqOn (fun θ ↦ wt θ yn * err θ yn * totalScore δ Qtilde P B θ yn j)
      (fun θ ↦ err θ yn * jointDensityDerivCoord δ Qtilde P B θ yn j) box := fun θ hθ ↦ by
    dsimp only [wt, err]; rw [jointDensityDerivCoord, totalScore, ← cosSqDensity_mul_cosSqScore hδ
      (θ j), sampleProbDerivCoord_eq hQt P B (hbox θ hθ) yn j, cosSqProdDensity_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; ring
  have hint1 yn : IntegrableOn (fun θ ↦ err θ yn * jointDensityDerivCoord δ Qtilde P B θ yn j)
      box volume := by
    have := continuous_cosSqDensity δ; have := continuous_cosSqDensityDeriv δ
    have := continuous_cosSqProdDensity (m := m + 1) δ
    have := continuous_sampleProb_perturbed Qtilde P B yn
    have := continuous_sampleProbDerivCoord Qtilde P B yn j
    exact integrableOn_paramBox_of_continuousOn <| (((Continuous.sub continuous_const
      (continuous_apply k)).congr fun θ ↦ (estErrProj_eq P (Phat_n yn) hB_orth θ k).symm).mul
      (by unfold jointDensityDerivCoord; fun_prop : Continuous fun θ ↦
        jointDensityDerivCoord δ Qtilde P B θ yn j)).continuousOn
  refine ⟨fun yn ↦ (hint1 yn).congr_fun (fun θ hθ ↦ (hEq yn hθ).symm)
    (measurableSet_paramBox _ δ), ?_⟩
  have hint_wt yn : IntegrableOn (fun θ ↦ wt θ yn) box volume :=
    integrableOn_paramBox_of_continuousOn ((continuous_cosSqProdDensity δ).mul
      (continuous_sampleProb_perturbed Qtilde P B yn)).continuousOn
  have hmem : (Finset.univ.erase j : Finset (Fin (m + 1))) = Finset.univ.map j.succAboveEmb := by
    ext i; simp [Finset.mem_map]
  have hibp_yn yn : ∫ θ in box, err θ yn * jointDensityDerivCoord δ Qtilde P B θ yn j =
      (if k = j then (1 : ℝ) else 0) * ∫ θ in box, wt θ yn := by
    rw [setIntegral_paramBox_succAbove hδ.le j (hint1 yn),
      setIntegral_paramBox_succAbove hδ.le j (hint_wt yn), ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_paramBox m δ) fun θ' _ ↦ ?_
    let f z := insCoord j z θ'; let p z := sampleProb Qtilde (perturbedDist P B (f z)) n yn
    let dp z := sampleProbDerivCoord Qtilde P B (f z) yn j
    let u z := dotProduct (Phat_n yn - P) (B k) - f z k; let u' : ℝ := -(if k = j then 1 else 0)
    let v z := cosSqProdDensity δ θ' * (cosSqDensity δ z * p z)
    let v' z := cosSqProdDensity δ θ' * (cosSqDensityDeriv δ z * p z + cosSqDensity δ z * dp z)
    have hu_deriv z (_ : z ∈ Set.uIcc (-δ) δ) : HasDerivAt u u' z := by
      by_cases hkj : k = j
      · subst hkj; simpa [u, u', f, insCoord] using ((hasDerivAt_id z).const_sub
          (dotProduct (Phat_n yn - P) (B k)) : HasDerivAt (fun t : ℝ ↦ _ - t) (-1) z)
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
        simpa [u, u', f, insCoord, Fin.succAbove_ne] using (hasDerivAt_const z _ :
          HasDerivAt (fun _ : ℝ ↦ dotProduct (Phat_n yn - P) (B (j.succAbove l)) - θ' l) 0 z)
    have hv_deriv z (_ : z ∈ Set.uIcc (-δ) δ) : HasDerivAt v (v' z) z := by
      simpa [v, v', p, dp, f] using ((hasDerivAt_cosSqDensity hδ.ne' z).mul
        (hasDerivAt_sampleProb_insertNth Qtilde P B j θ' yn z)).const_mul (cosSqProdDensity δ θ')
    have hv'_cont : Continuous v' := continuous_const.mul (((continuous_cosSqDensityDeriv δ).mul
        ((continuous_sampleProb_perturbed Qtilde P B yn).comp (continuous_insCoord j θ'))).add
      ((continuous_cosSqDensity δ).mul ((continuous_sampleProbDerivCoord Qtilde P B yn j).comp
        (continuous_insCoord j θ'))))
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
      (continuous_const.intervalIntegrable (-δ) δ) (hv'_cont.intervalIntegrable (-δ) δ)
    simp only [v, cosSqDensity_at_pos δ hδ.ne', cosSqDensity_at_neg δ hδ.ne', zero_mul, mul_zero,
      sub_self, zero_sub] at hibp
    rw [intervalIntegral.integral_congr fun z _ ↦ show err (f z) yn *
        jointDensityDerivCoord δ Qtilde P B (f z) yn j = u z * v' z from by
      have hprod : ∏ i ∈ Finset.univ.erase j, cosSqDensity δ (f z i) = cosSqProdDensity δ θ' := by
        rw [hmem, Finset.prod_map]; simp [cosSqProdDensity_def, f, insCoord]
      dsimp only [err, u]; rw [estErrProj_eq P (Phat_n yn) hB_orth (f z) k]
      dsimp [v', p, dp, jointDensityDerivCoord]; simp only [f, insCoord, Fin.insertNth_apply_same]
      rw [hprod, cosSqProdDensity_insertNth]; ring, hibp, intervalIntegral.integral_const_mul,
      ← neg_mul, show -u' = if k = j then 1 else 0 by simp [u']]
    exact congrArg _ (intervalIntegral.integral_congr fun z _ ↦ by
      dsimp [wt]; rw [cosSqProdDensity_insertNth]; ring)
  rw [Finset.sum_congr rfl fun yn _ ↦ setIntegral_congr_fun (measurableSet_paramBox _ _) (hEq yn),
    Finset.sum_congr rfl fun yn _ ↦ hibp_yn yn, ← Finset.mul_sum,
    ← integral_sum_finset _ fun yn _ ↦ hint_wt yn, setIntegral_congr_fun
      (measurableSet_paramBox _ δ) fun θ hθ ↦ show ∑ yn, wt θ yn = cosSqProdDensity δ θ by
      dsimp only [wt]; rw [← Finset.mul_sum, sum_sampleProb_eq_one hQt
        (probSimplexInterior_subset_probSimplex (hbox θ hθ)) n, mul_one],
    setIntegral_cosSqProdDensity hδ, mul_one]

private lemma integrableOn_cosSqProd_mul_cosSqScore_mul {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (g : (Fin (m + 1) → ℝ) → ℝ) (hg_cont : Continuous g)
    (hg_bnd : ∀ θ ∈ paramBox (m + 1) δ, |g θ| ≤ 1) (i j : Fin (m + 1)) :
    IntegrableOn (fun θ ↦ cosSqProdDensity δ θ * g θ * (cosSqScore δ (θ i) * cosSqScore δ (θ j)))
      (paramBox (m + 1) δ) volume := by
  classical
  by_cases hij : i = j
  · subst hij
    have : IsFiniteMeasure (volume.restrict (paramBox (m + 1) δ)) :=
      isFiniteMeasure_restrict.mpr (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top.ne
    have hsc : Measurable (cosSqScore δ) :=
      (continuous_cosSqDensityDeriv δ).measurable.div (continuous_cosSqDensity δ).measurable
    refine (integrable_const ((1 / δ) ^ m * (Real.pi ^ 2 / δ ^ 3))).mono'
      (((continuous_cosSqProdDensity δ).measurable.mul hg_cont.measurable).mul
        ((hsc.comp (measurable_pi_apply i)).mul
          (hsc.comp (measurable_pi_apply i)))).aestronglyMeasurable
      (ae_restrict_of_forall_mem (measurableSet_paramBox _ δ) fun θ hθ ↦ ?_)
    have h1 : 0 ≤ ∏ l ∈ Finset.univ.erase i, cosSqDensity δ (θ l) :=
      Finset.prod_nonneg fun l _ ↦ cosSqDensity_nonneg hδ.le (θ l)
    have h1_le : (∏ l ∈ Finset.univ.erase i, cosSqDensity δ (θ l)) ≤ (1 / δ) ^ m :=
      (Finset.prod_le_prod₀ (fun l _ ↦ cosSqDensity_nonneg hδ.le (θ l)) fun l _ ↦
        cosSqDensity_def _ _ ▸ mul_le_of_le_one_right (by positivity)
          (Real.cos_sq_le_one _)).trans_eq (by simp [Finset.card_erase_of_mem])
    have h3 := cosSqDensity_mul_cosSqScore_sq_le hδ (θ i)
    rw [Real.norm_eq_abs, show cosSqProdDensity δ θ * g θ * (cosSqScore δ (θ i) * cosSqScore δ
        (θ i)) = g θ * ((∏ l ∈ Finset.univ.erase i, cosSqDensity δ (θ l)) * (cosSqDensity δ (θ i)
          * (cosSqScore δ (θ i)) ^ 2)) by rw [cosSqProdDensity_def,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring,
      abs_mul, abs_of_nonneg (mul_nonneg h1 h3.1)]
    exact (mul_le_mul (hg_bnd θ hθ) (mul_le_mul h1_le h3.2 h3.1 (by positivity))
      (mul_nonneg h1 h3.1) zero_le_one).trans (by simp)
  · have := continuous_cosSqDensity δ; have := continuous_cosSqDensityDeriv δ
    refine (integrableOn_paramBox_of_continuousOn (by fun_prop : Continuous fun θ :
        Fin (m + 1) → ℝ ↦ (∏ l ∈ (Finset.univ.erase i).erase j, cosSqDensity δ (θ l)) *
          cosSqDensityDeriv δ (θ i) * cosSqDensityDeriv δ (θ j) * g θ).continuousOn).congr_fun
      (fun θ _ ↦ ?_) (measurableSet_paramBox _ δ)
    dsimp only; rw [cosSqProdDensity_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨Ne.symm hij,
        Finset.mem_univ j⟩), ← cosSqDensity_mul_cosSqScore hδ (θ i),
      ← cosSqDensity_mul_cosSqScore hδ (θ j)]; ring

private lemma integrableOn_dataScore_mul_dataScore {w m n : ℕ} {Ytilde : Type*} [Fintype Ytilde]
    (δ : ℝ) {Qtilde : Fin w → Ytilde → ℝ} (hQt : IsMechanism Qtilde) (P : Fin w → ℝ)
    (B : Fin (m + 1) → Fin w → ℝ)
    (hbox : ∀ θ ∈ paramBox (m + 1) δ, perturbedDist P B θ ∈ probSimplexInterior w)
    (yn : Fin n → Ytilde) (i j : Fin (m + 1)) :
    IntegrableOn (fun θ ↦ cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn *
        (dataScore Qtilde P B θ yn i * dataScore Qtilde P B θ yn j))
      (paramBox (m + 1) δ) volume := by
  classical
  rw [show (fun θ ↦ cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn *
      (dataScore Qtilde P B θ yn i * dataScore Qtilde P B θ yn j)) = fun θ ↦ cosSqProdDensity δ θ *
        ∑ t₁, ∑ t₂, sampleProb Qtilde (perturbedDist P B θ) n yn * (scoreDir Qtilde
          (perturbedDist P B θ) (B i) (yn t₁) * scoreDir Qtilde (perturbedDist P B θ) (B j)
            (yn t₂)) from funext fun θ ↦ by
    simp only [dataScore, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]]
  refine integrableOn_paramBox_of_continuousOn ((continuous_cosSqProdDensity δ).continuousOn.mul
    (continuousOn_sum_finset Finset.univ fun t₁ _ ↦
      continuousOn_sum_finset Finset.univ fun t₂ _ ↦ ?_))
  by_cases hsup : yn t₁ ∈ mechSupport Qtilde ∧ yn t₂ ∈ mechSupport Qtilde
  · exact (continuous_sampleProb_perturbed Qtilde P B yn).continuousOn.mul
      (((continuousOn_scoreDir_dist hQt (B i) hsup.1).comp
        (continuous_perturbedDist P B).continuousOn fun θ hθ ↦ hbox θ hθ).mul
        ((continuousOn_scoreDir_dist hQt (B j) hsup.2).comp
          (continuous_perturbedDist P B).continuousOn fun θ hθ ↦ hbox θ hθ))
  · obtain ⟨t, ht⟩ : ∃ t, yn t ∉ mechSupport Qtilde :=
      not_and_or.mp hsup |>.elim (fun h ↦ ⟨t₁, h⟩) (fun h ↦ ⟨t₂, h⟩)
    refine continuousOn_const.congr (f := fun _ ↦ (0 : ℝ)) fun θ _ ↦ ?_
    dsimp only; rw [sampleProb_apply, Finset.prod_eq_zero (Finset.mem_univ t)
      (outputMarginal_eq_zero_of_notMem_mechSupport hQt (perturbedDist P B θ) ht), zero_mul]

private lemma integrableOn_dataScore_mul_cosSqScore {w m n : ℕ} {Ytilde : Type*} [Fintype Ytilde]
    {δ : ℝ} (hδ : 0 < δ) {Qtilde : Fin w → Ytilde → ℝ} (hQt : IsMechanism Qtilde)
    (P : Fin w → ℝ) (B : Fin (m + 1) → Fin w → ℝ)
    (hbox : ∀ θ ∈ paramBox (m + 1) δ, perturbedDist P B θ ∈ probSimplexInterior w)
    (yn : Fin n → Ytilde) (a b : Fin (m + 1)) :
    IntegrableOn (fun θ ↦ cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn *
        (dataScore Qtilde P B θ yn a * cosSqScore δ (θ b))) (paramBox (m + 1) δ) volume := by
  have := continuous_cosSqDensity δ; have := continuous_cosSqDensityDeriv δ
  have := continuous_sampleProbDerivCoord Qtilde P B yn a
  refine (integrableOn_paramBox_of_continuousOn (by fun_prop : Continuous fun θ ↦
    (∏ l ∈ Finset.univ.erase b, cosSqDensity δ (θ l)) * cosSqDensityDeriv δ (θ b) *
      sampleProbDerivCoord Qtilde P B θ yn a).continuousOn).congr_fun
    (fun θ hθ ↦ ?_) (measurableSet_paramBox _ δ)
  dsimp only; rw [cosSqProdDensity_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
    sampleProbDerivCoord_eq hQt P B (hbox θ hθ) yn a, ← cosSqDensity_mul_cosSqScore hδ (θ b)]; ring

private lemma sum_integral_dataScore_mul_cosSqScore {w m n : ℕ} {Ytilde : Type*} [Fintype Ytilde]
    {δ : ℝ} (hδ : 0 < δ) {Qtilde : Fin w → Ytilde → ℝ} (hQt : IsMechanism Qtilde)
    (P : Fin w → ℝ) {B : Fin (m + 1) → Fin w → ℝ} (hB_mem : ∀ i, B i ∈ directionSubspace w)
    (hbox : ∀ θ ∈ paramBox (m + 1) δ, perturbedDist P B θ ∈ probSimplexInterior w)
    (i j : Fin (m + 1)) :
    ∑ yn : Fin n → Ytilde, ∫ θ in paramBox (m + 1) δ,
      cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn *
        (dataScore Qtilde P B θ yn i * cosSqScore δ (θ j)) = 0 := by
  rw [← integral_sum_finset Finset.univ fun yn _ ↦
    integrableOn_dataScore_mul_cosSqScore hδ hQt P B hbox yn i j,
    setIntegral_congr_fun (measurableSet_paramBox _ δ) fun θ hθ ↦ ?_, integral_zero]
  have hs : ∑ yn : Fin n → Ytilde,
      sampleProb Qtilde (perturbedDist P B θ) n yn * dataScore Qtilde P B θ yn i = 0 := by
    simp_rw [dataScore, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun t _ ↦ by
      rw [sum_sampleProb_mul_coord hQt (probSimplexInterior_subset_probSimplex (hbox θ hθ)) _ t,
        sum_outputMarginal_mul_scoreDir hQt (hbox θ hθ) (hB_mem i)]
  rw [show ∑ yn, cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn *
      (dataScore Qtilde P B θ yn i * cosSqScore δ (θ j)) = cosSqProdDensity δ θ *
    cosSqScore δ (θ j) * ∑ yn, sampleProb Qtilde (perturbedDist P B θ) n yn *
      dataScore Qtilde P B θ yn i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hs, mul_zero]

private lemma sum_integral_totalScore_mul_totalScore {w m n : ℕ} {Ytilde : Type*} [Fintype Ytilde]
    {δ : ℝ} (hδ : 0 < δ) {Qtilde : Fin w → Ytilde → ℝ} (hQt : IsMechanism Qtilde)
    (P : Fin w → ℝ) {B : Fin (m + 1) → Fin w → ℝ} (hB_mem : ∀ i, B i ∈ directionSubspace w)
    (hbox : ∀ θ ∈ paramBox (m + 1) δ, perturbedDist P B θ ∈ probSimplexInterior w)
    (i j : Fin (m + 1)) :
    (∀ yn : Fin n → Ytilde, IntegrableOn (fun θ ↦ cosSqProdDensity δ θ *
      sampleProb Qtilde (perturbedDist P B θ) n yn *
        (totalScore δ Qtilde P B θ yn i * totalScore δ Qtilde P B θ yn j))
      (paramBox (m + 1) δ) volume) ∧
      ∑ yn : Fin n → Ytilde, ∫ θ in paramBox (m + 1) δ,
        cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn *
          (totalScore δ Qtilde P B θ yn i * totalScore δ Qtilde P B θ yn j) =
        (n : ℝ) * expectFisherMatrix Qtilde B P δ i j +
          (if i = j then Real.pi ^ 2 / δ ^ 2 else 0) := by
  classical
  let wt θ yn := cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn
  let D θ (yn : Fin n → Ytilde) k := dataScore Qtilde P B θ yn k
  let C (θ : Fin (m + 1) → ℝ) k := cosSqScore δ (θ k); let box := paramBox (m + 1) δ
  have ht1 (yn : Fin n → Ytilde) := integrableOn_dataScore_mul_dataScore δ hQt P B hbox yn i j
  have ht2 (yn : Fin n → Ytilde) := integrableOn_dataScore_mul_cosSqScore hδ hQt P B hbox yn i j
  have ht3 (yn : Fin n → Ytilde) : IntegrableOn (fun θ ↦ wt θ yn * (C θ i * D θ yn j)) box volume :=
    (integrableOn_dataScore_mul_cosSqScore hδ hQt P B hbox yn j i).congr_fun
      (fun _ _ ↦ by ring) (measurableSet_paramBox _ δ)
  have ht4 (yn : Fin n → Ytilde) : IntegrableOn (fun θ ↦ wt θ yn * (C θ i * C θ j)) box volume :=
    integrableOn_cosSqProd_mul_cosSqScore_mul hδ _ (continuous_sampleProb_perturbed Qtilde P B yn)
      (fun θ hθ ↦ by have hp := probSimplexInterior_subset_probSimplex (hbox θ hθ)
                     rw [abs_of_nonneg (sampleProb_nonneg hQt hp n yn)]
                     exact sampleProb_le_one hQt hp n yn) i j
  refine ⟨fun yn ↦ (((ht1 yn).add (ht2 yn)).add ((ht3 yn).add (ht4 yn))).congr_fun
    (fun _ _ ↦ by dsimp only [Pi.add_apply, totalScore, D, C]; ring)
    (measurableSet_paramBox _ δ), ?_⟩
  have hadd yn : ∫ θ in box, wt θ yn * (totalScore δ Qtilde P B θ yn i *
      totalScore δ Qtilde P B θ yn j) = (∫ θ in box, wt θ yn * (D θ yn i * D θ yn j)) +
      (∫ θ in box, wt θ yn * (D θ yn i * C θ j)) + (∫ θ in box, wt θ yn * (C θ i * D θ yn j)) +
      (∫ θ in box, wt θ yn * (C θ i * C θ j)) := by
    have h12 := integral_add (ht1 yn) (ht2 yn)
    have h123 := integral_add ((ht1 yn).add (ht2 yn)) (ht3 yn)
    have h1234 := integral_add (((ht1 yn).add (ht2 yn)).add (ht3 yn)) (ht4 yn)
    simp only [Pi.add_apply] at h1234 h123 h12; rw [h123, h12] at h1234
    exact (setIntegral_congr_fun (measurableSet_paramBox _ δ) fun _ _ ↦ by
      dsimp only [totalScore, D, C]; ring).trans h1234
  have h1 : ∑ yn, ∫ θ in box, wt θ yn * (D θ yn i * D θ yn j) =
      (n : ℝ) * expectFisherMatrix Qtilde B P δ i j := by
    rw [← integral_sum_finset Finset.univ fun yn _ ↦ ht1 yn, expectFisherMatrix_apply,
      ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_paramBox _ δ) fun θ hθ ↦ ?_
    have hPθ := hbox θ hθ; have hPθs := probSimplexInterior_subset_probSimplex hPθ
    dsimp only [wt, D, dataScore]; simp_rw [mul_assoc, ← Finset.mul_sum]; rw [mul_left_comm]
    congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    simp_rw [show ∀ t₁ : Fin n, ∑ yn : Fin n → Ytilde, ∑ t₂, sampleProb Qtilde
        (perturbedDist P B θ) n yn * (scoreDir Qtilde (perturbedDist P B θ) (B i) (yn t₁) *
          scoreDir Qtilde (perturbedDist P B θ) (B j) (yn t₂)) =
        fisherMatrix Qtilde B (perturbedDist P B θ) i j from fun t₁ ↦ by
      rw [Finset.sum_comm, Finset.sum_eq_single t₁]
      · rw [sum_sampleProb_mul_coord hQt hPθs (fun y ↦ scoreDir Qtilde (perturbedDist P B θ)
          (B i) y * scoreDir Qtilde (perturbedDist P B θ) (B j) y) t₁, fisherMatrix_apply,
          fisherInfo_apply]
      · exact fun t₂ _ ht₂ ↦ sum_sampleProb_mul_coord_ne_eq_zero
          (sum_outputMarginal_mul_scoreDir hQt hPθ (hB_mem i)) (Ne.symm ht₂)
      · exact fun ht₁ ↦ absurd (Finset.mem_univ t₁) ht₁]; simp
  have h4 : ∑ yn, ∫ θ in box, wt θ yn * (C θ i * C θ j) =
      if i = j then Real.pi ^ 2 / δ ^ 2 else 0 := by
    have hF := integrableOn_cosSqProd_mul_cosSqScore_mul hδ (fun _ ↦ 1) continuous_const
      (fun _ _ ↦ by norm_num) i j
    rw [← integral_sum_finset Finset.univ fun yn _ ↦ ht4 yn,
      setIntegral_congr_fun (measurableSet_paramBox _ δ) fun θ hθ ↦ show
        ∑ yn, wt θ yn * (C θ i * C θ j) = cosSqProdDensity δ θ * (C θ i * C θ j) by
        dsimp only [wt]; rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sampleProb_eq_one hQt
          (probSimplexInterior_subset_probSimplex (hbox θ hθ)) n, mul_one],
      setIntegral_paramBox_succAbove hδ.le i (by simpa using hF)]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      simp_rw [show ∀ (θ' : Fin m → ℝ) (z : ℝ), cosSqProdDensity δ (insCoord i z θ') *
            (C (insCoord i z θ') i * C (insCoord i z θ') i) =
          cosSqProdDensity δ θ' * (cosSqDensity δ z * (cosSqScore δ z) ^ 2) from fun _ _ ↦ by
        rw [cosSqProdDensity_insertNth]; simp [C, insCoord]; ring,
        intervalIntegral.integral_const_mul, intervalIntegral_cosSqDensity_mul_cosSqScore_sq hδ,
        integral_mul_const, setIntegral_cosSqProdDensity hδ, one_mul]
    · simp only [hij, ↓reduceIte]; obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      simp_rw [show ∀ (θ' : Fin m → ℝ) (z : ℝ), cosSqProdDensity δ (insCoord i z θ') *
            (C (insCoord i z θ') i * C (insCoord i z θ') (i.succAbove l)) =
          (cosSqProdDensity δ θ' * cosSqScore δ (θ' l)) * cosSqDensityDeriv δ z from fun _ _ ↦ by
        rw [cosSqProdDensity_insertNth]; simp [C, insCoord, ← cosSqDensity_mul_cosSqScore hδ]; ring,
        intervalIntegral.integral_const_mul, intervalIntegral_cosSqDensityDeriv hδ, mul_zero,
        integral_zero]
  dsimp only [wt, D, C, box] at hadd h1 h4
  rw [Finset.sum_congr rfl fun yn _ ↦ hadd yn]; simp only [Finset.sum_add_distrib]
  rw [h1, sum_integral_dataScore_mul_cosSqScore (n := n) hδ hQt P hB_mem hbox i j,
    show ∑ yn, ∫ θ in paramBox (m + 1) δ, cosSqProdDensity δ θ * sampleProb Qtilde
        (perturbedDist P B θ) n yn * (cosSqScore δ (θ i) * dataScore Qtilde P B θ yn j) = 0 by
      simp_rw [mul_comm (cosSqScore δ _)]
      exact sum_integral_dataScore_mul_cosSqScore (n := n) hδ hQt P hB_mem hbox j i, h4]; ring

private lemma bayesianCRLB_cosSqPrior_succ {w m n : ℕ} {Y Ytilde : Type*}
    [Fintype Y] [Fintype Ytilde] {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q)
    {Qtilde : Fin w → Ytilde → ℝ} (hdeg : Degrades Q Qtilde) {P : Fin w → ℝ}
    {B : Fin (m + 1) → Fin w → ℝ} (hB_mem : ∀ i, B i ∈ directionSubspace w)
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0) {δ : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ ∈ paramBox (m + 1) δ, perturbedDist P B θ ∈ probSimplexInterior w)
    (Phat_n : (Fin n → Ytilde) → Fin w → ℝ) :
    trInv ((n : ℝ) • expectFisherMatrix Q B P δ + (Real.pi ^ 2 / δ ^ 2) • 1) ≤
      ENNReal.ofReal (∫ θ in paramBox (m + 1) δ,
        cosSqProdDensity δ θ * mseAt Qtilde Phat_n (perturbedDist P B θ)) := by
  classical
  have hQt := isMechanism_of_degrades hQ hdeg
  let A := (n : ℝ) • expectFisherMatrix Qtilde B P δ + (Real.pi ^ 2 / δ ^ 2) • 1
  have hA : A.PosDef := posDef_add_smul_one
    (posSemidef_smul (expectFisherMatrix_posSemidef hQt B hδ hbox) (Nat.cast_nonneg n))
    (by positivity)
  refine (trInv_anti_of_sub_posSemidef (show (((n : ℝ) • expectFisherMatrix Q B P δ +
      (Real.pi ^ 2 / δ ^ 2) • 1) - A).PosSemidef by
    rw [show ((n : ℝ) • expectFisherMatrix Q B P δ + (Real.pi ^ 2 / δ ^ 2) • 1) - A =
        (n : ℝ) • (expectFisherMatrix Q B P δ - expectFisherMatrix Qtilde B P δ) by
      ext i j; simp [A, smul_eq_mul]; ring]
    exact posSemidef_smul (expectFisherMatrix_sub_posSemidef_of_degrades hQ hdeg B hδ hbox)
      (Nat.cast_nonneg n))).trans ?_
  rw [trInv_of_posDef hA]; refine ENNReal.ofReal_le_ofReal ?_
  let wt θ yn := cosSqProdDensity δ θ * sampleProb Qtilde (perturbedDist P B θ) n yn
  let err θ yn k := dotProduct (Phat_n yn - perturbedDist P B θ) (B k)
  let sc θ (yn : Fin n → Ytilde) j := totalScore δ Qtilde P B θ yn j; let box := paramBox (m + 1) δ
  have herr_sq_int yn k : IntegrableOn (fun θ ↦ wt θ yn * (err θ yn k) ^ 2) box volume :=
    integrableOn_paramBox_of_continuousOn (((continuous_cosSqProdDensity δ).mul
      (continuous_sampleProb_perturbed Qtilde P B yn)).mul (((continuous_const.sub
        (continuous_apply k)).congr fun θ ↦
          (estErrProj_eq P (Phat_n yn) hB_orth θ k).symm).pow 2)).continuousOn
  have hdiag_le (k : Fin (m + 1)) : A⁻¹ k k ≤
      ∑ yn : Fin n → Ytilde, ∫ θ in box, wt θ yn * (err θ yn k) ^ 2 := by
    let v := A⁻¹ *ᵥ Pi.single k 1; let S θ yn := ∑ j : Fin (m + 1), v j * sc θ yn j
    have hv_k : v k = A⁻¹ k k := by simp [v]
    have hvAv : dotProduct v (A *ᵥ v) = A⁻¹ k k := by
      have hAv : A *ᵥ v = Pi.single k 1 := by
        dsimp [v]; rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
          Matrix.one_mulVec]
      rw [hAv]; simpa [dotProduct, Pi.single_apply] using hv_k
    have hES_eq yn θ : wt θ yn * (err θ yn k * S θ yn) =
        ∑ j, v j * (wt θ yn * err θ yn k * sc θ yn j) := by
      simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hSS_eq yn θ : wt θ yn * (S θ yn) ^ 2 = ∑ i, ∑ j,
        (v i * v j) * (wt θ yn * (sc θ yn i * sc θ yn j)) := by
      simp only [S, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hES_int yn j := (sum_integral_err_mul_totalScore hδ hQt P hB_orth hbox Phat_n k j).1 yn
    have hSS_int (yn : Fin n → Ytilde) i j :=
      (sum_integral_totalScore_mul_totalScore hδ hQt P hB_mem hbox i j).1 yn
    have hES : ∑ yn, ∫ θ in box, wt θ yn * (err θ yn k * S θ yn) = A⁻¹ k k := by
      simp_rw [fun yn ↦ (by simp_rw [hES_eq yn]; exact sum_integral_const_mul (hES_int yn) :
        ∫ θ in box, wt θ yn * (err θ yn k * S θ yn) =
          ∑ j, v j * ∫ θ in box, wt θ yn * err θ yn k * sc θ yn j)]
      rw [Finset.sum_comm]
      have hterm j : ∑ yn, v j * ∫ θ in box, wt θ yn * err θ yn k * sc θ yn j =
          v j * if k = j then 1 else 0 := by
        rw [← Finset.mul_sum, (sum_integral_err_mul_totalScore hδ hQt P hB_orth hbox Phat_n k j).2]
      simp [hterm, hv_k]
    have hSS : ∑ yn, ∫ θ in box, wt θ yn * (S θ yn) ^ 2 = A⁻¹ k k := by
      simp_rw [fun yn ↦ (by
        rw [funext (hSS_eq yn), integral_sum_finset _ fun i _ ↦ integrable_sum_finset _ fun j _ ↦
          (hSS_int yn i j).const_mul (v i * v j)]
        exact Finset.sum_congr rfl fun i _ ↦ sum_integral_const_mul (hSS_int yn i) :
        ∫ θ in box, wt θ yn * (S θ yn) ^ 2 =
          ∑ i, ∑ j, (v i * v j) * ∫ θ in box, wt θ yn * (sc θ yn i * sc θ yn j))]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
        (by simpa [dotProduct, Matrix.mulVec, Finset.mul_sum] using hvAv)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, (sum_integral_totalScore_mul_totalScore hδ hQt P hB_mem hbox i j).2]
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> ring
    have hnonneg : 0 ≤ ∑ yn, ∫ θ in box, wt θ yn * (err θ yn k - S θ yn) ^ 2 :=
      Finset.sum_nonneg fun yn _ ↦ setIntegral_nonneg (measurableSet_paramBox _ δ) fun θ hθ ↦
        mul_nonneg (mul_nonneg (cosSqProdDensity_nonneg hδ.le θ) (sampleProb_nonneg hQt
          (probSimplexInterior_subset_probSimplex (hbox θ hθ)) n yn)) (sq_nonneg _)
    have hexpand yn : ∫ θ in box, wt θ yn * (err θ yn k - S θ yn) ^ 2 = (∫ θ in box, wt θ yn *
        (err θ yn k) ^ 2) - 2 * (∫ θ in box, wt θ yn * (err θ yn k * S θ yn)) +
        (∫ θ in box, wt θ yn * (S θ yn) ^ 2) := by
      have hab : IntegrableOn (fun θ ↦ wt θ yn * (err θ yn k * S θ yn)) box volume := by
        simp_rw [hES_eq yn]; exact integrable_sum_finset _ fun j _ ↦ (hES_int yn j).const_mul _
      have hb2 : IntegrableOn (fun θ ↦ wt θ yn * (S θ yn) ^ 2) box volume := by
        simp_rw [hSS_eq yn]; exact integrable_sum_finset _ fun i _ ↦
          integrable_sum_finset _ fun j _ ↦ (hSS_int yn i j).const_mul _
      have h1 := integral_sub (herr_sq_int yn k) (hab.const_mul 2)
      have h2 := integral_add ((herr_sq_int yn k).sub (hab.const_mul 2)) hb2
      simp only [Pi.sub_apply] at h1 h2; rw [h1, integral_const_mul] at h2
      rwa [show (fun θ ↦ wt θ yn * (err θ yn k - S θ yn) ^ 2) = fun θ ↦ wt θ yn * (err θ yn k) ^ 2 -
        2 * (wt θ yn * (err θ yn k * S θ yn)) + wt θ yn * (S θ yn) ^ 2 from funext fun _ ↦ by ring]
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hES, hSS]
      at hnonneg; linarith
  refine (Finset.sum_le_sum fun k _ ↦ hdiag_le k).trans ?_; rw [Finset.sum_comm]
  have herr_norm_int yn : IntegrableOn (fun θ ↦ wt θ yn * ∑ k, (err θ yn k) ^ 2) box volume := by
    simp_rw [Finset.mul_sum]; exact integrable_sum_finset _ fun k _ ↦ herr_sq_int yn k
  simp_rw [fun yn ↦ (by rw [← integral_sum_finset _ fun k _ ↦ herr_sq_int yn k]; exact
    setIntegral_congr_fun (measurableSet_paramBox _ δ) fun _ _ ↦ by rw [Finset.mul_sum] :
    ∑ k, ∫ θ in box, wt θ yn * (err θ yn k) ^ 2 = ∫ θ in box, wt θ yn * ∑ k, (err θ yn k) ^ 2)]
  rw [← integral_sum_finset _ fun yn _ ↦ herr_norm_int yn]
  refine (setIntegral_mono_on (integrable_sum_finset _ fun yn _ ↦ herr_norm_int yn)
    (integrableOn_paramBox_of_continuousOn ((continuous_cosSqProdDensity δ).continuousOn.mul
      (continuous_mseAt_perturbed Qtilde P B Phat_n).continuousOn))
    (measurableSet_paramBox (m + 1) δ) fun θ hθ ↦ ?_).trans_eq rfl
  dsimp only [Pi.mul_apply]; rw [mseAt_def, Finset.mul_sum]; simp_rw [← mul_assoc]
  exact Finset.sum_le_sum fun yn _ ↦ mul_le_mul_of_nonneg_left (bessel_le_sum_sq hB_orth _)
    (mul_nonneg (cosSqProdDensity_nonneg hδ.le θ)
      (sampleProb_nonneg hQt (probSimplexInterior_subset_probSimplex (hbox θ hθ)) n yn))

/-- Multivariate Bayesian Cramér-Rao lower bound for the product $\cos^2$ prior on
$[-\delta, \delta]^{w-1}$ (`main.tex` eq. (58)): for any mechanism $Q$,
any degraded mechanism $\tilde{Q}$ ($Q \sqsupseteq \tilde{Q}$), any $P \in \Delta_w^\circ$, any
orthonormal basis $B$ of $\vec{\Delta}_w$, and any $n$-sample estimator $\hat{P}_n$,
$$\mathrm{tr}_{-1}\!\left(n \mathbb{E}_\Theta[J_{\tilde{P}^{(\Theta)}, Q; B}] +
\frac{\pi^2}{\delta^2} \mathbf{I}_{w-1}\right) \le
\mathbb{E}_\Theta[R_n(\tilde{Q}, \hat{P}_n; \tilde{P}^{(\Theta)})].$$ -/
theorem bayesianCRLB_cosSqPrior {w n : ℕ} {Y Ytilde : Type*} [Fintype Y] [Fintype Ytilde]
    {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q)
    {Qtilde : Fin w → Ytilde → ℝ} (hdeg : Degrades Q Qtilde)
    {P : Fin w → ℝ} {B : Fin (w - 1) → Fin w → ℝ}
    (hB_mem : ∀ i, B i ∈ directionSubspace w)
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hbox : ∀ θ ∈ paramBox (w - 1) δ, perturbedDist P B θ ∈ probSimplexInterior w)
    (Phat_n : (Fin n → Ytilde) → Fin w → ℝ) :
    trInv ((n : ℝ) • expectFisherMatrix Q B P δ + (Real.pi ^ 2 / δ ^ 2) • 1) ≤
      ENNReal.ofReal (∫ θ in paramBox (w - 1) δ,
        cosSqProdDensity δ θ * mseAt Qtilde Phat_n (perturbedDist P B θ)) := by
  rcases Nat.lt_or_ge w 2 with hw | hw
  · have : IsEmpty (Fin (w - 1)) := ⟨fun i ↦ by have := i.isLt; omega⟩
    rw [trInv_of_isEmpty]; exact bot_le
  · obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
    exact bayesianCRLB_cosSqPrior_succ hQ hdeg hB_mem hB_orth hδ hbox Phat_n

/-! ### Section 3: Regularized Fisher Trace, Compact Dini Exchange, and Theorem 7 -/

/-- Regularized Fisher inverse trace $\overline{R}_n(Q) = \mathrm{tr}_{-1}\!\left((1 + C n^{-1/4})
J_{P, Q; B} + \pi^2 n^{-1/2} \mathbf{I}_{w-1}\right)$ (`\label{eq:UnifAsympCRLBLimit}`,
`main.tex` line 579). -/
noncomputable def regFisherTrInv {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (B : Fin (w - 1) → Fin w → ℝ) (P : Fin w → ℝ) (C : ℝ) (n : ℕ) : ℝ≥0∞ :=
  trInv ((1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ))) • fisherMatrix Q B P +
    (Real.pi ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) •
      (1 : Matrix (Fin (w - 1)) (Fin (w - 1)) ℝ))

/-- Definitional unfolding of `regFisherTrInv`. -/
lemma regFisherTrInv_def {w : ℕ} {Y : Type*} [Fintype Y] (Q : Fin w → Y → ℝ)
    (B : Fin (w - 1) → Fin w → ℝ) (P : Fin w → ℝ) (C : ℝ) (n : ℕ) :
    regFisherTrInv Q B P C n = trInv ((1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ))) • fisherMatrix Q B P +
      (Real.pi ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) • 1) := by rfl

private lemma ofReal_mul_trInv_smul {m : Type*} [Fintype m] [DecidableEq m] {c : ℝ} (hc : 0 < c)
    (M : Matrix m m ℝ) : ENNReal.ofReal c * trInv (c • M) = trInv M := by
  by_cases hM : M.PosDef
  · have hinv : (c • M)⁻¹ = c⁻¹ • M⁻¹ := Matrix.inv_eq_right_inv <| by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit)]
    rw [trInv_of_posDef (posDef_smul hM hc), trInv_of_posDef hM, hinv, Matrix.trace_smul,
      smul_eq_mul, ← ENNReal.ofReal_mul hc.le, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  · have hcM : ¬ (c • M).PosDef := fun h ↦ hM <| by
      simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using posDef_smul h (inv_pos.mpr hc)
    rw [trInv_of_not_posDef hcM, trInv_of_not_posDef hM,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']

private lemma regFisherTrInv_mono {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) (B : Fin (w - 1) → Fin w → ℝ) {P : Fin w → ℝ} (hPs : P ∈ probSimplex w)
    {C : ℝ} (hC : 0 ≤ C) {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    regFisherTrInv Q B P C n₁ ≤ regFisherTrInv Q B P C n₂ := by
  have hn1 : (0 : ℝ) < n₁ := Nat.cast_pos.mpr (by omega)
  refine trInv_anti_of_sub_posSemidef ?_
  rw [show ((1 + C * (n₁ : ℝ) ^ (-(1 / 4 : ℝ))) • fisherMatrix Q B P + (Real.pi ^ 2 *
      (n₁ : ℝ) ^ (-(1 / 2 : ℝ))) • (1 : Matrix _ _ ℝ)) - ((1 + C * (n₂ : ℝ) ^ (-(1 / 4 : ℝ))) •
      fisherMatrix Q B P + (Real.pi ^ 2 * (n₂ : ℝ) ^ (-(1 / 2 : ℝ))) • 1) = (C * ((n₁ : ℝ) ^
      (-(1 / 4 : ℝ)) - (n₂ : ℝ) ^ (-(1 / 4 : ℝ)))) • fisherMatrix Q B P + (Real.pi ^ 2 *
      ((n₁ : ℝ) ^ (-(1 / 2 : ℝ)) - (n₂ : ℝ) ^ (-(1 / 2 : ℝ)))) • 1 by
    ext i j; simp [smul_eq_mul]; ring]
  exact (posSemidef_smul (posSemidef_fisherMatrix hQ B hPs) (mul_nonneg hC (sub_nonneg.mpr
    (Real.rpow_le_rpow_of_nonpos hn1 (Nat.cast_le.mpr hle) (by norm_num))))).add
    (posSemidef_smul_one (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
      (Real.rpow_le_rpow_of_nonpos hn1 (Nat.cast_le.mpr hle) (by norm_num)))))

private lemma regFisherMat_posDef {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) (B : Fin (w - 1) → Fin w → ℝ) {P : Fin w → ℝ} (hPs : P ∈ probSimplex w)
    {n : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    ((1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ))) • fisherMatrix Q B P +
      (Real.pi ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) • (1 : Matrix _ _ ℝ)).PosDef :=
  posDef_add_smul_one (posSemidef_smul (posSemidef_fisherMatrix hQ B hPs) (by positivity))
    (mul_pos (pow_pos Real.pi_pos 2) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _))

private lemma continuousAt_ofReal_trace_inv {m : Type*} [Fintype m] [DecidableEq m]
    {X : Matrix m m ℝ} (hX : X.PosDef) :
    ContinuousAt (fun A : Matrix m m ℝ ↦ ENNReal.ofReal (A⁻¹).trace) X := by
  have hinv : ContinuousAt (fun A : Matrix m m ℝ ↦ A⁻¹) X := by
    simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
    exact (continuous_id.matrix_det.continuousAt.inv₀ hX.det_pos.ne').smul
      continuous_id.matrix_adjugate.continuousAt
  exact ENNReal.continuous_ofReal.continuousAt.comp
    ((Continuous.matrix_trace continuous_id).continuousAt.comp hinv)

private lemma dotProduct_mulVec_eq_zero_of_posSemidef {m : Type*} [Fintype m]
    {F : Matrix m m ℝ} (hF : F.PosSemidef) {v : m → ℝ} (hv : dotProduct v (F *ᵥ v) = 0) :
    F *ᵥ v = 0 := by
  let u := F *ᵥ v; let c := dotProduct u u; let a := dotProduct u (F *ᵥ u); let t := -c / (a + 1)
  have ha : 0 ≤ a := by simpa using hF.dotProduct_mulVec_nonneg u
  have hsymm : dotProduct v (F *ᵥ u) = c := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      show Fᵀ = F by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hF.1.eq,
      dotProduct_comm]
  have hq := hF.dotProduct_mulVec_nonneg (v + t • u)
  simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, hv, hsymm, zero_add] at hq
  have hmul : 0 ≤ (a + 1) ^ 2 * (t * c + t * (c + t * a)) := mul_nonneg (sq_nonneg _) hq
  rw [show (a + 1) ^ 2 * (t * c + t * (c + t * a)) = -(c ^ 2 * (a + 2)) by
    dsimp [t]; field_simp [(by positivity : a + 1 ≠ 0)]; ring] at hmul
  have hc0 : c = 0 := by nlinarith [sq_nonneg c]
  ext i; by_contra hi
  exact absurd hc0 (Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩).ne'

private lemma dotProduct_mulVec_le_dotProduct_mul_trace {m : Type*} [Fintype m]
    {B : Matrix m m ℝ} (hB : B.PosSemidef) (v : m → ℝ) :
    dotProduct v (B *ᵥ v) ≤ dotProduct v v * B.trace := by
  classical
  have hB_symm i j : B j i = B i j := by
    simpa [star_trivial] using congrFun (congrFun hB.1.eq i) j
  have heb a b : dotProduct (Pi.single a (1 : ℝ)) (B *ᵥ Pi.single b 1) = B a b := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  have hpair i j : 2 * (v i * B i j * v j) ≤ (v i) ^ 2 * B j j + (v j) ^ 2 * B i i := by
    have h := hB.dotProduct_mulVec_nonneg (v i • Pi.single j 1 - v j • Pi.single i 1)
    simp only [star_trivial, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, heb, hB_symm i j] at h; linarith
  rw [← mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
    show 2 * dotProduct v (B *ᵥ v) = ∑ i, ∑ j, 2 * (v i * B i j * v j) by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    show 2 * (dotProduct v v * B.trace) = ∑ i, ∑ j, ((v i) ^ 2 * B j j + (v j) ^ 2 * B i i) by
      simp only [dotProduct, Matrix.trace, Matrix.diag, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]; ring]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j

private lemma tendsto_regFisherTrInv {w : ℕ} {Y : Type*} [Fintype Y] {Q : Fin w → Y → ℝ}
    (hQ : IsMechanism Q) (B : Fin (w - 1) → Fin w → ℝ) {P : Fin w → ℝ} (hPs : P ∈ probSimplex w)
    {C : ℝ} (hC : 0 ≤ C) :
    Filter.Tendsto (regFisherTrInv Q B P C) Filter.atTop (nhds (trInv (fisherMatrix Q B P))) := by
  classical
  let F := fisherMatrix Q B P; let α : ℕ → ℝ := fun n ↦ 1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ))
  let β : ℕ → ℝ := fun n ↦ Real.pi ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))
  let M : ℕ → Matrix (Fin (w - 1)) (Fin (w - 1)) ℝ := fun n ↦ α n • F + β n • 1
  have hβ_ten : Filter.Tendsto β Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Real.pi ^ 2)).mul
      ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have hβ_pos n (hn : 1 ≤ n) : 0 < β n :=
    mul_pos (pow_pos Real.pi_pos 2) (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
  by_cases hF : F.PosDef
  · have hα : Filter.Tendsto α Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := C)).mul
        ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop))
    rw [trInv_of_posDef hF]
    exact ((continuousAt_ofReal_trace_inv hF).tendsto.comp (by
      simpa using (hα.smul (tendsto_const_nhds (x := F))).add (hβ_ten.smul
        (tendsto_const_nhds (x := (1 : Matrix (Fin (w - 1)) (Fin (w - 1)) ℝ)))))).congr'
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn using
        (trInv_of_posDef (regFisherMat_posDef hQ B hPs hn hC)).symm)
  · rw [trInv_of_not_posDef hF, ENNReal.tendsto_nhds_top_iff_nnreal]
    have hF_psd := posSemidef_fisherMatrix hQ B hPs
    obtain ⟨v, hv_ne, hv_nonpos⟩ : ∃ v ≠ 0, ¬ (0 < dotProduct v (F *ᵥ v)) := by
      by_contra! h; exact hF (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hF_psd.1, h⟩)
    have hFv : F *ᵥ v = 0 := dotProduct_mulVec_eq_zero_of_posSemidef hF_psd
      (le_antisymm (not_lt.mp hv_nonpos) (by simpa using hF_psd.dotProduct_mulVec_nonneg v))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    have hvv_pos : 0 < dotProduct v v :=
      Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    intro x; have hx1 : 0 < (x : ℝ) + 1 := add_pos_of_nonneg_of_pos x.coe_nonneg zero_lt_one
    filter_upwards [Filter.eventually_ge_atTop 1,
      (tendsto_order.1 hβ_ten).2 _ (inv_pos.mpr hx1)] with n hn hβ_lt
    have hMn_pd := regFisherMat_posDef hQ B hPs hn hC
    have hMinv_v : (M n)⁻¹ *ᵥ v = (β n)⁻¹ • v := by
      have h1 := congrArg ((β n)⁻¹ • (M n)⁻¹.mulVec ·) (by
        simp [M, Matrix.add_mulVec, Matrix.smul_mulVec, hFv] : M n *ᵥ v = β n • v)
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        hMn_pd.isUnit), Matrix.one_mulVec, Matrix.mulVec_smul, smul_smul,
        inv_mul_cancel₀ (hβ_pos n hn).ne', one_smul, eq_comm] at h1
    have htr_ge : (β n)⁻¹ ≤ ((M n)⁻¹).trace := le_of_mul_le_mul_left (by
      have hle := dotProduct_mulVec_le_dotProduct_mul_trace hMn_pd.inv.posSemidef v
      change dotProduct v ((M n)⁻¹ *ᵥ v) ≤ dotProduct v v * ((M n)⁻¹).trace at hle
      simpa [hMinv_v, dotProduct_smul, smul_eq_mul, mul_comm _ (dotProduct v v)] using hle) hvv_pos
    rw [regFisherTrInv, trInv_of_posDef hMn_pd]
    exact ENNReal.coe_lt_ofReal.mpr (by linarith [(lt_inv_comm₀ hx1 (hβ_pos n hn)).mpr hβ_lt])

private abbrev UnifBox {w : ℕ} (Y : Type*) [Fintype Y] (P : Fin w → ℝ)
    (B : Fin (w - 1) → Fin w → ℝ) (C : ℝ) (n : ℕ) : Prop :=
  ∀ θ ∈ paramBox (w - 1) ((n : ℝ) ^ (-(1 / 4 : ℝ))), perturbedDist P B θ ∈ probSimplexInterior w ∧
    ∀ {Q : Fin w → Y → ℝ}, IsMechanism Q → ((1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ))) •
      fisherMatrix Q B P - fisherMatrix Q B (perturbedDist P B θ)).PosSemidef

private lemma regFisherTrInv_le_nat_mul_worstCaseMSE {w : ℕ} {Y Ytilde : Type*} [Fintype Y]
    [Fintype Ytilde] {Q : Fin w → Y → ℝ} (hQ : IsMechanism Q) {Qtilde : Fin w → Ytilde → ℝ}
    (hdeg : Degrades Q Qtilde) (P : Fin w → ℝ) {B : Fin (w - 1) → Fin w → ℝ}
    (hB_mem : ∀ i, B i ∈ directionSubspace w)
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0) {C : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hbox : ∀ θ ∈ paramBox (w - 1) ((n : ℝ) ^ (-(1 / 4 : ℝ))),
      perturbedDist P B θ ∈ probSimplexInterior w ∧ ((1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ))) •
        fisherMatrix Q B P - fisherMatrix Q B (perturbedDist P B θ)).PosSemidef)
    (Phat_n : (Fin n → Ytilde) → Fin w → ℝ) :
    regFisherTrInv Q B P C n ≤ (n : ℝ≥0∞) * ENNReal.ofReal (worstCaseMSE Qtilde Phat_n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega); let δ := (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hn_pos _
  have hpi : Real.pi ^ 2 / δ ^ 2 = (n : ℝ) * (Real.pi ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [show δ ^ 2 = (n : ℝ) ^ (-(1 / 2 : ℝ)) by
        dsimp [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num,
      div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg,
      show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]; ring
  let M := (1 + C * δ) • fisherMatrix Q B P + (Real.pi ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) • 1
  have hsub_psd : ((n : ℝ) • M -
      ((n : ℝ) • expectFisherMatrix Q B P δ + (Real.pi ^ 2 / δ ^ 2) • 1)).PosSemidef := by
    rw [show (n : ℝ) • M - ((n : ℝ) • expectFisherMatrix Q B P δ + (Real.pi ^ 2 / δ ^ 2) • 1) =
        (n : ℝ) • ((1 + C * δ) • fisherMatrix Q B P - expectFisherMatrix Q B P δ) by
      ext i j; simp [M, smul_eq_mul, hpi]; ring]
    exact posSemidef_smul (smul_fisherMatrix_sub_expectFisherMatrix_posSemidef hQ B hδ_pos
      (fun θ hθ ↦ (hbox θ hθ).1) (fun θ hθ ↦ (hbox θ hθ).2)) hn_pos.le
  have hbcrlb := (trInv_anti_of_sub_posSemidef hsub_psd).trans
    (bayesianCRLB_cosSqPrior hQ hdeg hB_mem hB_orth hδ_pos (fun θ hθ ↦ (hbox θ hθ).1) Phat_n)
  have hint_le : (∫ θ in paramBox (w - 1) δ, cosSqProdDensity δ θ *
      mseAt Qtilde Phat_n (perturbedDist P B θ)) ≤ worstCaseMSE Qtilde Phat_n :=
    (setIntegral_mono_on (integrableOn_paramBox_of_continuousOn
        ((continuous_cosSqProdDensity δ).continuousOn.mul
          (continuous_mseAt_perturbed Qtilde P B Phat_n).continuousOn))
      ((integrableOn_paramBox_of_continuousOn
          (continuous_cosSqProdDensity δ).continuousOn).mul_const _)
      (measurableSet_paramBox (w - 1) δ) fun θ hθ ↦ mul_le_mul_of_nonneg_left
        (le_worstCaseMSE (isMechanism_of_degrades hQ hdeg) Phat_n
          (probSimplexInterior_subset_probSimplex (hbox θ hθ).1))
        (cosSqProdDensity_nonneg hδ_pos.le θ)).trans_eq
      (by rw [integral_mul_const, setIntegral_cosSqProdDensity hδ_pos, one_mul])
  have hle := mul_le_mul_right (hbcrlb.trans (ENNReal.ofReal_le_ofReal hint_le)) (ENNReal.ofReal n)
  rwa [ofReal_mul_trInv_smul hn_pos M, ENNReal.ofReal_natCast] at hle

/-- Compact Dini exchange (`main.tex` Appendix C-C):
for any compact set $\mathcal{Q}$ of mechanisms and $P \in \Delta_w^\circ$,
$\liminf_{n \to \infty} \inf_{Q \in \mathcal{Q}} \overline{R}_n(Q) =
\inf_{Q \in \mathcal{Q}} \mathrm{tr}_{-1}(J_{P, Q; B})$. -/
theorem liminf_iInf_regFisherTrInv_eq {w : ℕ} {Y : Type*} [Fintype Y]
    {𝒬 : Set (Fin w → Y → ℝ)} (h𝒬_comp : IsCompact 𝒬)
    (h𝒬_mech : ∀ Q ∈ 𝒬, IsMechanism Q) (B : Fin (w - 1) → Fin w → ℝ)
    {P : Fin w → ℝ} (hP : P ∈ probSimplexInterior w) {C : ℝ} (hC : 0 ≤ C) :
    Filter.liminf (fun n : ℕ ↦ ⨅ Q ∈ 𝒬, regFisherTrInv Q B P C n) Filter.atTop =
      ⨅ Q ∈ 𝒬, trInv (fisherMatrix Q B P) := by
  have hPs := probSimplexInterior_subset_probSimplex hP
  refine Filter.Tendsto.liminf_eq (tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩)
  · obtain ⟨b, hab, hbL⟩ := exists_between ha
    have : CompactSpace ↑𝒬 := isCompact_iff_compactSpace.mp h𝒬_comp
    have hcont (n : ℕ) (hn : 1 ≤ n) :
        Continuous (fun Q : ↑𝒬 ↦ regFisherTrInv Q.1 B P C n) := by
      let M : (Fin w → Y → ℝ) → Matrix (Fin (w - 1)) (Fin (w - 1)) ℝ := fun Q ↦ (1 + C * (n : ℝ) ^
        (-(1 / 4 : ℝ))) • fisherMatrix Q B P + (Real.pi ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) • 1
      have hM : ContinuousOn M 𝒬 := (((continuousOn_fisherMatrix B hP).mono h𝒬_mech).const_smul
        (1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ)))).add (continuousOn_const (c := _))
      exact (ContinuousOn.congr (f := fun Q ↦ ENNReal.ofReal ((M Q)⁻¹).trace)
        (fun Q hQ ↦ (continuousAt_ofReal_trace_inv
          (regFisherMat_posDef (h𝒬_mech Q hQ) B hPs hn hC)).comp_continuousWithinAt (f := M)
          (hM Q hQ)) fun Q hQ ↦
          trInv_of_posDef (regFisherMat_posDef (h𝒬_mech Q hQ) B hPs hn hC)).domRestrict
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun n : {n : ℕ // 1 ≤ n} ↦
        (fun Q : ↑𝒬 ↦ regFisherTrInv Q.1 B P C n.1) ⁻¹' Set.Ioi b)
      (fun n ↦ isOpen_Ioi.preimage (hcont n.1 n.2)) fun Q _ ↦ by
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (((tendsto_order.1
          (tendsto_regFisherTrInv (h𝒬_mech Q.1 Q.2) B hPs hC)).1 b
            (hbL.trans_le (biInf_le (fun Q' ↦ trInv (fisherMatrix Q' B P)) Q.2))).and
            (Filter.eventually_ge_atTop 1))
        exact Set.mem_iUnion.mpr ⟨⟨N, (hN N le_rfl).2⟩, (hN N le_rfl).1⟩
    refine Filter.eventually_atTop.mpr ⟨max 1 (t.sup fun n ↦ n.1), fun n hn ↦ hab.trans_le
      (le_iInf₂ fun Q hQ ↦ ?_)⟩
    obtain ⟨n₀, hn₀t, hn₀⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ ⟨Q, hQ⟩))
    exact le_of_lt hn₀ |>.trans (regFisherTrInv_mono (h𝒬_mech Q hQ) B hPs hC n₀.2
      ((le_trans (Finset.le_sup hn₀t) (le_max_right 1 _)).trans hn))
  · obtain ⟨Q, hQ, hQa⟩ : ∃ Q ∈ 𝒬, trInv (fisherMatrix Q B P) < a := by
      by_contra! h; exact not_le_of_gt ha (le_iInf₂ fun Q hQ ↦ h Q hQ)
    refine Filter.Eventually.of_forall fun n ↦ (biInf_le (fun Q' ↦ regFisherTrInv Q' B P C n)
      hQ).trans_lt ((trInv_anti_of_sub_posSemidef ?_).trans_lt hQa)
    rw [show (1 + C * (n : ℝ) ^ (-(1 / 4 : ℝ))) • fisherMatrix Q B P + (Real.pi ^ 2 * (n : ℝ) ^
        (-(1 / 2 : ℝ))) • (1 : Matrix _ _ ℝ) - fisherMatrix Q B P = (C * (n : ℝ) ^
        (-(1 / 4 : ℝ))) • fisherMatrix Q B P + (Real.pi ^ 2 * (n : ℝ) ^ (-(1 / 2 : ℝ))) • 1 by
      ext i j; simp [smul_eq_mul]; ring]
    exact (posSemidef_smul (posSemidef_fisherMatrix (h𝒬_mech Q hQ) B hPs)
      (by positivity)).add (posSemidef_smul_one (by positivity))

private lemma iInf_trInv_le_liminf_of_box {w : ℕ} (hw : 2 ≤ w) {Y : Type*} [Fintype Y]
    {𝒬 : Set (Fin w → Y → ℝ)} (h𝒬_comp : IsCompact 𝒬) (h𝒬_mech : ∀ Q ∈ 𝒬, IsMechanism Q)
    (g : ℕ → ℝ≥0∞) (hg : ∀ P ∈ probSimplexInterior w, ∀ (B : Fin (w - 1) → Fin w → ℝ),
      (∀ i, B i ∈ directionSubspace w) → (∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0) →
      ∀ (N : ℕ) (C : ℝ), 1 ≤ N → 0 < C → (∀ n, N ≤ n → UnifBox Y P B C n) →
      ∀ n : ℕ, N ≤ n → (⨅ Q ∈ 𝒬, regFisherTrInv Q B P C n) / (n : ℝ≥0∞) ≤ g n) :
    ⨆ P ∈ probSimplexInterior w, ⨅ Q ∈ 𝒬,
        trInv (fisherMatrix Q
          (subspaceONB (directionSubspace w) (finrank_directionSubspace w)) P) ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * g n) Filter.atTop := by
  let B := subspaceONB (directionSubspace w) (finrank_directionSubspace w)
  refine iSup₂_le fun P hP ↦ ?_
  obtain ⟨N, hN, C, hC, hbox⟩ := fisherMatrix_le_const_mul_of_mem_box hw Y hP
    (subspaceONB_mem _ _) (dotProduct_subspaceONB _ _)
  rw [← liminf_iInf_regFisherTrInv_eq h𝒬_comp h𝒬_mech B hP hC.le]
  refine Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n))]
  exact hg P hP B (subspaceONB_mem _ _) (dotProduct_subspaceONB _ _) N C hN hC hbox n hn

private lemma iInf_regFisherTrInv_le_div_nat {w n : ℕ} {Y Ytilde : Type*} [Fintype Y]
    [Fintype Ytilde] {𝒬 : Set (Fin w → Y → ℝ)} (h𝒬_mech : ∀ Q ∈ 𝒬, IsMechanism Q)
    (P : Fin w → ℝ) {B : Fin (w - 1) → Fin w → ℝ} (hB_mem : ∀ i, B i ∈ directionSubspace w)
    (hB_orth : ∀ i j, dotProduct (B i) (B j) = if i = j then 1 else 0) {C : ℝ} (hn : 1 ≤ n)
    (hbox : UnifBox Y P B C n) {Qtilde : Fin w → Ytilde → ℝ} (hdeg : ∃ Q ∈ 𝒬, Degrades Q Qtilde)
    (Phat_n : (Fin n → Ytilde) → Fin w → ℝ) :
    (⨅ Q ∈ 𝒬, regFisherTrInv Q B P C n) / (n : ℝ≥0∞) ≤
      ENNReal.ofReal (worstCaseMSE Qtilde Phat_n) := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ENNReal.div_le_iff_le_mul (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n)), mul_comm]
  obtain ⟨Q, hQ, hQq⟩ := hdeg
  exact (biInf_le (fun Q' ↦ regFisherTrInv Q' B P C n) hQ).trans
    (regFisherTrInv_le_nat_mul_worstCaseMSE (h𝒬_mech Q hQ) hQq P hB_mem hB_orth hn
      (fun θ hθ ↦ ⟨(hbox θ hθ).1, (hbox θ hθ).2 (h𝒬_mech Q hQ)⟩) Phat_n)

/-- Uniform Asymptotic Cramér-Rao Lower Bound (`main.tex` Section V-A, Theorem 7): if a compact
set $\mathcal{Q}$ of mechanisms on a fixed finite output
alphabet $Y$ degrades a class $\tilde{\mathcal{Q}}$ of mechanisms on $\tilde{Y}$, then
$$\sup_{P \in \Delta_w^\circ} \inf_{Q \in \mathcal{Q}} \mathrm{tr}_{-1}(J_{P, Q}) \le
\liminf_{n \to \infty} \inf_{\tilde{Q} \in \tilde{\mathcal{Q}}} \inf_{\hat{P}_n}
n \cdot R_n(\tilde{Q}, \hat{P}_n).$$ -/
theorem unifAsympCRLB {w : ℕ} (hw : 2 ≤ w) {Y Ytilde : Type*} [Fintype Y] [Fintype Ytilde]
    {𝒬 : Set (Fin w → Y → ℝ)} (h𝒬_comp : IsCompact 𝒬)
    (h𝒬_mech : ∀ Q ∈ 𝒬, IsMechanism Q) (𝒬tilde : Set (Fin w → Ytilde → ℝ))
    (hdeg : ∀ Qtilde ∈ 𝒬tilde, ∃ Q ∈ 𝒬, Degrades Q Qtilde) :
    ⨆ P ∈ probSimplexInterior w, ⨅ Q ∈ 𝒬,
        trInv (fisherMatrix Q
          (subspaceONB (directionSubspace w) (finrank_directionSubspace w)) P) ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) *
        ⨅ Qtilde ∈ 𝒬tilde, ⨅ Phat_n : (Fin n → Ytilde) → Fin w → ℝ,
          ENNReal.ofReal (worstCaseMSE Qtilde Phat_n)) Filter.atTop :=
  iInf_trInv_le_liminf_of_box hw h𝒬_comp h𝒬_mech _
    fun P _ _ hBm hBo _ _ hN _ hbox n hn ↦ le_iInf₂ fun Qtilde hQt ↦ le_iInf fun Phat_n ↦
      iInf_regFisherTrInv_le_div_nat h𝒬_mech P hBm hBo (hN.trans hn) (hbox n hn)
        (hdeg Qtilde hQt) Phat_n

/-- Specialization of `unifAsympCRLB` to classes of mechanisms with arbitrary finite output
alphabets `Fin m` (`m : ℕ`), directly matching `optPUTFinite` and `optPUT`. -/
theorem unifAsympCRLB_fin {w : ℕ} (hw : 2 ≤ w) {Y : Type*} [Fintype Y]
    {𝒬 : Set (Fin w → Y → ℝ)} (h𝒬_comp : IsCompact 𝒬)
    (h𝒬_mech : ∀ Q ∈ 𝒬, IsMechanism Q)
    (𝒬tilde : ∀ m : ℕ, Set (Fin w → Fin m → ℝ))
    (hdeg : ∀ (m : ℕ) (Qtilde : Fin w → Fin m → ℝ),
      Qtilde ∈ 𝒬tilde m → ∃ Q ∈ 𝒬, Degrades Q Qtilde) :
    ⨆ P ∈ probSimplexInterior w, ⨅ Q ∈ 𝒬,
        trInv (fisherMatrix Q
          (subspaceONB (directionSubspace w) (finrank_directionSubspace w)) P) ≤
      Filter.liminf (fun n : ℕ ↦ (n : ℝ≥0∞) *
        ⨅ (m : ℕ) (Qtilde ∈ 𝒬tilde m) (Phat_n : (Fin n → Fin m) → Fin w → ℝ),
          ENNReal.ofReal (worstCaseMSE Qtilde Phat_n)) Filter.atTop :=
  iInf_trInv_le_liminf_of_box hw h𝒬_comp h𝒬_mech _
    fun P _ _ hBm hBo _ _ hN _ hbox n hn ↦ le_iInf fun m ↦ le_iInf₂ fun Qtilde hQt ↦
      le_iInf fun Phat_n ↦ iInf_regFisherTrInv_le_div_nat h𝒬_mech P hBm hBo (hN.trans hn)
        (hbox n hn) (hdeg m Qtilde hQt) Phat_n

end Papers.arxiv_2509_24173
