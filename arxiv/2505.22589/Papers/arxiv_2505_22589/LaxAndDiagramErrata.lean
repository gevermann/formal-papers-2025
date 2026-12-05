module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Bychkov, Alexey Litvinov, "On dual
   regime in Yang-Baxter deformed $\mathrm{O}(2N)$ sigma models", arXiv:2505.22589 (v2),
   https://arxiv.org/abs/2505.22589, DOI: https://doi.org/10.1007/JHEP10(2025)080. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.DynkinIndex
public import PaperLib.Geometry.Lie.BiInvariant
public import Mathlib.Algebra.Lie.Classical
public import Papers.arxiv_2505_22589.DualSpheresDiagrams
public import Papers.arxiv_2505_22589.GeneralSpheresFlow
public import Papers.arxiv_2505_22589.GeneralizedRicciFlow
public import Papers.arxiv_2505_22589.LaxAndMCYBE
public import Papers.arxiv_2505_22589.SphereDeformation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lax Connection, PCM Ricci/RG, and Restriction-Diagram Counterexamples (`arXiv:2505.22589v2`)

This module formalizes compiling counterexamples and non-vacuous witnesses for three source
discrepancies in Bychkov and Litvinov, *On dual regime in Yang-Baxter deformed $\mathrm{O}(2N)$
sigma models* (`arXiv:2505.22589v2`), proved under standard Lean axioms:

1. **Sec. 2.1, eqs. (2.9)–(2.10)**: sign of $\frac{d}{dt}(\lambda^{-2})$ for
   $\lambda^2(t) = (-h^\vee t)^{-1}$, scale-rescaled Einstein identity
   $\mathrm{Ric} = (h^\vee \lambda^2) G \neq h^\vee G$ for $\lambda^2 \neq 1$, and a coordinate
   counterexample on rescaled $\mathbb{S}^3$.
2. **Sec. 2.2, eqs. (2.30)–(2.31)**: non-flatness of the printed $\mathrm{YB}$-$G/H$ Lax pair
   (`ybSymmLaxPlus`, `ybSymmLaxMinus`) on $\mathrm{SO}(3)/\mathrm{SO}(2)$, contrasted with a
   flatness witness for the repaired Delduc–Magro–Vicedo Lax pair (`ybSymm_dmvLax_flat_iff`), plus
   a concrete $\mathfrak{sl}_2(\mathbb{C})$ instantiation of `drinfeldJimboR_isMYBE`.
3. **Sec. 3.1–3.2, eqs. (3.25), (3.41)**: failure of $(V, \omega)$ pullback along the left
   restriction arrows $\mathrm{YB}\text{-}\mathbb{S}^5 \to \mathrm{YB}\text{-}\mathbb{S}^3$ and
   $\mathrm{YB}\text{-}\mathbb{S}^7 \to \mathrm{YB}\text{-}\mathbb{S}^5$.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_22589

open Bundle Filter LieAlgebra Manifold Matrix Set VectorField
open LinearMap (BilinForm)
open scoped ContDiff Manifold Topology

/-! ### 1. PCM Einstein Scale & 1-Loop RG ODE Discrepancies (Eqs. (2.9)–(2.10)) -/

/-- **Counterexample to eq. (2.10)**: differentiating `(pcmRunningCouplingSq hDual s)⁻¹` yields
`-hDual`, not `+hDual`, whenever `hDual ≠ 0`. -/
theorem pcm_paper_rg_ode_fails (hDual t : ℝ) (hh : hDual ≠ 0) :
    deriv (fun s ↦ (pcmRunningCouplingSq hDual s)⁻¹) t = -hDual ∧
      deriv (fun s ↦ (pcmRunningCouplingSq hDual s)⁻¹) t ≠ hDual := by
  have hd : deriv (fun s ↦ (pcmRunningCouplingSq hDual s)⁻¹) t = -hDual := by
    linarith [neg_deriv_inv_pcmRunningCouplingSq hDual t]
  exact ⟨hd, fun h ↦ hh (by linarith)⟩

/-- Concrete $\mathrm{SU}(2)$ ($h^\vee = 2$) witness at $t = -1$ for `pcm_paper_rg_ode_fails`. -/
theorem pcm_paper_rg_ode_su2_witness :
    pcmRunningCouplingSq 2 (-1) = 1 / 2 ∧
      deriv (fun s ↦ (pcmRunningCouplingSq 2 s)⁻¹) (-1) = -2 ∧
      deriv (fun s ↦ (pcmRunningCouplingSq 2 s)⁻¹) (-1) ≠ 2 := by
  have hf := pcm_paper_rg_ode_fails 2 (-1) (by norm_num)
  exact ⟨by rw [pcmRunningCouplingSq_apply]; norm_num, hf.1, hf.2⟩

section PCMEinsteinCounterexample

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **Counterexample to eq. (2.9) at non-unit scale**: under the hypotheses of
`pcm_ricciTensor_one_einstein`, whenever `lamSq ≠ 1`, `hDual ≠ 0`, and `inner ℝ a b ≠ 0`,
`cov.ricciTensor 1 a b ≠ hDual * inner ℝ a b` (because $\mathrm{Ric}_1 = h^\vee \lambda^2 G_1$).
-/
theorem pcm_paper_einstein_fails_of_lamSq_ne_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [T2Space G] [RiemannianBundle (fun g : G ↦ TangentSpace I g)]
    [IsContMDiffRiemannianBundle I 1 E (fun g : G ↦ TangentSpace I g)]
    {cov : CovariantDerivative I E (fun g : G ↦ TangentSpace I g)}
    [cov.ContMDiffCovariantDerivative ∞] (hcov : cov.IsLeviCivitaConnection)
    (hL : ∀ (g : G) (a b : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a g) (mulInvariantVectorField b g) = inner ℝ a b)
    (had : BilinForm.lieInvariant (TangentSpace I (1 : G)) (innerₗ (TangentSpace I (1 : G))))
    {Φ : BilinForm ℝ (TangentSpace I (1 : G))} {hDual lamSq : ℝ}
    (hlam : lamSq ≠ 0) (hlam1 : lamSq ≠ 1) (hh : hDual ≠ 0)
    (hRatio : (LieAlgebra.ad ℝ (TangentSpace I (1 : G))).HasFormRatio Φ
      (BilinForm.endTraceForm ℝ (TangentSpace I (1 : G))) (4 * hDual))
    (hMetric : ∀ a b : TangentSpace I (1 : G), inner ℝ a b = -lamSq⁻¹ * Φ a b)
    (a b : TangentSpace I (1 : G)) (hab : inner ℝ a b ≠ 0) :
    cov.ricciTensor 1 a b ≠ hDual * inner ℝ a b := by
  have hRic := pcm_ricciTensor_one_einstein hcov hL had hlam hRatio hMetric a b
  intro h; rw [h] at hRic
  have hne : hDual * (lamSq - 1) * inner ℝ a b ≠ 0 :=
    mul_ne_zero (mul_ne_zero hh (sub_ne_zero.mpr hlam1)) hab
  exact hne (by linear_combination -hRic)

end PCMEinsteinCounterexample

/-- Unit round metric on $\mathbb{S}^3$ in Hopf coordinates $(x_0, x_1, x_2)$:
$\mathrm{diag}(1, \cos^2 x_0, \sin^2 x_0)$. -/
def s3UnitMetric (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, (Real.cos (x 0) ^ 2 : ℂ), (Real.sin (x 0) ^ 2 : ℂ)]

theorem s3UnitMetric_def (x : Fin 3 → ℝ) : s3UnitMetric x =
    Matrix.diagonal ![1, (Real.cos (x 0) ^ 2 : ℂ), (Real.sin (x 0) ^ 2 : ℂ)] := by rfl

@[simp] theorem s3UnitMetric_apply (x : Fin 3 → ℝ) (i j : Fin 3) :
    s3UnitMetric x i j = if i = j then
      (![1, (Real.cos (x 0) ^ 2 : ℂ), (Real.sin (x 0) ^ 2 : ℂ)] : Fin 3 → ℂ) i else 0 := by
  by_cases hij : i = j
  · subst hij; simp [s3UnitMetric_def]
  · simp [s3UnitMetric_def, hij]

/-- Rescaled $\mathbb{S}^3$ metric $\lambda^{-2} g_{\mathbb{S}^3}$ with coupling $\lambda^2$. -/
def s3RescaledMetric (lamSq : ℝ) (_ : ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((lamSq⁻¹ : ℝ) : ℂ) • s3UnitMetric x

theorem s3RescaledMetric_def (lamSq t : ℝ) (x : Fin 3 → ℝ) :
    s3RescaledMetric lamSq t x = ((lamSq⁻¹ : ℝ) : ℂ) • s3UnitMetric x := by rfl

@[simp] theorem s3RescaledMetric_apply (lamSq t : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    s3RescaledMetric lamSq t x i j = ((lamSq⁻¹ : ℝ) : ℂ) * s3UnitMetric x i j := by rfl

private theorem s3RescaledMetric_ricci_00 {lamSq : ℝ} (hlam : lamSq ≠ 0) :
    let y3 : Fin 3 → ℝ := fun _ ↦ Real.pi / 4
    ricciTensorCoord (s3RescaledMetric lamSq) (-1) y3 0 0 = 2 := by
  intro y3
  let d : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℂ) := fun _ y i ↦
    ((lamSq⁻¹ : ℝ) : ℂ) * (![1, (Real.cos (y 0) ^ 2 : ℂ), (Real.sin (y 0) ^ 2 : ℂ)] : Fin 3 → ℂ) i
  have hG : s3RescaledMetric lamSq = fun s y ↦ Matrix.diagonal (d s y) := by
    ext s y i j; by_cases hij : i = j <;> simp [d, hij]
  let U : Set (Fin 3 → ℝ) := {y | Real.cos (y 0) ≠ 0 ∧ Real.sin (y 0) ≠ 0}
  have hU_open : IsOpen U :=
    (isOpen_compl_singleton.preimage (Real.continuous_cos.comp (continuous_apply 0))).inter
      (isOpen_compl_singleton.preimage (Real.continuous_sin.comp (continuous_apply 0)))
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hy3_mem : y3 ∈ U :=
    ⟨by rw [show y3 0 =
      Real.pi / 4 from rfl, Real.cos_pi_div_four]; exact div_ne_zero hsq2 (by norm_num),
     by rw [show y3 0 =
       Real.pi / 4 from rfl, Real.sin_pi_div_four]; exact div_ne_zero hsq2 (by norm_num)⟩
  have hU_nhds : ∀ᶠ y in 𝓝 y3, y ∈ U := hU_open.mem_nhds hy3_mem
  have hd_ne : ∀ y ∈ U, ∀ i : Fin 3, d (-1) y i ≠ 0 := fun y hy i ↦ by
    have hl : ((lamSq⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hlam)
    fin_cases i
    · simpa [d] using hl
    · exact mul_ne_zero hl (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hy.1))
    · exact mul_ne_zero hl (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hy.2))
  have h00 : ∀ y ∈ U, ∀ lam : Fin 3,
      christoffel (fun s z ↦ Matrix.diagonal (d s z)) (-1) y lam 0 0 = 0 := fun y hy lam ↦ by
    by_cases h0 : lam = 0
    · subst h0; rw [christoffel_diagonal_self d (hd_ne y hy),
        coordDeriv_of_indep 0 _ y (fun _ ↦ rfl), zero_div]
    · rw [christoffel_diagonal_pair d (hd_ne y hy) h0,
        coordDeriv_of_indep lam _ y (fun _ ↦ rfl), neg_zero, zero_div]
  have h110 : ∀ y ∈ U, christoffel (fun s z ↦ Matrix.diagonal (d s z)) (-1) y 1 1 0 =
      (-(Real.sin (y 0) / Real.cos (y 0)) : ℝ) := fun y hy ↦ by
    rw [christoffel_diagonal_fst d (hd_ne y hy) (by decide : (1 : Fin 3) ≠ 0)]
    have hcos : HasDerivAt (fun s ↦ lamSq⁻¹ * Real.cos s ^ 2)
        (lamSq⁻¹ * (-2 * Real.sin (y 0) * Real.cos (y 0))) (y 0) := by
      convert ((Real.hasDerivAt_cos (y 0)).pow 2).const_mul lamSq⁻¹ using 1; ring
    rw [coordDeriv_apply, show (fun s ↦ d (-1) (Function.update y 0 s) 1) =
        fun s ↦ ((lamSq⁻¹ * Real.cos s ^ 2 : ℝ) : ℂ) by ext s; simp [d], hcos.ofReal_comp.deriv,
      show d (-1) y 1 = ((lamSq⁻¹ * Real.cos (y 0) ^ 2 : ℝ) : ℂ) by simp [d],
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      show (lamSq⁻¹ * (-2 * Real.sin (y 0) * Real.cos (y 0))) /
        (2 * (lamSq⁻¹ * Real.cos (y 0) ^ 2)) = -(Real.sin (y 0) / Real.cos (y 0)) by
        field_simp [hlam, hy.1]]
  have h220 : ∀ y ∈ U, christoffel (fun s z ↦ Matrix.diagonal (d s z)) (-1) y 2 2 0 =
      (Real.cos (y 0) / Real.sin (y 0) : ℝ) := fun y hy ↦ by
    rw [christoffel_diagonal_fst d (hd_ne y hy) (by decide : (2 : Fin 3) ≠ 0)]
    have hsin : HasDerivAt (fun s ↦ lamSq⁻¹ * Real.sin s ^ 2)
        (lamSq⁻¹ * (2 * Real.sin (y 0) * Real.cos (y 0))) (y 0) := by
      convert ((Real.hasDerivAt_sin (y 0)).pow 2).const_mul lamSq⁻¹ using 1; ring
    rw [coordDeriv_apply, show (fun s ↦ d (-1) (Function.update y 0 s) 2) =
        fun s ↦ ((lamSq⁻¹ * Real.sin s ^ 2 : ℝ) : ℂ) by ext s; simp [d], hsin.ofReal_comp.deriv,
      show d (-1) y 2 = ((lamSq⁻¹ * Real.sin (y 0) ^ 2 : ℝ) : ℂ) by simp [d],
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      show (lamSq⁻¹ * (2 * Real.sin (y 0) * Real.cos (y 0))) /
        (2 * (lamSq⁻¹ * Real.sin (y 0) ^ 2)) = Real.cos (y 0) / Real.sin (y 0) by
        field_simp [hlam, hy.2]]
  have hcot_one : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (div_ne_zero hsq2 (by norm_num))
  have hcd1 : coordDeriv 0 (fun y ↦ christoffel (fun s z ↦ Matrix.diagonal (d s z)) (-1) y 1 1 0)
      y3 = -2 := by
    rw [coordDeriv_congr_nhds 0 (hU_nhds.mono h110), coordDeriv_apply, show (fun s ↦
        ((-(Real.sin (Function.update y3 0 s 0) / Real.cos (Function.update y3 0 s 0)) : ℝ) : ℂ)) =
        fun s ↦ ((-(Real.sin s / Real.cos s) : ℝ) : ℂ) by ext s; simp]
    have hq := ((Real.hasDerivAt_sin (Real.pi / 4)).div (Real.hasDerivAt_cos (Real.pi / 4))
      hy3_mem.1).neg
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show -((Real.cos (Real.pi / 4) * Real.cos (Real.pi / 4) -
        Real.sin (Real.pi / 4) * (-Real.sin (Real.pi / 4))) / Real.cos (Real.pi / 4) ^ 2) = -2 by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, div_pow]; ring_nf; rw [hsq]; norm_num]
      at hq
    simpa [y3] using hq.ofReal_comp.deriv
  have hcd2 : coordDeriv 0 (fun y ↦ christoffel (fun s z ↦ Matrix.diagonal (d s z)) (-1) y 2 2 0)
      y3 = -2 := by
    rw [coordDeriv_congr_nhds 0 (hU_nhds.mono h220), coordDeriv_apply, show (fun s ↦
        ((Real.cos (Function.update y3 0 s 0) / Real.sin (Function.update y3 0 s 0) : ℝ) : ℂ)) =
        fun s ↦ ((Real.cot s : ℝ) : ℂ) by ext s; simp [Real.cot_eq_cos_div_sin]]
    have hq := (hasDerivAt_cot_of_ne hy3_mem.2).ofReal_comp.deriv
    rw [show y3 0 = Real.pi / 4 from rfl, hcot_one] at hq
    exact hq.trans (by norm_num)
  rw [hG, ricciTensorCoord_apply, Fin.sum_univ_three, riemannTensor_self, zero_add]
  have hR1 : riemannTensor (fun s z ↦ Matrix.diagonal (d s z)) (-1) y3 1 0 1 0 = 1 := by
    rw [riemannTensor_apply, coordDeriv_congr_nhds 1 (hU_nhds.mono fun y hy ↦ h00 y hy 1),
      coordDeriv_const, hcd1, Fin.sum_univ_three, h00 y3 hy3_mem 0, h00 y3 hy3_mem 1,
      h00 y3 hy3_mem 2,
      christoffel_diagonal_of_ne d (hd_ne y3 hy3_mem) (lam := 1) (mu := 0) (nu := 2)
        (by decide) (by decide) (by decide),
      christoffel_diagonal_snd d (hd_ne y3 hy3_mem) (by decide : (0 : Fin 3) ≠ 1),
      ← christoffel_diagonal_fst d (hd_ne y3 hy3_mem) (by decide : (1 : Fin 3) ≠ 0),
      h110 y3 hy3_mem]
    simp only [Complex.ofReal_neg, y3, Real.sin_pi_div_four, Real.cos_pi_div_four,
      div_self (div_ne_zero hsq2 (by norm_num : (2 : ℝ) ≠ 0)), Complex.ofReal_one,
      mul_zero, zero_mul]
    norm_num
  have hR2 : riemannTensor (fun s z ↦ Matrix.diagonal (d s z)) (-1) y3 2 0 2 0 = 1 := by
    rw [riemannTensor_apply, coordDeriv_congr_nhds 2 (hU_nhds.mono fun y hy ↦ h00 y hy 2),
      coordDeriv_const, hcd2, Fin.sum_univ_three, h00 y3 hy3_mem 0, h00 y3 hy3_mem 1,
      h00 y3 hy3_mem 2,
      christoffel_diagonal_of_ne d (hd_ne y3 hy3_mem) (lam := 2) (mu := 0) (nu := 1)
        (by decide) (by decide) (by decide),
      christoffel_diagonal_snd d (hd_ne y3 hy3_mem) (by decide : (0 : Fin 3) ≠ 2),
      ← christoffel_diagonal_fst d (hd_ne y3 hy3_mem) (by decide : (2 : Fin 3) ≠ 0),
      h220 y3 hy3_mem]
    simp only [y3, Real.sin_pi_div_four, Real.cos_pi_div_four,
      div_self (div_ne_zero hsq2 (by norm_num : (2 : ℝ) ≠ 0)), Complex.ofReal_one,
      mul_zero, zero_mul]
    norm_num
  rw [hR1, hR2]; norm_num

/-- **0-hypothesis coordinate counterexample to eq. (2.9)**: on rescaled $\mathbb{S}^3$ with
$G = \lambda^{-2} g_{\mathbb{S}^3}$ ($\lambda^2 = 2$, $h^\vee = 2$), the $(0, 0)$ coordinate Ricci
entry equals $2$ while $2 G_{00} = 1$, and in general `ricciTensorCoord = (2 * lamSq) • G` holds
for all `lamSq ≠ 0` while `ricciTensorCoord ≠ 2 • G` whenever `lamSq ≠ 1`. -/
theorem pcm_s3_rescaled_einstein_fails :
    let y3 : Fin 3 → ℝ := fun _ ↦ Real.pi / 4
    ricciTensorCoord (s3RescaledMetric 2) (-1) y3 0 0 = 2 ∧
      (2 : ℂ) * s3RescaledMetric 2 (-1) y3 0 0 = 1 ∧
      ricciTensorCoord (s3RescaledMetric 2) (-1) y3 0 0 ≠
        (2 : ℂ) * s3RescaledMetric 2 (-1) y3 0 0 ∧
      (∀ lamSq : ℝ, lamSq ≠ 0 →
        ricciTensorCoord (s3RescaledMetric lamSq) (-1) y3 0 0 =
          ((2 * lamSq : ℝ) : ℂ) * s3RescaledMetric lamSq (-1) y3 0 0 ∧
        (lamSq ≠ 1 → ricciTensorCoord (s3RescaledMetric lamSq) (-1) y3 0 0 ≠
          (2 : ℂ) * s3RescaledMetric lamSq (-1) y3 0 0)) := by
  intro y3
  have h2 := s3RescaledMetric_ricci_00 (lamSq := 2) (by norm_num)
  have hg2 : (2 : ℂ) * s3RescaledMetric 2 (-1) y3 0 0 = 1 := by
    simp [s3RescaledMetric_apply, s3UnitMetric_apply]
  refine ⟨h2, hg2, by rw [h2, hg2]; norm_num, fun lamSq hlam ↦ ?_⟩
  have hlamR := s3RescaledMetric_ricci_00 (lamSq := lamSq) hlam
  have hmul : ((2 * lamSq : ℝ) : ℂ) * s3RescaledMetric lamSq (-1) y3 0 0 = 2 := by
    simp only [s3RescaledMetric_apply, s3UnitMetric_apply, ↓reduceIte, Matrix.cons_val_zero,
      mul_one]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hlam]
  refine ⟨hlamR.trans hmul.symm, fun hlam1 hbad ↦ ?_⟩
  rw [hlamR] at hbad
  have hbad' : (2 : ℂ) = (2 : ℂ) * ((lamSq⁻¹ : ℝ) : ℂ) := by
    simpa [s3RescaledMetric_apply, s3UnitMetric_apply] using hbad
  have h1 : ((lamSq⁻¹ : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]; linear_combination -hbad' / 2
  exact hlam1 (inv_eq_one.mp (Complex.ofReal_injective h1))

/-! ### 2. Yang–Baxter $G/H$ Lax Pair Discrepancies & Witnesses (Eqs. (2.30)–(2.31)) -/

private def so3ReflMat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]

private theorem so3ReflMat_mul_self : so3ReflMat * so3ReflMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [so3ReflMat, Matrix.mul_apply, Fin.sum_univ_three]

private theorem so3ReflMat_conj_mem_so (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    so3ReflMat * A.1 * so3ReflMat ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  have hT : so3ReflMatᵀ = so3ReflMat := Matrix.diagonal_transpose _
  rw [LieAlgebra.Orthogonal.mem_so, Matrix.transpose_mul, Matrix.transpose_mul, hT,
    (LieAlgebra.Orthogonal.mem_so (Fin 3) ℝ A.1).mp A.2,
    Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Symmetric-pair $\mathbb{Z}_2$ involution on $\mathfrak{so}(3)$ by conjugation with
$\mathrm{diag}(1, 1, -1)$, whose $+1$-eigenspace is $\mathfrak{so}(2)$ and whose $-1$-eigenspace
corresponds to $T_o(\mathrm{SO}(3)/\mathrm{SO}(2))$. -/
def so3SymmInvolution :
    LieAlgebra.Orthogonal.so (Fin 3) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ where
  toFun A := ⟨so3ReflMat * A.1 * so3ReflMat, so3ReflMat_conj_mem_so A⟩
  map_add' _ _ := Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := Subtype.ext <| by simp
  map_lie' {A B} := Subtype.ext <| by
    change so3ReflMat * (A.1 * B.1 - B.1 * A.1) * so3ReflMat =
      (so3ReflMat * A.1 * so3ReflMat) * (so3ReflMat * B.1 * so3ReflMat) -
        (so3ReflMat * B.1 * so3ReflMat) * (so3ReflMat * A.1 * so3ReflMat)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    congr 1 <;> rw [← Matrix.mul_assoc so3ReflMat so3ReflMat, so3ReflMat_mul_self, Matrix.one_mul]
  invFun A := ⟨so3ReflMat * A.1 * so3ReflMat, so3ReflMat_conj_mem_so A⟩
  left_inv A := Subtype.ext <| by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc so3ReflMat, so3ReflMat_mul_self, Matrix.one_mul, Matrix.mul_one]
  right_inv A := Subtype.ext <| by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc so3ReflMat, so3ReflMat_mul_self, Matrix.one_mul, Matrix.mul_one]

theorem so3SymmInvolution_def (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    (so3SymmInvolution A).1 = Matrix.diagonal ![1, 1, -1] * A.1 * Matrix.diagonal ![1, 1, -1] := by
  rfl

@[simp] theorem so3SymmInvolution_apply (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    (so3SymmInvolution A).1 = Matrix.diagonal ![1, 1, -1] * A.1 * Matrix.diagonal ![1, 1, -1] := by
  rfl

theorem so3SymmInvolution_isInvolutive : so3SymmInvolution.IsInvolutive := fun A ↦
  so3SymmInvolution.left_inv A

/-- Standard skew-symmetric generator $E_{ab} - E_{ba} \in \mathfrak{so}(3)$. -/
def so3BasisGen (a b : Fin 3) : LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  ⟨Matrix.single a b 1 - Matrix.single b a 1, by
    rw [LieAlgebra.Orthogonal.mem_so]; ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.single_apply,
      and_comm, neg_sub]⟩

theorem so3BasisGen_def (a b : Fin 3) :
    (so3BasisGen a b).1 = Matrix.single a b 1 - Matrix.single b a 1 := by rfl

@[simp] theorem so3BasisGen_apply (a b i j : Fin 3) : (so3BasisGen a b).1 i j =
    (if i = a ∧ j = b then 1 else 0) - (if i = b ∧ j = a then 1 else 0) := by
  simp only [so3BasisGen_def, Matrix.sub_apply, Matrix.single_apply, eq_comm]

private theorem so3BasisGen_02_mem_anti :
    so3BasisGen 0 2 ∈ so3SymmInvolution.antiFixedSubmodule := by
  rw [LieEquiv.mem_antiFixedSubmodule_iff]
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem so3BasisGen_12_mem_anti :
    so3BasisGen 1 2 ∈ so3SymmInvolution.antiFixedSubmodule := by
  rw [LieEquiv.mem_antiFixedSubmodule_iff]
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem so3BasisGen_01_mem_fixed :
    so3BasisGen 0 1 ∈ so3SymmInvolution.toLieHom.fixedSubalgebra := by
  rw [LieHom.mem_fixedSubalgebra]
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private theorem lie_so3BasisGen_02_12 :
    ⁅so3BasisGen 0 2, so3BasisGen 1 2⁆ = -so3BasisGen 0 1 := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  change ((so3BasisGen 0 2).1 * (so3BasisGen 1 2).1 -
    (so3BasisGen 1 2).1 * (so3BasisGen 0 2).1) i j = _
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private theorem so3BasisGen_01_ne_zero : so3BasisGen 0 1 ≠ 0 := fun h ↦ by
  have h01 := congrArg (fun M : LieAlgebra.Orthogonal.so (Fin 3) ℝ ↦ M.1 0 1) h
  simp at h01

/-- **Non-vacuous $\mathrm{SO}(3)/\mathrm{SO}(2)$ witness for `ybSymm_dmvLax_flat_iff`**: at
$\eta = 0$, $\mu = 1$, $B_\pm = 0$, $d_{+-}^K = d_{-+}^K = d_{-+}^B = 0$, $K_+ = E_{02}-E_{20}$,
$K_- = E_{12}-E_{21}$, and $d_{+-}^B = -[K_+, K_-] = E_{01}-E_{10} \neq 0$, the equation of
motion and Maurer–Cartan flatness hold, and the repaired Delduc–Magro–Vicedo Lax pair is flat for
all $z \neq \pm 1$. -/
theorem ybSymm_dmvLax_so3_witness :
    let KPlus := so3BasisGen 0 2
    let KMinus := so3BasisGen 1 2
    let BPlus : LieAlgebra.Orthogonal.so (Fin 3) ℝ := 0
    let BMinus : LieAlgebra.Orthogonal.so (Fin 3) ℝ := 0
    let dBPlusMinus := -⁅KPlus, KMinus⁆
    let dBMinusPlus : LieAlgebra.Orthogonal.so (Fin 3) ℝ := 0
    let dKPlusMinus : LieAlgebra.Orthogonal.so (Fin 3) ℝ := 0
    let dKMinusPlus : LieAlgebra.Orthogonal.so (Fin 3) ℝ := 0
    KPlus ∈ so3SymmInvolution.antiFixedSubmodule ∧
      KMinus ∈ so3SymmInvolution.antiFixedSubmodule ∧
      dBPlusMinus ∈ so3SymmInvolution.toLieHom.fixedSubalgebra ∧
      dBPlusMinus = so3BasisGen 0 1 ∧
      dBPlusMinus ≠ 0 ∧
      (dKPlusMinus + ⁅BPlus, KMinus⁆) + (dKMinusPlus + ⁅BMinus, KPlus⁆) = 0 ∧
      IsMaurerCartanFlat dBPlusMinus dBMinusPlus (BPlus + KPlus) (BMinus + KMinus) ∧
      ∀ z : ℝ, z ≠ 1 → z ≠ -1 →
        mcZeroCurvature (dBPlusMinus + ((1 - z) / (1 + z)) • ((1 : ℝ) • dKPlusMinus))
          (dBMinusPlus + ((1 + z) / (1 - z)) • ((1 : ℝ) • dKMinusPlus))
          (ybSymmDMVLaxPlus z 1 BPlus KPlus) (ybSymmDMVLaxMinus z 1 BMinus KMinus) = 0 := by
  intro KPlus KMinus BPlus BMinus dBPlusMinus dBMinusPlus dKPlusMinus dKMinusPlus
  have hdBeq : dBPlusMinus = so3BasisGen 0 1 := by
    dsimp [dBPlusMinus, KPlus, KMinus]; rw [lie_so3BasisGen_02_12, neg_neg]
  have hdBmem : dBPlusMinus ∈ so3SymmInvolution.toLieHom.fixedSubalgebra :=
    hdBeq ▸ so3BasisGen_01_mem_fixed
  have hdBne : dBPlusMinus ≠ 0 := hdBeq ▸ so3BasisGen_01_ne_zero
  have hEOM : (dKPlusMinus + ⁅BPlus, KMinus⁆) + (dKMinusPlus + ⁅BMinus, KPlus⁆) = 0 := by
    simp [dKPlusMinus, dKMinusPlus, BPlus, BMinus]
  have hflat : IsMaurerCartanFlat dBPlusMinus dBMinusPlus (BPlus + KPlus) (BMinus + KMinus) := by
    simp only [isMaurerCartanFlat_iff, dBPlusMinus, dBMinusPlus, BPlus, BMinus, sub_zero, zero_add]
    rw [← lie_skew KPlus KMinus]; abel
  have hDMV := (ybSymm_dmvLax_flat_iff so3SymmInvolution_isInvolutive (η := (0 : ℝ)) (cSq := 0)
    (μ := 1) (by norm_num) one_ne_zero (Rg := 0)
    ((LinearMap.isMYBE_zero_iff_isCYBE _ _).mpr (LinearMap.isCYBE_zero _))
    hdBmem (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _) (zero_mem _)
    so3BasisGen_02_mem_anti so3BasisGen_12_mem_anti hEOM).mp
  refine ⟨so3BasisGen_02_mem_anti, so3BasisGen_12_mem_anti, hdBmem, hdBeq, hdBne, hEOM, hflat,
    hDMV ?_⟩
  simpa [isMaurerCartanFlat_iff, dBPlusMinus, dBMinusPlus, dKPlusMinus, dKMinusPlus, BPlus,
    BMinus] using hflat

/-- **Counterexample to eqs. (2.30)–(2.31)**: on the $\mathrm{SO}(3)/\mathrm{SO}(2)$ solution of
`ybSymm_dmvLax_so3_witness`, the printed Lax pair `(ybSymmLaxPlus 2 κ 0 KPlus,
ybSymmLaxMinus 2 κ 0 KMinus)` fails zero curvature at $z = 2$ for every $|\kappa| < 1$, and at
$\kappa = 0$ fails under both natural derivative conventions `(dBPlusMinus, 0)` and
`(dBPlusMinus + (1 / (1 + 2)) • dBPlusMinus, 0)` from eq. (2.31). -/
theorem ybSymm_paperLax_fails_nonflat :
    let KPlus := so3BasisGen 0 2
    let KMinus := so3BasisGen 1 2
    let dBPlusMinus := -⁅KPlus, KMinus⁆
    mcZeroCurvature dBPlusMinus 0 (ybSymmLaxPlus (2 : ℝ) 0 0 KPlus)
        (ybSymmLaxMinus (2 : ℝ) 0 0 KMinus) = (-4 / 3 : ℝ) • ⁅KPlus, KMinus⁆ ∧
      (-4 / 3 : ℝ) • ⁅KPlus, KMinus⁆ ≠ 0 ∧
      mcZeroCurvature (dBPlusMinus + (1 / (1 + 2 : ℝ)) • dBPlusMinus) 0
        (ybSymmLaxPlus (2 : ℝ) 0 0 KPlus) (ybSymmLaxMinus (2 : ℝ) 0 0 KMinus) =
        (5 / 3 : ℝ) • dBPlusMinus ∧
      (5 / 3 : ℝ) • dBPlusMinus ≠ 0 ∧
      ∀ κ : ℝ, |κ| < 1 →
        mcZeroCurvature dBPlusMinus 0 (ybSymmLaxPlus (2 : ℝ) κ 0 KPlus)
          (ybSymmLaxMinus (2 : ℝ) κ 0 KMinus) = -((4 - κ ^ 2) / 3) • ⁅KPlus, KMinus⁆ ∧
        mcZeroCurvature dBPlusMinus 0 (ybSymmLaxPlus (2 : ℝ) κ 0 KPlus)
          (ybSymmLaxMinus (2 : ℝ) κ 0 KMinus) ≠ 0 := by
  intro KPlus KMinus dBPlusMinus
  have hbr_ne : ⁅KPlus, KMinus⁆ ≠ 0 := by
    dsimp [KPlus, KMinus]; rw [lie_so3BasisGen_02_12, neg_eq_zero]
    exact so3BasisGen_01_ne_zero
  have hdB_ne : dBPlusMinus ≠ 0 := neg_ne_zero.mpr hbr_ne
  have hgen : ∀ κ : ℝ, |κ| < 1 →
      mcZeroCurvature dBPlusMinus 0 (ybSymmLaxPlus (2 : ℝ) κ 0 KPlus)
        (ybSymmLaxMinus (2 : ℝ) κ 0 KMinus) = -((4 - κ ^ 2) / 3) • ⁅KPlus, KMinus⁆ ∧
      mcZeroCurvature dBPlusMinus 0 (ybSymmLaxPlus (2 : ℝ) κ 0 KPlus)
        (ybSymmLaxMinus (2 : ℝ) κ 0 KMinus) ≠ 0 := fun κ hκ ↦ by
    have hpos : 0 < 1 - κ ^ 2 := by nlinarith [abs_lt.mp hκ]
    have hsq : Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2) = 1 - κ ^ 2 :=
      Real.mul_self_sqrt hpos.le
    have hmc : mcZeroCurvature dBPlusMinus 0 (ybSymmLaxPlus (2 : ℝ) κ 0 KPlus)
        (ybSymmLaxMinus (2 : ℝ) κ 0 KMinus) = -((4 - κ ^ 2) / 3) • ⁅KPlus, KMinus⁆ := by
      simp only [mcZeroCurvature_apply, ybSymmLaxPlus_apply, ybSymmLaxMinus_apply, zero_add,
        sub_zero, smul_lie, lie_smul, smul_smul, dBPlusMinus]
      rw [show Real.sqrt (1 - κ ^ 2) / (1 + (2 : ℝ)) * (Real.sqrt (1 - κ ^ 2) / (1 - (2 : ℝ))) =
          -(1 - κ ^ 2) / 3 by
        calc _ = (Real.sqrt (1 - κ ^ 2) * Real.sqrt (1 - κ ^ 2)) / (-3) := by ring
          _ = -(1 - κ ^ 2) / 3 := by rw [hsq]; ring]
      module
    have hc_ne : -((4 - κ ^ 2) / 3) ≠ 0 := by nlinarith [abs_lt.mp hκ]
    exact ⟨hmc, hmc.symm ▸ fun h ↦ hbr_ne ((smul_eq_zero.mp h).resolve_left hc_ne)⟩
  obtain ⟨h0, h0ne⟩ := hgen 0 (by norm_num)
  have h0' : (-((4 - (0 : ℝ) ^ 2) / 3)) • ⁅KPlus, KMinus⁆ = (-4 / 3 : ℝ) • ⁅KPlus, KMinus⁆ := by
    norm_num
  rw [h0'] at h0
  have hlit : mcZeroCurvature (dBPlusMinus + (1 / (1 + 2 : ℝ)) • dBPlusMinus) 0
      (ybSymmLaxPlus (2 : ℝ) 0 0 KPlus) (ybSymmLaxMinus (2 : ℝ) 0 0 KMinus) =
      (5 / 3 : ℝ) • dBPlusMinus := by
    simp only [mcZeroCurvature_apply, ybSymmLaxPlus_apply, ybSymmLaxMinus_apply, zero_add,
      sub_zero, sq, mul_zero, sub_zero, Real.sqrt_one, smul_lie, lie_smul, smul_smul]
    rw [show ⁅KPlus, KMinus⁆ = -dBPlusMinus by dsimp [dBPlusMinus]; rw [neg_neg]]
    module
  refine ⟨h0, h0.symm ▸ h0ne, hlit, fun h ↦ hdB_ne ((smul_eq_zero.mp h).resolve_left (by norm_num)),
    hgen⟩

private abbrev sl2C := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ

private theorem sl2C_entry_11 (X : sl2C) : X.1 1 1 = -X.1 0 0 :=
  eq_neg_of_add_eq_zero_right <| by simp

private def sl2CMkEnd (f : sl2C → Matrix (Fin 2) (Fin 2) ℂ) (hf : ∀ X, (f X).trace = 0)
    (ha : ∀ X Y, f (X + Y) = f X + f Y) (hs : ∀ (r : ℂ) X, f (r • X) = r • f X) :
    Module.End ℂ sl2C where
  toFun X := ⟨f X, hf X⟩
  map_add' X Y := Subtype.ext (ha X Y)
  map_smul' r X := Subtype.ext (hs r X)

private def sl2CNPlus : LieSubalgebra ℂ sl2C where
  carrier := {X | X.1 0 0 = 0 ∧ X.1 1 0 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' r {x} hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem' {a b} ha hb := by
    change ⁅a, b⁆.1 0 0 = 0 ∧ ⁅a, b⁆.1 1 0 = 0
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]

private def sl2CCartan : LieSubalgebra ℂ sl2C where
  carrier := {X | X.1 0 1 = 0 ∧ X.1 1 0 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' r {x} hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem' {a b} ha hb := by
    change ⁅a, b⁆.1 0 1 = 0 ∧ ⁅a, b⁆.1 1 0 = 0
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]

private def sl2CNMinus : LieSubalgebra ℂ sl2C where
  carrier := {X | X.1 0 0 = 0 ∧ X.1 0 1 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' r {x} hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem' {a b} ha hb := by
    change ⁅a, b⁆.1 0 0 = 0 ∧ ⁅a, b⁆.1 0 1 = 0
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]

private def sl2CPPlus : Module.End ℂ sl2C :=
  sl2CMkEnd (fun X ↦ Matrix.of ![![0, X.1 0 1], ![0, 0]])
    (fun _ ↦ by simp [Matrix.trace])
    (fun _ _ ↦ Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun _ _ ↦ Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

private def sl2CPZero : Module.End ℂ sl2C :=
  sl2CMkEnd (fun X ↦ Matrix.of ![![X.1 0 0, 0], ![0, X.1 1 1]])
    (fun X ↦ by simp [Matrix.trace, Fin.sum_univ_two, sl2C_entry_11 X])
    (fun _ _ ↦ Matrix.ext fun i j ↦ by (fin_cases i <;> fin_cases j <;> simp); ring)
    (fun _ _ ↦ Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

private def sl2CPMinus : Module.End ℂ sl2C :=
  sl2CMkEnd (fun X ↦ Matrix.of ![![0, 0], ![X.1 1 0, 0]])
    (fun _ ↦ by simp [Matrix.trace])
    (fun _ _ ↦ Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (fun _ _ ↦ Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

/-- Concrete $\mathfrak{sl}_2(\mathbb{C})$ instantiation of `drinfeldJimboR_isMYBE` matching
`drinfeldJimboSl2 c`. -/
theorem drinfeldJimboSl2_mybe_witness (c : ℂ) :
    LinearMap.IsMYBE (LieAlgebra.lieBracket ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
      (c ^ 2) (drinfeldJimboSl2 c) := by
  have hsum : sl2CPPlus + sl2CPZero + sl2CPMinus = LinearMap.id := by
    ext X i j
    fin_cases i <;> fin_cases j <;> simp [sl2CPPlus, sl2CPZero, sl2CPMinus, sl2CMkEnd]
  have hdr : drinfeldJimboR c sl2CPPlus sl2CPMinus = drinfeldJimboSl2 c := by
    ext X i j
    fin_cases i <;> fin_cases j <;>
      simp [drinfeldJimboR_apply, drinfeldJimboSl2_apply_val, sl2CPPlus, sl2CPMinus, sl2CMkEnd]
  rw [← hdr]
  refine drinfeldJimboR_isMYBE c (NPlus := sl2CNPlus) (H := sl2CCartan) (NMinus := sl2CNMinus) hsum
    (fun _ ↦ by simp [sl2CNPlus, sl2CPPlus, sl2CMkEnd])
    (fun _ ↦ by simp [sl2CCartan, sl2CPZero, sl2CMkEnd])
    (fun _ ↦ by simp [sl2CNMinus, sl2CPMinus, sl2CMkEnd])
    (fun x hx ↦ ⟨Subtype.ext (Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [sl2CPPlus, sl2CMkEnd, sl2C_entry_11 x, hx.1, hx.2]),
      Subtype.ext (Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [sl2CPMinus, sl2CMkEnd, hx.2])⟩)
    (fun x hx ↦ ⟨Subtype.ext (Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [sl2CPPlus, sl2CMkEnd, hx.1]),
      Subtype.ext (Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [sl2CPMinus, sl2CMkEnd, hx.2])⟩)
    (fun x hx ↦ ⟨Subtype.ext (Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [sl2CPPlus, sl2CMkEnd, hx.2]),
      Subtype.ext (Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [sl2CPMinus, sl2CMkEnd, sl2C_entry_11 x, hx.1, hx.2])⟩)
    (fun x hx y hy ↦ Subtype.ext (Matrix.ext fun i j ↦ by
      change ⁅x, y⁆.1 i j = 0
      rw [LieAlgebra.SpecialLinear.sl_bracket]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2, hy.1, hy.2]
      all_goals ring))
    (fun x hx y hy ↦ by
      change ⁅x, y⁆.1 0 0 = 0 ∧ ⁅x, y⁆.1 1 0 = 0
      rw [LieAlgebra.SpecialLinear.sl_bracket]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2, hy.1, hy.2])
    (fun x hx y hy ↦ by
      change ⁅x, y⁆.1 0 0 = 0 ∧ ⁅x, y⁆.1 0 1 = 0
      rw [LieAlgebra.SpecialLinear.sl_bracket]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2, hy.1, hy.2])

/-! ### 3. Left-Arrow $(V, \omega)$ Failure in Diagrams (3.25) and (3.41) -/

private theorem kappaRG_pos_lt_one_neg_one' {C : ℝ} (hC : 0 < C) :
    0 < kappaRG C 1 (-1) ∧ kappaRG C 1 (-1) < 1 := by
  rw [kappaRG_apply, mul_one, mul_neg_one, Real.tanh_neg, neg_neg, Real.tanh_eq_sinh_div_cosh]
  exact ⟨div_pos (Real.sinh_pos_iff.mpr hC) (Real.cosh_pos C),
    by rw [← Real.tanh_eq_sinh_div_cosh]; exact Real.tanh_lt_one C⟩

private theorem pi_div_four_sin_sq_cot :
    Real.sin (Real.pi / 4) ^ 2 = 1 / 2 ∧ Real.cos (Real.pi / 4) ^ 2 = 1 / 2 ∧
      Real.cot (Real.pi / 4) = 1 := by
  have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  · rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact div_self (div_ne_zero hsq (by norm_num))

/-- **Counterexamples to the left restriction arrows in eqs. (3.25) and (3.41)**: while `(G, B)`
pull back along $\mathrm{YB}\text{-}\mathbb{S}^5 \to \mathrm{YB}\text{-}\mathbb{S}^3$ and
$\mathrm{YB}\text{-}\mathbb{S}^7 \to \mathrm{YB}\text{-}\mathbb{S}^5$ (via
`ybOdd_restrict_to_ybOdd_pred`), neither `ybOddV` nor `ybOddOmega` agrees with its pullback at
$(\theta_k = \pi/4, t = -1)$. -/
theorem ybOdd_leftArrow_V_omega_errata (c : ℝ) :
    let y3 : Fin 3 → ℝ := fun _ ↦ Real.pi / 4
    let y5 : Fin 5 → ℝ := fun _ ↦ Real.pi / 4
    ybOddV 2 (-1 / 2) (restrictYBOddPredMap 1 c y3) (restrictYBOddPredIdx 1 0) ≠
        ybOddV 1 (-1) y3 0 ∧
      ybOddOmega 2 (-1 / 2) (restrictYBOddPredMap 1 c y3) (restrictYBOddPredIdx 1 1) ≠
        ybOddOmega 1 (-1) y3 1 ∧
      ybOddV 3 (-2 / 3) (restrictYBOddPredMap 2 c y5) (restrictYBOddPredIdx 2 0) ≠
        ybOddV 2 (-1) y5 0 ∧
      ybOddOmega 3 (-2 / 3) (restrictYBOddPredMap 2 c y5) (restrictYBOddPredIdx 2 1) ≠
        ybOddOmega 2 (-1) y5 1 := by
  intro y3 y5
  obtain ⟨hsin_sq, hcos_sq, hcot⟩ := pi_div_four_sin_sq_cot
  have hκ2_eq : kappaRG (2 * (2 : ℕ)) 1 (-1 / 2) = kappaRG 2 1 (-1) := by
    rw [kappaRG_apply, kappaRG_apply]; congr 2; norm_num
  have hκ3_eq : kappaRG (2 * (3 : ℕ)) 1 (-2 / 3) = kappaRG 4 1 (-1) := by
    rw [kappaRG_apply, kappaRG_apply]; congr 2; norm_num
  have hκ2 := kappaRG_pos_lt_one_neg_one' (by norm_num : (0 : ℝ) < 2)
  have hκ4 := kappaRG_pos_lt_one_neg_one' (by norm_num : (0 : ℝ) < 4)
  set κ₂ : ℝ := kappaRG 2 1 (-1)
  set κ₃ : ℝ := kappaRG 4 1 (-1)
  have hθ1 : (fun k : Fin 1 ↦ y3 ⟨2 * k.1, by omega⟩) = ![Real.pi / 4] := by
    ext k; fin_cases k; rfl
  have hθ2p : (fun k : Fin 2 ↦ restrictYBOddPredMap 1 c y3 ⟨2 * k.1, by omega⟩) =
      ![Real.pi / 4, Real.pi / 2] := by ext k; fin_cases k <;> simp [restrictYBOddPredMap_apply, y3]
  have hθ2 : (fun k : Fin 2 ↦ y5 ⟨2 * k.1, by omega⟩) = ![Real.pi / 4, Real.pi / 4] := by
    ext k; fin_cases k <;> rfl
  have hθ3p : (fun k : Fin 3 ↦ restrictYBOddPredMap 2 c y5 ⟨2 * k.1, by omega⟩) =
      ![Real.pi / 4, Real.pi / 4, Real.pi / 2] := by
    ext k; fin_cases k <;> simp [restrictYBOddPredMap_apply, y5]
  have hF20_eq : sphereF 2 κ₂ ![Real.pi / 4, Real.pi / 2] 0 = sphereF 1 κ₂ ![Real.pi / 4] 0 := by
    simp [sphereF_apply, sinProdSq_apply]
  have hF30_eq : sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 0 =
      sphereF 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0 := by simp [sphereF_apply, sinProdSq_apply]
  have hF31_eq : sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 1 =
      sphereF 2 κ₃ ![Real.pi / 4, Real.pi / 4] 1 := by
    simp only [sphereF_apply, sinProdSq_apply, Finset.prod_filter, Fin.prod_univ_three,
      Fin.prod_univ_two, show (0 : Fin 3) < 1 by decide, show ¬((1 : Fin 3) < 1) by decide,
      show ¬((2 : Fin 3) < 1) by decide, show (0 : Fin 2) < 1 by decide,
      show ¬((1 : Fin 2) < 1) by decide, ↓reduceIte, mul_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  have hF2_lt : sphereF 2 κ₂ ![Real.pi / 4, Real.pi / 2] 1 <
      sphereF 2 κ₂ ![Real.pi / 4, Real.pi / 2] 0 := by
    rw [sphereF_apply, sphereF_apply, sinProdSq_apply, sinProdSq_apply, Finset.prod_filter,
      Finset.prod_filter, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [show ¬((0 : Fin 2) < 0) by decide, ↓reduceIte, show ¬((1 : Fin 2) < 0) by decide,
      show (0 : Fin 2) < 1 by decide, show ¬((1 : Fin 2) < 1) by decide, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi_div_two, hsin_sq]
    have hpos : 0 < 1 - κ₂ ^ 2 * 1 ^ 2 * (1 / 2) := by nlinarith [hκ2.1, hκ2.2]
    exact inv_strictAnti₀ hpos (by nlinarith [sq_pos_of_pos hκ2.1])
  have hF3_lt : sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 2 <
      sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 0 := by
    rw [sphereF_apply, sphereF_apply, sinProdSq_apply, sinProdSq_apply, Finset.prod_filter,
      Finset.prod_filter, Fin.prod_univ_three, Fin.prod_univ_three]
    simp only [show ¬((0 : Fin 3) < 0) by decide, show ¬((1 : Fin 3) < 0) by decide,
      show ¬((2 : Fin 3) < 0) by decide, show (0 : Fin 3) < 2 by decide,
      show (1 : Fin 3) < 2 by decide, show ¬((2 : Fin 3) < 2) by decide, ↓reduceIte, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one,
      show (![Real.pi / 4, Real.pi / 4, Real.pi / 2] : Fin 3 → ℝ) 2 = Real.pi / 2 from rfl,
      Real.sin_pi_div_two, hsin_sq]
    have hpos : 0 < 1 - κ₃ ^ 2 * 1 ^ 2 * (1 / 2) := by nlinarith [hκ4.1, hκ4.2]
    exact inv_strictAnti₀ hpos (by nlinarith [sq_pos_of_pos hκ4.1])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hf1 : Finset.univ.filter ((0 : Fin 1) < ·) = ∅ := by ext j; fin_cases j; simp
    have hf2 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by ext j; fin_cases j <;> simp
    have hidx10 : restrictYBOddPredIdx 1 0 = 0 := by simp [restrictYBOddPredIdx_apply]
    have hcot2 : Real.cot (restrictYBOddPredMap 1 c y3 ⟨2 * ((0 : Fin 5).1 / 2), by omega⟩) =
        1 := by simp [restrictYBOddPredMap_apply, y3, hcot]
    have hcot1 : Real.cot (y3 ⟨2 * ((0 : Fin 3).1 / 2), by omega⟩) = 1 := hcot
    have hV2 : ybOddV 2 (-1 / 2) (restrictYBOddPredMap 1 c y3) (restrictYBOddPredIdx 1 0) =
        ((1 - sphereF 2 κ₂ ![Real.pi / 4, Real.pi / 2] 0 +
          2 * (sphereF 2 κ₂ ![Real.pi / 4, Real.pi / 2] 1 -
            sphereF 2 κ₂ ![Real.pi / 4, Real.pi / 2] 0) : ℝ) : ℂ) := by
      rw [hidx10, ybOddV_apply]
      simp only [eq_true (by decide : (0 : Fin 5).1 < 2 * 2 ∧ (0 : Fin 5).1 % 2 = 0), ↓reduceDIte]
      rw [hcot2, hκ2_eq, hθ2p, show (⟨(0 : Fin 5).1 / 2, by omega⟩ : Fin 2) = 0 from rfl, hf2,
        Finset.sum_singleton]
      push_cast; ring
    have hV1 : ybOddV 1 (-1) y3 0 = ((1 - sphereF 1 κ₂ ![Real.pi / 4] 0 : ℝ) : ℂ) := by
      rw [ybOddV_apply]
      simp only [eq_true (by decide : (0 : Fin 3).1 < 2 * 1 ∧ (0 : Fin 3).1 % 2 = 0), ↓reduceDIte]
      rw [hcot1, show (2 * (1 : ℕ) : ℝ) = 2 by norm_num, hθ1,
        show (⟨(0 : Fin 3).1 / 2, by omega⟩ : Fin 1) = 0 from rfl, hf1, Finset.sum_empty]
      push_cast; ring
    rw [hV2, hV1, ← hF20_eq]; intro h
    linarith [Complex.ofReal_injective h, hF2_lt]
  · have hS0_pos : 0 < sphereS 1 κ₂ ![Real.pi / 4] 0 := by
      rw [sphereS_apply, show sinProdSq 1 ![Real.pi / 4] 0 = 1 by simp [sinProdSq_apply], mul_one]
      exact mul_pos hκ2.1 (sphereF_pos (abs_lt.mpr ⟨by linarith [hκ2.1], hκ2.2⟩) _ 0)
    have hS0_eq : sphereS 2 κ₂ ![Real.pi / 4, Real.pi / 2] 0 = sphereS 1 κ₂ ![Real.pi / 4] 0 := by
      rw [sphereS_apply, sphereS_apply, hF20_eq]; simp [sinProdSq_apply]
    have hidx11 : restrictYBOddPredIdx 1 1 = 1 := by simp [restrictYBOddPredIdx_apply]
    have hcos2 : Real.cos (restrictYBOddPredMap 1 c y3 ⟨2 * ((1 : Fin 5).1 / 2), by omega⟩) ^ 2 =
        1 / 2 := by
      rw [show restrictYBOddPredMap 1 c y3 ⟨2 * ((1 : Fin 5).1 / 2), by omega⟩ = Real.pi / 4 by
        simp [restrictYBOddPredMap_apply, y3]]
      exact hcos_sq
    have hcos1 : Real.cos (y3 ⟨2 * ((1 : Fin 3).1 / 2), by omega⟩) ^ 2 = 1 / 2 := hcos_sq
    have hW2 : ybOddOmega 2 (-1 / 2) (restrictYBOddPredMap 1 c y3) (restrictYBOddPredIdx 1 1) =
        Complex.I * ((4 * sphereS 1 κ₂ ![Real.pi / 4] 0 * (1 / 2) : ℝ) : ℂ) := by
      rw [hidx11, ybOddOmega_apply]
      simp only [eq_true (by decide : (1 : Fin 5).1 < 2 * 2 ∧ (1 : Fin 5).1 % 2 = 1), ↓reduceDIte]
      rw [hcos2, hκ2_eq, hθ2p,
        show sphereS 2 κ₂ ![Real.pi / 4, Real.pi / 2] ⟨(1 : Fin 5).1 / 2, by omega⟩ =
          sphereS 1 κ₂ ![Real.pi / 4] 0 from hS0_eq,
        show (2 * (((2 : ℕ) : ℝ) - 1 - (((1 : Fin 5).1 / 2 : ℕ) : ℝ)) + 2) = 4 by
          rw [Fin.val_one]; norm_num]
    have hW1 : ybOddOmega 1 (-1) y3 1 =
        Complex.I * ((2 * sphereS 1 κ₂ ![Real.pi / 4] 0 * (1 / 2) : ℝ) : ℂ) := by
      rw [ybOddOmega_apply]
      simp only [eq_true (by decide : (1 : Fin 3).1 < 2 * 1 ∧ (1 : Fin 3).1 % 2 = 1), ↓reduceDIte]
      rw [hcos1, show (2 * (1 : ℕ) : ℝ) = 2 by norm_num, hθ1,
        show sphereS 1 κ₂ ![Real.pi / 4] ⟨(1 : Fin 3).1 / 2, by omega⟩ =
          sphereS 1 κ₂ ![Real.pi / 4] 0 from rfl,
        show (2 * (((1 : ℕ) : ℝ) - 1 - (((1 : Fin 3).1 / 2 : ℕ) : ℝ)) + 2) = 2 by
          rw [Fin.val_one]; norm_num]
    rw [hW2, hW1]; intro h
    have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at him
    linarith
  · have hf2 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by ext j; fin_cases j <;> simp
    have hf3 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by ext j; fin_cases j <;> simp
    have hidx20 : restrictYBOddPredIdx 2 0 = 0 := by simp [restrictYBOddPredIdx_apply]
    have hcot3 : Real.cot (restrictYBOddPredMap 2 c y5 ⟨2 * ((0 : Fin 7).1 / 2), by omega⟩) =
        1 := by simp [restrictYBOddPredMap_apply, y5, hcot]
    have hcot2 : Real.cot (y5 ⟨2 * ((0 : Fin 5).1 / 2), by omega⟩) = 1 := hcot
    have hV3 : ybOddV 3 (-2 / 3) (restrictYBOddPredMap 2 c y5) (restrictYBOddPredIdx 2 0) =
        ((1 - sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 0 +
          2 * ((sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 1 -
              sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 0) +
            (sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 2 -
              sphereF 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 0)) : ℝ) : ℂ) := by
      rw [hidx20, ybOddV_apply]
      simp only [eq_true (by decide : (0 : Fin 7).1 < 2 * 3 ∧ (0 : Fin 7).1 % 2 = 0), ↓reduceDIte]
      rw [hcot3, hκ3_eq, hθ3p, show (⟨(0 : Fin 7).1 / 2, by omega⟩ : Fin 3) = 0 from rfl, hf3,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
      push_cast; ring
    have hV2 : ybOddV 2 (-1) y5 0 =
        ((1 - sphereF 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0 +
          2 * (sphereF 2 κ₃ ![Real.pi / 4, Real.pi / 4] 1 -
            sphereF 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0) : ℝ) : ℂ) := by
      rw [ybOddV_apply]
      simp only [eq_true (by decide : (0 : Fin 5).1 < 2 * 2 ∧ (0 : Fin 5).1 % 2 = 0), ↓reduceDIte]
      rw [hcot2, show (2 * (2 : ℕ) : ℝ) = 4 by norm_num, hθ2,
        show (⟨(0 : Fin 5).1 / 2, by omega⟩ : Fin 2) = 0 from rfl, hf2, Finset.sum_singleton]
      push_cast; ring
    rw [hV3, hV2, ← hF30_eq, ← hF31_eq]; intro h
    linarith [Complex.ofReal_injective h, hF3_lt]
  · have hS0_pos : 0 < sphereS 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0 := by
      rw [sphereS_apply,
        show sinProdSq 2 ![Real.pi / 4, Real.pi / 4] 0 = 1 by simp [sinProdSq_apply], mul_one]
      exact mul_pos hκ4.1 (sphereF_pos (abs_lt.mpr ⟨by linarith [hκ4.1], hκ4.2⟩) _ 0)
    have hS0_eq : sphereS 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] 0 =
        sphereS 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0 := by
      rw [sphereS_apply, sphereS_apply, hF30_eq]; simp [sinProdSq_apply]
    have hidx21 : restrictYBOddPredIdx 2 1 = 1 := by simp [restrictYBOddPredIdx_apply]
    have hcos3 : Real.cos (restrictYBOddPredMap 2 c y5 ⟨2 * ((1 : Fin 7).1 / 2), by omega⟩) ^ 2 =
        1 / 2 := by
      rw [show restrictYBOddPredMap 2 c y5 ⟨2 * ((1 : Fin 7).1 / 2), by omega⟩ = Real.pi / 4 by
        simp [restrictYBOddPredMap_apply, y5]]
      exact hcos_sq
    have hcos2 : Real.cos (y5 ⟨2 * ((1 : Fin 5).1 / 2), by omega⟩) ^ 2 = 1 / 2 := hcos_sq
    have hW3 : ybOddOmega 3 (-2 / 3) (restrictYBOddPredMap 2 c y5) (restrictYBOddPredIdx 2 1) =
        Complex.I * ((6 * sphereS 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0 * (1 / 2) : ℝ) : ℂ) := by
      rw [hidx21, ybOddOmega_apply]
      simp only [eq_true (by decide : (1 : Fin 7).1 < 2 * 3 ∧ (1 : Fin 7).1 % 2 = 1), ↓reduceDIte]
      rw [hcos3, hκ3_eq, hθ3p,
        show sphereS 3 κ₃ ![Real.pi / 4, Real.pi / 4, Real.pi / 2] ⟨(1 : Fin 7).1 / 2, by omega⟩ =
          sphereS 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0 from hS0_eq,
        show (2 * (((3 : ℕ) : ℝ) - 1 - (((1 : Fin 7).1 / 2 : ℕ) : ℝ)) + 2) = 6 by
          rw [Fin.val_one]; norm_num]
    have hW2 : ybOddOmega 2 (-1) y5 1 =
        Complex.I * ((4 * sphereS 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0 * (1 / 2) : ℝ) : ℂ) := by
      rw [ybOddOmega_apply]
      simp only [eq_true (by decide : (1 : Fin 5).1 < 2 * 2 ∧ (1 : Fin 5).1 % 2 = 1), ↓reduceDIte]
      rw [hcos2, show (2 * (2 : ℕ) : ℝ) = 4 by norm_num, hθ2,
        show sphereS 2 κ₃ ![Real.pi / 4, Real.pi / 4] ⟨(1 : Fin 5).1 / 2, by omega⟩ =
          sphereS 2 κ₃ ![Real.pi / 4, Real.pi / 4] 0 from rfl,
        show (2 * (((2 : ℕ) : ℝ) - 1 - (((1 : Fin 5).1 / 2 : ℕ) : ℝ)) + 2) = 4 by
          rw [Fin.val_one]; norm_num]
    rw [hW3, hW2]; intro h
    have him := congrArg Complex.im h
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add] at him
    linarith

end Papers.arxiv_2505_22589
