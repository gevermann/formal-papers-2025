module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Kelvin Transformation", arXiv:2511.02858,
   https://arxiv.org/abs/2511.02858. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.LocalField.VladimirovOperator
public import PaperLib.Analysis.HarmonicAnalysis.LocalField.UnramifiedCoordinates

/-!
# Non-Archimedean Kelvin Transformation: Sections 1–3

This module formalizes Sections 1–3 of Antoniouk and Kochubei,
*Non-Archimedean Kelvin Transformation* (`arXiv:2511.02858`):

1. **Section 1 (Vladimirov–Taibleson operator and introduction erratum)**: defines
   `vladimirovConst`, `vladimirovOp`, and the literally printed `paperPrintedVladimirovConst` /
   `paperPrintedVladimirovOp`, proves a concrete counterexample on $\mathbb{Q}_2^2$ showing
   that the printed $(q - 1)$ numerator disagrees with the Fourier multiplier
   $\|\xi\|_K^\alpha$, and establishes the sharp Fourier-multiplier repair with $(q^\alpha - 1)$.
2. **Section 2 (Local fields and unramified canonical coordinates)**: formalizes existence,
   uniqueness, residue cardinality, and separability of degree-$n$ unramified extensions $L / K$,
   residue-lifted integral bases, the coordinate isomorphism `coordIsom`, the fundamental norm
   identity $|\mathcal{U}(x)|_L = \|x\|_K^n$ and its $n$-th root form, non-Archimedean
   orthogonality of the canonical basis, and Haar measure preservation $dx = dx_1 \cdots dx_n$.
3. **Section 3 (Fourier analysis, Sobolev spaces, and automorphism erratum)**: formalizes
   rank-zero characters, the Fourier transform and inversion on $\mathcal{D}(K^n)$, the Fourier
   symbol $\|\xi\|_K^\alpha$ of $D^{\alpha,n}$, the Sobolev scale $\mathcal{H}_\ell(K^n)$ and
   Fréchet space $\mathcal{H}_\infty(K^n) \hookrightarrow C_0(K^n)$, density of
   $\mathcal{D}(K^n)$, continuity/injectivity/real-invariance of `vladimirovSmoothOp`, and the
   disproof of the paper's "bicontinuous automorphism" claim (non-surjectivity for all
   $n \ge 1, \alpha > 0$, explicit $\mathbf{1}_{\mathcal{O}_K^n}$ obstruction for $n \le 2\alpha$,
   and failure of continuity of any left inverse on the range).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_02858

open Filter LocalFieldAnalysis LocalFieldAnalysis.Unramified MeasureTheory Measure Set TauCeti
  Topology ValuativeRel
open scoped ComplexInnerProductSpace ENNReal InnerProductSpace NNRat NNReal ZeroAtInfty

/-! ### Section 1: Vladimirov–Taibleson Operator and Normalizing Constant Erratum -/

section Section1

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable (K) in
/-- The corrected Vladimirov–Taibleson normalizing constant
$c_{n,\alpha} = (q^\alpha - 1) / (1 - q^{-\alpha - n})$. -/
noncomputable def vladimirovConst (n : ℕ) (α : ℝ) : ℝ :=
  LocalFieldAnalysis.vladimirovConst K n α

/-- Defining formula for `vladimirovConst`. -/
theorem vladimirovConst_def (n : ℕ) (α : ℝ) :
    vladimirovConst K n α = LocalFieldAnalysis.vladimirovConst K n α := by rfl

/-- Explicit rational-power formula for `vladimirovConst`. -/
theorem vladimirovConst_eq (n : ℕ) (α : ℝ) :
    vladimirovConst K n α =
      ((Nat.card 𝓀[K] : ℝ) ^ α - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - n)) :=
  LocalFieldAnalysis.vladimirovConst_def n α

/-- Positivity of `vladimirovConst K n α` for $\alpha > 0$. -/
theorem vladimirovConst_pos {n : ℕ} {α : ℝ} (hα : 0 < α) :
    0 < vladimirovConst K n α :=
  LocalFieldAnalysis.vladimirovConst_pos hα

variable (K) in
/-- The Vladimirov–Taibleson hypersingular integral operator $D^{\alpha,n}$ on $K^n$. -/
noncomputable def vladimirovOp (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) : ℂ :=
  LocalFieldAnalysis.vladimirovSingularOp K n α u x

/-- Function-level defining identity for `vladimirovOp`. -/
theorem vladimirovOp_def (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (α : ℝ) (u : (Fin n → K) → ℂ) :
    vladimirovOp K n α u = LocalFieldAnalysis.vladimirovSingularOp K n α u := by rfl

/-- Pointwise evaluation formula for `vladimirovOp`. -/
@[simp, grind =]
theorem vladimirovOp_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    vladimirovOp K n α u x = LocalFieldAnalysis.vladimirovSingularOp K n α u x := by rfl

/-- Integral representation of `vladimirovOp`. -/
theorem vladimirovOp_eq_integral {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    vladimirovOp K n α u x = vladimirovConst K n α •
      ∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)
        ∂(localVecHaar K n) :=
  LocalFieldAnalysis.vladimirovSingularOp_apply α u x

/-- Additivity of `vladimirovOp` when both hypersingular integrands are integrable. -/
theorem vladimirovOp_add {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (α : ℝ) {u v : (Fin n → K) → ℂ} {x : Fin n → K}
    (hu : Integrable (fun y ↦ ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y))
      (localVecHaar K n))
    (hv : Integrable (fun y ↦ ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (v x - v y))
      (localVecHaar K n)) :
    vladimirovOp K n α (u + v) x =
      vladimirovOp K n α u x + vladimirovOp K n α v x :=
  LocalFieldAnalysis.vladimirovSingularOp_add α hu hv

/-- Complex scalar homogeneity of `vladimirovOp`. -/
theorem vladimirovOp_smul {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (α : ℝ) (c : ℂ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    vladimirovOp K n α (c • u) x = c • vladimirovOp K n α u x :=
  LocalFieldAnalysis.vladimirovSingularOp_smul α c u x

variable (K) in
/-- The normalizing constant $(q - 1) / (1 - q^{-\alpha - n})$ literally printed in the
introduction of the source paper. -/
noncomputable def paperPrintedVladimirovConst (n : ℕ) (α : ℝ) : ℝ :=
  ((Nat.card 𝓀[K] : ℝ) - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - n))

/-- Defining formula for `paperPrintedVladimirovConst`. -/
theorem paperPrintedVladimirovConst_def (n : ℕ) (α : ℝ) :
    paperPrintedVladimirovConst K n α =
      ((Nat.card 𝓀[K] : ℝ) - 1) / (1 - (Nat.card 𝓀[K] : ℝ) ^ (-α - n)) := by rfl

variable (K) in
/-- The singular integral operator defined with the literally printed normalizing constant
`paperPrintedVladimirovConst`. -/
noncomputable def paperPrintedVladimirovOp (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) : ℂ :=
  paperPrintedVladimirovConst K n α •
    ∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)
      ∂(localVecHaar K n)

/-- Function-level defining identity for `paperPrintedVladimirovOp`. -/
theorem paperPrintedVladimirovOp_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) :
    paperPrintedVladimirovOp K n α u = fun x ↦ paperPrintedVladimirovConst K n α •
      ∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)
        ∂(localVecHaar K n) := by rfl

/-- Pointwise evaluation formula for `paperPrintedVladimirovOp`. -/
@[simp, grind =]
theorem paperPrintedVladimirovOp_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (α : ℝ) (u : (Fin n → K) → ℂ) (x : Fin n → K) :
    paperPrintedVladimirovOp K n α u x = paperPrintedVladimirovConst K n α •
      ∫ y : Fin n → K, ((localVecNorm K (x - y) : ℝ) ^ (-(n + α : ℝ))) • (u x - u y)
        ∂(localVecHaar K n) := by rfl

/-- Counterexample on $\mathbb{Q}_2^2$ with $\alpha = 2$: the literally printed constant
$16/15$ differs from the true normalizing constant $16/5$. -/
theorem paperPrintedConst_ne_vladimirovConst_padic_two :
    paperPrintedVladimirovConst ℚ_[2] 2 2 = 16 / 15 ∧
      vladimirovConst ℚ_[2] 2 2 = 16 / 5 ∧
      paperPrintedVladimirovConst ℚ_[2] 2 2 ≠ vladimirovConst ℚ_[2] 2 2 := by
  have hp : paperPrintedVladimirovConst ℚ_[2] 2 2 = 16 / 15 := by
    rw [paperPrintedVladimirovConst_def, _root_.Padic.natCard_residueField 2]; norm_num
  have hc : vladimirovConst ℚ_[2] 2 2 = 16 / 5 := by
    rw [vladimirovConst_eq, _root_.Padic.natCard_residueField 2]; norm_num
  refine ⟨hp, hc, ?_⟩
  rw [hp, hc]; norm_num

/-- Counterexample on $\mathbb{Q}_2^2$ with $\alpha = 2$: for $u = \mathbf{1}_{\mathbb{Z}_2^2}
\in \mathcal{D}(\mathbb{Q}_2^2)$, the literally printed singular operator evaluates to $4/15$ at
$0$, whereas the Fourier multiplier $\mathcal{F}^{-1}(\|\xi\|^2 \widehat{u})(0) = 4/5$. -/
theorem paperPrintedVladimirovOp_ne_fourier_padic_two :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let χ := padicStdAddChar 2
    let u : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
    u ∈ localSchwartz (Fin 2 → ℚ_[2]) ∧
      paperPrintedVladimirovOp ℚ_[2] 2 2 u 0 = 4 / 15 ∧
      localVecFourierInv ℚ_[2] 2 χ
        (fun ξ ↦ (((localVecNorm ℚ_[2] ξ : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) *
          localVecFourier ℚ_[2] 2 χ u ξ) 0 = 4 / 5 ∧
      paperPrintedVladimirovOp ℚ_[2] 2 2 u 0 ≠
        localVecFourierInv ℚ_[2] 2 χ
          (fun ξ ↦ (((localVecNorm ℚ_[2] ξ : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) *
            localVecFourier ℚ_[2] 2 χ u ξ) 0 := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let u : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
  have hu : u ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  obtain ⟨hc, hsing, -, -, -, -, -⟩ := vladimirov_padic_two_witness
  have hfour : localVecFourierInv ℚ_[2] 2 χ
      (fun ξ ↦ (((localVecNorm ℚ_[2] ξ : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) *
        localVecFourier ℚ_[2] 2 χ u ξ) 0 = 4 / 5 := by
    rw [← LocalFieldAnalysis.vladimirovSingularOp_localSchwartz (by omega) hχ (by norm_num) hu 0]
    exact hsing
  have hI : (∫ y : Fin 2 → ℚ_[2],
      ((localVecNorm ℚ_[2] (0 - y) : ℝ) ^ (-((2 : ℕ) + (2 : ℝ)))) • (u 0 - u y)
        ∂(localVecHaar ℚ_[2] 2)) = 1 / 4 := by
    rw [LocalFieldAnalysis.vladimirovSingularOp_apply, hc, Complex.real_smul] at hsing
    have h16 : (((16 / 5 : ℝ) : ℂ)) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h16
    have hsing' : (((16 / 5 : ℝ) : ℂ)) * (∫ y : Fin 2 → ℚ_[2],
        ((localVecNorm ℚ_[2] (0 - y) : ℝ) ^ (-((2 : ℕ) + (2 : ℝ)))) • (u 0 - u y)
          ∂(localVecHaar ℚ_[2] 2)) = 4 / 5 := by
      simpa only [u] using hsing
    rw [hsing']
    norm_num
  have hpval : paperPrintedVladimirovOp ℚ_[2] 2 2 u 0 = 4 / 15 := by
    rw [paperPrintedVladimirovOp_apply, paperPrintedConst_ne_vladimirovConst_padic_two.1,
      Complex.real_smul, hI]
    norm_num
  refine ⟨hu, hpval, hfour, ?_⟩
  rw [hpval, hfour]; norm_num

/-- Sharp repair of the singular operator identity: with `vladimirovConst` ($q^\alpha - 1$ in the
numerator), `vladimirovOp` coincides pointwise with the Fourier multiplier
$\mathcal{F}_\chi^{-1}(\|\cdot\|_K^\alpha \mathcal{F}_\chi \varphi)$ on $\mathcal{D}(K^n)$ for
all $n \ge 1$ and $\alpha > 0$. -/
theorem vladimirovOp_eq_fourier_localSchwartz {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α) {φ : (Fin n → K) → ℂ}
    (hφ : φ ∈ localSchwartz (Fin n → K)) (x : Fin n → K) :
    vladimirovOp K n α φ x = localVecFourierInv K n χ
      (fun ξ ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) * localVecFourier K n χ φ ξ) x :=
  LocalFieldAnalysis.vladimirovSingularOp_localSchwartz hn hχ hα hφ x

end Section1

/-! ### Section 2: Local Fields and Canonical Unramified Coordinates -/

section Section2

/-- Existence of a degree-$n$ unramified extension $L / K$ for every $n \ge 1$. -/
theorem exists_unramifiedExtension.{u} (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {n : ℕ} (hn : 1 ≤ n) :
    ∃ (L : Type u) (_ : Field L) (_ : ValuativeRel L) (_ : TopologicalSpace L)
      (_ : IsNonarchimedeanLocalField L) (_ : Algebra K L) (_ : ValuativeExtension K L),
      IsUnramified K L ∧ Module.finrank K L = n :=
  LocalFieldAnalysis.Unramified.exists_unramifiedExtension_finrank_eq K hn

/-- Uniqueness up to $K$-algebra isomorphism of degree-$n$ unramified extensions of $K$. -/
theorem unique_unramifiedExtension {K L L' : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [IsUnramified K L] [Field L'] [ValuativeRel L'] [TopologicalSpace L']
    [IsNonarchimedeanLocalField L'] [Algebra K L'] [ValuativeExtension K L']
    [IsUnramified K L'] (h : Module.finrank K L = Module.finrank K L') :
    Nonempty (L ≃ₐ[K] L') :=
  LocalFieldAnalysis.Unramified.nonempty_algEquiv_of_finrank_eq h

/-- Residue field cardinality of an unramified extension of degree $n$ equals $q^n$. -/
theorem residueCard_unramified {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]
    {n : ℕ} (hn : Module.finrank K L = n) :
    Nat.card 𝓀[L] = Nat.card 𝓀[K] ^ n := by
  rw [natCard_residueField K L, IsUnramified.inertiaDegree_eq_finrank, hn]

/-- Every unramified extension of nonarchimedean local fields is separable. -/
theorem isSeparable_unramified {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L] :
    Algebra.IsSeparable K L := by
  have := finite_of_valuativeExtension K L
  let n := Module.finrank K L
  let E := TauCeti.unramifiedExtension K (AlgebraicClosure K) n
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) E
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) E
  have _ := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) E
  have _ := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) E
  have _ : IsUnramified K E := isUnramified_unramifiedExtension
  have hfinE : Module.finrank K E = n := finrank_unramifiedExtension Module.finrank_pos.ne'
  obtain ⟨e⟩ := LocalFieldAnalysis.Unramified.nonempty_algEquiv_of_finrank_eq (K := K) (L := E)
    (L' := L) hfinE
  exact AlgEquiv.Algebra.isSeparable e

section UnramifiedNormAndHaar

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [IsUnramified K L]

/-- Existence of a canonical $\mathcal{O}_K$-basis of $\mathcal{O}_L$ lifting a residue
$\kappa_K$-basis of $\kappa_L$ for any unramified extension $L / K$ of degree $n$. -/
theorem exists_canonicalBasis {n : ℕ} (hn : Module.finrank K L = n) :
    ∃ (b : Module.Basis (Fin n) 𝓀[K] 𝓀[L]) (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]),
      ∀ i : Fin n, IsLocalRing.residue 𝒪[L] (B i) = b i :=
  LocalFieldAnalysis.Unramified.exists_integerRing_basis_fin hn

/-- The canonical $K$-linear topological coordinate isomorphism $\mathcal{U} : K^n \simeq_K L$
attached to an integral $\mathcal{O}_K$-basis `B` of $\mathcal{O}_L$. -/
noncomputable def coordIsom {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    (Fin n → K) ≃L[K] L :=
  LocalFieldAnalysis.Unramified.coordContinuousLinearEquiv B

/-- Defining identity for `coordIsom`. -/
theorem coordIsom_def {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    coordIsom B = LocalFieldAnalysis.Unramified.coordContinuousLinearEquiv B := by rfl

/-- Evaluation of `coordIsom B` agrees with `coordContinuousLinearEquiv B`. -/
@[simp, grind =]
theorem coordIsom_apply {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    coordIsom B x = LocalFieldAnalysis.Unramified.coordContinuousLinearEquiv B x := by rfl

/-- Inverse evaluation of `coordIsom B` agrees with `(coordContinuousLinearEquiv B).symm`. -/
@[simp, grind =]
theorem coordIsom_symm_apply {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (y : L) :
    (coordIsom B).symm y =
      (LocalFieldAnalysis.Unramified.coordContinuousLinearEquiv B).symm y := by rfl

private lemma coe_coordIsom_eq_coordHomeomorph {n : ℕ}
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    (coordIsom B : (Fin n → K) → L) = coordHomeomorph B := by
  ext x
  rw [coordIsom_apply, coordContinuousLinearEquiv_apply, coordHomeomorph_apply]

/-- Coordinate expansion formula `coordIsom B x = ∑ i, x i • (B i : L)`. -/
theorem coordIsom_eq_sum {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    coordIsom B x = ∑ i : Fin n, x i • (B i : L) := by
  rw [coordIsom_apply, coordContinuousLinearEquiv_apply, coordEquiv_apply]

/-- Representation of the normalized absolute value in canonical unramified coordinates:
$|\mathcal{U}(x)|_L = \|x\|_K^n$. -/
theorem norm_coordIsom_eq {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    normalizedAbsoluteValue L (coordIsom B x) = localVecNorm K x ^ n := by
  rw [coordIsom_apply, coordContinuousLinearEquiv_apply, normalizedAbsoluteValue_coordEquiv]

/-- Real $n$-th root form of the canonical coordinate norm identity:
$|\mathcal{U}(x)|_L^{1/n} = \|x\|_K$. -/
theorem norm_coordIsom_rpow_eq {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (x : Fin n → K) :
    (normalizedAbsoluteValue L (coordIsom B x) : ℝ) ^ ((1 : ℝ) / n) = localVecNorm K x := by
  rw [coordIsom_apply, coordContinuousLinearEquiv_apply,
    normalizedAbsoluteValue_coordEquiv_rpow]

/-- Inverse form of the canonical coordinate norm identity: for every $y \in L$,
$|y|_L = \|\mathcal{U}^{-1}(y)\|_K^n$. -/
theorem norm_coordIsom_symm_eq {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) (y : L) :
    normalizedAbsoluteValue L y = localVecNorm K ((coordIsom B).symm y) ^ n := by
  rw [coordIsom_symm_apply, coordContinuousLinearEquiv_symm_apply,
    localVecNorm_coordEquiv_symm]

/-- Non-Archimedean orthogonality of the canonical basis: each basis element has unit norm, the
extended absolute value $|\cdot|_L^{1/n}$ satisfies
$|\sum_i x_i B_i|_L^{1/n} = \max_i |x_i B_i|_L^{1/n} = \|x\|_K$, and `localVecNorm` is invariant
under expansion in the standard basis. -/
theorem orthogonality_canonicalBasis {n : ℕ} (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L])
    (x : Fin n → K) :
    (∀ i : Fin n, normalizedAbsoluteValue L (B i : L) = 1) ∧
      (normalizedAbsoluteValue L (∑ i : Fin n, x i • (B i : L)) : ℝ) ^ ((1 : ℝ) / n) =
        Finset.univ.sup' ⟨⟨0, one_le_of_integerBasis B⟩, Finset.mem_univ _⟩
          (fun i : Fin n ↦
            (normalizedAbsoluteValue L (x i • (B i : L)) : ℝ) ^ ((1 : ℝ) / n)) ∧
      localVecNorm K (∑ i : Fin n, x i • Pi.single i (1 : K)) = localVecNorm K x := by
  have hsingle (i : Fin n) (a : K) :
      a • (B i : L) = coordIsom B (Pi.single i a) := by
    rw [coordIsom_apply, coordContinuousLinearEquiv_apply, coordEquiv_single]
  have hbasis_norm (i : Fin n) : normalizedAbsoluteValue L (B i : L) = 1 := by
    have h1 := hsingle i 1
    rw [one_smul] at h1
    rw [h1, norm_coordIsom_eq, localVecNorm_single, map_one, one_pow]
  have hterm (i : Fin n) :
      (normalizedAbsoluteValue L (x i • (B i : L)) : ℝ) ^ ((1 : ℝ) / n) =
        (normalizedAbsoluteValue K (x i) : ℝ) := by
    rw [hsingle i (x i), norm_coordIsom_rpow_eq, localVecNorm_single]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, one_le_of_integerBasis B⟩, Finset.mem_univ _⟩
  have hsup :
      (localVecNorm K x : ℝ) =
        Finset.univ.sup' hne
          (fun i : Fin n ↦ (normalizedAbsoluteValue K (x i) : ℝ)) := by
    obtain ⟨i₀, hi₀⟩ := exists_coord_localVecNorm_eq (one_le_of_integerBasis B) x
    apply le_antisymm
    · rw [← hi₀]
      exact Finset.le_sup' (fun i : Fin n ↦ (normalizedAbsoluteValue K (x i) : ℝ))
        (Finset.mem_univ i₀)
    · refine Finset.sup'_le hne _ fun i _ ↦ ?_
      exact NNRat.cast_le.mpr (normalizedAbsoluteValue_le_localVecNorm x i)
  have hvec : ∑ i : Fin n, x i • Pi.single i (1 : K) = x := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨hbasis_norm, ?_, by rw [hvec]⟩
  rw [← coordIsom_eq_sum B x, norm_coordIsom_rpow_eq, hsup,
    show (fun i : Fin n ↦ (normalizedAbsoluteValue K (x i) : ℝ)) =
      fun i : Fin n ↦ (normalizedAbsoluteValue L (x i • (B i : L)) : ℝ) ^ ((1 : ℝ) / n) from
      funext fun i ↦ (hterm i).symm]

/-- Pushforward of `localVecHaar K n` under `coordIsom B` equals `localAddHaar L`. -/
theorem map_coordIsom_localVecHaar {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] [MeasurableSpace L] [BorelSpace L]
    (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    Measure.map (coordIsom B) (localVecHaar K n) = localAddHaar L := by
  rw [coe_coordIsom_eq_coordHomeomorph B]
  exact LocalFieldAnalysis.Unramified.map_coordEquiv_localVecHaar B

/-- Haar measure uniqueness and product identification under `coordIsom`: pulling back
`localAddHaar L` gives unit measure on $\mathcal{O}_K^n$ and coincides with the $n$-fold product
measure `dx_1 ... dx_n`. -/
theorem haar_pullback_coordIsom_eq_pi {n : ℕ} [MeasurableSpace K] [BorelSpace K]
    [MeasurableSpace L] [BorelSpace L] (B : Module.Basis (Fin n) 𝒪[K] 𝒪[L]) :
    Measure.map (coordIsom B).symm (localAddHaar L) (integerBox K (Fin n)) = 1 ∧
      Measure.map (coordIsom B).symm (localAddHaar L) =
        Measure.pi (fun _ : Fin n ↦ localAddHaar K) := by
  let _ : BorelSpace (Fin n → K) := Pi.borelSpace
  have hsymm : ((coordIsom B).symm : L → (Fin n → K)) = (coordHomeomorph B).symm := by
    ext y
    rw [coordIsom_symm_apply, coordContinuousLinearEquiv_symm_apply, coordHomeomorph_symm_apply]
  have hmap : Measure.map (coordIsom B).symm (localAddHaar L) = localVecHaar K n := by
    rw [hsymm]
    exact LocalFieldAnalysis.Unramified.map_coordEquiv_symm_localAddHaar B
  refine ⟨?_, ?_⟩
  · rw [hmap, localVecHaar_integerBox]
  · rw [hmap, localVecHaar_eq_pi]

end UnramifiedNormAndHaar

end Section2

/-! ### Section 3: Fourier Analysis, Sobolev Spaces, and Non-Automorphism Erratum -/

section BruhatSchwartz

variable (K : Type*) [TopologicalSpace K]

/-- The Bruhat–Schwartz space $\mathcal{D}(K^n)$ of locally constant compactly supported
complex-valued functions on $K^n$. -/
def bruhatSchwartz (n : ℕ) : Submodule ℂ ((Fin n → K) → ℂ) :=
  TauCeti.localSchwartz (Fin n → K)

variable {K}

/-- Defining identity for `bruhatSchwartz`. -/
theorem bruhatSchwartz_def (n : ℕ) :
    bruhatSchwartz K n = TauCeti.localSchwartz (Fin n → K) := by rfl

/-- Membership characterization for `bruhatSchwartz` as locally constant compactly supported
functions. -/
@[simp, grind =]
theorem mem_bruhatSchwartz_iff {n : ℕ} {f : (Fin n → K) → ℂ} :
    f ∈ bruhatSchwartz K n ↔ IsLocallyConstant f ∧ HasCompactSupport f :=
  TauCeti.mem_localSchwartz_iff

/-- Bridge lemma identifying membership in `bruhatSchwartz K n` with `TauCeti.localSchwartz`. -/
theorem mem_bruhatSchwartz_iff_localSchwartz {n : ℕ} {f : (Fin n → K) → ℂ} :
    f ∈ bruhatSchwartz K n ↔ f ∈ TauCeti.localSchwartz (Fin n → K) := by rfl

end BruhatSchwartz

section Section3

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every nonarchimedean local field admits a rank-zero additive character
$\chi : K \to \mathbb{C}$. -/
theorem exists_rankZeroChar :
    ∃ χ : AddChar K ℂ, IsRankZeroAddChar K χ :=
  LocalFieldAnalysis.exists_isRankZeroAddChar K

variable (K) in
/-- Normalized Fourier transform on $K^n$ with respect to the rank-zero character $\chi$. -/
noncomputable def fourierTransform (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ)
    (ξ : Fin n → K) : ℂ :=
  LocalFieldAnalysis.localVecFourier K n χ f ξ

/-- Function-level defining identity for `fourierTransform`. -/
theorem fourierTransform_def (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) :
    fourierTransform K n χ f = LocalFieldAnalysis.localVecFourier K n χ f := by rfl

/-- Pointwise evaluation formula for `fourierTransform`. -/
@[simp, grind =]
theorem fourierTransform_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) (ξ : Fin n → K) :
    fourierTransform K n χ f ξ = LocalFieldAnalysis.localVecFourier K n χ f ξ := by rfl

/-- Integral representation of `fourierTransform`. -/
theorem fourierTransform_eq_integral {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) (ξ : Fin n → K) :
    fourierTransform K n χ f ξ = ∫ x, f x * χ (dotBilin K n x ξ) ∂(localVecHaar K n) :=
  LocalFieldAnalysis.localVecFourier_apply χ f ξ

variable (K) in
/-- Normalized inverse Fourier transform on $K^n$. -/
noncomputable def fourierTransformInv (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ)
    (x : Fin n → K) : ℂ :=
  LocalFieldAnalysis.localVecFourierInv K n χ f x

/-- Function-level defining identity for `fourierTransformInv`. -/
theorem fourierTransformInv_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) :
    fourierTransformInv K n χ f = LocalFieldAnalysis.localVecFourierInv K n χ f := by rfl

/-- Pointwise evaluation formula for `fourierTransformInv`. -/
@[simp, grind =]
theorem fourierTransformInv_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) (x : Fin n → K) :
    fourierTransformInv K n χ f x = LocalFieldAnalysis.localVecFourierInv K n χ f x := by rfl

/-- Integral representation of `fourierTransformInv`. -/
theorem fourierTransformInv_eq_integral {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (f : (Fin n → K) → ℂ) (x : Fin n → K) :
    fourierTransformInv K n χ f x =
      ∫ ξ, f ξ * χ (-(dotBilin K n ξ x)) ∂(localVecHaar K n) :=
  LocalFieldAnalysis.localVecFourierInv_apply χ f x

/-- The Fourier transform preserves the Bruhat–Schwartz space $\mathcal{D}(K^n)$. -/
theorem fourierTransform_mem_bruhatSchwartz {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {φ : (Fin n → K) → ℂ} (hφ : φ ∈ bruhatSchwartz K n) :
    fourierTransform K n χ φ ∈ bruhatSchwartz K n :=
  LocalFieldAnalysis.localVecFourier_mem_localSchwartz hχ
    (mem_bruhatSchwartz_iff_localSchwartz.mp hφ)

/-- Fourier inversion on the Bruhat–Schwartz space $\mathcal{D}(K^n)$. -/
theorem fourierTransformInv_fourierTransform {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {φ : (Fin n → K) → ℂ} (hφ : φ ∈ bruhatSchwartz K n) :
    fourierTransformInv K n χ (fourierTransform K n χ φ) = φ :=
  LocalFieldAnalysis.localVecFourierInv_localVecFourier hχ
    (mem_bruhatSchwartz_iff_localSchwartz.mp hφ)

/-- Fourier multiplier representation of $D^{\alpha,n}$ on $\mathcal{D}(K^n)$:
$(D^{\alpha,n}\varphi)(x) = \mathcal{F}^{-1}(\|\xi\|_{K^n}^\alpha \mathcal{F}\varphi)(x)$. -/
theorem vladimirovOp_bruhatSchwartz {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α) {φ : (Fin n → K) → ℂ}
    (hφ : φ ∈ bruhatSchwartz K n) (x : Fin n → K) :
    vladimirovOp K n α φ x = fourierTransformInv K n χ
      (fun ξ ↦ (((localVecNorm K ξ : ℝ) ^ α : ℝ) : ℂ) * fourierTransform K n χ φ ξ) x :=
  vladimirovOp_eq_fourier_localSchwartz hn hχ hα
    (mem_bruhatSchwartz_iff_localSchwartz.mp hφ) x

variable (K) in
/-- The local-field Sobolev Hilbert space $\mathcal{H}_\ell(K^n)$ of order $\ell \in \mathbb{N}$.
-/
abbrev SobolevSpace (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (ℓ : ℕ) : Type _ :=
  LocalFieldAnalysis.LocalVecSobolevSpace K n χ hχ ℓ

/-- Explicit weighted Fourier integral formula for the inner product on $\mathcal{H}_\ell(K^n)$.
-/
theorem sobolevInner_eq_integral {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (u v : SobolevSpace K n χ hχ ℓ) :
    ⟪u, v⟫_ℂ = ∫ ξ, ((localVecBracket K ξ ^ ℓ : ℝ) : ℂ) *
      (star ((localVecFourierLp K n χ hχ u.toL2 : (Fin n → K) → ℂ) ξ) *
        (localVecFourierLp K n χ hχ v.toL2 : (Fin n → K) → ℂ) ξ) ∂(localVecHaar K n) :=
  LocalFieldAnalysis.localVecSobolevSpace_inner_eq_integral u v

/-- Exact test-function inner product formula on $\mathcal{D}(K^n) \subseteq
\mathcal{H}_\ell(K^n)$: under Mathlib's conjugate-left inner product, `⟪ψ, φ⟫_ℂ` equals
$\int_{K^n} \langle \xi \rangle^\ell \widehat{\varphi}(\xi) \overline{\widehat{\psi}(\xi)}\,
d\xi$. -/
theorem sobolevInner_bruhatSchwartz_eq_integral {n ℓ : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {φ ψ : (Fin n → K) → ℂ} (hφ : φ ∈ bruhatSchwartz K n) (hψ : ψ ∈ bruhatSchwartz K n) :
    ⟪LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ
        ⟨ψ, mem_bruhatSchwartz_iff_localSchwartz.mp hψ⟩,
      LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ
        ⟨φ, mem_bruhatSchwartz_iff_localSchwartz.mp hφ⟩⟫_ℂ =
      ∫ ξ, ((localVecBracket K ξ ^ ℓ : ℝ) : ℂ) *
        (fourierTransform K n χ φ ξ * star (fourierTransform K n χ ψ ξ))
          ∂(localVecHaar K n) := by
  have hφs : φ ∈ TauCeti.localSchwartz (Fin n → K) :=
    mem_bruhatSchwartz_iff_localSchwartz.mp hφ
  have hψs : ψ ∈ TauCeti.localSchwartz (Fin n → K) :=
    mem_bruhatSchwartz_iff_localSchwartz.mp hψ
  rw [sobolevInner_eq_integral]
  have haeφ : (localVecFourierLp K n χ hχ
      (LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ ⟨φ, hφs⟩).toL2 :
        (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] fourierTransform K n χ φ := by
    rw [LocalVecSobolevSpace.toL2_ofLocalSchwartz, localSchwartzToLp_apply,
      localVecFourierLp_of_mem_localSchwartz hχ hφs]
    exact (localSchwartz_memLp _ (localVecFourier_mem_localSchwartz hχ hφs)).coeFn_toLp
  have haeψ : (localVecFourierLp K n χ hχ
      (LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ ⟨ψ, hψs⟩).toL2 :
        (Fin n → K) → ℂ) =ᵐ[localVecHaar K n] fourierTransform K n χ ψ := by
    rw [LocalVecSobolevSpace.toL2_ofLocalSchwartz, localSchwartzToLp_apply,
      localVecFourierLp_of_mem_localSchwartz hχ hψs]
    exact (localSchwartz_memLp _ (localVecFourier_mem_localSchwartz hχ hψs)).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [haeφ, haeψ] with ξ h1 h2
  rw [h1, h2, mul_comm (star (fourierTransform K n χ ψ ξ))]

variable (K) in
/-- Continuous contractive embedding $\mathcal{H}_m(K^n) \hookrightarrow \mathcal{H}_\ell(K^n)$
for $\ell \le m$. -/
noncomputable def sobolevIncl (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) {m ℓ : ℕ} (h : ℓ ≤ m) :
    SobolevSpace K n χ hχ m →L[ℂ] SobolevSpace K n χ hχ ℓ :=
  LocalFieldAnalysis.LocalVecSobolevSpace.cast h

/-- Defining identity for `sobolevIncl`. -/
theorem sobolevIncl_def (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) {m ℓ : ℕ} (h : ℓ ≤ m) :
    sobolevIncl K n χ hχ h = LocalFieldAnalysis.LocalVecSobolevSpace.cast h := by rfl

/-- Pointwise evaluation formula for `sobolevIncl`. -/
@[simp, grind =]
theorem sobolevIncl_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ} {m ℓ : ℕ} (h : ℓ ≤ m)
    (u : SobolevSpace K n χ hχ m) :
    sobolevIncl K n χ hχ h u = LocalFieldAnalysis.LocalVecSobolevSpace.cast h u := by rfl

/-- Contraction bound for `sobolevIncl`. -/
theorem norm_sobolevIncl_le {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ} {m ℓ : ℕ} (h : ℓ ≤ m)
    (u : SobolevSpace K n χ hχ m) :
    ‖sobolevIncl K n χ hχ h u‖ ≤ ‖u‖ :=
  LocalFieldAnalysis.LocalVecSobolevSpace.norm_cast_le h u

variable (K) in
/-- Isometric identification $\mathcal{H}_0(K^n) \simeq_{\mathbb{C}} L^2(K^n)$. -/
noncomputable def sobolevSpace_zero_equiv_L2 (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    SobolevSpace K n χ hχ 0 ≃ₗᵢ[ℂ] Lp ℂ 2 (localVecHaar K n) :=
  LocalFieldAnalysis.LocalVecSobolevSpace.zeroEquivL2

/-- Defining identity for `sobolevSpace_zero_equiv_L2`. -/
theorem sobolevSpace_zero_equiv_L2_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    sobolevSpace_zero_equiv_L2 K n χ hχ =
      LocalFieldAnalysis.LocalVecSobolevSpace.zeroEquivL2 := by rfl

/-- Pointwise evaluation formula for `sobolevSpace_zero_equiv_L2`. -/
@[simp, grind =]
theorem sobolevSpace_zero_equiv_L2_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (u : SobolevSpace K n χ hχ 0) :
    sobolevSpace_zero_equiv_L2 K n χ hχ u =
      LocalFieldAnalysis.LocalVecSobolevSpace.zeroEquivL2 u := by rfl

/-- `sobolevSpace_zero_equiv_L2` sends `u` to its underlying $L^2$ element `u.toL2`. -/
theorem sobolevSpace_zero_equiv_L2_eq_toL2 {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (u : SobolevSpace K n χ hχ 0) :
    sobolevSpace_zero_equiv_L2 K n χ hχ u = u.toL2 :=
  LocalFieldAnalysis.LocalVecSobolevSpace.zeroEquivL2_apply u

variable (K) in
/-- The smooth Fréchet Sobolev space $\mathcal{H}_\infty(K^n) = \bigcap_{\ell=0}^\infty
\mathcal{H}_\ell(K^n)$. -/
abbrev SmoothSobolevSpace (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) : Type _ :=
  LocalFieldAnalysis.LocalVecSmoothSobolev K n χ hχ

/-- Every element of $\mathcal{H}_\infty(K^n)$ belongs to every Sobolev level
$\mathcal{H}_\ell(K^n)$ and injects into $L^2(K^n)$. -/
theorem smoothSobolev_toL2_injective {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ} :
    Function.Injective (LocalVecSmoothSobolev.toL2 (K := K) (n := n) (χ := χ) (hχ := hχ)) :=
  fun _ _ h ↦ LocalVecSmoothSobolev.ext_toL2 h

/-- Density of $\mathcal{D}(K^n)$ in $\mathcal{H}_\ell(K^n)$ for every $\ell \in \mathbb{N}$. -/
theorem denseRange_bruhatSchwartz_sobolev (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) (ℓ : ℕ) :
    DenseRange (LocalFieldAnalysis.LocalVecSobolevSpace.ofLocalSchwartz K n χ hχ ℓ) :=
  LocalFieldAnalysis.denseRange_ofLocalSchwartz K n χ hχ ℓ

/-- Density of $\mathcal{D}(K^n)$ in the Fréchet space $\mathcal{H}_\infty(K^n)$. -/
theorem denseRange_bruhatSchwartz_smoothSobolev (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    DenseRange (LocalFieldAnalysis.LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ) :=
  LocalFieldAnalysis.denseRange_smoothOfLocalSchwartz K n χ hχ

variable (K) in
/-- Continuous linear embedding $\mathcal{H}_\infty(K^n) \hookrightarrow C_0(K^n, \mathbb{C})$.
-/
noncomputable def smoothSobolevToC0 (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    SmoothSobolevSpace K n χ hχ →L[ℂ] C₀(Fin n → K, ℂ) :=
  LocalFieldAnalysis.LocalVecSmoothSobolev.toC0

/-- Defining identity for `smoothSobolevToC0`. -/
theorem smoothSobolevToC0_def (n : ℕ) [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    smoothSobolevToC0 K n χ hχ = LocalFieldAnalysis.LocalVecSmoothSobolev.toC0 := by rfl

/-- Pointwise evaluation formula for `smoothSobolevToC0`. -/
@[simp, grind =]
theorem smoothSobolevToC0_apply {n : ℕ} [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)]
    {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ} (u : SmoothSobolevSpace K n χ hχ) :
    smoothSobolevToC0 K n χ hχ u =
      LocalFieldAnalysis.LocalVecSmoothSobolev.toC0 u := by rfl

variable (K) in
/-- The real Fréchet subspace $\mathcal{H}_\infty^{\mathbb{R}}(K^n)$ of real-valued smooth
Sobolev functions. -/
noncomputable def SmoothSobolevSpaceReal (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    Submodule ℝ (SmoothSobolevSpace K n χ hχ) :=
  LocalFieldAnalysis.LocalVecSmoothSobolev.localVecSmoothSobolevReal K n χ hχ

/-- Defining identity for `SmoothSobolevSpaceReal`. -/
theorem SmoothSobolevSpaceReal_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ) :
    SmoothSobolevSpaceReal K n χ hχ =
      LocalFieldAnalysis.LocalVecSmoothSobolev.localVecSmoothSobolevReal K n χ hχ := by rfl

/-- Membership characterization for `SmoothSobolevSpaceReal`. -/
@[simp, grind =]
theorem mem_SmoothSobolevSpaceReal_iff {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    {u : SmoothSobolevSpace K n χ hχ} :
    u ∈ SmoothSobolevSpaceReal K n χ hχ ↔
      ∀ x : Fin n → K, (smoothSobolevToC0 K n χ hχ u x).im = 0 :=
  LocalFieldAnalysis.LocalVecSmoothSobolev.mem_localVecSmoothSobolevReal_iff

variable (K) in
/-- Continuous linear Vladimirov–Taibleson operator
$D^{\alpha,n} : \mathcal{H}_\infty(K^n) \to \mathcal{H}_\infty(K^n)$ for $\alpha \ge 0$. -/
noncomputable def vladimirovSmoothOp (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ)
    (α : ℝ) (hα : 0 ≤ α) :
    SmoothSobolevSpace K n χ hχ →L[ℂ] SmoothSobolevSpace K n χ hχ :=
  LocalFieldAnalysis.vladimirovSmoothOp K n χ hχ α hα

/-- Defining identity for `vladimirovSmoothOp`. -/
theorem vladimirovSmoothOp_def (n : ℕ) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] (χ : AddChar K ℂ) (hχ : IsRankZeroAddChar K χ)
    (α : ℝ) (hα : 0 ≤ α) :
    vladimirovSmoothOp K n χ hχ α hα =
      LocalFieldAnalysis.vladimirovSmoothOp K n χ hχ α hα := by rfl

/-- Pointwise application identity for `vladimirovSmoothOp`. -/
@[simp, grind =]
theorem vladimirovSmoothOp_apply {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (α : ℝ) (hα : 0 ≤ α) (u : SmoothSobolevSpace K n χ hχ) :
    vladimirovSmoothOp K n χ hχ α hα u =
      LocalFieldAnalysis.vladimirovSmoothOp K n χ hχ α hα u := by rfl

/-- Pointwise coincidence of `vladimirovSmoothOp` with the hypersingular integral operator
`vladimirovOp` on continuous representatives of $\mathcal{H}_\infty(K^n)$. -/
theorem vladimirovSmoothOp_apply_eq_vladimirovOp {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α)
    (u : SmoothSobolevSpace K n χ hχ) (x : Fin n → K) :
    smoothSobolevToC0 K n χ hχ (vladimirovSmoothOp K n χ hχ α hα.le u) x =
      vladimirovOp K n α (smoothSobolevToC0 K n χ hχ u) x :=
  (LocalFieldAnalysis.vladimirovSingularOp_eq_vladimirovSmoothOp hn hχ hα u x).symm

/-- Continuity of `vladimirovSmoothOp` on $\mathcal{H}_\infty(K^n)$. -/
theorem vladimirovSmoothOp_continuous {n : ℕ} [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} {hχ : IsRankZeroAddChar K χ}
    (α : ℝ) (hα : 0 ≤ α) :
    Continuous (vladimirovSmoothOp K n χ hχ α hα) :=
  (vladimirovSmoothOp K n χ hχ α hα).continuous

/-- Injectivity of `vladimirovSmoothOp` on $\mathcal{H}_\infty(K^n)$ for $n \ge 1$ and
$\alpha > 0$. -/
theorem vladimirovSmoothOp_injective {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) :
    Function.Injective (vladimirovSmoothOp K n χ hχ α hα.le) :=
  LocalFieldAnalysis.injective_vladimirovSmoothOp hn hχ hα

/-- Invariance of the real smooth Sobolev subspace under `vladimirovSmoothOp`. -/
theorem vladimirovSmoothOp_mem_real {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) {u : SmoothSobolevSpace K n χ hχ}
    (hu : u ∈ SmoothSobolevSpaceReal K n χ hχ) :
    vladimirovSmoothOp K n χ hχ α hα.le u ∈ SmoothSobolevSpaceReal K n χ hχ :=
  LocalFieldAnalysis.vladimirovSmoothOp_mem_real hn hχ hα hu

/-- Disproof of the paper's surjectivity claim: `vladimirovSmoothOp` is never surjective on
$\mathcal{H}_\infty(K^n)$ for any $n \ge 1$ (hence all $n \ge 2$) and any $\alpha > 0$. -/
theorem vladimirovSmoothOp_not_surjective {n : ℕ} (hn : 1 ≤ n) [MeasurableSpace (Fin n → K)]
    [BorelSpace (Fin n → K)] {χ : AddChar K ℂ} (hχ : IsRankZeroAddChar K χ)
    {α : ℝ} (hα : 0 < α) :
    ¬ Function.Surjective (vladimirovSmoothOp K n χ hχ α hα.le) :=
  LocalFieldAnalysis.not_surjective_vladimirovSmoothOp hn hχ hα

/-- Explicit Bruhat–Schwartz obstruction to surjectivity: for $n \le 2\alpha$,
$\mathbf{1}_{\mathcal{O}_K^n} \in \mathcal{D}(K^n) \subseteq \mathcal{H}_\infty(K^n)$ does not
lie in the range of `vladimirovSmoothOp`. -/
theorem indicator_integerBox_notMem_range {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α) (hnα : (n : ℝ) ≤ 2 * α) :
    LocalVecSmoothSobolev.ofLocalSchwartz K n χ hχ
        ⟨(integerBox K (Fin n)).indicator 1,
          localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1⟩ ∉
      Set.range (vladimirovSmoothOp K n χ hχ α hα.le) :=
  LocalFieldAnalysis.indicator_integerBox_notMem_range_vladimirovSmoothOp hn hχ hα hnα

/-- Disproof of the paper's bicontinuity claim: there is a sequence $u_k \in \mathcal{H}_\infty$
with $d_\infty(u_k, 0) = 1$ and $D^{\alpha,n} u_k \to 0$; consequently, neither any global left
inverse nor any inverse restricted to the range of $D^{\alpha,n}$ (with the subspace topology)
can be continuous at $0$. -/
theorem vladimirovSmoothOp_not_bicontinuous_on_range {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace (Fin n → K)] [BorelSpace (Fin n → K)] {χ : AddChar K ℂ}
    (hχ : IsRankZeroAddChar K χ) {α : ℝ} (hα : 0 < α) :
    (∃ u : ℕ → SmoothSobolevSpace K n χ hχ,
      (∀ k : ℕ, dist (u k) 0 = 1) ∧
      Tendsto (fun k ↦ vladimirovSmoothOp K n χ hχ α hα.le (u k)) atTop (𝓝 0)) ∧
      (∀ inv : SmoothSobolevSpace K n χ hχ → SmoothSobolevSpace K n χ hχ,
        (∀ u, inv (vladimirovSmoothOp K n χ hχ α hα.le u) = u) → ¬ ContinuousAt inv 0) ∧
      (∀ inv : Set.range (vladimirovSmoothOp K n χ hχ α hα.le) →
          SmoothSobolevSpace K n χ hχ,
        (∀ u, inv ⟨vladimirovSmoothOp K n χ hχ α hα.le u, ⟨u, rfl⟩⟩ = u) →
          ¬ ContinuousAt inv ⟨0, ⟨0, map_zero _⟩⟩) := by
  refine ⟨LocalFieldAnalysis.not_continuous_inv_vladimirovSmoothOp hn hχ hα,
    fun inv hinv ↦
      LocalFieldAnalysis.not_continuousAt_zero_leftInv_vladimirovSmoothOp hn hχ hα inv hinv,
    fun inv hinv hcont ↦ ?_⟩
  obtain ⟨u, hdist, htend⟩ := LocalFieldAnalysis.not_continuous_inv_vladimirovSmoothOp hn hχ hα
  have htend_sub :
      Tendsto (fun k ↦
          (⟨vladimirovSmoothOp K n χ hχ α hα.le (u k), ⟨u k, rfl⟩⟩ :
            Set.range (vladimirovSmoothOp K n χ hχ α hα.le)))
        atTop (𝓝 ⟨0, ⟨0, map_zero _⟩⟩) :=
    tendsto_subtype_rng.mpr htend
  have hlim_u : Tendsto u atTop (𝓝 0) := by
    have h1 := hcont.tendsto.comp htend_sub
    have h0 : inv ⟨0, ⟨0, map_zero _⟩⟩ = 0 := by
      simpa only [map_zero] using hinv 0
    rw [h0] at h1
    simpa only [Function.comp_def, hinv] using h1
  exact one_ne_zero (tendsto_nhds_unique (by simpa only [hdist] using tendsto_const_nhds)
    (tendsto_iff_dist_tendsto_zero.mp hlim_u))

end Section3

/-! ### Concrete Section 1–3 Witness on $\mathbb{Q}_2^2$ and $\mathbb{Q}_2(\zeta_3)$ -/

section ConcreteWitness

/-- Concrete witness instantiating all Section 1–3 objects on $K = \mathbb{Q}_2$, $n = 2$,
$\alpha = 2$, and the unramified quadratic extension $L = \mathbb{Q}_2(\zeta_3)$. -/
theorem padic_two_sections_one_to_three_witness :
    let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
    have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
    let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
    have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
    let χ := padicStdAddChar 2
    have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
    let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
    have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
      localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
    let u : SmoothSobolevSpace ℚ_[2] 2 χ hχ :=
      LocalVecSmoothSobolev.ofLocalSchwartz ℚ_[2] 2 χ hχ ⟨f₀, hf₀⟩
    vladimirovConst ℚ_[2] 2 2 = 16 / 5 ∧
      paperPrintedVladimirovConst ℚ_[2] 2 2 = 16 / 15 ∧
      vladimirovOp ℚ_[2] 2 2 f₀ 0 = 4 / 5 ∧
      paperPrintedVladimirovOp ℚ_[2] 2 2 f₀ 0 = 4 / 15 ∧
      fourierTransform ℚ_[2] 2 χ f₀ = f₀ ∧
      fourierTransformInv ℚ_[2] 2 χ (fourierTransform ℚ_[2] 2 χ f₀) = f₀ ∧
      (Nat.card 𝓀[UnramifiedQuadratic] = 4 ∧
        ∃ B : Module.Basis (Fin 2) 𝒪[ℚ_[2]] 𝒪[UnramifiedQuadratic],
          normalizedAbsoluteValue UnramifiedQuadratic
              (coordIsom B ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]) = 4 ∧
            Measure.map (coordIsom B) (localVecHaar ℚ_[2] 2) =
              localAddHaar UnramifiedQuadratic) ∧
      smoothSobolevToC0 ℚ_[2] 2 χ hχ
          (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num) u) 0 = 4 / 5 ∧
      vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num) u ∈
        SmoothSobolevSpaceReal ℚ_[2] 2 χ hχ ∧
      Function.Injective (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num)) ∧
      ¬ Function.Surjective (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num)) ∧
      u ∉ Set.range (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num)) ∧
      (∀ inv : Set.range (vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num)) →
          SmoothSobolevSpace ℚ_[2] 2 χ hχ,
        (∀ w, inv ⟨vladimirovSmoothOp ℚ_[2] 2 χ hχ 2 (by norm_num) w, ⟨w, rfl⟩⟩ = w) →
          ¬ ContinuousAt inv ⟨0, ⟨0, map_zero _⟩⟩) := by
  let _ : MeasurableSpace (Fin 2 → ℚ_[2]) := borel (Fin 2 → ℚ_[2])
  have _ : BorelSpace (Fin 2 → ℚ_[2]) := ⟨rfl⟩
  let _ : MeasurableSpace UnramifiedQuadratic := borel UnramifiedQuadratic
  have _ : BorelSpace UnramifiedQuadratic := ⟨rfl⟩
  let χ := padicStdAddChar 2
  have hχ : IsRankZeroAddChar ℚ_[2] χ := isRankZeroAddChar_padicStdAddChar 2
  let f₀ : (Fin 2 → ℚ_[2]) → ℂ := (integerBox ℚ_[2] (Fin 2)).indicator 1
  have hf₀ : f₀ ∈ localSchwartz (Fin 2 → ℚ_[2]) :=
    localSchwartz_indicator_isCompact_isOpen isCompact_integerBox isOpen_integerBox 1
  obtain ⟨hc, hsing, hsm, hreal, hinj, hnsurj, hnotmem⟩ := vladimirov_padic_two_witness
  obtain ⟨-, hp_val, -, -⟩ := paperPrintedVladimirovOp_ne_fourier_padic_two
  obtain ⟨-, -, -, hcard, B, -, -, hv2, hhaar, -, -⟩ := unramifiedQuadratic_basis_witness
  have hfour : fourierTransform ℚ_[2] 2 χ f₀ = f₀ :=
    localVecFourier_indicator_integerBox hχ
  have hinv : fourierTransformInv ℚ_[2] 2 χ (fourierTransform ℚ_[2] 2 χ f₀) = f₀ :=
    fourierTransformInv_fourierTransform hχ (mem_bruhatSchwartz_iff_localSchwartz.mpr hf₀)
  have hB : normalizedAbsoluteValue UnramifiedQuadratic
      (coordIsom B ![(2 : ℚ_[2]), (2 : ℚ_[2])⁻¹]) = 4 ∧
      Measure.map (coordIsom B) (localVecHaar ℚ_[2] 2) =
        localAddHaar UnramifiedQuadratic := by
    refine ⟨?_, ?_⟩
    · simpa only [coordIsom_apply, coordContinuousLinearEquiv_apply] using hv2
    · rw [coe_coordIsom_eq_coordHomeomorph B]
      exact hhaar
  refine ⟨hc, paperPrintedConst_ne_vladimirovConst_padic_two.1, hsing, hp_val, hfour, hinv,
    ⟨hcard, B, hB⟩, hsm, hreal, hinj, hnsurj, hnotmem, ?_⟩
  exact (vladimirovSmoothOp_not_bicontinuous_on_range (by omega) hχ (by norm_num)).2.2

end ConcreteWitness

end Papers.arxiv_2511_02858
