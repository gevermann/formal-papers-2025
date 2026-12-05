module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, "Function recovery and optimal
   sampling in the presence of nonuniform evaluation costs", arXiv:2502.10613,
   https://arxiv.org/abs/2502.10613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixChernoff
public import Papers.arxiv_2502_10613.Setup

/-!
# Subdomain Norms, Discrete Stability Constants, and Complex Matrix Chernoff

Formalizes subdomain `L²`/`L^∞` norms, the subdomain Christoffel function and constant
`κ_w(𝒫, L²_ϱ(Ω))`, discrete stability constants `α₀` and `α` (Section 3.1), and the complex
Hermitian Matrix Chernoff lower-tail inequality via
real block embedding for Ben Adcock, *Function recovery and optimal sampling in the presence of
nonuniform evaluation costs* (`arXiv:2502.10613`):

1. **Subdomain norms and Christoffel function**: `subdomainL2Norm`, `subdomainEssSupNorm`,
   `ApproxSpace.toSubdomainLp`, `subdomainChristoffelFun`, `subdomainWeightedChristoffelConst`,
   and `subdomainEssSupNorm_le_sqrt_mul_subdomainL2Norm`.
2. **Discrete stability constants**: `discreteStabilityConst` (`α₀`) and
   `subdomainDiscreteStabilityConst` (`α`), coercivity
   `subdomainDiscreteStabilityConst_mul_norm_le`, and `L²` stability
   `subdomainL2Norm_le_of_stability_ge`.
3. **Complex Hermitian Matrix Chernoff bound**: `complex_hermitian_matrix_chernoff_lambdaMin_le`,
   derived from `Matrix.matrix_chernoff_lambdaMin_le` via the real `2d × 2d` Hermitian block map.

## Main declarations

* `Papers.arxiv_2502_10613.subdomainL2Norm`, `Papers.arxiv_2502_10613.subdomainEssSupNorm`,
  `Papers.arxiv_2502_10613.ApproxSpace.toSubdomainLp`,
  `Papers.arxiv_2502_10613.subdomainChristoffelFun`,
  `Papers.arxiv_2502_10613.subdomainWeightedChristoffelConst`,
  `Papers.arxiv_2502_10613.subdomainEssSupNorm_le_sqrt_mul_subdomainL2Norm`.
* `Papers.arxiv_2502_10613.discreteStabilityConst`,
  `Papers.arxiv_2502_10613.subdomainDiscreteStabilityConst`,
  `Papers.arxiv_2502_10613.subdomainDiscreteStabilityConst_mul_norm_le`,
  `Papers.arxiv_2502_10613.subdomainL2Norm_le_of_stability_ge`.
* `Papers.arxiv_2502_10613.complex_hermitian_matrix_chernoff_lambdaMin_le`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 3 and Section 3.1 (proof of
    `\label{lem:accuracy-subdomain}`): `subdomainL2Norm`, `subdomainEssSupNorm`,
    `subdomainChristoffelFun`, `subdomainWeightedChristoffelConst`, `discreteStabilityConst`,
    `subdomainDiscreteStabilityConst`, `complex_hermitian_matrix_chernoff_lambdaMin_le`.

## Formalization Notes

* Section 3.1 (inline display after `\eqref{32C-today}`): the text remarks `α ≤ α₀`. Passing from
  `D` to `Ω ⊆ D` shrinks both the empirical sum (via `𝟙_Ω`) and the denominator norm
  `‖p‖_{L²_ϱ(Ω)} ≤ ‖p‖_{L²_ϱ(D)}`, so neither `α ≤ α₀` nor `α₀ ≤ α` holds unconditionally for
  proper subdomains. When `Ω = D`, `α = α₀` holds identically
  (`subdomainDiscreteStabilityConst_univ`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_10613

/-! ### 1. Subdomain Norms, Restriction Operator, and Subdomain Christoffel Function -/

section SubdomainChristoffel

variable {D : Type*} [MeasurableSpace D]

/-- Subdomain `L²_ϱ(Ω)` norm `‖f‖_{L²_ϱ(Ω)} = (eLpNorm f 2 (ϱ.restrict Ω)).toReal`. -/
def subdomainL2Norm (f : D → ℂ) (Ω : Set D) (ϱ : Measure D) : ℝ :=
  (eLpNorm f 2 (ϱ.restrict Ω)).toReal

/-- Definitional unfolding of `subdomainL2Norm`. -/
lemma subdomainL2Norm_def (f : D → ℂ) (Ω : Set D) (ϱ : Measure D) :
    subdomainL2Norm f Ω ϱ = (eLpNorm f 2 (ϱ.restrict Ω)).toReal := rfl

/-- Nonnegativity of `subdomainL2Norm`. -/
lemma subdomainL2Norm_nonneg (f : D → ℂ) (Ω : Set D) (ϱ : Measure D) :
    0 ≤ subdomainL2Norm f Ω ϱ := ENNReal.toReal_nonneg

/-- On `Ω = Set.univ`, `subdomainL2Norm f Set.univ ϱ = (eLpNorm f 2 ϱ).toReal`. -/
@[simp] lemma subdomainL2Norm_univ (f : D → ℂ) (ϱ : Measure D) :
    subdomainL2Norm f Set.univ ϱ = (eLpNorm f 2 ϱ).toReal := by
  rw [subdomainL2Norm_def, Measure.restrict_univ]

/-- For `hf : MemLp f 2 ϱ`, `subdomainL2Norm f Set.univ ϱ = ‖hf.toLp f‖`. -/
lemma subdomainL2Norm_univ_eq_norm_toLp {ϱ : Measure D} {f : D → ℂ} (hf : MemLp f 2 ϱ) :
    subdomainL2Norm f Set.univ ϱ = ‖hf.toLp f‖ := by rw [subdomainL2Norm_univ, Lp.norm_toLp]

/-- Subdomain `L²` norm is bounded above by the full-domain `L²` norm for `MemLp f 2 ϱ`. -/
lemma subdomainL2Norm_le_univ {ϱ : Measure D} {f : D → ℂ} (hf : MemLp f 2 ϱ) (Ω : Set D) :
    subdomainL2Norm f Ω ϱ ≤ subdomainL2Norm f Set.univ ϱ := by
  rw [subdomainL2Norm_def, subdomainL2Norm_univ]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f Measure.restrict_le_self)

/-- Triangle inequality for `subdomainL2Norm` of differences. -/
lemma subdomainL2Norm_sub_le {ϱ : Measure D} (Ω : Set D) {f g h : D → ℂ}
    (hfh : MemLp (f - h) 2 (ϱ.restrict Ω)) (hhg : MemLp (h - g) 2 (ϱ.restrict Ω)) :
    subdomainL2Norm (f - g) Ω ϱ ≤ subdomainL2Norm (f - h) Ω ϱ + subdomainL2Norm (h - g) Ω ϱ := by
  have hsplit : f - g = (f - h) + (h - g) := by ext x; simp
  rw [subdomainL2Norm_def, subdomainL2Norm_def, subdomainL2Norm_def, hsplit]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfh.eLpNorm_ne_top, hhg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)).trans_eq (ENNReal.toReal_add hfh.eLpNorm_ne_top hhg.eLpNorm_ne_top)

/-- Squared `subdomainL2Norm` equals the set integral `∫ x in Ω, Complex.normSq (f x) ∂ϱ`. -/
theorem subdomainL2Norm_sq_eq_integral {ϱ : Measure D} {Ω : Set D} {f : D → ℂ}
    (hf : MemLp f 2 (ϱ.restrict Ω)) :
    subdomainL2Norm f Ω ϱ ^ 2 = ∫ x in Ω, Complex.normSq (f x) ∂ϱ := by
  rw [subdomainL2Norm_def, ← Lp.norm_toLp f hf]
  have hinner : (⟪hf.toLp f, hf.toLp f⟫_ℂ).re = ‖hf.toLp f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hcomm := Complex.reCLM.integral_comp_comm (L2.integrable_inner (hf.toLp f) (hf.toLp f))
  rw [← hinner, MeasureTheory.L2.inner_def]
  change Complex.reCLM (∫ x in Ω, ⟪(hf.toLp f) x, (hf.toLp f) x⟫_ℂ ∂ϱ) = _
  rw [← hcomm]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K, Complex.normSq_eq_norm_sq]; norm_cast

/-- Subdomain `L^∞_ϱ(Ω)` essential supremum norm
`‖f‖_{L^∞_ϱ(Ω)} = (eLpNorm f ⊤ (ϱ.restrict Ω)).toReal`. -/
def subdomainEssSupNorm (f : D → ℂ) (Ω : Set D) (ϱ : Measure D) : ℝ :=
  (eLpNorm f ⊤ (ϱ.restrict Ω)).toReal

/-- Definitional unfolding of `subdomainEssSupNorm`. -/
lemma subdomainEssSupNorm_def (f : D → ℂ) (Ω : Set D) (ϱ : Measure D) :
    subdomainEssSupNorm f Ω ϱ = (eLpNorm f ⊤ (ϱ.restrict Ω)).toReal := rfl

/-- Nonnegativity of `subdomainEssSupNorm`. -/
lemma subdomainEssSupNorm_nonneg (f : D → ℂ) (Ω : Set D) (ϱ : Measure D) :
    0 ≤ subdomainEssSupNorm f Ω ϱ := ENNReal.toReal_nonneg

/-- On `Ω = Set.univ`, `subdomainEssSupNorm f Set.univ ϱ = (eLpNorm f ⊤ ϱ).toReal`. -/
@[simp] lemma subdomainEssSupNorm_univ (f : D → ℂ) (ϱ : Measure D) :
    subdomainEssSupNorm f Set.univ ϱ = (eLpNorm f ⊤ ϱ).toReal := by
  rw [subdomainEssSupNorm_def, Measure.restrict_univ]

/-- Triangle inequality for `subdomainEssSupNorm` when the two summands have finite `L^∞` norms. -/
lemma subdomainEssSupNorm_sub_le {ϱ : Measure D} (Ω : Set D) {f g h : D → ℂ}
    (hfh_top : eLpNorm (f - h) ⊤ (ϱ.restrict Ω) ≠ ⊤)
    (hhg_top : eLpNorm (h - g) ⊤ (ϱ.restrict Ω) ≠ ⊤) :
    subdomainEssSupNorm (f - g) Ω ϱ ≤
      subdomainEssSupNorm (f - h) Ω ϱ + subdomainEssSupNorm (h - g) Ω ϱ := by
  have hsplit : f - g = (f - h) + (h - g) := by ext x; simp
  rw [subdomainEssSupNorm_def, subdomainEssSupNorm_def, subdomainEssSupNorm_def, hsplit]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfh_top, hhg_top⟩)
    (eLpNorm_add_le le_top)).trans_eq (ENNReal.toReal_add hfh_top hhg_top)

namespace ApproxSpace

variable {ϱ : Measure D} (P : ApproxSpace D ϱ)

/-- Linear map restricting elements of `P.carrier` into `MeasureTheory.Lp ℂ 2 (ϱ.restrict Ω)`. -/
def toSubdomainLp (Ω : Set D) : P.carrier →ₗ[ℂ] Lp ℂ 2 (ϱ.restrict Ω) where
  toFun p := ((P.memLp_two p.1 p.2).restrict Ω).toLp p.1
  map_add' p q := by
    ext1
    filter_upwards [((P.memLp_two (p + q).1 (p + q).2).restrict Ω).coeFn_toLp,
      ((P.memLp_two p.1 p.2).restrict Ω).coeFn_toLp,
      ((P.memLp_two q.1 q.2).restrict Ω).coeFn_toLp,
      Lp.coeFn_add (((P.memLp_two p.1 p.2).restrict Ω).toLp p.1)
        (((P.memLp_two q.1 q.2).restrict Ω).toLp q.1)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]; rfl
  map_smul' c p := by
    ext1
    filter_upwards [((P.memLp_two (c • p).1 (c • p).2).restrict Ω).coeFn_toLp,
      ((P.memLp_two p.1 p.2).restrict Ω).coeFn_toLp,
      Lp.coeFn_smul c (((P.memLp_two p.1 p.2).restrict Ω).toLp p.1)] with x h1 h2 h3
    simp only [RingHom.id_apply] at *; rw [h1, h3, Pi.smul_apply, h2]; rfl

/-- The norm of `P.toSubdomainLp Ω p` equals `subdomainL2Norm p.1 Ω ϱ`. -/
lemma norm_toSubdomainLp (Ω : Set D) (p : P.carrier) :
    ‖P.toSubdomainLp Ω p‖ = subdomainL2Norm p.1 Ω ϱ := by
  rw [toSubdomainLp, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, subdomainL2Norm_def]

/-- On `Ω = Set.univ`, `‖P.toSubdomainLp Set.univ p‖ = ‖P.toLp p‖`. -/
@[simp] lemma norm_toSubdomainLp_univ (p : P.carrier) :
    ‖P.toSubdomainLp Set.univ p‖ = ‖P.toLp p‖ := by
  rw [norm_toSubdomainLp, subdomainL2Norm_univ, P.norm_toLp]

/-- When `ϱ.restrict Ω ≠ 0`, the constant function `1` has nonzero image under
`P.toSubdomainLp Ω`. -/
theorem toSubdomainLp_one_ne_zero {Ω : Set D} [hΩ : NeZero (ϱ.restrict Ω)] :
    P.toSubdomainLp Ω ⟨fun _ : D ↦ (1 : ℂ), P.one_mem⟩ ≠ 0 := by
  intro h0
  have hae : (fun _ : D ↦ (1 : ℂ)) =ᵐ[ϱ.restrict Ω] 0 :=
    ((P.memLp_two _ P.one_mem).restrict Ω).coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h0)
  have hmeas : (ϱ.restrict Ω) Set.univ = 0 := by convert (ae_iff.mp hae) using 2; ext; simp
  exact hΩ.out (Measure.measure_univ_eq_zero.mp hmeas)

/-- The range of `P.toSubdomainLp Ω` inside `MeasureTheory.Lp ℂ 2 (ϱ.restrict Ω)`. -/
def subdomainLpSubmodule (Ω : Set D) : Submodule ℂ (Lp ℂ 2 (ϱ.restrict Ω)) :=
  LinearMap.range (P.toSubdomainLp Ω)

instance instFiniteDimensionalSubdomainLpSubmodule (Ω : Set D) :
    FiniteDimensional ℂ (P.subdomainLpSubmodule Ω) := LinearMap.finiteDimensional_range _

instance instCompleteSpaceSubdomainLpSubmodule (Ω : Set D) :
    CompleteSpace (P.subdomainLpSubmodule Ω) := FiniteDimensional.completeSpace ℂ _

/-- The dimension `n'` of `𝒫` viewed inside `L²_ϱ(Ω)` is at most `P.dim`. -/
theorem finrank_subdomainLpSubmodule_le (Ω : Set D) :
    Module.finrank ℂ (P.subdomainLpSubmodule Ω) ≤ P.dim := LinearMap.finrank_range_le _

/-- Whenever `ϱ.restrict Ω ≠ 0`, `1 ≤ Module.finrank ℂ (P.subdomainLpSubmodule Ω)`. -/
theorem one_le_finrank_subdomainLpSubmodule {Ω : Set D} [NeZero (ϱ.restrict Ω)] :
    1 ≤ Module.finrank ℂ (P.subdomainLpSubmodule Ω) := by
  let p₁ : P.carrier := ⟨fun _ : D ↦ (1 : ℂ), P.one_mem⟩
  have : Nontrivial (P.subdomainLpSubmodule Ω) := ⟨⟨⟨P.toSubdomainLp Ω p₁, ⟨p₁, rfl⟩⟩, 0,
    fun h ↦ P.toSubdomainLp_one_ne_zero (congr_arg Subtype.val h)⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

end ApproxSpace

/-- Subdomain reciprocal Christoffel function
`𝒦(𝒫, L²_ϱ(Ω))(x) = sup { |p(x)|² : p ∈ 𝒫, ‖p‖_{L²_ϱ(Ω)}² = 1 }`. -/
def subdomainChristoffelFun {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (x : D) : ℝ :=
  sSup {r : ℝ | ∃ p : P.carrier, ‖P.toSubdomainLp Ω p‖ ^ 2 = 1 ∧ r = Complex.normSq (p.1 x)}

/-- Definitional unfolding of `subdomainChristoffelFun`. -/
lemma subdomainChristoffelFun_def {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) (x : D) :
    subdomainChristoffelFun P Ω x =
      sSup {r : ℝ | ∃ p : P.carrier, ‖P.toSubdomainLp Ω p‖ ^ 2 = 1 ∧ r = Complex.normSq (p.1 x)} :=
  rfl

/-- On `Ω = Set.univ`, `subdomainChristoffelFun P Set.univ x = christoffelFun P x`. -/
@[simp] lemma subdomainChristoffelFun_univ {ϱ : Measure D} (P : ApproxSpace D ϱ) (x : D) :
    subdomainChristoffelFun P Set.univ x = christoffelFun P x := by
  simp only [subdomainChristoffelFun_def, christoffelFun_def, ApproxSpace.norm_toSubdomainLp_univ]

/-- Almost everywhere with respect to `ϱ.restrict Ω`, any element `p ∈ ker (P.toSubdomainLp Ω)`
vanishes pointwise at `x`. -/
theorem ae_ker_toSubdomainLp_eq_zero {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D) :
    ∀ᵐ x ∂(ϱ.restrict Ω), ∀ p : P.carrier, P.toSubdomainLp Ω p = 0 → p.1 x = 0 := by
  let K₀ : Submodule ℂ P.carrier := LinearMap.ker (P.toSubdomainLp Ω)
  let ψ := Module.finBasis ℂ K₀
  have hae_ker : ∀ᵐ x ∂(ϱ.restrict Ω), ∀ j : Fin (Module.finrank ℂ K₀), ((ψ j : K₀).1).1 x = 0 :=
    ae_all_iff.mpr fun j ↦ ((P.memLp_two _ ((ψ j : K₀).1).2).restrict Ω).coeFn_toLp.symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp (ψ j).2)
  filter_upwards [hae_ker] with x hx p hp
  have hq : p = ∑ j, ψ.repr ⟨p, hp⟩ j • (ψ j : K₀).1 := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      (congr_arg Subtype.val (ψ.sum_repr ⟨p, hp⟩)).symm
  rw [hq]; simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hx, mul_zero, sum_const_zero]

/-- Almost-everywhere orthonormal-basis representation and pointwise evaluation bound for
`subdomainChristoffelFun P Ω`. -/
theorem ae_subdomainChristoffelFun_onb_and_eval_bound {ϱ : Measure D} (P : ApproxSpace D ϱ)
    (Ω : Set D) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (P.subdomainLpSubmodule Ω))
    (φ : ι → P.carrier) (hφ : ∀ i : ι, P.toSubdomainLp Ω (φ i) = (b i : Lp ℂ 2 (ϱ.restrict Ω))) :
    ∀ᵐ x ∂(ϱ.restrict Ω),
      subdomainChristoffelFun P Ω x = ∑ i : ι, Complex.normSq ((φ i).1 x) ∧
      ∀ p : P.carrier, Complex.normSq (p.1 x) ≤
        subdomainChristoffelFun P Ω x * ‖P.toSubdomainLp Ω p‖ ^ 2 := by
  classical
  filter_upwards [ae_ker_toSubdomainLp_eq_zero P Ω] with x hx_ker
  have heval_expand : ∀ p : P.carrier,
      p.1 x = ∑ i : ι, ⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ * (φ i).1 x := by
    intro p
    let p_proj : P.carrier := ∑ i : ι, ⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ • φ i
    have hker_mem : P.toSubdomainLp Ω (p - p_proj) = 0 := by
      rw [map_sub, sub_eq_zero]; simp only [p_proj, map_sum, map_smul, hφ]
      simpa [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] using
        congr_arg Subtype.val (b.sum_repr ⟨P.toSubdomainLp Ω p, ⟨p, rfl⟩⟩).symm
    rw [sub_eq_zero.mp (hx_ker (p - p_proj) hker_mem)]; simp [p_proj, Finset.sum_apply]
  have hnorm_sq : ∀ p : P.carrier, ‖P.toSubdomainLp Ω p‖ ^ 2 =
      ∑ i : ι, Complex.normSq ⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ := by
    intro p
    have hpar := congr_arg (fun t : ℝ ↦ t ^ 2) (b.repr.norm_map ⟨P.toSubdomainLp Ω p, ⟨p, rfl⟩⟩)
    rw [EuclideanSpace.norm_sq_eq] at hpar
    simp_rw [b.repr_apply_apply, ← Complex.normSq_eq_norm_sq] at hpar; exact hpar.symm
  have hcs : ∀ p : P.carrier,
      Complex.normSq (p.1 x) ≤ ‖P.toSubdomainLp Ω p‖ ^ 2 * ∑ i : ι, Complex.normSq ((φ i).1 x) := by
    intro p; rw [heval_expand p, hnorm_sq p, Complex.normSq_eq_norm_sq]
    calc ‖∑ i : ι, ⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ * (φ i).1 x‖ ^ 2
        ≤ (∑ i : ι, ‖⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ * (φ i).1 x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ i : ι, ‖⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ‖ *
            ‖(φ i).1 x‖) ^ 2 := by simp_rw [norm_mul]
      _ ≤ (∑ i : ι, ‖⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ‖ ^ 2) *
            (∑ i : ι, ‖(φ i).1 x‖ ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq univ _ _
      _ = (∑ i : ι, Complex.normSq ⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω p⟫_ℂ) *
            (∑ i : ι, Complex.normSq ((φ i).1 x)) := by simp_rw [Complex.normSq_eq_norm_sq]
  let S := {r : ℝ | ∃ p : P.carrier, ‖P.toSubdomainLp Ω p‖ ^ 2 = 1 ∧ r = Complex.normSq (p.1 x)}
  let Kx : ℝ := ∑ i : ι, Complex.normSq ((φ i).1 x)
  have hbdd : BddAbove S := ⟨Kx, by
    rintro r ⟨p, hp1, rfl⟩; have hle := hcs p; rw [hp1, one_mul] at hle; exact hle⟩
  have hK_eq : subdomainChristoffelFun P Ω x = Kx := by
    change sSup S = Kx
    rcases eq_or_lt_of_le (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) with hzero | hpos
    · by_cases hne : S.Nonempty
      · refine le_antisymm (csSup_le hne fun r ⟨p, hp1, hr⟩ ↦ ?_) ?_
        · have hle := hcs p; rw [hp1, one_mul] at hle; change Complex.normSq (p.1 x) ≤ Kx at hle
          rw [hr]; exact hle
        · obtain ⟨r₀, p₀, hp₀, hr₀⟩ := hne
          have hle := hcs p₀; rw [hp₀, one_mul] at hle; change Complex.normSq (p₀.1 x) ≤ Kx at hle
          have hr₀_eq : r₀ = Kx := by rw [hr₀]; linarith [Complex.normSq_nonneg (p₀.1 x)]
          exact hr₀_eq ▸ le_csSup hbdd ⟨p₀, hp₀, hr₀⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne, Real.sSup_empty]; exact hzero
    · let q : P.carrier := ∑ i : ι, (star ((φ i).1 x)) • φ i
      have hq_norm_sq : ‖P.toSubdomainLp Ω q‖ ^ 2 = Kx := by
        rw [hnorm_sq q]; refine sum_congr rfl fun i _ ↦ ?_
        have hcoeff : ⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), P.toSubdomainLp Ω q⟫_ℂ =
            star ((φ i).1 x) := by
          simp only [q, map_sum, map_smul, hφ, inner_sum]; rw [Finset.sum_eq_single i]
          · rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
            change star ((φ i).1 x) * ((‖b i‖ : ℂ) ^ 2) = star ((φ i).1 x)
            rw [b.orthonormal.1 i]; norm_num
          · intro j _ hji
            have horth0 : ⟪(b i : Lp ℂ 2 (ϱ.restrict Ω)), (b j : Lp ℂ 2 (ϱ.restrict Ω))⟫_ℂ = 0 :=
              b.orthonormal.2 hji.symm
            rw [inner_smul_right, horth0, mul_zero]
          · intro hi; exact False.elim (hi (mem_univ i))
        rw [hcoeff, Complex.star_def, Complex.normSq_conj]
      have hq_eval : q.1 x = (Kx : ℂ) := by
        simp only [q, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Kx, Complex.ofReal_sum]
        refine sum_congr rfl fun i _ ↦ ?_; rw [Complex.star_def, mul_comm, Complex.mul_conj]
      let pStar : P.carrier := ((Real.sqrt Kx)⁻¹ : ℂ) • q
      have hpStar_norm : ‖P.toSubdomainLp Ω pStar‖ ^ 2 = 1 := by
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hpos.le,
          hq_norm_sq]; exact inv_mul_cancel₀ hpos.ne'
      have hpStar_eval : Kx = Complex.normSq (pStar.1 x) := by
        simp only [pStar, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hq_eval,
          Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal]
        rw [Real.mul_self_sqrt hpos.le]; field_simp [hpos.ne']; change Kx * Kx = Kx ^ 2; ring
      refine le_antisymm (csSup_le ⟨Kx, pStar, hpStar_norm, hpStar_eval⟩ ?_)
        (le_csSup hbdd ⟨pStar, hpStar_norm, hpStar_eval⟩)
      rintro r ⟨p, hp1, rfl⟩; have hle := hcs p; rw [hp1, one_mul] at hle; exact hle
  exact ⟨hK_eq, fun p ↦ by rw [hK_eq, mul_comm]; exact hcs p⟩

/-- Subdomain weighted Christoffel constant
`κ_w(𝒫, L²_ϱ(Ω)) = essSup_{x ~ ϱ|_Ω} { w(x) * 𝒦(𝒫, L²_ϱ(Ω))(x) }`. -/
def subdomainWeightedChristoffelConst {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D)
    (w : D → ℝ) : ℝ :=
  (essSup (fun x ↦ ENNReal.ofReal (w x * subdomainChristoffelFun P Ω x)) (ϱ.restrict Ω)).toReal

/-- Definitional unfolding of `subdomainWeightedChristoffelConst`. -/
lemma subdomainWeightedChristoffelConst_def {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D)
    (w : D → ℝ) : subdomainWeightedChristoffelConst P Ω w =
      (essSup (fun x ↦ ENNReal.ofReal (w x * subdomainChristoffelFun P Ω x))
        (ϱ.restrict Ω)).toReal := rfl

/-- On `Ω = Set.univ`,
`subdomainWeightedChristoffelConst P Set.univ w = weightedChristoffelConst P w`. -/
@[simp] lemma subdomainWeightedChristoffelConst_univ {ϱ : Measure D} (P : ApproxSpace D ϱ)
    (w : D → ℝ) :
    subdomainWeightedChristoffelConst P Set.univ w = weightedChristoffelConst P w := by
  simp only [subdomainWeightedChristoffelConst_def, weightedChristoffelConst_def,
    Measure.restrict_univ, subdomainChristoffelFun_univ]

/-- Nonnegativity of `subdomainWeightedChristoffelConst`. -/
lemma subdomainWeightedChristoffelConst_nonneg {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D)
    (w : D → ℝ) : 0 ≤ subdomainWeightedChristoffelConst P Ω w := ENNReal.toReal_nonneg

/-- For `w ≥ 0` with finite `essSup`, `w(x) * 𝒦(𝒫, L²_ϱ(Ω))(x) ≤ κ_w` holds
`ϱ.restrict Ω`-almost everywhere. -/
theorem ae_mul_subdomainChristoffelFun_le {ϱ : Measure D}
    (P : ApproxSpace D ϱ) (Ω : Set D) {w : D → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw_ess : essSup (fun x ↦ ENNReal.ofReal (w x * subdomainChristoffelFun P Ω x))
      (ϱ.restrict Ω) ≠ ⊤) :
    ∀ᵐ x ∂(ϱ.restrict Ω),
      w x * subdomainChristoffelFun P Ω x ≤ subdomainWeightedChristoffelConst P Ω w := by
  let b := stdOrthonormalBasis ℂ (P.subdomainLpSubmodule Ω)
  filter_upwards [ae_le_essSup
      (f := fun x ↦ ENNReal.ofReal (w x * subdomainChristoffelFun P Ω x)) (μ := ϱ.restrict Ω),
    ae_subdomainChristoffelFun_onb_and_eval_bound P Ω b (fun i ↦ Classical.choose (b i).2)
      (fun i ↦ Classical.choose_spec (b i).2)] with x hx ⟨hKx, _⟩
  have hKx_nn : 0 ≤ subdomainChristoffelFun P Ω x := by
    rw [hKx]; exact sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [subdomainWeightedChristoffelConst_def, ← ENNReal.toReal_ofReal (mul_nonneg (hw x) hKx_nn)]
  exact ENNReal.toReal_mono hw_ess hx

/-- Uniform-to-`L²` envelope bound on `Ω` for any `p ∈ 𝒫`:
`‖p‖_{L^∞_ϱ(Ω)} ≤ √(κ_1(𝒫, L²_ϱ(Ω))) * ‖p‖_{L²_ϱ(Ω)}` and `eLpNorm p.1 ⊤ (ϱ.restrict Ω) ≠ ⊤`. -/
theorem subdomainEssSupNorm_le_sqrt_mul_subdomainL2Norm {ϱ : Measure D}
    (P : ApproxSpace D ϱ) (Ω : Set D)
    (hκ_fin : essSup (fun x ↦ ENNReal.ofReal (subdomainChristoffelFun P Ω x))
      (ϱ.restrict Ω) ≠ ⊤) (p : P.carrier) :
    eLpNorm p.1 ⊤ (ϱ.restrict Ω) ≠ ⊤ ∧ subdomainEssSupNorm p.1 Ω ϱ ≤
      Real.sqrt (subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1)) * subdomainL2Norm p.1 Ω ϱ := by
  let κ := subdomainWeightedChristoffelConst P Ω (fun _ ↦ 1)
  have hκ_ess : essSup (fun x ↦ ENNReal.ofReal ((1 : ℝ) * subdomainChristoffelFun P Ω x))
      (ϱ.restrict Ω) ≠ ⊤ := by simpa only [one_mul] using hκ_fin
  let b := stdOrthonormalBasis ℂ (P.subdomainLpSubmodule Ω)
  have hae : ∀ᵐ x ∂(ϱ.restrict Ω),
      ‖p.1 x‖ₑ ≤ ENNReal.ofReal (Real.sqrt κ * subdomainL2Norm p.1 Ω ϱ) := by
    filter_upwards [ae_mul_subdomainChristoffelFun_le P Ω (fun _ ↦ zero_le_one) hκ_ess,
      ae_subdomainChristoffelFun_onb_and_eval_bound P Ω b (fun i ↦ Classical.choose (b i).2)
        (fun i ↦ Classical.choose_spec (b i).2)] with x hxK ⟨_, heval⟩
    rw [one_mul] at hxK
    have hp_sq : ‖p.1 x‖ ^ 2 ≤ (Real.sqrt κ * subdomainL2Norm p.1 Ω ϱ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (subdomainWeightedChristoffelConst_nonneg _ _ _),
        ← Complex.normSq_eq_norm_sq, ← P.norm_toSubdomainLp Ω p]
      exact (heval p).trans (mul_le_mul_of_nonneg_right hxK (sq_nonneg _))
    rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_; nlinarith [norm_nonneg (p.1 x),
      mul_nonneg (Real.sqrt_nonneg κ) (subdomainL2Norm_nonneg p.1 Ω ϱ)]
  have hess_le : eLpNorm p.1 ⊤ (ϱ.restrict Ω) ≤
      ENNReal.ofReal (Real.sqrt κ * subdomainL2Norm p.1 Ω ϱ) := by
    rw [eLpNorm_exponent_top ((P.memLp_two p.1 p.2).restrict Ω).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound hae
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hess_le, ?_⟩
  rw [subdomainEssSupNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess_le).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (subdomainL2Norm_nonneg _ _ _)))

/-- When `ϱ.restrict Ω ≠ 0`, `v > 0` `ϱ.restrict Ω`-a.e., and `κ_w < ∞`,
`0 < subdomainWeightedChristoffelConst P Ω (weightFn v)`. -/
theorem subdomainWeightedChristoffelConst_pos {ϱ : Measure D}
    (P : ApproxSpace D ϱ) {Ω : Set D} [hΩ : NeZero (ϱ.restrict Ω)] {v : D → ℝ}
    (hv_pos : ∀ᵐ x ∂(ϱ.restrict Ω), 0 < v x)
    (hκw_fin : essSup (fun x ↦ ENNReal.ofReal (weightFn v x * subdomainChristoffelFun P Ω x))
      (ϱ.restrict Ω) ≠ ⊤) : 0 < subdomainWeightedChristoffelConst P Ω (weightFn v) := by
  let b := stdOrthonormalBasis ℂ (P.subdomainLpSubmodule Ω)
  let p₁ : P.carrier := ⟨fun _ : D ↦ (1 : ℂ), P.one_mem⟩
  have hae_pos : ∀ᵐ x ∂(ϱ.restrict Ω), 0 < weightFn v x * subdomainChristoffelFun P Ω x := by
    filter_upwards [hv_pos, ae_subdomainChristoffelFun_onb_and_eval_bound P Ω b
      (fun i ↦ Classical.choose (b i).2) (fun i ↦ Classical.choose_spec (b i).2)]
      with x hvx ⟨_, heval⟩
    have h1 : (1 : ℝ) ≤ subdomainChristoffelFun P Ω x * ‖P.toSubdomainLp Ω p₁‖ ^ 2 := by
      simpa [p₁] using heval p₁
    have hKx_pos : 0 < subdomainChristoffelFun P Ω x := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg ‖P.toSubdomainLp Ω p₁‖)]
    exact mul_pos (inv_pos.mpr hvx) hKx_pos
  have hess_pos : 0 < essSup (fun x ↦ ENNReal.ofReal (weightFn v x * subdomainChristoffelFun P Ω x))
      (ϱ.restrict Ω) := by
    by_contra h0
    have heq0 : essSup (fun x ↦ ENNReal.ofReal (weightFn v x * subdomainChristoffelFun P Ω x))
        (ϱ.restrict Ω) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    have hfalse : ∀ᵐ x ∂(ϱ.restrict Ω), False := by
      filter_upwards [hae_pos, ae_le_essSup
        (f := fun x ↦ ENNReal.ofReal (weightFn v x * subdomainChristoffelFun P Ω x))
        (μ := ϱ.restrict Ω)] with x hx1 hx2
      rw [heq0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hx2; linarith
    have hmeas : (ϱ.restrict Ω) Set.univ = 0 := by convert (ae_iff.mp hfalse) using 2; ext; simp
    exact hΩ.out (Measure.measure_univ_eq_zero.mp hmeas)
  exact ENNReal.toReal_pos hess_pos.ne' hκw_fin

end SubdomainChristoffel

/-! ### 2. Discrete Stability Constants `α₀` and `α` -/

section DiscreteStability

variable {D : Type*} [MeasurableSpace D]

/-- Discrete stability constant `α₀` over `D`. -/
def discreteStabilityConst {ϱ : Measure D} (P : ApproxSpace D ϱ) (w : D → ℝ) {m : ℕ}
    (x : Fin m → D) : ℝ :=
  sInf {r : ℝ | ∃ p : P.carrier, ‖P.toLp p‖ = 1 ∧
    r = Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)))}

/-- Definitional unfolding of `discreteStabilityConst`. -/
lemma discreteStabilityConst_def {ϱ : Measure D} (P : ApproxSpace D ϱ) (w : D → ℝ) {m : ℕ}
    (x : Fin m → D) :
    discreteStabilityConst P w x =
      sInf {r : ℝ | ∃ p : P.carrier, ‖P.toLp p‖ = 1 ∧
        r = Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)))} :=
  rfl

/-- Subdomain discrete stability constant `α` over `Ω ⊆ D`. -/
def subdomainDiscreteStabilityConst {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D)
    (w : D → ℝ) {m : ℕ} (x : Fin m → D) : ℝ :=
  sInf {r : ℝ | ∃ p : P.carrier, ‖P.toSubdomainLp Ω p‖ = 1 ∧
    r = Real.sqrt ((1 / (m : ℝ)) *
      ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i))}

/-- Definitional unfolding of `subdomainDiscreteStabilityConst`. -/
lemma subdomainDiscreteStabilityConst_def {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D)
    (w : D → ℝ) {m : ℕ} (x : Fin m → D) :
    subdomainDiscreteStabilityConst P Ω w x =
      sInf {r : ℝ | ∃ p : P.carrier, ‖P.toSubdomainLp Ω p‖ = 1 ∧
        r = Real.sqrt ((1 / (m : ℝ)) *
          ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i))} :=
  rfl

/-- On `Ω = Set.univ`,
`subdomainDiscreteStabilityConst P Set.univ w x = discreteStabilityConst P w x`. -/
@[simp] lemma subdomainDiscreteStabilityConst_univ {ϱ : Measure D} (P : ApproxSpace D ϱ)
    (w : D → ℝ) {m : ℕ} (x : Fin m → D) :
    subdomainDiscreteStabilityConst P Set.univ w x = discreteStabilityConst P w x := by
  simp only [subdomainDiscreteStabilityConst, discreteStabilityConst,
    ApproxSpace.norm_toSubdomainLp_univ, Set.indicator_univ, Pi.one_apply, mul_one]

/-- Fundamental coercivity inequality: for every `p : P.carrier`,
`α * ‖p‖_{L²_ϱ(Ω)} ≤ √((1/m) ∑_{i=1}^m w(x_i) |p(x_i)|² 𝟙_Ω(x_i))`. -/
theorem subdomainDiscreteStabilityConst_mul_norm_le {ϱ : Measure D} (P : ApproxSpace D ϱ)
    (Ω : Set D) (w : D → ℝ) {m : ℕ} (x : Fin m → D) (p : P.carrier) :
    subdomainDiscreteStabilityConst P Ω w x * ‖P.toSubdomainLp Ω p‖ ≤
      Real.sqrt ((1 / (m : ℝ)) *
        ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i)) := by
  set c : ℝ := ‖P.toSubdomainLp Ω p‖
  rcases eq_or_lt_of_le (norm_nonneg (P.toSubdomainLp Ω p)) with hc0 | hc_pos
  · change 0 = c at hc0; rw [← hc0, mul_zero]; exact Real.sqrt_nonneg _
  · let q : P.carrier := ((c⁻¹ : ℝ) : ℂ) • p
    have hq_norm : ‖P.toSubdomainLp Ω q‖ = 1 := by
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
      exact inv_mul_cancel₀ hc_pos.ne'
    have hbdd : BddBelow {r : ℝ | ∃ p' : P.carrier, ‖P.toSubdomainLp Ω p'‖ = 1 ∧
        r = Real.sqrt ((1 / (m : ℝ)) *
          ∑ i : Fin m, w (x i) * Complex.normSq (p'.1 (x i)) * Ω.indicator 1 (x i))} :=
      ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _⟩
    have hle_q := csInf_le hbdd ⟨q, hq_norm, rfl⟩
    have hsum : (1 / (m : ℝ)) *
        ∑ i : Fin m, w (x i) * Complex.normSq (q.1 (x i)) * Ω.indicator 1 (x i) =
        (c⁻¹) ^ 2 * ((1 / (m : ℝ)) *
          ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i)) := by
      have hterm : ∀ i : Fin m, w (x i) * Complex.normSq (q.1 (x i)) * Ω.indicator 1 (x i) =
          (c⁻¹) ^ 2 * (w (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i)) := fun i ↦ by
        simp only [q, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          Complex.normSq_mul, Complex.normSq_ofReal]; ring
      simp_rw [hterm, ← mul_sum]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc_pos.le)] at hle_q
    have hmul := mul_le_mul_of_nonneg_left hle_q hc_pos.le
    change subdomainDiscreteStabilityConst P Ω w x * c ≤ _
    rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul, mul_comm c] at hmul; exact hmul

/-- When `7 / 16 ≤ α` and `w ≥ 0`, every `p : P.carrier` satisfies
`subdomainL2Norm p.1 Ω ϱ ≤ (16 / 7) * √((1/m) ∑_{i=1}^m w(x_i) |p(x_i)|²)`. -/
theorem subdomainL2Norm_le_of_stability_ge {ϱ : Measure D} (P : ApproxSpace D ϱ) (Ω : Set D)
    {w : D → ℝ} (hw : ∀ y, 0 ≤ w y) {m : ℕ} {x : Fin m → D}
    (hα : (7 / 16 : ℝ) ≤ subdomainDiscreteStabilityConst P Ω w x) (p : P.carrier) :
    subdomainL2Norm p.1 Ω ϱ ≤
      (16 / 7 : ℝ) * Real.sqrt ((1 / (m : ℝ)) *
        ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i))) := by
  rw [← P.norm_toSubdomainLp Ω p]
  have h2 := (mul_le_mul_of_nonneg_right hα (norm_nonneg _)).trans
    (subdomainDiscreteStabilityConst_mul_norm_le P Ω w x p)
  have h3 : Real.sqrt ((1 / (m : ℝ)) *
      ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)) * Ω.indicator 1 (x i)) ≤
      Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i))) := by
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity))
    have hterm_nn : 0 ≤ w (x i) * Complex.normSq (p.1 (x i)) :=
      mul_nonneg (hw (x i)) (Complex.normSq_nonneg _)
    have hind_le : Ω.indicator (1 : D → ℝ) (x i) ≤ 1 := by by_cases hi : x i ∈ Ω <;> simp [hi]
    nlinarith
  linarith [h2.trans h3]

/-- Positive subdomain stability on `Ω = Set.univ` implies strict positivity of the weighted
empirical seminorm on all nonzero `p : P.carrier`. -/
theorem empirical_normSq_pos_of_univ_stability_pos {ϱ : Measure D} (P : ApproxSpace D ϱ)
    {w : D → ℝ} {m : ℕ} {x : Fin m → D}
    (hα : 0 < subdomainDiscreteStabilityConst P Set.univ w x) (p : P.carrier) (hp : p ≠ 0) :
    0 < (1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)) := by
  have hp_norm : 0 < ‖P.toSubdomainLp Set.univ p‖ := by
    rw [P.norm_toSubdomainLp_univ, norm_pos_iff]
    exact fun h0 ↦ hp (P.toLp_injective (h0.trans (map_zero P.toLp).symm))
  have hcoerc := subdomainDiscreteStabilityConst_mul_norm_le P Set.univ w x p
  simp only [Set.indicator_univ, Pi.one_apply, mul_one] at hcoerc
  exact Real.sqrt_pos.mp (lt_of_lt_of_le (mul_pos hα hp_norm) hcoerc)

end DiscreteStability

/-! ### 3. Complex Hermitian Matrix Chernoff Lower-Tail Inequality -/

section ComplexMatrixChernoff

private def complexToRealBlock {d : Type*} (M : Matrix d d ℂ) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

private def realifyVec {d : Type*} (c : d → ℂ) : d ⊕ d → ℝ :=
  Sum.elim (fun i ↦ (c i).re) (fun i ↦ (c i).im)

private lemma complexToRealBlock_one {d : Type*} [DecidableEq d] :
    complexToRealBlock (1 : Matrix d d ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [complexToRealBlock, Matrix.one_apply, h]

private lemma complexToRealBlock_add {d : Type*} (A B : Matrix d d ℂ) :
    complexToRealBlock (A + B) = complexToRealBlock A + complexToRealBlock B := by
  ext (i | i) (j | j) <;> simp [complexToRealBlock]; ring

private lemma complexToRealBlock_sum {d ι : Type*} (s : Finset ι) (X : ι → Matrix d d ℂ) :
    complexToRealBlock (∑ i ∈ s, X i) = ∑ i ∈ s, complexToRealBlock (X i) := by
  classical
  induction s using Finset.induction with
  | empty => ext (i | i) (j | j) <;> simp [complexToRealBlock]
  | @insert a s ha ih => simp [Finset.sum_insert ha, complexToRealBlock_add, ih]

private lemma continuous_complexToRealBlock {d : Type*} :
    Continuous (complexToRealBlock : Matrix d d ℂ → Matrix (d ⊕ d) (d ⊕ d) ℝ) := by
  refine continuous_matrix fun i j ↦ ?_; rcases i with i | i <;> rcases j with j | j
  · change Continuous fun M : Matrix d d ℂ ↦ (M i j).re; fun_prop
  · change Continuous fun M : Matrix d d ℂ ↦ -(M i j).im; fun_prop
  · change Continuous fun M : Matrix d d ℂ ↦ (M i j).im; fun_prop
  · change Continuous fun M : Matrix d d ℂ ↦ (M i j).re; fun_prop

private def complexToRealBlockCLM {d : Type*} [Fintype d] :
    Matrix d d ℂ →L[ℝ] Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨complexToRealBlock, complexToRealBlock_add⟩,
      fun r A ↦ by ext (i | i) (j | j) <;> simp [complexToRealBlock]⟩

private lemma complexToRealBlock_mulVec_realifyVec {d : Type*} [Fintype d]
    (M : Matrix d d ℂ) (c : d → ℂ) :
    complexToRealBlock M *ᵥ realifyVec c = realifyVec (M *ᵥ c) := by
  ext (i | i)
  · simp only [complexToRealBlock, realifyVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.map_apply, Matrix.neg_apply, Complex.re_sum, Complex.mul_re]
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring
  · simp only [complexToRealBlock, realifyVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.map_apply, Complex.im_sum, Complex.mul_im]
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ ↦ by ring

private lemma realifyVec_dotProduct_realifyVec {d : Type*} [Fintype d] (u v : d → ℂ) :
    realifyVec u ⬝ᵥ realifyVec v = (star u ⬝ᵥ v).re := by
  simp only [realifyVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, neg_mul, sub_neg_eq_add]; rw [← sum_add_distrib]

private lemma norm_toLp2_realifyVec {d : Type*} [Fintype d] (c : d → ℂ) :
    ‖(WithLp.toLp 2 (realifyVec c) : EuclideanSpace ℝ (d ⊕ d))‖ =
      ‖(WithLp.toLp 2 c : EuclideanSpace ℂ d)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
  simp only [realifyVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs]
  rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
  rw [sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma isSymm_complexToRealBlock_of_isHermitian {d : Type*} {M : Matrix d d ℂ}
    (hM : M.IsHermitian) : (complexToRealBlock M).IsSymm := by
  ext (i | i) (j | j)
  · simpa [complexToRealBlock, Complex.star_def] using
      congr_arg Complex.re (congr_fun (congr_fun hM.eq i) j)
  · have him := congr_arg Complex.im (congr_fun (congr_fun hM.eq j) i)
    simp only [complexToRealBlock, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_im] at *; linarith
  · have him := congr_arg Complex.im (congr_fun (congr_fun hM.eq i) j)
    simp only [complexToRealBlock, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      Complex.star_def, Complex.conj_im] at *; linarith
  · simpa [complexToRealBlock, Complex.star_def] using
      congr_arg Complex.re (congr_fun (congr_fun hM.eq i) j)

private lemma posSemidef_complexToRealBlock_of_hermitian_re_nonneg {d : Type*} [Fintype d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian)
    (hM_psd : ∀ c : d → ℂ, 0 ≤ (star c ⬝ᵥ M *ᵥ c).re) :
    (complexToRealBlock M).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_complexToRealBlock_of_isHermitian hM), fun y ↦ ?_⟩
  let c : d → ℂ := fun i ↦ ⟨y (Sum.inl i), y (Sum.inr i)⟩
  have hy : y = realifyVec c := by ext (i | i) <;> rfl
  rw [hy, star_trivial, complexToRealBlock_mulVec_realifyVec, realifyVec_dotProduct_realifyVec]
  exact hM_psd c

private lemma norm_complexToRealBlock_le {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) : ‖complexToRealBlock M‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let c : EuclideanSpace ℂ d := WithLp.toLp 2 fun i ↦ ⟨y.ofLp (Sum.inl i), y.ofLp (Sum.inr i)⟩
  have hy : y = WithLp.toLp 2 (realifyVec c.ofLp) := by ext (i | i) <;> rfl
  have happly : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
      (complexToRealBlock M) y = WithLp.toLp 2 (realifyVec
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M c).ofLp) := by
    rw [hy]; ext (i | i)
    · exact congr_fun (complexToRealBlock_mulVec_realifyVec M c.ofLp) (Sum.inl i)
    · exact congr_fun (complexToRealBlock_mulVec_realifyVec M c.ofLp) (Sum.inr i)
  rw [happly, norm_toLp2_realifyVec, hy, norm_toLp2_realifyVec]
  exact ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M).le_opNorm c

private lemma lambdaMin_complexToRealBlock_le_of_re_dotProduct_le {d : Type*} [Fintype d]
    [DecidableEq d] [Nonempty d] {G : Matrix d d ℂ} (hG : G.IsHermitian) {t : ℝ}
    (hc : ∃ c : EuclideanSpace ℂ d, ‖c‖ = 1 ∧ (star c.ofLp ⬝ᵥ G *ᵥ c.ofLp).re ≤ t) :
    (complexToRealBlock G).lambdaMin ≤ t := by
  obtain ⟨c, hc1, hct⟩ := hc
  let y : EuclideanSpace ℝ (d ⊕ d) := WithLp.toLp 2 (realifyVec c.ofLp)
  have hle : (complexToRealBlock G).lambdaMin • (1 : Matrix (d ⊕ d) (d ⊕ d) ℝ) ≤
      complexToRealBlock G :=
    ((isSymm_complexToRealBlock_of_isHermitian hG).le_lambdaMin_iff_smul_one_le _).mp le_rfl
  have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg y.ofLp
  have hynorm : star y.ofLp ⬝ᵥ y.ofLp = 1 := by
    have hi := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) y
    rw [EuclideanSpace.inner_eq_star_dotProduct, norm_toLp2_realifyVec, hc1] at hi
    simpa only [one_pow, RCLike.ofReal_real_eq_id, id_eq, dotProduct_comm] using hi
  rw [star_trivial] at hynorm
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  rw [hynorm, mul_one] at hq
  have hquad : y.ofLp ⬝ᵥ (complexToRealBlock G *ᵥ y.ofLp) = (star c.ofLp ⬝ᵥ G *ᵥ c.ofLp).re := by
    change realifyVec c.ofLp ⬝ᵥ (complexToRealBlock G *ᵥ realifyVec c.ofLp) = _
    rw [complexToRealBlock_mulVec_realifyVec, realifyVec_dotProduct_realifyVec]
  linarith

private lemma isHermitian_finsetSum_cm {d ι : Type*} (s : Finset ι) (f : ι → Matrix d d ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.isHermitian_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **Complex Hermitian Matrix Chernoff lower-tail inequality**: for `m` independent Hermitian
positive-semidefinite random matrices `X : Fin m → Ω₀ → Matrix d d ℂ` with `‖X i ω‖ ≤ R` (`R > 0`)
almost surely and `∑ i, ∫ ω, X i ω ∂μ = 1`, for every `δ ∈ [0, 1)`,
`μ.real {ω | ∃ c : EuclideanSpace ℂ d, ‖c‖ = 1 ∧`
`  (star c.ofLp ⬝ᵥ (∑ i, X i ω) *ᵥ c.ofLp).re ≤ 1 - δ} ≤`
`  2 * card d * exp (-chernoffLowerRate δ / R)`. -/
theorem complex_hermitian_matrix_chernoff_lambdaMin_le {d Ω₀ : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ] {m : ℕ}
    {X : Fin m → Ω₀ → Matrix d d ℂ} (hX_ind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (hX_herm : ∀ i, ∀ᵐ ω ∂μ, (X i ω).IsHermitian)
    (hX_psd : ∀ i, ∀ᵐ ω ∂μ, ∀ c : d → ℂ, 0 ≤ (star c ⬝ᵥ X i ω *ᵥ c).re)
    {R : ℝ} (hR : 0 < R) (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖X i ω‖ ≤ R)
    (hX_sum : ∑ i : Fin m, ∫ ω, X i ω ∂μ = 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    μ.real {ω | ∃ c : EuclideanSpace ℂ d, ‖c‖ = 1 ∧
      (star c.ofLp ⬝ᵥ (∑ i : Fin m, X i ω) *ᵥ c.ofLp).re ≤ 1 - δ} ≤
      2 * (Fintype.card d : ℝ) * Real.exp (-Matrix.chernoffLowerRate δ / R) := by
  let Y : Fin m → Ω₀ → Matrix (d ⊕ d) (d ⊕ d) ℝ := fun i ω ↦ complexToRealBlock (X i ω)
  have hY_sum : ∑ i ∈ (univ : Finset (Fin m)), ∫ ω, Y i ω ∂μ = 1 := by
    have hcomm : ∀ i : Fin m, ∫ ω, Y i ω ∂μ = complexToRealBlock (∫ ω, X i ω ∂μ) := fun i ↦
      complexToRealBlockCLM.integral_comp_comm
        (Integrable.of_bound (hX_meas i).aestronglyMeasurable R (hX_bdd i))
    simp_rw [hcomm]; rw [← complexToRealBlock_sum, hX_sum, complexToRealBlock_one]
  have hmc := Matrix.matrix_chernoff_lambdaMin_le (X := Y)
    (hX_ind.comp (fun _ ↦ complexToRealBlock) fun _ ↦ continuous_complexToRealBlock.measurable)
    (fun i ↦ continuous_complexToRealBlock.measurable.comp_aemeasurable (hX_meas i))
    (fun i _ ↦ (hX_herm i).and (hX_psd i) |>.mono fun _ ⟨hH, hP⟩ ↦
      posSemidef_complexToRealBlock_of_hermitian_re_nonneg hH hP)
    hR (fun i _ ↦ (hX_bdd i).mono fun ω hω ↦ (norm_complexToRealBlock_le (X i ω)).trans hω)
    (by dsimp only [Y]; rw [hY_sum, Matrix.lambdaMin_one]) hδ0 hδ1
  have hsum_herm : ∀ᵐ ω ∂μ, (∑ i : Fin m, X i ω).IsHermitian := by
    filter_upwards [(ae_ball_iff (univ : Finset (Fin m)).countable_toSet).mpr
      (fun i _ ↦ hX_herm i)] with ω hω
    exact isHermitian_finsetSum_cm univ _ hω
  have hsub : {ω | ∃ c : EuclideanSpace ℂ d, ‖c‖ = 1 ∧
      (star c.ofLp ⬝ᵥ (∑ i : Fin m, X i ω) *ᵥ c.ofLp).re ≤ 1 - δ} ⊆
      {ω | (∑ i ∈ (univ : Finset (Fin m)), Y i ω).lambdaMin ≤ (1 - δ) * 1} ∪
        {ω | ¬ (∑ i : Fin m, X i ω).IsHermitian} := by
    intro ω hω; by_cases hH : (∑ i : Fin m, X i ω).IsHermitian
    · left; rw [mem_ofPred_eq, mul_one,
        show ∑ i ∈ (univ : Finset (Fin m)), Y i ω = complexToRealBlock (∑ i : Fin m, X i ω) from
          (complexToRealBlock_sum univ fun i ↦ X i ω).symm]
      exact lambdaMin_complexToRealBlock_le_of_re_dotProduct_le hH hω
    · exact Or.inr hH
  have hnull : μ.real {ω | ¬ (∑ i : Fin m, X i ω).IsHermitian} = 0 := by
    simp [Measure.real, ae_iff.mp hsum_herm]
  refine ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by rw [hnull, add_zero]))).trans (hmc.trans_eq ?_)
  simp only [Fintype.card_sum, Nat.cast_add, two_mul, one_div, neg_div]; ring_nf

/-- Rank-one Hermitian outer product `u u*` on `d → ℂ`. -/
def rankOneOuter {d : Type*} (u : d → ℂ) : Matrix d d ℂ :=
  Matrix.of fun j k : d ↦ star (u j) * u k

/-- Entrywise evaluation of `rankOneOuter u`. -/
@[simp] lemma rankOneOuter_apply {d : Type*} (u : d → ℂ) (j k : d) :
    rankOneOuter u j k = star (u j) * u k := rfl

/-- Positive semidefiniteness of `rankOneOuter u`. -/
lemma rankOneOuter_re_dotProduct_nonneg {d : Type*} [Fintype d] (u c : d → ℂ) :
    0 ≤ (star c ⬝ᵥ rankOneOuter u *ᵥ c).re := by
  have hquad : star c ⬝ᵥ rankOneOuter u *ᵥ c =
      (star (∑ j : d, c j * u j)) * (∑ k : d, c k * u k) := by
    simp only [rankOneOuter, dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
      star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring
  rw [hquad, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- Operator norm bound `‖rankOneOuter u‖ ≤ ∑ j, Complex.normSq (u j)`. -/
lemma rankOneOuter_norm_le {d : Type*} [Fintype d] [DecidableEq d] (u : d → ℂ) :
    ‖rankOneOuter u‖ ≤ ∑ j : d, Complex.normSq (u j) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    fun c ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (rankOneOuter u) c‖ ^ 2 ≤
      ((∑ j : d, Complex.normSq (u j)) * ‖c‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : d,
        ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
          (rankOneOuter u) c).ofLp j‖ ^ 2 =
        Complex.normSq (u j) * ‖∑ k : d, u k * c.ofLp k‖ ^ 2 := fun j ↦ by
      change ‖∑ k : d, star (u j) * u k * c.ofLp k‖ ^ 2 = _
      have hfac : ∑ k : d, star (u j) * u k * c.ofLp k = star (u j) * ∑ k : d, u k * c.ofLp k := by
        rw [Finset.mul_sum]; refine sum_congr rfl fun k _ ↦ by ring
      rw [hfac, norm_mul, norm_star, mul_pow, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← sum_mul]
    rw [mul_pow, sq (∑ j : d, Complex.normSq (u j)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    calc ‖∑ k : d, u k * c.ofLp k‖ ^ 2
        ≤ (∑ k : d, ‖u k * c.ofLp k‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ fun k : d ↦ u k * c.ofLp k) 2
      _ = (∑ k : d, ‖u k‖ * ‖c.ofLp k‖) ^ 2 := by simp_rw [norm_mul]
      _ ≤ (∑ k : d, ‖u k‖ ^ 2) * (∑ k : d, ‖c.ofLp k‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq univ _ _
      _ = (∑ k : d, Complex.normSq (u k)) * ‖c‖ ^ 2 := by
          simp_rw [Complex.normSq_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  have h1 : 0 ≤ ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (rankOneOuter u) c‖ :=
    norm_nonneg _
  have h2 : 0 ≤ (∑ j : d, Complex.normSq (u j)) * ‖c‖ :=
    mul_nonneg (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) (norm_nonneg _)
  nlinarith

end ComplexMatrixChernoff

end Papers.arxiv_2502_10613
