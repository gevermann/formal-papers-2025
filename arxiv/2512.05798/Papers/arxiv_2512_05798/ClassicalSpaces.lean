module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Junming Liu, P. Muthukumar,
   "Multiplicative operators on analytic function spaces", arXiv:2512.05798 (v1),
   https://arxiv.org/abs/2512.05798v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanComposition
public import Papers.arxiv_2512_05798.Basic
public import Papers.arxiv_2512_05798.BesovCore
public import Papers.arxiv_2512_05798.BesovOne
public import Papers.arxiv_2512_05798.BlochSpaceCore
public import Papers.arxiv_2512_05798.LittleBlochCore

import PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanDensity
import Mathlib.Analysis.Complex.AbsMax
import Papers.arxiv_2512_05798.BesovBoundary

/-!
# Almost Multiplicative Operators and Algebraic Consistency on Classical Disc Spaces

Characterizes nonzero almost multiplicative bounded linear operators as composition operators and
establishes algebraic consistency across the classical Banach spaces of analytic functions on the
open unit disc $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ studied by Behera, Liu, and
Muthukumar (`arXiv:2512.05798v1`) under standard Lean axioms:

1. **Analytic disc space instances**: `IsAnalyticDiskSpace` instances for `AnalyticBesovSpace p`
   ($1 < p < \infty$), `AnalyticBesovOneSpace` ($B_1$), and `LittleBlochSpace` ($\mathcal{B}_0$).
2. **Analytic Besov spaces $B_p$ ($1 < p < \infty$)**: closed-graph boundedness of composition
   operators mapping $B_p$ into itself (`besovCompOp_of_mapsTo`), bounded polynomial multiplication
   operators (`besovPolyMulCLM`), and characterization of nonzero almost multiplicative operators
   on $B_p$ as composition operators
   (`isAlmostMultiplicative_iff_isCompositionOp_analyticBesovSpace`).
3. **Little Bloch space $\mathcal{B}_0$ and Bloch space $\mathcal{B}$**: characterization of
   nonzero almost multiplicative operators on $\mathcal{B}_0$
   (`isAlmostMultiplicative_iff_isCompositionOp_littleBlochSpace`,
   `isAlmostMultiplicative_iff_exists_littleBlochCompOp`) and on $\mathcal{B}$
   (`isAlmostMultiplicative_iff_isCompositionOp_diskBlochSpace`,
   `isAlmostMultiplicative_iff_exists_diskBlochCompOp`).
4. **Weighted Bergman spaces $A_\alpha^p$ ($1 \le p < \infty$, $\alpha > -1$)**: polynomial
   embedding and density (`ofPolynomialWeightedBergman`, `dense_range_ofPolynomialWeightedBergman`),
   polynomial multipliers (`exists_mul_polynomial_weightedBergman`, `weightedBergmanPolyMulCLM`),
   Beta-function monomial norm identities (`norm_monomial_weightedBergman_rpow_eq_beta`,
   `integral_monomial_weightedBergman_rpow_eq_mul_beta`) and monomial norm decay
   (`tendsto_norm_monomial_weightedBergman_atTop`), and characterization of nonzero almost
   multiplicative operators (`isAlmostMultiplicative_iff_isCompositionOp_diskWeightedBergmanSpace`,
   `isAlmostMultiplicative_iff_exists_compOp_diskWeightedBergmanSpace`).
5. **Algebraic consistency**: `IsAlgebraicallyConsistent` for $B_p$ ($1 < p < \infty$),
   $\mathcal{B}_0$, $\mathcal{B}$, and $A_\alpha^p$ ($1 \le p < \infty$, $\alpha > -1$).

## Main declarations

* `Papers.arxiv_2512_05798.instIsAnalyticDiskSpaceAnalyticBesovSpace`,
  `Papers.arxiv_2512_05798.instIsAnalyticDiskSpaceAnalyticBesovOneSpace`,
  `Papers.arxiv_2512_05798.instIsAnalyticDiskSpaceLittleBlochSpace`
* `Papers.arxiv_2512_05798.besovCompOp_of_mapsTo`,
  `Papers.arxiv_2512_05798.besovPolyMulCLM`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_analyticBesovSpace`
* `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_littleBlochSpace`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_exists_littleBlochCompOp`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_diskBlochSpace`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_exists_diskBlochCompOp`
* `Papers.arxiv_2512_05798.ofPolynomialWeightedBergman`,
  `Papers.arxiv_2512_05798.dense_range_ofPolynomialWeightedBergman`,
  `Papers.arxiv_2512_05798.exists_mul_polynomial_weightedBergman`,
  `Papers.arxiv_2512_05798.weightedBergmanPolyMulCLM`,
  `Papers.arxiv_2512_05798.norm_monomial_weightedBergman_rpow_eq_beta`,
  `Papers.arxiv_2512_05798.integral_monomial_weightedBergman_rpow_eq_mul_beta`,
  `Papers.arxiv_2512_05798.tendsto_norm_monomial_weightedBergman_atTop`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_isCompositionOp_diskWeightedBergmanSpace`,
  `Papers.arxiv_2512_05798.isAlmostMultiplicative_iff_exists_compOp_diskWeightedBergmanSpace`
* `Papers.arxiv_2512_05798.isAlgebraicallyConsistent_analyticBesovSpace`,
  `Papers.arxiv_2512_05798.isAlgebraicallyConsistent_littleBlochSpace`,
  `Papers.arxiv_2512_05798.isAlgebraicallyConsistent_diskBlochSpace`,
  `Papers.arxiv_2512_05798.isAlgebraicallyConsistent_diskWeightedBergmanSpace`

## Source correspondence

In `Multiplicative_operators_5-12-2025.tex`:
* Section 3, Theorem 3.3 (`\label{almultbesov}`, lines 451–511):
  `isAlmostMultiplicative_iff_isCompositionOp_analyticBesovSpace`, `besovCompOp_of_mapsTo`.
* Section 4, Theorem 4.1 (`\label{almultlilbloch}`, lines 527–585):
  `isAlmostMultiplicative_iff_isCompositionOp_littleBlochSpace`,
  `isAlmostMultiplicative_iff_exists_littleBlochCompOp`.
* Section 4, Theorem 4.4 (`\label{almultbloch}`, lines 631–644):
  `isAlmostMultiplicative_iff_isCompositionOp_diskBlochSpace`,
  `isAlmostMultiplicative_iff_exists_diskBlochCompOp`.
* Section 5, Theorem 5.1 (`\label{bergalmult}`, lines 660–717) and monomial Beta identity
  (lines 674–681): `ofPolynomialWeightedBergman`, `dense_range_ofPolynomialWeightedBergman`,
  `norm_monomial_weightedBergman_rpow_eq_beta`,
  `integral_monomial_weightedBergman_rpow_eq_mul_beta`,
  `tendsto_norm_monomial_weightedBergman_atTop`,
  `isAlmostMultiplicative_iff_isCompositionOp_diskWeightedBergmanSpace`,
  `isAlmostMultiplicative_iff_exists_compOp_diskWeightedBergmanSpace`.
* Section 6, Remark 6.3 (`\label{fnspalgcon}`, lines 784–791) and polynomial multiplier remarks
  (lines 800, 842–845): `isAlgebraicallyConsistent_analyticBesovSpace`,
  `isAlgebraicallyConsistent_littleBlochSpace`, `isAlgebraicallyConsistent_diskBlochSpace`,
  `isAlgebraicallyConsistent_diskWeightedBergmanSpace`, `exists_mul_polynomial_weightedBergman`,
  `weightedBergmanPolyMulCLM`, `besovPolyMulCLM`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2512_05798

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### 1. `IsAnalyticDiskSpace` Instances for Besov and Little Bloch Spaces -/

section AnalyticDiskSpaceInstances

/-- The analytic Besov space `AnalyticBesovSpace p` ($1 < p < \infty$) is a normed space of
analytic functions on the open unit disc. -/
instance instIsAnalyticDiskSpaceAnalyticBesovSpace (p : ℝ) [Fact (1 < p)] :
    IsAnalyticDiskSpace (AnalyticBesovSpace p) where
  differentiableOn := AnalyticBesovSpace.differentiableOn
  ext_ball := AnalyticBesovSpace.ext
  add_apply_of_mem f g _ _ := AnalyticBesovSpace.add_apply f g _
  smul_apply_of_mem c f _ _ := AnalyticBesovSpace.smul_apply c f _

/-- The analytic Besov space `AnalyticBesovOneSpace` ($B_1$) is a normed space of analytic
functions on the open unit disc. -/
instance instIsAnalyticDiskSpaceAnalyticBesovOneSpace :
    IsAnalyticDiskSpace AnalyticBesovOneSpace where
  differentiableOn := AnalyticBesovOneSpace.differentiableOn
  ext_ball := AnalyticBesovOneSpace.ext
  add_apply_of_mem f g _ _ := AnalyticBesovOneSpace.add_apply f g _
  smul_apply_of_mem c f _ _ := AnalyticBesovOneSpace.smul_apply c f _

/-- The little Bloch space `LittleBlochSpace` ($\mathcal{B}_0$) is a normed space of analytic
functions on the open unit disc. -/
instance instIsAnalyticDiskSpaceLittleBlochSpace :
    IsAnalyticDiskSpace LittleBlochSpace where
  differentiableOn := LittleBlochSpace.differentiableOn
  ext_ball := LittleBlochSpace.ext_on_ball
  add_apply_of_mem f g _ _ := LittleBlochSpace.add_apply f g _
  smul_apply_of_mem c f _ _ := LittleBlochSpace.smul_apply c f _

end AnalyticDiskSpaceInstances

/-! ### Private Modulus-Growth and Maximum-Modulus Helpers -/

section PrivateHelpers

private lemma one_add_mul_le_pow_of_nonneg {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_mul_le_pow_of_nonneg hδ n
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg δ)]

/-- If `0 ≤ r` and `r ^ (n + 1) / (n + 1) → 0` as `n → ∞`, then `r ≤ 1`. -/
private lemma le_one_of_tendsto_pow_div_succ_zero {r : ℝ} (hr0 : 0 ≤ r)
    (htend : Tendsto (fun n : ℕ ↦ r ^ (n + 1) / (n + 1 : ℝ)) atTop (𝓝 0)) : r ≤ 1 := by
  by_contra! hr1
  let s : ℝ := Real.sqrt r
  have hs1 : 1 < s := by
    dsimp only [s]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hr1
  let δ : ℝ := s - 1
  have hδ : 0 < δ := sub_pos.mpr hs1
  have hlow : ∀ n : ℕ, δ ^ 2 ≤ r ^ (n + 1) / (n + 1 : ℝ) := fun n ↦ by
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hbern : ((n : ℝ) + 1) * δ ≤ s ^ (n + 1) := by
      have h1 := one_add_mul_le_pow_of_nonneg hδ.le (n + 1)
      rw [show 1 + δ = s by dsimp only [δ]; ring, Nat.cast_add, Nat.cast_one] at h1
      linarith
    have hsq : (((n : ℝ) + 1) * δ) ^ 2 ≤ r ^ (n + 1) := by
      calc (((n : ℝ) + 1) * δ) ^ 2
          ≤ (s ^ (n + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hbern 2
        _ = (s ^ 2) ^ (n + 1) := by ring
        _ = r ^ (n + 1) := by rw [Real.sq_sqrt hr0]
    rw [le_div_iff₀ hn1_pos]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith [sq_pos_of_pos hδ]
  linarith [ge_of_tendsto' htend hlow, sq_pos_of_pos hδ]

/-- If `r ^ n ≤ B` for all `n : ℕ`, then `r ≤ 1`. -/
private lemma le_one_of_forall_pow_le {r B : ℝ} (hB : ∀ n : ℕ, r ^ n ≤ B) :
    r ≤ 1 := by
  by_contra! hr1
  have hδ : 0 < r - 1 := sub_pos.mpr hr1
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (r - 1))
  have hbern := one_add_mul_le_pow_of_nonneg hδ.le n
  rw [show 1 + (r - 1) = r by ring] at hbern
  have hgt : B < (n : ℝ) * (r - 1) := (div_lt_iff₀ hδ).mp hn
  linarith [hB n]

/-- If `r ^ n → 0` as `n → ∞`, then `r < 1`. -/
private lemma lt_one_of_tendsto_pow_zero {r : ℝ}
    (htend : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0)) : r < 1 := by
  by_contra! hr1
  have h1 : (1 : ℝ) ≤ 0 := ge_of_tendsto' htend fun n ↦ one_le_pow₀ hr1
  linarith

/-- Maximum modulus dichotomy on `Metric.ball (0 : ℂ) 1`: a holomorphic map bounded by `1` in norm
either maps `Metric.ball (0 : ℂ) 1` into itself or equals a unimodular constant on
`Metric.ball (0 : ℂ) 1`. -/
private lemma mapsTo_ball_or_eqOn_const_sphere_of_norm_le_one {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1) :
    MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∨
      ∃ c ∈ sphere (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, φ z = c := by
  by_cases hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
  · exact Or.inl hmaps
  · right
    have hex : ∃ z₀ ∈ ball (0 : ℂ) 1, φ z₀ ∉ ball (0 : ℂ) 1 := by
      by_contra! hall
      exact hmaps hall
    rcases hex with ⟨z₀, hz₀, hnot_ball⟩
    have hz₀_ge : 1 ≤ ‖φ z₀‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hnot_ball)
    have hz₀_norm : ‖φ z₀‖ = 1 := le_antisymm (hle z₀ hz₀) hz₀_ge
    have hmax : IsMaxOn (norm ∘ φ) (ball (0 : ℂ) 1) z₀ := fun z hz ↦ by
      change ‖φ z‖ ≤ ‖φ z₀‖
      rw [hz₀_norm]
      exact hle z hz
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hφ hz₀ hmax
    exact ⟨φ z₀, mem_sphere_zero_iff_norm.mpr hz₀_norm, fun z hz ↦ heq hz⟩

end PrivateHelpers

/-! ### 2. Section 3: Analytic Besov Spaces $B_p$ ($1 < p < \infty$) -/

section AnalyticBesovRigidity

/-- Linear composition map `f ↦ f ∘ φ` on `AnalyticBesovSpace p` when an analytic self-map `φ` of
`Metric.ball (0 : ℂ) 1` pulls `AnalyticBesovSpace p` back into itself. -/
def besovCompLinearMap {p : ℝ} {φ : ℂ → ℂ}
    (hcomp : ∀ f : AnalyticBesovSpace p, ∃ g : AnalyticBesovSpace p,
      ∀ z ∈ ball (0 : ℂ) 1, g z = f (φ z)) :
    AnalyticBesovSpace p →ₗ[ℂ] AnalyticBesovSpace p where
  toFun f := Classical.choose (hcomp f)
  map_add' f₁ f₂ := AnalyticBesovSpace.ext fun z hz ↦ by
    rw [Classical.choose_spec (hcomp (f₁ + f₂)) z hz,
      AnalyticBesovSpace.add_apply (Classical.choose (hcomp f₁)) (Classical.choose (hcomp f₂)) z,
      Classical.choose_spec (hcomp f₁) z hz, Classical.choose_spec (hcomp f₂) z hz,
      AnalyticBesovSpace.add_apply f₁ f₂ (φ z)]
  map_smul' c f := AnalyticBesovSpace.ext fun z hz ↦ by
    rw [Classical.choose_spec (hcomp (c • f)) z hz, RingHom.id_apply,
      AnalyticBesovSpace.smul_apply c (Classical.choose (hcomp f)) z,
      Classical.choose_spec (hcomp f) z hz, AnalyticBesovSpace.smul_apply c f (φ z)]

@[simp, grind =]
theorem besovCompLinearMap_apply_of_mem {p : ℝ} {φ : ℂ → ℂ}
    (hcomp : ∀ f : AnalyticBesovSpace p, ∃ g : AnalyticBesovSpace p,
      ∀ z ∈ ball (0 : ℂ) 1, g z = f (φ z))
    (f : AnalyticBesovSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    besovCompLinearMap hcomp f z = f (φ z) :=
  Classical.choose_spec (hcomp f) z hz

/-- By the closed graph theorem, any analytic self-map `φ` of `Metric.ball (0 : ℂ) 1` pulling
`AnalyticBesovSpace p` ($1 < p < \infty$) back into itself induces a bounded linear composition
operator `besovCompOp_of_mapsTo hφ hcomp : AnalyticBesovSpace p →L[ℂ] AnalyticBesovSpace p`. -/
def besovCompOp_of_mapsTo {p : ℝ} [Fact (1 < p)] {φ : ℂ → ℂ} (hφ : IsAnalyticSelfMap φ)
    (hcomp : ∀ f : AnalyticBesovSpace p, ∃ g : AnalyticBesovSpace p,
      ∀ z ∈ ball (0 : ℂ) 1, g z = f (φ z)) :
    AnalyticBesovSpace p →L[ℂ] AnalyticBesovSpace p where
  toLinearMap := besovCompLinearMap hcomp
  cont := by
    refine (besovCompLinearMap hcomp).continuous_of_isClosed_graph ?_
    have hgraph : ((besovCompLinearMap hcomp).graph :
        Set (AnalyticBesovSpace p × AnalyticBesovSpace p)) =
        ⋂ z : ball (0 : ℂ) 1,
          {fg : AnalyticBesovSpace p × AnalyticBesovSpace p | fg.2 z.1 = fg.1 (φ z.1)} := by
      ext ⟨f, g⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h ⟨z, hz⟩ ↦ by rw [h, besovCompLinearMap_apply_of_mem hcomp f hz],
        fun h ↦ AnalyticBesovSpace.ext fun z hz ↦
          (h ⟨z, hz⟩).trans (besovCompLinearMap_apply_of_mem hcomp f hz).symm⟩
    rw [hgraph]
    exact isClosed_iInter fun ⟨z, hz⟩ ↦
      isClosed_eq ((AnalyticBesovSpace.continuous_eval hz).comp continuous_snd)
        ((AnalyticBesovSpace.continuous_eval (hφ.apply_mem hz)).comp continuous_fst)

@[simp, grind =]
theorem besovCompOp_of_mapsTo_apply_of_mem {p : ℝ} [Fact (1 < p)] {φ : ℂ → ℂ}
    (hφ : IsAnalyticSelfMap φ)
    (hcomp : ∀ f : AnalyticBesovSpace p, ∃ g : AnalyticBesovSpace p,
      ∀ z ∈ ball (0 : ℂ) 1, g z = f (φ z))
    (f : AnalyticBesovSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    besovCompOp_of_mapsTo hφ hcomp f z = f (φ z) :=
  besovCompLinearMap_apply_of_mem hcomp f hz

/-- Bounded linear multiplication operator $M_P : B_p \to B_p$, $f \mapsto P f$, on
`AnalyticBesovSpace p` ($1 < p < \infty$) obtained from polynomial multiplier closure and the
closed graph theorem. -/
def besovPolyMulCLM (p : ℝ) [Fact (1 < p)] (P : Polynomial ℂ) :
    AnalyticBesovSpace p →L[ℂ] AnalyticBesovSpace p :=
  mulOpCLM (fun _ hz ↦ AnalyticBesovSpace.continuous_eval hz)
    (AnalyticBesovSpace.exists_mul_polynomial_besov P)

@[simp, grind =]
theorem besovPolyMulCLM_apply_of_mem {p : ℝ} [Fact (1 < p)] (P : Polynomial ℂ)
    (f : AnalyticBesovSpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    besovPolyMulCLM p P f z = P.eval z * f z :=
  mulOpCLM_apply_of_mem (fun _ hw ↦ AnalyticBesovSpace.continuous_eval hw)
    (AnalyticBesovSpace.exists_mul_polynomial_besov P) f hz

/-- For $1 < p < \infty$, a nonzero continuous linear operator
`T : AnalyticBesovSpace p →L[ℂ] AnalyticBesovSpace p` is almost multiplicative if and only if it
is a composition operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_analyticBesovSpace
    {p : ℝ} [Fact (1 < p)]
    {T : AnalyticBesovSpace p →L[ℂ] AnalyticBesovSpace p} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T := by
  refine ⟨fun hTm ↦ ?_, IsCompositionOp.isAlmostMultiplicative⟩
  have hpoly_mem : ∀ P : Polynomial ℂ,
      ∃ f : AnalyticBesovSpace p, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z :=
    fun P ↦ ⟨AnalyticBesovSpace.ofPolynomial p P,
      fun _ hz ↦ AnalyticBesovSpace.ofPolynomial_apply_of_mem P hz⟩
  let coord₀ : AnalyticBesovSpace p := AnalyticBesovSpace.monomial p 1
  have hcoord₀ : ∀ z ∈ ball (0 : ℂ) 1, coord₀ z = z := fun z hz ↦ by simp [coord₀, hz]
  let φ : AnalyticBesovSpace p := T coord₀
  have hφ_le_one : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦ by
    let L : AnalyticBesovSpace p →L[ℂ] ℂ := (AnalyticBesovSpace.evalCLM p hz).comp T
    let gn : ℕ → AnalyticBesovSpace p :=
      fun n ↦ ((n + 1 : ℂ))⁻¹ • AnalyticBesovSpace.monomial p (n + 1)
    have hgn_eval : ∀ n : ℕ, ‖L (gn n)‖ = ‖φ z‖ ^ (n + 1) / (n + 1 : ℝ) := fun n ↦ by
      let Qn : Polynomial ℂ := Polynomial.C ((n + 1 : ℂ)⁻¹) * Polynomial.X ^ (n + 1)
      have hQn : ∀ w ∈ ball (0 : ℂ) 1, gn n w = Qn.eval w := fun w hw ↦ by
        simp [gn, Qn, hw]
      have hTgn : L (gn n) = Qn.eval (φ z) := by
        change T (gn n) z = Qn.eval (φ z)
        exact apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord₀ Qn hQn hz
      rw [hTgn]
      simp only [Qn, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, norm_mul, norm_inv, norm_pow, div_eq_inv_mul]
      congr 1
      have hcast : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
    have hupper : Tendsto (fun n : ℕ ↦ ‖L‖ * ‖gn n‖) atTop (𝓝 0) := by
      simpa using (AnalyticBesovSpace.tendsto_norm_monomial_div_atTop (p := p)).const_mul ‖L‖
    have htend : Tendsto (fun n : ℕ ↦ ‖φ z‖ ^ (n + 1) / (n + 1 : ℝ)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ by positivity)
        (fun n ↦ by rw [← hgn_eval n]; exact L.le_opNorm (gn n)) hupper
    exact le_one_of_tendsto_pow_div_succ_zero (norm_nonneg (φ z)) htend
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    rcases mapsTo_ball_or_eqOn_const_sphere_of_norm_le_one φ.differentiableOn hφ_le_one with
      hmaps | ⟨c, hc_sph, hc_eq⟩
    · exact hmaps
    · exfalso
      have hc_norm : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc_sph
      obtain ⟨P, M, _, hP_norm, hP_unbdd⟩ :=
        AnalyticBesovSpace.exists_poly_seq_besov_norm_bdd_eval_unbounded (p := p) hc_norm
      have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hbdd : ∀ k : ℕ, ‖(P k).eval c‖ ≤ ‖T‖ * M := fun k ↦ by
        have hev : T (AnalyticBesovSpace.ofPolynomial p (P k)) 0 = (P k).eval c := by
          rw [apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord₀ (P k)
            (fun _ hw ↦ AnalyticBesovSpace.ofPolynomial_apply_of_mem (P k) hw) h0_mem,
            hc_eq 0 h0_mem]
        calc ‖(P k).eval c‖
            = ‖T (AnalyticBesovSpace.ofPolynomial p (P k)) 0‖ := by rw [← hev]
          _ ≤ ‖T (AnalyticBesovSpace.ofPolynomial p (P k))‖ :=
              AnalyticBesovSpace.norm_apply_zero_le _
          _ ≤ ‖T‖ * ‖AnalyticBesovSpace.ofPolynomial p (P k)‖ := T.le_opNorm _
          _ ≤ ‖T‖ * M := mul_le_mul_of_nonneg_left (hP_norm k) (norm_nonneg T)
      obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hP_unbdd (‖T‖ * M + 1)).exists
      linarith [hbdd k]
  have hTz : ∀ coord : AnalyticBesovSpace p, (∀ z ∈ ball (0 : ℂ) 1, coord z = z) →
      MapsTo (T coord) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun coord hcoord ↦ by
    have heq : coord = coord₀ :=
      AnalyticBesovSpace.ext fun z hz ↦ (hcoord z hz).trans (hcoord₀ z hz).symm
    rwa [heq]
  exact (isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials hT hpoly_mem
    AnalyticBesovSpace.dense_polynomialSubspace hTz
    (fun _ ha ↦ AnalyticBesovSpace.continuous_eval ha)).mp hTm

end AnalyticBesovRigidity

/-! ### 3. Section 4: Little Bloch Space $\mathcal{B}_0$ and Bloch Space $\mathcal{B}$ -/

section BlochAndLittleBlochRigidity

private lemma mapsTo_ball_of_isAlmostMultiplicative_littleBloch
    {T : LittleBlochSpace →L[ℂ] LittleBlochSpace} (hT : T ≠ 0)
    (hTm : IsAlmostMultiplicative T) :
    MapsTo (T (LittleBlochSpace.monomial 1)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hpoly_mem : ∀ P : Polynomial ℂ,
      ∃ f : LittleBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z :=
    fun P ↦ ⟨LittleBlochSpace.ofPolynomial P,
      fun _ hz ↦ LittleBlochSpace.ofPolynomial_apply_of_mem P hz⟩
  let coord₀ : LittleBlochSpace := LittleBlochSpace.monomial 1
  have hcoord₀ : ∀ z ∈ ball (0 : ℂ) 1, coord₀ z = z := fun z hz ↦ by simp [coord₀, hz]
  let φ : LittleBlochSpace := T coord₀
  have hφ_le_one : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦ by
    let L : LittleBlochSpace →L[ℂ] ℂ := (LittleBlochSpace.evalCLM hz).comp T
    have hpow_le : ∀ n : ℕ, ‖φ z‖ ^ n ≤ ‖L‖ := fun n ↦ by
      have hTn : L (LittleBlochSpace.monomial n) = (φ z) ^ n := by
        change T (LittleBlochSpace.monomial n) z = (φ z) ^ n
        simpa using apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord₀
          (Polynomial.X ^ n) (fun w hw ↦ by simp [hw]) hz
      calc ‖φ z‖ ^ n
          = ‖L (LittleBlochSpace.monomial n)‖ := by rw [hTn, norm_pow]
        _ ≤ ‖L‖ * ‖LittleBlochSpace.monomial n‖ := L.le_opNorm _
        _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (LittleBlochSpace.norm_monomial_le_one n)
            (norm_nonneg L)
        _ = ‖L‖ := mul_one _
    exact le_one_of_forall_pow_le hpow_le
  rcases mapsTo_ball_or_eqOn_const_sphere_of_norm_le_one φ.differentiableOn hφ_le_one with
    hmaps | ⟨c, hc_sph, hc_eq⟩
  · exact hmaps
  · exfalso
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hbdd : ∀ n : ℕ, ‖(blochOddHarmonicPoly c n).eval c‖ ≤ ‖T‖ := fun n ↦ by
      let pn : LittleBlochSpace := LittleBlochSpace.ofPolynomial (blochOddHarmonicPoly c n)
      have hpn_norm : ‖pn‖ ≤ 1 := by
        rw [← LittleBlochSpace.norm_toBloch, LittleBlochSpace.toBloch_ofPolynomial]
        exact norm_ofPolynomialBloch_blochOddHarmonicPoly_le_one hc_sph n
      have hev : T pn 0 = (blochOddHarmonicPoly c n).eval c := by
        rw [apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord₀
          (blochOddHarmonicPoly c n)
          (fun _ hw ↦ LittleBlochSpace.ofPolynomial_apply_of_mem _ hw) h0_mem,
          hc_eq 0 h0_mem]
      calc ‖(blochOddHarmonicPoly c n).eval c‖
          = ‖(T pn).toBloch 0‖ := by rw [← hev]; rfl
        _ ≤ ‖(T pn).toBloch‖ := DiskBlochSpace.norm_apply_zero_le _
        _ = ‖T pn‖ := LittleBlochSpace.norm_toBloch _
        _ ≤ ‖T‖ * ‖pn‖ := T.le_opNorm pn
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hpn_norm (norm_nonneg T)
        _ = ‖T‖ := mul_one _
    obtain ⟨n, hn⟩ :=
      (Filter.tendsto_atTop.mp (tendsto_norm_eval_blochOddHarmonicPoly_atTop hc_sph)
        (‖T‖ + 1)).exists
    linarith [hbdd n]

/-- A nonzero continuous linear operator `T : LittleBlochSpace →L[ℂ] LittleBlochSpace` on the
little Bloch space $\mathcal{B}_0$ is almost multiplicative if and only if it is a composition
operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_littleBlochSpace
    {T : LittleBlochSpace →L[ℂ] LittleBlochSpace} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T := by
  refine ⟨fun hTm ↦ ?_, IsCompositionOp.isAlmostMultiplicative⟩
  have hpoly_mem : ∀ P : Polynomial ℂ,
      ∃ f : LittleBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z :=
    fun P ↦ ⟨LittleBlochSpace.ofPolynomial P,
      fun _ hz ↦ LittleBlochSpace.ofPolynomial_apply_of_mem P hz⟩
  have hpoly_dense :
      Dense {f : LittleBlochSpace | ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z} := by
    refine dense_range_ofPolynomial_littleBloch.mono ?_
    rintro _ ⟨P, rfl⟩
    exact ⟨P, fun _ hz ↦ LittleBlochSpace.ofPolynomial_apply_of_mem P hz⟩
  have hTz : ∀ coord : LittleBlochSpace, (∀ z ∈ ball (0 : ℂ) 1, coord z = z) →
      MapsTo (T coord) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun coord hcoord ↦ by
    have heq : coord = LittleBlochSpace.monomial 1 :=
      LittleBlochSpace.ext_on_ball fun z hz ↦ (hcoord z hz).trans (by simp [hz])
    rw [heq]
    exact mapsTo_ball_of_isAlmostMultiplicative_littleBloch hT hTm
  exact (isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials hT hpoly_mem
    hpoly_dense hTz (fun _ ha ↦ (LittleBlochSpace.evalCLM ha).continuous)).mp hTm

/-- A nonzero continuous linear operator `T : LittleBlochSpace →L[ℂ] LittleBlochSpace` on the
little Bloch space $\mathcal{B}_0$ is almost multiplicative if and only if `T = littleBlochCompOp φ
hmaps` for some analytic self-map `φ : LittleBlochSpace` of `Metric.ball (0 : ℂ) 1`. -/
theorem isAlmostMultiplicative_iff_exists_littleBlochCompOp
    {T : LittleBlochSpace →L[ℂ] LittleBlochSpace} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔
      ∃ (φ : LittleBlochSpace) (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)),
        T = littleBlochCompOp φ hmaps := by
  constructor
  · intro hTm
    rcases (isAlmostMultiplicative_iff_isCompositionOp_littleBlochSpace hT).mp hTm with
      ⟨ψ, hψ, hTψ⟩
    let φ : LittleBlochSpace := T (LittleBlochSpace.monomial 1)
    have hφ_eq : ∀ z ∈ ball (0 : ℂ) 1, φ z = ψ z := fun z hz ↦ by
      change T (LittleBlochSpace.monomial 1) z = ψ z
      rw [hTψ (LittleBlochSpace.monomial 1) z hz,
        LittleBlochSpace.monomial_apply_of_mem 1 (hψ.apply_mem hz), pow_one]
    have hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [hφ_eq z hz]
      exact hψ.apply_mem hz
    refine ⟨φ, hmaps, ContinuousLinearMap.ext fun f ↦ LittleBlochSpace.ext_on_ball fun z hz ↦ ?_⟩
    rw [hTψ f z hz, littleBlochCompOp_apply_of_mem φ hmaps f hz, hφ_eq z hz]
  · rintro ⟨φ, hmaps, rfl⟩
    exact IsCompositionOp.isAlmostMultiplicative
      ⟨φ, ⟨φ.differentiableOn, hmaps⟩, fun f _ hz ↦ littleBlochCompOp_apply_of_mem φ hmaps f hz⟩

private lemma mapsTo_ball_of_isAlmostMultiplicative_diskBloch
    {T : DiskBlochSpace →L[ℂ] DiskBlochSpace} (hT : T ≠ 0)
    (hTm : IsAlmostMultiplicative T) :
    MapsTo (T (DiskBlochSpace.monomial 1)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hpoly_mem : ∀ P : Polynomial ℂ,
      ∃ f : DiskBlochSpace, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z :=
    fun P ↦ ⟨ofPolynomialBloch P, fun _ hz ↦ ofPolynomialBloch_apply_of_mem P hz⟩
  let coord₀ : DiskBlochSpace := DiskBlochSpace.monomial 1
  have hcoord₀ : ∀ z ∈ ball (0 : ℂ) 1, coord₀ z = z := fun z hz ↦ by simp [coord₀, hz]
  let φ : DiskBlochSpace := T coord₀
  have hφ_le_one : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 := fun z hz ↦ by
    let L : DiskBlochSpace →L[ℂ] ℂ := (DiskBlochSpace.evalCLM hz).comp T
    have hpow_le : ∀ n : ℕ, ‖φ z‖ ^ n ≤ ‖L‖ := fun n ↦ by
      have hTn : L (DiskBlochSpace.monomial n) = (φ z) ^ n := by
        change T (DiskBlochSpace.monomial n) z = (φ z) ^ n
        simpa using apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord₀
          (Polynomial.X ^ n) (fun w hw ↦ by simp [hw]) hz
      calc ‖φ z‖ ^ n
          = ‖L (DiskBlochSpace.monomial n)‖ := by rw [hTn, norm_pow]
        _ ≤ ‖L‖ * ‖DiskBlochSpace.monomial n‖ := L.le_opNorm _
        _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (norm_monomial_bloch_le_one n) (norm_nonneg L)
        _ = ‖L‖ := mul_one _
    exact le_one_of_forall_pow_le hpow_le
  rcases mapsTo_ball_or_eqOn_const_sphere_of_norm_le_one φ.differentiableOn hφ_le_one with
    hmaps | ⟨c, hc_sph, hc_eq⟩
  · exact hmaps
  · exfalso
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hbdd : ∀ n : ℕ, ‖(blochOddHarmonicPoly c n).eval c‖ ≤ ‖T‖ := fun n ↦ by
      let pn : DiskBlochSpace := ofPolynomialBloch (blochOddHarmonicPoly c n)
      have hpn_norm : ‖pn‖ ≤ 1 := norm_ofPolynomialBloch_blochOddHarmonicPoly_le_one hc_sph n
      have hev : T pn 0 = (blochOddHarmonicPoly c n).eval c := by
        rw [apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord₀
          (blochOddHarmonicPoly c n) (fun _ hw ↦ ofPolynomialBloch_apply_of_mem _ hw) h0_mem,
          hc_eq 0 h0_mem]
      calc ‖(blochOddHarmonicPoly c n).eval c‖
          = ‖T pn 0‖ := by rw [← hev]
        _ ≤ ‖T pn‖ := DiskBlochSpace.norm_apply_zero_le _
        _ ≤ ‖T‖ * ‖pn‖ := T.le_opNorm pn
        _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hpn_norm (norm_nonneg T)
        _ = ‖T‖ := mul_one _
    obtain ⟨n, hn⟩ :=
      (Filter.tendsto_atTop.mp (tendsto_norm_eval_blochOddHarmonicPoly_atTop hc_sph)
        (‖T‖ + 1)).exists
    linarith [hbdd n]

/-- A nonzero continuous linear operator `T : Complex.DiskBlochSpace →L[ℂ] Complex.DiskBlochSpace`
on the Bloch space $\mathcal{B}$ is almost multiplicative if and only if it is a composition
operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_diskBlochSpace
    {T : DiskBlochSpace →L[ℂ] DiskBlochSpace} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T := by
  refine ⟨fun hTm ↦ ?_, IsCompositionOp.isAlmostMultiplicative⟩
  let one : DiskBlochSpace := DiskBlochSpace.monomial 0
  have hone : ∀ z ∈ ball (0 : ℂ) 1, one z = 1 := fun z hz ↦ by simp [one, hz]
  let coord : DiskBlochSpace := DiskBlochSpace.monomial 1
  let φ : DiskBlochSpace := T coord
  have hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    mapsTo_ball_of_isAlmostMultiplicative_diskBloch hT hTm
  refine ⟨φ, ⟨φ.differentiableOn, hmaps⟩, fun f w hw ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_bloch_sub_eq_mul_sub f (hmaps hw)
  let c_fw : DiskBlochSpace := f (φ w) • one
  let lin_w : DiskBlochSpace := coord - φ w • one
  have hprod : ∀ z ∈ ball (0 : ℂ) 1, (f - c_fw) z = lin_w z * g z := fun z hz ↦ by
    simp only [DiskBlochSpace.sub_apply, DiskBlochSpace.smul_apply, c_fw, lin_w, coord,
      hone z hz, DiskBlochSpace.monomial_apply_of_mem 1 hz, pow_one, mul_one]
    exact hg z hz
  have hTw := hTm lin_w g (f - c_fw) hprod w hw
  have hTone : T one w = 1 := apply_eq_one_of_isAlmostMultiplicative hT hTm hone hw
  have hT_cfw : T c_fw w = f (φ w) := by
    change T (f (φ w) • one) w = f (φ w)
    rw [map_smul, DiskBlochSpace.smul_apply, hTone, mul_one]
  have hT_lin : T lin_w w = 0 := by
    change T (coord - φ w • one) w = 0
    rw [map_sub, map_smul, DiskBlochSpace.sub_apply, DiskBlochSpace.smul_apply, hTone, mul_one]
    exact sub_self (φ w)
  rw [map_sub, DiskBlochSpace.sub_apply, hT_cfw, hT_lin, zero_mul] at hTw
  exact sub_eq_zero.mp hTw

/-- A nonzero continuous linear operator `T : Complex.DiskBlochSpace →L[ℂ] Complex.DiskBlochSpace`
on the Bloch space $\mathcal{B}$ is almost multiplicative if and only if
`T = diskBlochCompOp hφ hmaps` for some holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1`. -/
theorem isAlmostMultiplicative_iff_exists_diskBlochCompOp
    {T : DiskBlochSpace →L[ℂ] DiskBlochSpace} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔
      ∃ (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
        (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)),
        T = diskBlochCompOp hφ hmaps := by
  constructor
  · intro hTm
    rcases (isAlmostMultiplicative_iff_isCompositionOp_diskBlochSpace hT).mp hTm with
      ⟨φ, ⟨hφ, hmaps⟩, hTφ⟩
    refine ⟨φ, hφ, hmaps, ContinuousLinearMap.ext fun f ↦ DiskBlochSpace.ext_on_ball fun z hz ↦ ?_⟩
    rw [hTφ f z hz, diskBlochCompOp_apply_of_mem hφ hmaps f hz]
  · rintro ⟨φ, hφ, hmaps, rfl⟩
    exact IsCompositionOp.isAlmostMultiplicative
      ⟨φ, ⟨hφ, hmaps⟩, fun f _ hz ↦ diskBlochCompOp_apply_of_mem hφ hmaps f hz⟩

end BlochAndLittleBlochRigidity

/-! ### 4. Section 5: Weighted Bergman Spaces $A_\alpha^p$ ($1 \le p < \infty$, $\alpha > -1$) -/

section WeightedBergmanRigidity

/-- Canonical embedding of complex polynomials `P : Polynomial ℂ` into
`Complex.DiskWeightedBergmanSpace p α` ($\alpha > -1$). -/
def ofPolynomialWeightedBergman (p α : ℝ) [Fact (-1 < α)] (P : Polynomial ℂ) :
    DiskWeightedBergmanSpace p α :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (fun z ↦ P.eval z) P.differentiableOn <| by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      P.continuous.continuousOn
    exact MemLp.of_bound P.continuous.aestronglyMeasurable C
      ((Complex.ae_norm_lt_one_weightedDiskAreaMeasure α).mono fun z hz ↦
        hC z (mem_closedBall_zero_iff.mpr hz.le))

/-- Definitional expansion of `ofPolynomialWeightedBergman`. -/
theorem ofPolynomialWeightedBergman_def (p α : ℝ) [Fact (-1 < α)] (P : Polynomial ℂ) (z : ℂ) :
    ofPolynomialWeightedBergman p α P z = (ball (0 : ℂ) 1).indicator (fun w ↦ P.eval w) z :=
  rfl

@[simp, grind =]
theorem ofPolynomialWeightedBergman_apply_of_mem {p α : ℝ} [Fact (-1 < α)] (P : Polynomial ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ofPolynomialWeightedBergman p α P z = P.eval z :=
  DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz

@[simp]
theorem ofPolynomialWeightedBergman_add (p α : ℝ) [Fact (-1 < α)] (P Q : Polynomial ℂ) :
    ofPolynomialWeightedBergman p α (P + Q) =
      ofPolynomialWeightedBergman p α P + ofPolynomialWeightedBergman p α Q := by
  ext z hz; simp [hz]

@[simp]
theorem ofPolynomialWeightedBergman_smul (p α : ℝ) [Fact (-1 < α)] (c : ℂ) (P : Polynomial ℂ) :
    ofPolynomialWeightedBergman p α (c • P) = c • ofPolynomialWeightedBergman p α P := by
  ext z hz; simp [hz]

/-- Complex polynomials `Set.range (ofPolynomialWeightedBergman p α)` are norm-dense in
`Complex.DiskWeightedBergmanSpace p α` for $1 \le p < \infty$ and $\alpha > -1$. -/
theorem dense_range_ofPolynomialWeightedBergman (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    Dense (Set.range (ofPolynomialWeightedBergman p α)) := by
  refine (DiskWeightedBergmanSpace.dense_span_monomial (p := p) (α := α)).mono ?_
  intro q hq
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · rintro _ ⟨n, rfl⟩
    refine ⟨Polynomial.X ^ n, ?_⟩
    ext z hz; simp [hz]
  · refine ⟨0, ?_⟩
    ext z hz; simp [hz]
  · rintro _ _ _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
    exact ⟨P₁ + P₂, ofPolynomialWeightedBergman_add p α P₁ P₂⟩
  · rintro c _ _ ⟨P, rfl⟩
    exact ⟨c • P, ofPolynomialWeightedBergman_smul p α c P⟩

/-- Every complex polynomial `P : Polynomial ℂ` multiplies `Complex.DiskWeightedBergmanSpace p α`
into itself. -/
theorem exists_mul_polynomial_weightedBergman {p α : ℝ} (P : Polynomial ℂ)
    (f : DiskWeightedBergmanSpace p α) :
    ∃ Pf : DiskWeightedBergmanSpace p α, ∀ z ∈ ball (0 : ℂ) 1, Pf z = P.eval z * f z := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hmem : MemLp (fun z ↦ P.eval z * f z) (ENNReal.ofReal p)
      (Complex.weightedDiskAreaMeasure α) :=
    MemLp.of_le_mul f.memLp (c := C)
      (Complex.aestronglyMeasurable_weightedDiskAreaMeasure_of_continuousOn
        (P.continuous.continuousOn.mul f.continuousOn))
      ((Complex.ae_mem_ball_weightedDiskAreaMeasure α).mono fun z hz ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hC z (ball_subset_closedBall hz)) (norm_nonneg _))
  exact ⟨DiskWeightedBergmanSpace.mkOfDifferentiableOn p α (fun z ↦ P.eval z * f z)
    (P.differentiableOn.mul f.differentiableOn) hmem,
    fun _ hz ↦ DiskWeightedBergmanSpace.mkOfDifferentiableOn_apply_of_mem p α _ _ _ hz⟩

/-- Bounded linear multiplication operator $M_P : A_\alpha^p \to A_\alpha^p$, $f \mapsto P f$, on
`Complex.DiskWeightedBergmanSpace p α` ($1 \le p < \infty$, $\alpha > -1$) obtained via the closed
graph theorem. -/
def weightedBergmanPolyMulCLM (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] (P : Polynomial ℂ) :
    DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α :=
  mulOpCLM (fun z hz ↦ (DiskWeightedBergmanSpace.evalCLM p α z hz).continuous)
    (exists_mul_polynomial_weightedBergman P)

@[simp, grind =]
theorem weightedBergmanPolyMulCLM_apply_of_mem {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (P : Polynomial ℂ) (f : DiskWeightedBergmanSpace p α) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    weightedBergmanPolyMulCLM p α P f z = P.eval z * f z :=
  mulOpCLM_apply_of_mem (fun w hw ↦ (DiskWeightedBergmanSpace.evalCLM p α w hw).continuous)
    (exists_mul_polynomial_weightedBergman P) f hz

/-- Exact Beta-function identity for the unnormalized weighted Bergman norm of monomials $z^n$
($1 \le p < \infty$, $\alpha > -1$):
`‖DiskWeightedBergmanSpace.monomial p α n‖ ^ p = ProbabilityTheory.beta (n * p / 2 + 1) (α + 1)`.
-/
theorem norm_monomial_weightedBergman_rpow_eq_beta {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    (n : ℕ) :
    ‖DiskWeightedBergmanSpace.monomial p α n‖ ^ p =
      ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) := by
  rw [DiskWeightedBergmanSpace.norm_monomial_rpow, ProbabilityTheory.beta,
    show (n : ℝ) * p / 2 + 1 + (α + 1) = (n : ℝ) * p / 2 + α + 2 by ring]

/-- Exact Beta-function identity for the $(\alpha + 1)$-normalized weighted Bergman integral of
monomials $z^n$ ($1 \le p < \infty$, $\alpha > -1$):
`∫ z, ‖monomial p α n z‖ ^ p * ((α + 1) * (1 - ‖z‖ ^ 2) ^ α) ∂diskAreaMeasure =
  (α + 1) * ProbabilityTheory.beta (n * p / 2 + 1) (α + 1)`. -/
theorem integral_monomial_weightedBergman_rpow_eq_mul_beta {p α : ℝ} [Fact (1 ≤ p)]
    [Fact (-1 < α)] (n : ℕ) :
    ∫ z, ‖DiskWeightedBergmanSpace.monomial p α n z‖ ^ p * ((α + 1) * (1 - ‖z‖ ^ 2) ^ α)
        ∂Complex.diskAreaMeasure =
      (α + 1) * ProbabilityTheory.beta ((n : ℝ) * p / 2 + 1) (α + 1) := by
  have hcongr :
      (fun z : ℂ ↦ ‖DiskWeightedBergmanSpace.monomial p α n z‖ ^ p *
          ((α + 1) * (1 - ‖z‖ ^ 2) ^ α)) =
        fun z : ℂ ↦ (α + 1) *
          (‖DiskWeightedBergmanSpace.monomial p α n z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α) := by
    ext z; ring
  rw [hcongr, integral_const_mul, ← DiskWeightedBergmanSpace.norm_rpow_eq_integral_diskAreaMeasure,
    norm_monomial_weightedBergman_rpow_eq_beta]

/-- The monomial norms `‖Complex.DiskWeightedBergmanSpace.monomial p α n‖` tend to `0` as
`n → ∞` for $1 \le p < \infty$ and $\alpha > -1$. -/
theorem tendsto_norm_monomial_weightedBergman_atTop (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    Tendsto (fun n : ℕ ↦ ‖DiskWeightedBergmanSpace.monomial p α n‖) atTop (𝓝 0) := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hrpow_lim :
      Tendsto (fun n : ℕ ↦ ‖DiskWeightedBergmanSpace.monomial p α n‖ ^ p) atTop (𝓝 0) := by
    simp_rw [DiskWeightedBergmanSpace.norm_rpow_eq_integral]
    have hint_lim : Tendsto
        (fun n : ℕ ↦ ∫ z, ‖DiskWeightedBergmanSpace.monomial p α n z‖ ^ p
          ∂Complex.weightedDiskAreaMeasure α)
        atTop (𝓝 (∫ _z, (0 : ℝ) ∂Complex.weightedDiskAreaMeasure α)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (DiskWeightedBergmanSpace.monomial p α
          n).integrable_norm_rpow.aestronglyMeasurable)
        (integrable_const (1 : ℝ)) (fun n ↦ ?_) ?_
      · filter_upwards [Complex.ae_mem_ball_weightedDiskAreaMeasure α] with z hz
        rw [DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz,
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_pow]
        exact (Real.rpow_le_rpow (pow_nonneg (norm_nonneg z) n)
          (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le) hp.le).trans_eq
          (Real.one_rpow p)
      · filter_upwards [Complex.ae_mem_ball_weightedDiskAreaMeasure α] with z hz
        refine (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (norm_nonneg z) p)
          (Real.rpow_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz) hp)).congr fun n ↦ ?_
        rw [DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hz, norm_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z), mul_comm,
          Real.rpow_mul (norm_nonneg z), Real.rpow_natCast]
    simpa using hint_lim
  have hcont : Continuous (fun x : ℝ ↦ x ^ (1 / p)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le)
  have hlim := (hcont.tendsto 0).comp hrpow_lim
  rw [Real.zero_rpow (one_div_ne_zero hp.ne')] at hlim
  exact hlim.congr fun _ ↦ by
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- For $1 \le p < \infty$ and $\alpha > -1$, a nonzero continuous linear operator
`T : Complex.DiskWeightedBergmanSpace p α →L[ℂ] Complex.DiskWeightedBergmanSpace p α` is almost
multiplicative if and only if it is a composition operator. -/
theorem isAlmostMultiplicative_iff_isCompositionOp_diskWeightedBergmanSpace
    {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔ IsCompositionOp T := by
  refine ⟨fun hTm ↦ ?_, IsCompositionOp.isAlmostMultiplicative⟩
  have hpoly_mem : ∀ P : Polynomial ℂ,
      ∃ f : DiskWeightedBergmanSpace p α, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z :=
    fun P ↦ ⟨ofPolynomialWeightedBergman p α P,
      fun _ hz ↦ ofPolynomialWeightedBergman_apply_of_mem P hz⟩
  have hpoly_dense : Dense {f : DiskWeightedBergmanSpace p α |
      ∃ P : Polynomial ℂ, ∀ z ∈ ball (0 : ℂ) 1, f z = P.eval z} := by
    refine (dense_range_ofPolynomialWeightedBergman p α).mono ?_
    rintro _ ⟨P, rfl⟩
    exact ⟨P, fun _ hz ↦ ofPolynomialWeightedBergman_apply_of_mem P hz⟩
  let coord₀ : DiskWeightedBergmanSpace p α := DiskWeightedBergmanSpace.monomial p α 1
  have hcoord₀ : ∀ z ∈ ball (0 : ℂ) 1, coord₀ z = z := fun z hz ↦ by simp [coord₀, hz]
  let φ : DiskWeightedBergmanSpace p α := T coord₀
  have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    let L : DiskWeightedBergmanSpace p α →L[ℂ] ℂ :=
      (DiskWeightedBergmanSpace.evalCLM p α z hz).comp T
    have hpow_le : ∀ n : ℕ, ‖φ z‖ ^ n ≤ ‖L‖ * ‖DiskWeightedBergmanSpace.monomial p α n‖ :=
      fun n ↦ by
        have hTn : L (DiskWeightedBergmanSpace.monomial p α n) = (φ z) ^ n := by
          change T (DiskWeightedBergmanSpace.monomial p α n) z = (φ z) ^ n
          simpa using apply_eval_polynomial_of_isAlmostMultiplicative hT hTm hpoly_mem hcoord₀
            (Polynomial.X ^ n) (fun w hw ↦ by simp [hw]) hz
        calc ‖φ z‖ ^ n
            = ‖L (DiskWeightedBergmanSpace.monomial p α n)‖ := by rw [hTn, norm_pow]
          _ ≤ ‖L‖ * ‖DiskWeightedBergmanSpace.monomial p α n‖ := L.le_opNorm _
    have hupper : Tendsto (fun n : ℕ ↦ ‖L‖ * ‖DiskWeightedBergmanSpace.monomial p α n‖)
        atTop (𝓝 0) := by
      simpa using (tendsto_norm_monomial_weightedBergman_atTop p α).const_mul ‖L‖
    have htend : Tendsto (fun n : ℕ ↦ ‖φ z‖ ^ n) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ pow_nonneg (norm_nonneg (φ z)) n) hpow_le hupper
    exact mem_ball_zero_iff.mpr (lt_one_of_tendsto_pow_zero htend)
  have hTz : ∀ coord : DiskWeightedBergmanSpace p α, (∀ z ∈ ball (0 : ℂ) 1, coord z = z) →
      MapsTo (T coord) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun coord hcoord ↦ by
    have heq : coord = coord₀ :=
      DiskWeightedBergmanSpace.ext fun z hz ↦ (hcoord z hz).trans (hcoord₀ z hz).symm
    rwa [heq]
  exact (isAlmostMultiplicative_iff_isCompositionOp_of_dense_polynomials hT hpoly_mem
    hpoly_dense hTz (fun a ha ↦ (DiskWeightedBergmanSpace.evalCLM p α a ha).continuous)).mp hTm

/-- For $1 \le p < \infty$ and $\alpha > -1$, a nonzero continuous linear operator
`T : Complex.DiskWeightedBergmanSpace p α →L[ℂ] Complex.DiskWeightedBergmanSpace p α` is almost
multiplicative if and only if `T = Complex.DiskWeightedBergmanSpace.compOp p α hφ hmaps` for some
holomorphic self-map `φ` of `Metric.ball (0 : ℂ) 1`. -/
theorem isAlmostMultiplicative_iff_exists_compOp_diskWeightedBergmanSpace
    {p α : ℝ} [Fact (1 ≤ p)] [Fact (-1 < α)]
    {T : DiskWeightedBergmanSpace p α →L[ℂ] DiskWeightedBergmanSpace p α} (hT : T ≠ 0) :
    IsAlmostMultiplicative T ↔
      ∃ (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
        (hmaps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)),
        T = DiskWeightedBergmanSpace.compOp p α hφ hmaps := by
  constructor
  · intro hTm
    rcases (isAlmostMultiplicative_iff_isCompositionOp_diskWeightedBergmanSpace hT).mp hTm with
      ⟨φ, ⟨hφ, hmaps⟩, hTφ⟩
    refine ⟨φ, hφ, hmaps,
      ContinuousLinearMap.ext fun f ↦ DiskWeightedBergmanSpace.ext fun z hz ↦ ?_⟩
    rw [hTφ f z hz, DiskWeightedBergmanSpace.compOp_apply_of_mem p α hφ hmaps f hz]
  · rintro ⟨φ, hφ, hmaps, rfl⟩
    exact IsCompositionOp.isAlmostMultiplicative
      ⟨φ, ⟨hφ, hmaps⟩,
        fun f _ hz ↦ DiskWeightedBergmanSpace.compOp_apply_of_mem p α hφ hmaps f hz⟩

end WeightedBergmanRigidity

/-! ### 5. Section 6: Algebraic Consistency of Classical Disc Spaces -/

section AlgebraicConsistency

/-- For $1 < p < \infty$, the analytic Besov space `AnalyticBesovSpace p` ($B_p$) is algebraically
consistent. -/
theorem isAlgebraicallyConsistent_analyticBesovSpace (p : ℝ) [Fact (1 < p)] :
    IsAlgebraicallyConsistent (AnalyticBesovSpace p) :=
  isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp
    (fun _ hz ↦ AnalyticBesovSpace.continuous_eval hz)
    ⟨AnalyticBesovSpace.monomial p 0, fun _ hz ↦ by simp [hz]⟩
    (fun _ hT0 hTm ↦
      (isAlmostMultiplicative_iff_isCompositionOp_analyticBesovSpace hT0).mp hTm)

/-- The little Bloch space `LittleBlochSpace` ($\mathcal{B}_0$) is algebraically consistent. -/
theorem isAlgebraicallyConsistent_littleBlochSpace :
    IsAlgebraicallyConsistent LittleBlochSpace :=
  isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp
    (fun _ hz ↦ (LittleBlochSpace.evalCLM hz).continuous)
    ⟨LittleBlochSpace.monomial 0, fun _ hz ↦ by simp [hz]⟩
    (fun _ hT0 hTm ↦
      (isAlmostMultiplicative_iff_isCompositionOp_littleBlochSpace hT0).mp hTm)

/-- The Bloch space `Complex.DiskBlochSpace` ($\mathcal{B}$) is algebraically consistent. -/
theorem isAlgebraicallyConsistent_diskBlochSpace :
    IsAlgebraicallyConsistent DiskBlochSpace :=
  isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp
    (fun _ hz ↦ (DiskBlochSpace.evalCLM hz).continuous)
    ⟨DiskBlochSpace.monomial 0, fun _ hz ↦ by simp [hz]⟩
    (fun _ hT0 hTm ↦
      (isAlmostMultiplicative_iff_isCompositionOp_diskBlochSpace hT0).mp hTm)

/-- For $1 \le p < \infty$ and $\alpha > -1$, the weighted Bergman space
`Complex.DiskWeightedBergmanSpace p α` ($A_\alpha^p$) is algebraically consistent. -/
theorem isAlgebraicallyConsistent_diskWeightedBergmanSpace
    (p α : ℝ) [Fact (1 ≤ p)] [Fact (-1 < α)] :
    IsAlgebraicallyConsistent (DiskWeightedBergmanSpace p α) :=
  isAlgebraicallyConsistent_of_forall_almostMultiplicative_isCompositionOp
    (fun z hz ↦ (DiskWeightedBergmanSpace.evalCLM p α z hz).continuous)
    ⟨DiskWeightedBergmanSpace.monomial p α 0, fun _ hz ↦ by simp [hz]⟩
    (fun _ hT0 hTm ↦
      (isAlmostMultiplicative_iff_isCompositionOp_diskWeightedBergmanSpace hT0).mp hTm)

end AlgebraicConsistency

end Papers.arxiv_2512_05798
