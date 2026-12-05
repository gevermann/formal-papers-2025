module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Fricain, Jaydeb Sarkar, "The
   Cowen-Douglas class and de Branges-Rovnyak spaces", arXiv:2504.04068,
   https://arxiv.org/abs/2504.04068v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CowenDouglasCurvature.Rigidity
public import PaperLib.Analysis.DeBrangesRovnyak.AngularDerivative
public import PaperLib.Analysis.DeBrangesRovnyak.NonExtremeShift
public import Papers.arxiv_2504_04068.CowenDouglasClass

/-!
# Cowen–Douglas Curvatures, Unitary Invariants, and Angular Derivatives

Formalizes Sections 3 and 4 of Fricain and
Sarkar (`arXiv:2504.04068`): the rank-one Cowen–Douglas unitary classification theorem, the
Wirtinger logarithmic Laplacian identities, explicit curvature and unitary equivalence criteria for
$X_b$ and $S_b$ on non-extreme de Branges–Rovnyak spaces $\mathcal{H}(b)$, and preservation of
Carathéodory angular derivative points for rational non-inner symbols.

## Main declarations

* `Papers.arxiv_2504_04068.thm_cowen_douglas`: unitary classification of rank-one
  Cowen–Douglas operators on connected open planar domains via equality of curvatures.
* `Papers.arxiv_2504_04068.lem_calcul_one_add`,
  `Papers.arxiv_2504_04068.lem_calcul_one_sub`: mixed Wirtinger derivatives of
  $\log(1 + |\varphi(\omega)|^2)$ and $\log(1 - |\varphi(\omega)|^2)$.
* `Papers.arxiv_2504_04068.pythagoreanRatio`,
  `Papers.arxiv_2504_04068.thm_xb_unitary_equivalence`: unitary equivalence criterion
  $X_{b_1} \cong X_{b_2} \iff |\Phi_1'(\omega)| / (1 + |\Phi_1(\omega)|^2) =
  |\Phi_2'(\omega)| / (1 + |\Phi_2(\omega)|^2)$ on $\mathbb{D}$ for Pythagorean ratios
  $\Phi_j = b_j / a_j$.
* `Papers.arxiv_2504_04068.thm_sb_unitary_equivalent`: unitary equivalence criterion
  $S_{b_1} \cong S_{b_2} \iff |b_1'(\omega)| / (1 - |b_1(\omega)|^2) =
  |b_2'(\omega)| / (1 - |b_2(\omega)|^2)$ on $\mathbb{D}$.
* `Papers.arxiv_2504_04068.thm_cor_adc`: equality of Carathéodory angular derivative point sets
  for rational non-inner $b_1, b_2 \in H^\infty_1$ with $S_{b_1} \cong S_{b_2}$.

## Source correspondence

In `Version-4-4-25.tex` (`arXiv:2504.04068`):

* `\label{Thm:cowen-douglas}` (Theorem 3.1): `thm_cowen_douglas`.
* `\label{lem:calcul}` (Lemma 3.2): `lem_calcul_one_add`, `lem_calcul_one_sub`.
* `\label{Thm:Xb-unitary-equivalence}` (Theorem 3.3): `pythagoreanRatio`,
  `thm_xb_unitary_equivalence`.
* `\label{Thm-Sb-unitary-equivalent}` (Theorem 3.4): `thm_sb_unitary_equivalent`.
* `\label{cor:ADC}` (Theorem 4.1): `thm_cor_adc`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex ContinuousLinearMap Filter InnerProductSpace Metric Set Submodule Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

namespace Papers.arxiv_2504_04068

open TauCeti DeBrangesRovnyak DeBrangesRovnyak.DeBrangesRovnyakSpace

section CurvatureRigidity

/-- **Theorem 3.1.** Let $\Omega$ be a nonempty connected open subset
of $\mathbb{C}$ and $T_1 \in \mathcal{B}(\mathcal{H}_1)$, $T_2 \in \mathcal{B}(\mathcal{H}_2)$
belong to $B_1(\Omega)$. Then $T_1 \cong T_2$ if and only if $\mathcal{K}_{T_1} = \mathcal{K}_{T_2}$
on $\Omega$. -/
theorem thm_cowen_douglas
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (hT₁ : T₁.IsCowenDouglas 1 Ω) (hT₂ : T₂.IsCowenDouglas 1 Ω) :
    T₁.AreUnitarilyEquivalent T₂ ↔
      ∀ ω ∈ Ω, T₁.cowenDouglasCurvature ω = T₂.cowenDouglasCurvature ω :=
  areUnitarilyEquivalent_iff_cowenDouglasCurvature_eq hΩ_open hΩ_conn hT₁ hT₂

/-- **Lemma 3.2(i).** If $\varphi : \mathbb{D} \to \mathbb{C}$ is
holomorphic on $\mathbb{D}$, then for every $\omega \in \mathbb{D}$,
$\frac{\partial^2}{\partial\omega\partial\overline{\omega}} \log(1 + |\varphi(\omega)|^2) =
|\varphi'(\omega)|^2 / (1 + |\varphi(\omega)|^2)^2$. -/
theorem lem_calcul_one_add
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    {ω : ℂ} (hω : ω ∈ Metric.ball (0 : ℂ) 1) :
    Complex.planarWirtingerDeriv
        (Complex.planarWirtingerDerivBar
          (fun z ↦ (Real.log (1 + ‖φ z‖ ^ 2) : ℂ))) ω =
      ((‖deriv φ ω‖ ^ 2 / (1 + ‖φ ω‖ ^ 2) ^ 2 : ℝ) : ℂ) :=
  Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_add_norm_sq
    isOpen_ball hφ hω

/-- **Lemma 3.2(ii).** If $\varphi : \mathbb{D} \to \mathbb{D}$ is
holomorphic on $\mathbb{D}$ with $\varphi(\mathbb{D}) \subseteq \mathbb{D}$, then for every
$\omega \in \mathbb{D}$,
$\frac{\partial^2}{\partial\omega\partial\overline{\omega}} \log(1 - |\varphi(\omega)|^2) =
-|\varphi'(\omega)|^2 / (1 - |\varphi(\omega)|^2)^2$. -/
theorem lem_calcul_one_sub
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1))
    (hφ_lt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖φ z‖ < 1)
    {ω : ℂ} (hω : ω ∈ Metric.ball (0 : ℂ) 1) :
    Complex.planarWirtingerDeriv
        (Complex.planarWirtingerDerivBar
          (fun z ↦ (Real.log (1 - ‖φ z‖ ^ 2) : ℂ))) ω =
      ((-(‖deriv φ ω‖ ^ 2 / (1 - ‖φ ω‖ ^ 2) ^ 2) : ℝ) : ℂ) :=
  Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_sub_norm_sq
    isOpen_ball hφ hω (hφ_lt ω hω)

end CurvatureRigidity

section UnitaryEquivalenceCriteria

/-- The meromorphic ratio $\Phi_b(\omega) = b(\omega) / a(\omega)$ associated with a Pythagorean
pair $(a, b)$ on $\mathbb{D}$. -/
noncomputable def pythagoreanRatio
    (a b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (ω : ℂ) : ℂ :=
  Complex.evalHInftyDisc b ω / Complex.evalHInftyDisc a ω

/-- Explicit formula for `pythagoreanRatio`. -/
theorem pythagoreanRatio_def
    (a b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (ω : ℂ) :
    pythagoreanRatio a b ω = Complex.evalHInftyDisc b ω / Complex.evalHInftyDisc a ω := by rfl

/-- Evaluation of `pythagoreanRatio` at a point `ω`. -/
@[simp, grind =]
theorem pythagoreanRatio_apply
    (a b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) (ω : ℂ) :
    pythagoreanRatio a b ω = Complex.evalHInftyDisc b ω / Complex.evalHInftyDisc a ω := rfl

private lemma pythagoreanRatio_hyperbolic_formula
    {a b : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b) {ω : ℂ} (hω : ω ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (pythagoreanRatio a b) ω‖ / (1 + ‖pythagoreanRatio a b ω‖ ^ 2) =
      ‖Complex.evalHInftyDisc a ω * deriv (Complex.evalHInftyDisc b) ω -
          Complex.evalHInftyDisc b ω * deriv (Complex.evalHInftyDisc a) ω‖ /
        (‖Complex.evalHInftyDisc a ω‖ ^ 2 + ‖Complex.evalHInftyDisc b ω‖ ^ 2) := by
  have ha_ne : Complex.evalHInftyDisc a ω ≠ 0 := hab.evalHInftyDisc_ne_zero ω hω
  have ha_diff : DifferentiableAt ℂ (Complex.evalHInftyDisc a) ω :=
    (Complex.differentiableOn_evalHInftyDisc a).differentiableAt (isOpen_ball.mem_nhds hω)
  have hb_diff : DifferentiableAt ℂ (Complex.evalHInftyDisc b) ω :=
    (Complex.differentiableOn_evalHInftyDisc b).differentiableAt (isOpen_ball.mem_nhds hω)
  have hderiv : deriv (pythagoreanRatio a b) ω =
      (deriv (Complex.evalHInftyDisc b) ω * Complex.evalHInftyDisc a ω -
          Complex.evalHInftyDisc b ω * deriv (Complex.evalHInftyDisc a) ω) /
        Complex.evalHInftyDisc a ω ^ 2 :=
    deriv_div hb_diff ha_diff ha_ne
  rw [hderiv, pythagoreanRatio_apply, norm_div, norm_pow, norm_div, div_pow]
  have ha_pos : ‖Complex.evalHInftyDisc a ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha_ne)
  have hnum :
      ‖deriv (Complex.evalHInftyDisc b) ω * Complex.evalHInftyDisc a ω -
          Complex.evalHInftyDisc b ω * deriv (Complex.evalHInftyDisc a) ω‖ =
        ‖Complex.evalHInftyDisc a ω * deriv (Complex.evalHInftyDisc b) ω -
          Complex.evalHInftyDisc b ω * deriv (Complex.evalHInftyDisc a) ω‖ := by
    ring_nf
  rw [hnum]
  field_simp [ha_pos]

private lemma sq_eq_iff_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 2 = y ^ 2 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h0 : (x - y) * (x + y) = 0 := by nlinarith
  rcases mul_eq_zero.mp h0 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · linarith

/-- **Theorem 3.3.** Let $b_1, b_2 \in H^\infty_1$ be two
non-extreme points, let $(a_1, b_1)$ and $(a_2, b_2)$ be Pythagorean pairs, and set
$\Phi_j = b_j / a_j$ for $j = 1, 2$. Then $X_{b_1} \cong X_{b_2}$ if and only if for every
$\omega \in \mathbb{D}$,
$|\Phi_1'(\omega)| / (1 + |\Phi_1(\omega)|^2) = |\Phi_2'(\omega)| / (1 + |\Phi_2(\omega)|^2)$. -/
theorem thm_xb_unitary_equivalence
    {b₁ b₂ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hb₁ : b₁ ∈ Metric.closedBall 0 1) (hnon₁ : b₁ ∉ extremePoints ℝ (Metric.closedBall 0 1))
    (hb₂ : b₂ ∈ Metric.closedBall 0 1) (hnon₂ : b₂ ∉ extremePoints ℝ (Metric.closedBall 0 1))
    {a₁ a₂ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (ha₁ : Complex.IsPythagoreanPair a₁ b₁) (ha₂ : Complex.IsPythagoreanPair a₂ b₂) :
    (backwardShift b₁ hb₁).AreUnitarilyEquivalent (backwardShift b₂ hb₂) ↔
      ∀ ω ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv (pythagoreanRatio a₁ b₁) ω‖ / (1 + ‖pythagoreanRatio a₁ b₁ ω‖ ^ 2) =
          ‖deriv (pythagoreanRatio a₂ b₂) ω‖ / (1 + ‖pythagoreanRatio a₂ b₂ ω‖ ^ 2) := by
  have ha₁_eq : a₁ = Complex.pythagoreanMate b₁ :=
    Complex.eq_pythagoreanMate_of_isPythagoreanPair ha₁
  have ha₂_eq : a₂ = Complex.pythagoreanMate b₂ :=
    Complex.eq_pythagoreanMate_of_isPythagoreanPair ha₂
  subst ha₁_eq ha₂_eq
  rw [areUnitarilyEquivalent_backwardShift_iff hb₁ hnon₁ hb₂ hnon₂]
  refine ⟨fun hcurv ω hω ↦ ?_, fun hphi ω hω ↦ ?_⟩
  · have hω' : starRingEnd ℂ ω ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_conj]
      exact mem_ball_zero_iff.mp hω
    have hc := hcurv (starRingEnd ℂ ω) hω'
    have hk₁ := cowenDouglasCurvature_backwardShift b₁ hb₁ hnon₁ hω'
    have hk₂ := cowenDouglasCurvature_backwardShift b₂ hb₂ hnon₂ hω'
    rw [hk₁, hk₂, starRingEnd_self_apply] at hc
    have hsq :
        (‖deriv (pythagoreanRatio (Complex.pythagoreanMate b₁) b₁) ω‖ /
            (1 + ‖pythagoreanRatio (Complex.pythagoreanMate b₁) b₁ ω‖ ^ 2)) ^ 2 =
          (‖deriv (pythagoreanRatio (Complex.pythagoreanMate b₂) b₂) ω‖ /
            (1 + ‖pythagoreanRatio (Complex.pythagoreanMate b₂) b₂ ω‖ ^ 2)) ^ 2 := by
      rw [pythagoreanRatio_hyperbolic_formula ha₁ hω, pythagoreanRatio_hyperbolic_formula ha₂ hω,
        div_pow, div_pow]
      linarith
    exact (sq_eq_iff_of_nonneg (by positivity) (by positivity)).mp hsq
  · have hω' : starRingEnd ℂ ω ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_conj]
      exact mem_ball_zero_iff.mp hω
    have hk₁ := cowenDouglasCurvature_backwardShift b₁ hb₁ hnon₁ hω
    have hk₂ := cowenDouglasCurvature_backwardShift b₂ hb₂ hnon₂ hω
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (hphi (starRingEnd ℂ ω) hω')
    rw [pythagoreanRatio_hyperbolic_formula ha₁ hω', pythagoreanRatio_hyperbolic_formula ha₂ hω',
      div_pow, div_pow] at hsq
    calc (backwardShift b₁ hb₁).cowenDouglasCurvature ω
        = -((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ -
            ‖Complex.evalHInftyDisc (Complex.pythagoreanMate b₁) (starRingEnd ℂ ω) *
                deriv (Complex.evalHInftyDisc b₁) (starRingEnd ℂ ω) -
              Complex.evalHInftyDisc b₁ (starRingEnd ℂ ω) *
                deriv (Complex.evalHInftyDisc (Complex.pythagoreanMate b₁))
                  (starRingEnd ℂ ω)‖ ^ 2 /
              (‖Complex.evalHInftyDisc (Complex.pythagoreanMate b₁) (starRingEnd ℂ ω)‖ ^ 2 +
                ‖Complex.evalHInftyDisc b₁ (starRingEnd ℂ ω)‖ ^ 2) ^ 2 := hk₁
      _ = -((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ -
            ‖Complex.evalHInftyDisc (Complex.pythagoreanMate b₂) (starRingEnd ℂ ω) *
                deriv (Complex.evalHInftyDisc b₂) (starRingEnd ℂ ω) -
              Complex.evalHInftyDisc b₂ (starRingEnd ℂ ω) *
                deriv (Complex.evalHInftyDisc (Complex.pythagoreanMate b₂))
                  (starRingEnd ℂ ω)‖ ^ 2 /
              (‖Complex.evalHInftyDisc (Complex.pythagoreanMate b₂) (starRingEnd ℂ ω)‖ ^ 2 +
                ‖Complex.evalHInftyDisc b₂ (starRingEnd ℂ ω)‖ ^ 2) ^ 2 :=
          congrArg (fun x ↦ -((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ - x) hsq
      _ = (backwardShift b₂ hb₂).cowenDouglasCurvature ω := hk₂.symm

/-- **Theorem 3.4.** Let $b_1, b_2 \in H^\infty_1$ be two
non-extreme points. Then $S_{b_1} \cong S_{b_2}$ if and only if for every $\omega \in \mathbb{D}$,
$|b_1'(\omega)| / (1 - |b_1(\omega)|^2) = |b_2'(\omega)| / (1 - |b_2(\omega)|^2)$. -/
theorem thm_sb_unitary_equivalent
    {b₁ b₂ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hb₁ : b₁ ∈ Metric.closedBall 0 1) (hnon₁ : b₁ ∉ extremePoints ℝ (Metric.closedBall 0 1))
    (hb₂ : b₂ ∈ Metric.closedBall 0 1) (hnon₂ : b₂ ∉ extremePoints ℝ (Metric.closedBall 0 1)) :
    (forwardShift b₁ hb₁ hnon₁).AreUnitarilyEquivalent (forwardShift b₂ hb₂ hnon₂) ↔
      ∀ ω ∈ Metric.ball (0 : ℂ) 1,
        ‖deriv (Complex.evalHInftyDisc b₁) ω‖ /
            (1 - ‖Complex.evalHInftyDisc b₁ ω‖ ^ 2) =
          ‖deriv (Complex.evalHInftyDisc b₂) ω‖ /
            (1 - ‖Complex.evalHInftyDisc b₂ ω‖ ^ 2) := by
  rw [areUnitarilyEquivalent_forwardShift_iff hb₁ hnon₁ hb₂ hnon₂]
  refine ⟨fun hcurv ω hω ↦ ?_, fun hhyp ω hω ↦ ?_⟩
  · have h1 : 0 < 1 - ‖Complex.evalHInftyDisc b₁ ω‖ ^ 2 := by
      nlinarith [norm_nonneg (Complex.evalHInftyDisc b₁ ω),
        Complex.norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints hb₁ hnon₁ hω]
    have h2 : 0 < 1 - ‖Complex.evalHInftyDisc b₂ ω‖ ^ 2 := by
      nlinarith [norm_nonneg (Complex.evalHInftyDisc b₂ ω),
        Complex.norm_evalHInftyDisc_lt_one_of_not_mem_extremePoints hb₂ hnon₂ hω]
    have hω' : starRingEnd ℂ ω ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_conj]
      exact mem_ball_zero_iff.mp hω
    have hc := hcurv (starRingEnd ℂ ω) hω'
    have hk₁ := cowenDouglasCurvature_adjoint_forwardShift b₁ hb₁ hnon₁ hω'
    have hk₂ := cowenDouglasCurvature_adjoint_forwardShift b₂ hb₂ hnon₂ hω'
    rw [hk₁, hk₂, starRingEnd_self_apply] at hc
    have hsq :
        (‖deriv (Complex.evalHInftyDisc b₁) ω‖ /
            (1 - ‖Complex.evalHInftyDisc b₁ ω‖ ^ 2)) ^ 2 =
          (‖deriv (Complex.evalHInftyDisc b₂) ω‖ /
            (1 - ‖Complex.evalHInftyDisc b₂ ω‖ ^ 2)) ^ 2 := by
      rw [div_pow, div_pow]
      linarith
    exact (sq_eq_iff_of_nonneg (div_nonneg (norm_nonneg _) h1.le)
      (div_nonneg (norm_nonneg _) h2.le)).mp hsq
  · have hω' : starRingEnd ℂ ω ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_conj]
      exact mem_ball_zero_iff.mp hω
    have hk₁ := cowenDouglasCurvature_adjoint_forwardShift b₁ hb₁ hnon₁ hω
    have hk₂ := cowenDouglasCurvature_adjoint_forwardShift b₂ hb₂ hnon₂ hω
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (hhyp (starRingEnd ℂ ω) hω')
    rw [div_pow, div_pow] at hsq
    calc ((forwardShift b₁ hb₁ hnon₁)†).cowenDouglasCurvature ω
        = ‖deriv (Complex.evalHInftyDisc b₁) (starRingEnd ℂ ω)‖ ^ 2 /
            (1 - ‖Complex.evalHInftyDisc b₁ (starRingEnd ℂ ω)‖ ^ 2) ^ 2 -
          ((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ := hk₁
      _ = ‖deriv (Complex.evalHInftyDisc b₂) (starRingEnd ℂ ω)‖ ^ 2 /
            (1 - ‖Complex.evalHInftyDisc b₂ (starRingEnd ℂ ω)‖ ^ 2) ^ 2 -
          ((1 - ‖ω‖ ^ 2) ^ 2)⁻¹ := congrArg (· - ((1 - ‖ω‖ ^ 2) ^ 2)⁻¹) hsq
      _ = ((forwardShift b₂ hb₂ hnon₂)†).cowenDouglasCurvature ω := hk₂.symm

/-- **Theorem 4.1.** Let $b_1, b_2 \in H^\infty_1$ be two rational (not inner)
functions in $H^\infty_1$. Assume that $S_{b_1} \cong S_{b_2}$. Then $b_1$ and $b_2$ must have the
same Carathéodory angular derivative points. -/
theorem thm_cor_adc
    {b₁ b₂ : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)}
    (hb₁ : b₁ ∈ Metric.closedBall 0 1) (hb₂ : b₂ ∈ Metric.closedBall 0 1)
    (hrat₁ : Complex.IsRationalHInfty b₁) (hrat₂ : Complex.IsRationalHInfty b₂)
    (hnin₁ : ¬ Complex.IsInnerElement b₁) (hnin₂ : ¬ Complex.IsInnerElement b₂)
    (hue :
      (forwardShift b₁ hb₁
          (hrat₁.not_mem_extremePoints_of_not_isInnerElement hb₁ hnin₁)).AreUnitarilyEquivalent
        (forwardShift b₂ hb₂
          (hrat₂.not_mem_extremePoints_of_not_isInnerElement hb₂ hnin₂))) :
    {ζ : Circle | Complex.HasAngularDerivativeAt b₁ ζ} =
      {ζ : Circle | Complex.HasAngularDerivativeAt b₂ ζ} := by
  have hnon₁ := hrat₁.not_mem_extremePoints_of_not_isInnerElement hb₁ hnin₁
  have hnon₂ := hrat₂.not_mem_extremePoints_of_not_isInnerElement hb₂ hnin₂
  have hhyp := (thm_sb_unitary_equivalent hb₁ hnon₁ hb₂ hnon₂).mp hue
  exact Complex.IsRationalHInfty.angularDerivativePoints_eq_of_hyperbolicDeriv_eq
    hb₁ hb₂ hrat₁ hrat₂ hnin₁ hnin₂ hhyp

end UnitaryEquivalenceCriteria

end Papers.arxiv_2504_04068
