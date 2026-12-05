module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Silvia Sastre-Gómez,
   "Non-autonomous problem for a $2m$-th order semilinear nonlocal parabolic equation",
   arXiv:2507.20257v1, https://arxiv.org/abs/2507.20257, DOI:
   https://doi.org/10.1007/s00028-025-01174-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_20257/README.md.
-/

public import Papers.arxiv_2507_20257.Defs

/-!
# Comparison Principles for the $2m$-th Order Semilinear Nonlocal Parabolic Problem

Monotone comparison theorems for abstract $H_0^m(\Omega) \hookrightarrow L^2(\Omega)$ mild
solutions and for the time-rescaled Kirchhoff-type nonlocal parabolic equation against autonomous
auxiliary comparison problems on a bounded domain $\Omega \subset \mathbb{R}^N$:

1. Carvalho–Langa–Robinson comparison principles on open balls
   $B_r^{H_0^m(\Omega)}(0) = \{u \in H_0^m(\Omega) : \|u\| < r\}$ for positive semigroups on
   $L^2(\Omega)$ (`theoCLR_part1`, `theoCLR_part2_upper`, `theoCLR_part2_lower`, `theoCLR_part3`).
2. Time-translation invariance converting autonomous auxiliary mild solutions on $[0, \tau]$ into
   abstract mild solutions on $[s, s + \tau]$ (`isAbstractNonlocalMildSolution_sub_right`).
3. Pointwise scalar sandwiches dividing $b_0 f_0(y) \le f(x, \phi^{-1}(t), y) \le b_1 f_1(y)$ by
   the nonlocal diffusion coefficient $a(\langle (A + \lambda_0 I)u, u \rangle, t) \in [a_0, a_1]$,
   both under nonnegativity $0 \le b_0 f_0(y)$ (`rescaledReaction_pointwise_sandwich`) and without
   sign restrictions (`rescaledReaction_pointwise_min_max_sandwich`).
4. Two-sided autonomous comparison $z_1(t - s) \le w(t) \le z_0(t - s)$ for the rescaled nonlocal
   parabolic problem, established both for trajectories bounded a.e. in $L^\infty(\Omega)$ by $R$
   (`firstTheo_of_linfty_bound`) and unconditionally for all dimensions $N, m$ (including
   $N > 2m$) when the auxiliary nonlinearities are globally Lipschitz on $\mathbb{R}$
   (`firstTheo_of_global_lipschitz_aux`, `firstTheo_of_global_lipschitz`).

## Main declarations

- `Papers.arxiv_2507_20257.theoCLR_part1`,
  `Papers.arxiv_2507_20257.theoCLR_part2_upper`,
  `Papers.arxiv_2507_20257.theoCLR_part2_lower`,
  `Papers.arxiv_2507_20257.theoCLR_part3`: abstract comparison principles in $H_0^m(\Omega)$.
- `Papers.arxiv_2507_20257.isAbstractNonlocalMildSolution_sub_right`: time-shift of autonomous
  auxiliary mild solutions from $[0, \tau]$ to $[s, s + \tau]$.
- `Papers.arxiv_2507_20257.rescaledReaction_pointwise_sandwich`,
  `Papers.arxiv_2507_20257.rescaledReaction_pointwise_min_max_sandwich`: pointwise bounds for the
  time-rescaled nonlocal reaction.
- `Papers.arxiv_2507_20257.firstTheo_of_linfty_bound`,
  `Papers.arxiv_2507_20257.firstTheo_of_global_lipschitz_aux`,
  `Papers.arxiv_2507_20257.firstTheo_of_global_lipschitz`: two-sided autonomous comparison for
  mild solutions of the time-rescaled nonlocal parabolic equation.

## Source correspondence

Compiled source `NODEA_FB_SSG_25.tex` (`arXiv:2507.20257v1`):
- Section 2.1, Theorem 2.4: `theoCLR_part1`, `theoCLR_part2_upper`,
  `theoCLR_part2_lower`, `theoCLR_part3`.
- Section 2.1, `\eqref{SdfR}` and Theorem 2.5:
  `isAbstractNonlocalMildSolution_sub_right`, `rescaledReaction_pointwise_sandwich`,
  `rescaledReaction_pointwise_min_max_sandwich`, `firstTheo_of_linfty_bound`,
  `firstTheo_of_global_lipschitz_aux`, `firstTheo_of_global_lipschitz`.

## Formalization Notes

Statement discrepancies documented in `README.md#formalization-notes`:
- Theorem 2.4(i)–(iii) (`\label{TheoCLR}`, lines 324–335): positive-part Lipschitz continuity of
  the shifted reaction on $B_r^{H_0^m(\Omega)}(0)$ is included explicitly, and the typographical
  conclusion $u_g(t, t_0, u_0) \ge u_g(t, t_0, u_1)$ in item (iii) is repaired to
  $u_g(t, t_0, u_0) \ge u_\ell(t, t_0, u_1)$.
- Theorem 2.5 (`\label{FirstTheo}`, lines 342–373): dividing $b_0 f_0(y) \le f \le b_1 f_1(y)$ by
  $a \in [a_0, a_1]$ requires either $0 \le b_0 f_0(y)$ or the sign-unrestricted `min`/`max`
  bounds, and the embedding $H_0^m(\Omega) \hookrightarrow L^\infty(\Omega)$ invoked at line 372
  does not hold for $N > 2m$; we establish both the $L^\infty$-bounded trajectory theorem and the
  unconditional $N > 2m$ theorem for globally Lipschitz auxiliary reactions.
-/

public section

namespace Papers.arxiv_2507_20257

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Abstract Carvalho–Langa–Robinson comparison principles in $H_0^m(\Omega)$ -/

section AbstractComparison

variable {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}

/-- Same-reaction monotone comparison on an open energy ball
$B_r^{H_0^m(\Omega)}(0) = \{u \in H_0^m(\Omega) : \|u\| < r\}$: if $S_\Lambda$ is a positive
$C_0$-semigroup on $L^2(\Omega)$, $u_g, v_g$ are abstract mild solutions on $[t_0, t_0 + \tau]$
remaining in $B_r^{H_0^m(\Omega)}(0)$ with $v_g(t_0) \le u_g(t_0)$, and the shifted reaction
$u \mapsto \gamma \cdot \mathrm{wkp0ValueL2}(u) + g(t, u)$ is positive-part $L$-Lipschitz on
$B_r^{H_0^m(\Omega)}(0)$, then $v_g(t) \le u_g(t)$ for all $t \in [t_0, t_0 + \tau]$. -/
theorem theoCLR_part1
    {S_Λ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S_Λ.IsPositive)
    {g : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {t₀ τ r : ℝ} {u_g v_g : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hu_g : IsAbstractNonlocalMildSolution N m Ω S_Λ g t₀ τ u_g)
    (hv_g : IsAbstractNonlocalMildSolution N m Ω S_Λ g t₀ τ v_g)
    (hu_ball : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ‖u_g t‖ < r)
    (hv_ball : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ‖v_g t‖ < r)
    (ht₀ : v_g t₀ ≤ u_g t₀) (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc t₀ (t₀ + τ),
      ∀ y₁ : TauCeti.Wkp0 volume Ω 2 m, ‖y₁‖ < r →
      ∀ y₂ : TauCeti.Wkp0 volume Ω 2 m, ‖y₂‖ < r →
        ‖((γ • wkp0ValueL2 N m Ω y₁ + g t y₁) -
            (γ • wkp0ValueL2 N m Ω y₂ + g t y₂))⁺‖ ≤
          L * ‖(wkp0ValueL2 N m Ω y₁ - wkp0ValueL2 N m Ω y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ (t₀ + τ), v_g t ≤ u_g t :=
  Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_quasimonotone hS
    (fun _ _ ↦ wkp0ValueL2_le_iff) (B₀ := {u | ‖u‖ < r})
    (isAbstractNonlocalMildSolution_iff.mp hu_g)
    (isAbstractNonlocalMildSolution_iff.mp hv_g)
    hu_ball hv_ball ht₀ γ hL hlip

/-- Ordered-reaction comparison on $B_r^{H_0^m(\Omega)}(0)$ under positive-part Lipschitz
continuity of the shifted upper reaction
$u \mapsto \gamma \cdot \mathrm{wkp0ValueL2}(u) + g(t, u)$: if $\ell(t, u) \le g(t, u)$ on
$[t_0, t_0 + \tau] \times B_r^{H_0^m(\Omega)}(0)$ and $u_\ell(t_0) \le u_g(t_0)$, then
$u_\ell(t) \le u_g(t)$ on $[t_0, t_0 + \tau]$. -/
theorem theoCLR_part2_upper
    {S_Λ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S_Λ.IsPositive)
    {g ℓ : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {t₀ τ r : ℝ} {u_g u_ℓ : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hu_g : IsAbstractNonlocalMildSolution N m Ω S_Λ g t₀ τ u_g)
    (hu_ℓ : IsAbstractNonlocalMildSolution N m Ω S_Λ ℓ t₀ τ u_ℓ)
    (hu_g_ball : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ‖u_g t‖ < r)
    (hu_ℓ_ball : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ‖u_ℓ t‖ < r)
    (ht₀ : u_ℓ t₀ ≤ u_g t₀)
    (hle : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ∀ u : TauCeti.Wkp0 volume Ω 2 m, ‖u‖ < r → ℓ t u ≤ g t u)
    (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc t₀ (t₀ + τ),
      ∀ y₁ : TauCeti.Wkp0 volume Ω 2 m, ‖y₁‖ < r →
      ∀ y₂ : TauCeti.Wkp0 volume Ω 2 m, ‖y₂‖ < r →
        ‖((γ • wkp0ValueL2 N m Ω y₁ + g t y₁) -
            (γ • wkp0ValueL2 N m Ω y₂ + g t y₂))⁺‖ ≤
          L * ‖(wkp0ValueL2 N m Ω y₁ - wkp0ValueL2 N m Ω y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ (t₀ + τ), u_ℓ t ≤ u_g t :=
  Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_ordered_reaction hS
    (fun _ _ ↦ wkp0ValueL2_le_iff) (B₀ := {u | ‖u‖ < r})
    (isAbstractNonlocalMildSolution_iff.mp hu_g)
    (isAbstractNonlocalMildSolution_iff.mp hu_ℓ)
    hu_g_ball hu_ℓ_ball ht₀ hle γ hL hlip

/-- Ordered-reaction comparison on $B_r^{H_0^m(\Omega)}(0)$ under positive-part Lipschitz
continuity of the shifted lower reaction
$u \mapsto \gamma \cdot \mathrm{wkp0ValueL2}(u) + \ell(t, u)$: if $\ell(t, u) \le g(t, u)$ on
$[t_0, t_0 + \tau] \times B_r^{H_0^m(\Omega)}(0)$ and $u_\ell(t_0) \le u_g(t_0)$, then
$u_\ell(t) \le u_g(t)$ on $[t_0, t_0 + \tau]$. -/
theorem theoCLR_part2_lower
    {S_Λ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S_Λ.IsPositive)
    {g ℓ : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {t₀ τ r : ℝ} {u_g u_ℓ : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hu_g : IsAbstractNonlocalMildSolution N m Ω S_Λ g t₀ τ u_g)
    (hu_ℓ : IsAbstractNonlocalMildSolution N m Ω S_Λ ℓ t₀ τ u_ℓ)
    (hu_g_ball : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ‖u_g t‖ < r)
    (hu_ℓ_ball : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ‖u_ℓ t‖ < r)
    (ht₀ : u_ℓ t₀ ≤ u_g t₀)
    (hle : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ∀ u : TauCeti.Wkp0 volume Ω 2 m, ‖u‖ < r → ℓ t u ≤ g t u)
    (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Set.Icc t₀ (t₀ + τ),
      ∀ y₁ : TauCeti.Wkp0 volume Ω 2 m, ‖y₁‖ < r →
      ∀ y₂ : TauCeti.Wkp0 volume Ω 2 m, ‖y₂‖ < r →
        ‖((γ • wkp0ValueL2 N m Ω y₁ + ℓ t y₁) -
            (γ • wkp0ValueL2 N m Ω y₂ + ℓ t y₂))⁺‖ ≤
          L * ‖(wkp0ValueL2 N m Ω y₁ - wkp0ValueL2 N m Ω y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ (t₀ + τ), u_ℓ t ≤ u_g t :=
  Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_ordered_reaction_left hS
    (fun _ _ ↦ wkp0ValueL2_le_iff) (B₀ := {u | ‖u‖ < r})
    (isAbstractNonlocalMildSolution_iff.mp hu_g)
    (isAbstractNonlocalMildSolution_iff.mp hu_ℓ)
    hu_g_ball hu_ℓ_ball ht₀ hle γ hL hlip

/-- Sandwich monotone comparison on $B_r^{H_0^m(\Omega)}(0)$: if an intermediate map
$h : \mathbb{R} \times H_0^m(\Omega) \to L^2(\Omega)$ satisfies
$\gamma \cdot \mathrm{wkp0ValueL2}(u) + \ell(t, u) \le h(t, u) \le
\gamma \cdot \mathrm{wkp0ValueL2}(u) + g(t, u)$ and is positive-part $L$-Lipschitz on
$B_r^{H_0^m(\Omega)}(0)$ for $t \in [t_0, t_0 + \tau]$, then $u_\ell(t_0) \le u_g(t_0)$ implies
$u_\ell(t) \le u_g(t)$ for all $t \in [t_0, t_0 + \tau]$. -/
theorem theoCLR_part3
    {S_Λ : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S_Λ.IsPositive)
    {g ℓ h : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {t₀ τ r : ℝ} {u_g u_ℓ : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hu_g : IsAbstractNonlocalMildSolution N m Ω S_Λ g t₀ τ u_g)
    (hu_ℓ : IsAbstractNonlocalMildSolution N m Ω S_Λ ℓ t₀ τ u_ℓ)
    (hu_g_ball : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ‖u_g t‖ < r)
    (hu_ℓ_ball : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ‖u_ℓ t‖ < r)
    (ht₀ : u_ℓ t₀ ≤ u_g t₀) (γ : ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hsandwich : ∀ t ∈ Set.Icc t₀ (t₀ + τ), ∀ u : TauCeti.Wkp0 volume Ω 2 m, ‖u‖ < r →
      γ • wkp0ValueL2 N m Ω u + ℓ t u ≤ h t u ∧
        h t u ≤ γ • wkp0ValueL2 N m Ω u + g t u)
    (hlip : ∀ t ∈ Set.Icc t₀ (t₀ + τ),
      ∀ y₁ : TauCeti.Wkp0 volume Ω 2 m, ‖y₁‖ < r →
      ∀ y₂ : TauCeti.Wkp0 volume Ω 2 m, ‖y₂‖ < r →
        ‖(h t y₁ - h t y₂)⁺‖ ≤ L * ‖(wkp0ValueL2 N m Ω y₁ - wkp0ValueL2 N m Ω y₂)⁺‖) :
    ∀ t ∈ Set.Icc t₀ (t₀ + τ), u_ℓ t ≤ u_g t :=
  Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_sandwich hS
    (fun _ _ ↦ wkp0ValueL2_le_iff) (B₀ := {u | ‖u‖ < r})
    (isAbstractNonlocalMildSolution_iff.mp hu_g)
    (isAbstractNonlocalMildSolution_iff.mp hu_ℓ)
    hu_g_ball hu_ℓ_ball ht₀ γ hL hsandwich hlip

end AbstractComparison

/-! ### Pointwise-to-$L^2$ sandwich bridge and comparison for the rescaled nonlocal PDE -/

section NonlocalComparison

/-- Time-translation of an autonomous auxiliary mild solution: if $z : [0, \tau] \to H_0^m(\Omega)$
is an autonomous mild solution with reaction $g_{\mathrm{aux}}$, then $t \mapsto z(t - s)$ is an
abstract mild solution on $[s, s + \tau]$ with the same autonomous reaction. -/
theorem isAbstractNonlocalMildSolution_sub_right
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    {gAuxL2 : TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {τ : ℝ} {z : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hz : IsAuxMildSolution N m Ω S_lin gAuxL2 τ z) (s : ℝ) :
    IsAbstractNonlocalMildSolution N m Ω S_lin (fun _ u ↦ gAuxL2 u) s τ
      (fun t ↦ z (t - s)) := by
  rw [isAuxMildSolution_iff] at hz
  rw [isAbstractNonlocalMildSolution_iff, Analysis.Semigroups.isEmbeddedMildSolutionOn_iff]
  have hmaps : MapsTo (fun t : ℝ ↦ t - s) (Set.Icc s (s + τ)) (Set.Icc 0 τ) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have hsub_cont : ContinuousOn (fun t : ℝ ↦ t - s) (Set.Icc s (s + τ)) :=
    (continuous_id.sub continuous_const).continuousOn
  refine ⟨hz.completeSpace, hz.continuousOn.comp hsub_cont hmaps,
    hz.continuousOn_forcing.comp hsub_cont hmaps, fun t ht ↦ ?_⟩
  have hr : t - s ∈ Set.Icc 0 τ := hmaps ht
  have hduhamel := hz.eq_add_integral hr
  rw [sub_zero] at hduhamel
  rw [sub_self, hduhamel]
  congr 1
  rw [← intervalIntegral.integral_of_le hr.1, ← intervalIntegral.integral_of_le ht.1]
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun ξ ↦ S_lin.realOperator (t - s - ξ) (gAuxL2 (z ξ))) s (a := s) (b := t)
  rw [sub_self] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  have hts : t - s - (η - s) = t - η := by ring
  rw [hts]

/-- Sign-unrestricted pointwise sandwich for the rescaled nonlocal reaction: if
$0 < a_0 \le a(q, t) \le a_1$ and $b_0 f_0(y) \le f(x, \phi^{-1}(t), y) \le b_1 f_1(y)$, then
$\min((b_0 / a_1) f_0(y), (b_0 / a_0) f_0(y)) \le a(q, t)^{-1} f(x, \phi^{-1}(t), y) \le
\max((b_1 / a_1) f_1(y), (b_1 / a_0) f_1(y))$. -/
theorem rescaledReaction_pointwise_min_max_sandwich
    {N : ℕ} {a : ℝ → ℝ → ℝ} {φInv f₀ f₁ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ}
    {a₀ a₁ b₀ b₁ q t y : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (ha₀ : 0 < a₀) (ha_lo : a₀ ≤ a q t) (ha_hi : a q t ≤ a₁)
    (hf_lo : b₀ * f₀ y ≤ f x (φInv t) y) (hf_hi : f x (φInv t) y ≤ b₁ * f₁ y) :
    min ((b₀ / a₁) * f₀ y) ((b₀ / a₀) * f₀ y) ≤ (a q t)⁻¹ * f x (φInv t) y ∧
      (a q t)⁻¹ * f x (φInv t) y ≤ max ((b₁ / a₁) * f₁ y) ((b₁ / a₀) * f₁ y) := by
  have ha_pos : 0 < a q t := ha₀.trans_le ha_lo
  have hinv_lo : a₁⁻¹ ≤ (a q t)⁻¹ := inv_anti₀ ha_pos ha_hi
  have hinv_hi : (a q t)⁻¹ ≤ a₀⁻¹ := inv_anti₀ ha₀ ha_lo
  refine ⟨?_, ?_⟩
  · have h1 : min ((b₀ / a₁) * f₀ y) ((b₀ / a₀) * f₀ y) ≤ (a q t)⁻¹ * (b₀ * f₀ y) := by
      rcases le_total 0 (b₀ * f₀ y) with hnn | hnp
      · refine (min_le_left _ _).trans ?_
        calc (b₀ / a₁) * f₀ y = a₁⁻¹ * (b₀ * f₀ y) := by ring
          _ ≤ (a q t)⁻¹ * (b₀ * f₀ y) := mul_le_mul_of_nonneg_right hinv_lo hnn
      · refine (min_le_right _ _).trans ?_
        calc (b₀ / a₀) * f₀ y = a₀⁻¹ * (b₀ * f₀ y) := by ring
          _ ≤ (a q t)⁻¹ * (b₀ * f₀ y) := mul_le_mul_of_nonpos_right hinv_hi hnp
    exact h1.trans (mul_le_mul_of_nonneg_left hf_lo (inv_nonneg.mpr ha_pos.le))
  · have h2 : (a q t)⁻¹ * (b₁ * f₁ y) ≤ max ((b₁ / a₁) * f₁ y) ((b₁ / a₀) * f₁ y) := by
      rcases le_total 0 (b₁ * f₁ y) with hnn | hnp
      · refine (le_max_right _ _).trans' ?_
        calc (a q t)⁻¹ * (b₁ * f₁ y) ≤ a₀⁻¹ * (b₁ * f₁ y) :=
              mul_le_mul_of_nonneg_right hinv_hi hnn
          _ = (b₁ / a₀) * f₁ y := by ring
      · refine (le_max_left _ _).trans' ?_
        calc (a q t)⁻¹ * (b₁ * f₁ y) ≤ a₁⁻¹ * (b₁ * f₁ y) :=
              mul_le_mul_of_nonpos_right hinv_lo hnp
          _ = (b₁ / a₁) * f₁ y := by ring
    exact (mul_le_mul_of_nonneg_left hf_hi (inv_nonneg.mpr ha_pos.le)).trans h2

/-- Nonnegative pointwise sandwich for the rescaled nonlocal reaction: if
$0 < a_0 \le a(q, t) \le a_1$ and $0 \le b_0 f_0(y) \le f(x, \phi^{-1}(t), y) \le b_1 f_1(y)$ for
all $|y| \le R$, then $(b_0 / a_1) f_0(y) \le a(q, t)^{-1} f(x, \phi^{-1}(t), y) \le
(b_1 / a_0) f_1(y)$ for all $|y| \le R$. -/
theorem rescaledReaction_pointwise_sandwich
    {N : ℕ} {a : ℝ → ℝ → ℝ} {φInv f₀ f₁ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ}
    {a₀ a₁ b₀ b₁ R q t : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (ha₀ : 0 < a₀) (ha_lo : a₀ ≤ a q t) (ha_hi : a q t ≤ a₁)
    (hf_nn : ∀ y : ℝ, |y| ≤ R → 0 ≤ b₀ * f₀ y)
    (hf_lo : ∀ y : ℝ, |y| ≤ R → b₀ * f₀ y ≤ f x (φInv t) y)
    (hf_hi : ∀ y : ℝ, |y| ≤ R → f x (φInv t) y ≤ b₁ * f₁ y) :
    ∀ y : ℝ, |y| ≤ R →
      (b₀ / a₁) * f₀ y ≤ (a q t)⁻¹ * f x (φInv t) y ∧
        (a q t)⁻¹ * f x (φInv t) y ≤ (b₁ / a₀) * f₁ y := by
  intro y hy
  have ha_pos : 0 < a q t := ha₀.trans_le ha_lo
  have hinv_lo : a₁⁻¹ ≤ (a q t)⁻¹ := inv_anti₀ ha_pos ha_hi
  have hinv_hi : (a q t)⁻¹ ≤ a₀⁻¹ := inv_anti₀ ha₀ ha_lo
  have hnn0 : 0 ≤ b₀ * f₀ y := hf_nn y hy
  have hnn1 : 0 ≤ b₁ * f₁ y := hnn0.trans ((hf_lo y hy).trans (hf_hi y hy))
  refine ⟨?_, ?_⟩
  · calc (b₀ / a₁) * f₀ y = a₁⁻¹ * (b₀ * f₀ y) := by ring
      _ ≤ (a q t)⁻¹ * (b₀ * f₀ y) := mul_le_mul_of_nonneg_right hinv_lo hnn0
      _ ≤ (a q t)⁻¹ * f x (φInv t) y :=
          mul_le_mul_of_nonneg_left (hf_lo y hy) (inv_nonneg.mpr ha_pos.le)
  · calc (a q t)⁻¹ * f x (φInv t) y ≤ (a q t)⁻¹ * (b₁ * f₁ y) :=
          mul_le_mul_of_nonneg_left (hf_hi y hy) (inv_nonneg.mpr ha_pos.le)
      _ ≤ a₀⁻¹ * (b₁ * f₁ y) := mul_le_mul_of_nonneg_right hinv_hi hnn1
      _ = (b₁ / a₀) * f₁ y := by ring

private lemma abs_min_sub_min_le_max (p₁ q₁ p₂ q₂ : ℝ) :
    |min p₁ q₁ - min p₂ q₂| ≤ max |p₁ - p₂| |q₁ - q₂| := by
  have hone : ∀ a₁ b₁ a₂ b₂ : ℝ,
      min a₁ b₁ - min a₂ b₂ ≤ max |a₁ - a₂| |b₁ - b₂| := fun a₁ b₁ a₂ b₂ ↦ by
    rcases le_total a₂ b₂ with hab | hba
    · rw [min_eq_left hab]
      exact (sub_le_sub_right (min_le_left a₁ b₁) a₂).trans
        ((le_abs_self _).trans (le_max_left _ _))
    · rw [min_eq_right hba]
      exact (sub_le_sub_right (min_le_right a₁ b₁) b₂).trans
        ((le_abs_self _).trans (le_max_right _ _))
  rw [abs_sub_le_iff]
  refine ⟨hone p₁ q₁ p₂ q₂, ?_⟩
  simpa only [abs_sub_comm p₂ p₁, abs_sub_comm q₂ q₁] using hone p₂ q₂ p₁ q₁

private lemma abs_max_sub_max_le_max (p₁ q₁ p₂ q₂ : ℝ) :
    |max p₁ q₁ - max p₂ q₂| ≤ max |p₁ - p₂| |q₁ - q₂| := by
  have hone : ∀ a₁ b₁ a₂ b₂ : ℝ,
      max a₁ b₁ - max a₂ b₂ ≤ max |a₁ - a₂| |b₁ - b₂| := fun a₁ b₁ a₂ b₂ ↦ by
    rcases le_total a₁ b₁ with hab | hba
    · rw [max_eq_right hab]
      exact (sub_le_sub_left (le_max_right a₂ b₂) b₁).trans
        ((le_abs_self _).trans (le_max_right _ _))
    · rw [max_eq_left hba]
      exact (sub_le_sub_left (le_max_left a₂ b₂) a₁).trans
        ((le_abs_self _).trans (le_max_left _ _))
  rw [abs_sub_le_iff]
  refine ⟨hone p₁ q₁ p₂ q₂, ?_⟩
  simpa only [abs_sub_comm p₂ p₁, abs_sub_comm q₂ q₁] using hone p₂ q₂ p₁ q₁

private lemma exists_monotone_lipschitz_nemytskiiL2 {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {H : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hH_mono : Monotone H)
    (hH_lip : ∀ y₁ y₂ : ℝ, |H y₁ - H y₂| ≤ L * |y₁ - y₂|) :
    ∃ N_H : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) →
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))),
      (∀ v, (N_H v : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))] fun x ↦ H (v x)) ∧
      (∀ v₁ v₂, ‖(N_H v₁ - N_H v₂)⁺‖ ≤ L * ‖(v₁ - v₂)⁺‖) := by
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hcont : Continuous H := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hL1 : 0 < L + 1 := by linarith
    refine ⟨ε / (L + 1), div_pos hε hL1, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    calc |H y - H x| ≤ L * |y - x| := hH_lip y x
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hy.le hL
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε hL1)
      _ = ε := mul_div_cancel₀ ε hL1.ne'
  have hmem : ∀ v : Lp ℝ 2 μ, MemLp (fun x ↦ H (v x)) 2 μ := fun v ↦ by
    have hmeas := hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
    have hdom : MemLp (fun x ↦ |H 0| + L * ‖v x‖) 2 μ :=
      (memLp_const |H 0|).add ((Lp.memLp v).norm.const_mul L)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc |H (v x)| = |(H (v x) - H 0) + H 0| := by ring_nf
      _ ≤ |H (v x) - H 0| + |H 0| := abs_add_le _ _
      _ ≤ L * |v x - 0| + |H 0| := add_le_add (hH_lip (v x) 0) le_rfl
      _ = |H 0| + L * |v x| := by rw [sub_zero, add_comm]
  let N_H : Lp ℝ 2 μ → Lp ℝ 2 μ := fun v ↦ (hmem v).toLp (fun x ↦ H (v x))
  have hae : ∀ v : Lp ℝ 2 μ, (N_H v : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[μ] fun x ↦ H (v x) :=
    fun v ↦ MemLp.coeFn_toLp (hmem v)
  have hmono : Monotone N_H := fun v₁ v₂ hv ↦ by
    rw [← Lp.coeFn_le] at hv ⊢
    filter_upwards [hae v₁, hae v₂, hv] with x h1 h2 hx
    rw [h1, h2]
    exact hH_mono hx
  have hlip : ∀ v₁ v₂ : Lp ℝ 2 μ, ‖N_H v₁ - N_H v₂‖ ≤ L * ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub (N_H v₁) (N_H v₂), Lp.coeFn_sub v₁ v₂, hae v₁, hae v₂]
      with x hsub1 hsub2 h1 h2
    rw [hsub1, Pi.sub_apply, h1, h2, hsub2, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    exact hH_lip (v₁ x) (v₂ x)
  exact ⟨N_H, hae, fun v₁ v₂ ↦
    Analysis.Semigroups.norm_posPart_sub_le_of_monotoneOn (B := Set.univ) trivial trivial trivial
      (fun _ _ _ _ hab ↦ hmono hab) (fun a _ b _ ↦ hlip a b)⟩

private lemma le_of_embedded_ae_sandwich_linfty
    {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S.IsPositive)
    {ι : Y →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hι : ∀ y₁ y₂ : Y, y₁ ≤ y₂ ↔ ι y₁ ≤ ι y₂)
    {g ℓ : ℝ → Y → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {gPt ℓPt : ℝ → Y → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hgPt : ∀ t (u : Y),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        g t u x = gPt t u x (ι u x))
    (hℓPt : ∀ t (u : Y),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ℓ t u x = ℓPt t u x (ι u x))
    {t₀ t₁ R : ℝ} (hR : 0 ≤ R) {u v : ℝ → Y}
    (hu : Analysis.Semigroups.IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hv : Analysis.Semigroups.IsEmbeddedMildSolutionOn S ι ℓ t₀ t₁ v)
    (hu_bdd : ∀ t ∈ Set.Icc t₀ t₁,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |ι (u t) x| ≤ R)
    (hv_bdd : ∀ t ∈ Set.Icc t₀ t₁,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |ι (v t) x| ≤ R)
    (ht₀ : v t₀ ≤ u t₀)
    {γ L : ℝ} (hL : 0 ≤ L) {h : ℝ → ℝ}
    (hh_mono : MonotoneOn h (Set.Icc (-R) R))
    (hh_lip : ∀ y₁ ∈ Set.Icc (-R) R, ∀ y₂ ∈ Set.Icc (-R) R, |h y₁ - h y₂| ≤ L * |y₁ - y₂|)
    (hsandwich : ∀ t ∈ Set.Icc t₀ t₁, ∀ u : Y,
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y ∈ Set.Icc (-R) R,
        γ * y + ℓPt t u x y ≤ h y ∧ h y ≤ γ * y + gPt t u x y) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t := by
  let clamp : ℝ → ℝ := fun y ↦ max (-R) (min y R)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Set.Icc (-R) R := fun y ↦
    ⟨le_max_left (-R) (min y R), max_le (by linarith) (min_le_right y R)⟩
  have hclamp_eq : ∀ {y : ℝ}, y ∈ Set.Icc (-R) R → clamp y = y := fun hy ↦ by
    dsimp only [clamp]
    rw [min_eq_left hy.2, max_eq_right hy.1]
  have hclamp_lip : ∀ y₁ y₂ : ℝ, |clamp y₁ - clamp y₂| ≤ |y₁ - y₂| := fun y₁ y₂ ↦ by
    calc |clamp y₁ - clamp y₂|
        ≤ max |-R - -R| |min y₁ R - min y₂ R| :=
          abs_max_sub_max_le_max (-R) (min y₁ R) (-R) (min y₂ R)
      _ = |min y₁ R - min y₂ R| := by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      _ ≤ max |y₁ - y₂| |R - R| := abs_min_sub_min_le_max y₁ R y₂ R
      _ = |y₁ - y₂| := by rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  let H : ℝ → ℝ := fun y ↦ h (clamp y)
  have hH_mono : Monotone H := fun y₁ y₂ hy ↦
    hh_mono (hclamp_mem y₁) (hclamp_mem y₂) (max_le_max_left (-R) (min_le_min_right R hy))
  have hH_lip : ∀ y₁ y₂ : ℝ, |H y₁ - H y₂| ≤ L * |y₁ - y₂| := fun y₁ y₂ ↦
    (hh_lip _ (hclamp_mem y₁) _ (hclamp_mem y₂)).trans
      (mul_le_mul_of_nonneg_left (hclamp_lip y₁ y₂) hL)
  obtain ⟨N_H, hN_ae, hN_lip⟩ :=
    exists_monotone_lipschitz_nemytskiiL2 hΩ hL hH_mono hH_lip
  let B₀ : Set Y :=
    {w | ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), |ι w x| ≤ R}
  refine Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_sandwich hS hι (B₀ := B₀)
    (h := fun _ w ↦ N_H (ι w)) hu hv hu_bdd hv_bdd ht₀ γ hL ?_
    (fun _ _ y₁ _ y₂ _ ↦ hN_lip (ι y₁) (ι y₂))
  intro t ht w hw
  refine ⟨?_, ?_⟩
  · rw [← Lp.coeFn_le]
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hw,
      Lp.coeFn_add (γ • ι w) (ℓ t w), Lp.coeFn_smul γ (ι w), hℓPt t w, hN_ae (ι w)]
      with x hxΩ hwx hadd hsmul hℓx hnem
    have hy : ι w x ∈ Set.Icc (-R) R := abs_le.mp hwx
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hℓx, hnem]
    dsimp only [H]
    rw [hclamp_eq hy]
    exact (hsandwich t ht w x hxΩ (ι w x) hy).1
  · rw [← Lp.coeFn_le]
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hw, hN_ae (ι w),
      Lp.coeFn_add (γ • ι w) (g t w), Lp.coeFn_smul γ (ι w), hgPt t w]
      with x hxΩ hwx hnem hadd hsmul hgx
    have hy : ι w x ∈ Set.Icc (-R) R := abs_le.mp hwx
    rw [hnem, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hgx]
    dsimp only [H]
    rw [hclamp_eq hy]
    exact (hsandwich t ht w x hxΩ (ι w x) hy).2

private lemma le_of_embedded_ae_sandwich_global
    {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [PartialOrder Y]
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S.IsPositive)
    {ι : Y →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hι : ∀ y₁ y₂ : Y, y₁ ≤ y₂ ↔ ι y₁ ≤ ι y₂)
    {g ℓ : ℝ → Y → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    {gPt ℓPt : ℝ → Y → EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hgPt : ∀ t (u : Y),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        g t u x = gPt t u x (ι u x))
    (hℓPt : ∀ t (u : Y),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        ℓ t u x = ℓPt t u x (ι u x))
    {t₀ t₁ : ℝ} {u v : ℝ → Y}
    (hu : Analysis.Semigroups.IsEmbeddedMildSolutionOn S ι g t₀ t₁ u)
    (hv : Analysis.Semigroups.IsEmbeddedMildSolutionOn S ι ℓ t₀ t₁ v)
    (ht₀ : v t₀ ≤ u t₀)
    {γ L : ℝ} (hL : 0 ≤ L) {H : ℝ → ℝ}
    (hH_mono : Monotone H)
    (hH_lip : ∀ y₁ y₂ : ℝ, |H y₁ - H y₂| ≤ L * |y₁ - y₂|)
    (hsandwich : ∀ t ∈ Set.Icc t₀ t₁, ∀ u : Y,
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y : ℝ,
        γ * y + ℓPt t u x y ≤ H y ∧ H y ≤ γ * y + gPt t u x y) :
    ∀ t ∈ Set.Icc t₀ t₁, v t ≤ u t := by
  obtain ⟨N_H, hN_ae, hN_lip⟩ :=
    exists_monotone_lipschitz_nemytskiiL2 hΩ hL hH_mono hH_lip
  refine Analysis.Semigroups.le_of_isEmbeddedMildSolutionOn_sandwich hS hι (B₀ := Set.univ)
    (h := fun _ w ↦ N_H (ι w)) hu hv (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) ht₀ γ hL ?_
    (fun _ _ y₁ _ y₂ _ ↦ hN_lip (ι y₁) (ι y₂))
  intro t ht w _
  refine ⟨?_, ?_⟩
  · rw [← Lp.coeFn_le]
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      Lp.coeFn_add (γ • ι w) (ℓ t w), Lp.coeFn_smul γ (ι w), hℓPt t w, hN_ae (ι w)]
      with x hxΩ hadd hsmul hℓx hnem
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hℓx, hnem]
    exact (hsandwich t ht w x hxΩ (ι w x)).1
  · rw [← Lp.coeFn_le]
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hN_ae (ι w),
      Lp.coeFn_add (γ • ι w) (g t w), Lp.coeFn_smul γ (ι w), hgPt t w]
      with x hxΩ hnem hadd hsmul hgx
    rw [hnem, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hgx]
    exact (hsandwich t ht w x hxΩ (ι w x)).2

/-- Two-sided autonomous comparison for trajectories bounded a.e. in $L^\infty(\Omega)$ by $R$:
on a bounded domain $\Omega \subset \mathbb{R}^N$ with a positive semigroup $S_{\mathrm{lin}}$ on
$L^2(\Omega)$, if $u_0 \le u_1 \le u_2$ in $H_0^m(\Omega)$, $z_1$ is an autonomous mild solution
with lower reaction $g_{\mathrm{aux},1}$ ($z_1(0) = u_0$), $w$ is a mild solution of the
time-rescaled nonlocal parabolic equation ($w(s) = u_1$), and $z_0$ is an autonomous mild solution
with upper reaction $g_{\mathrm{aux},0}$ ($z_0(0) = u_2$) whose trajectories remain a.e. in
$[-R, R]$ on $\Omega$, and $h_{\mathrm{lo}}, h_{\mathrm{hi}} : \mathbb{R} \to \mathbb{R}$ are
monotone and $L$-Lipschitz on $[-R, R]$ sandwiching the shifted reactions, then
$z_1(t - s) \le w(t) \le z_0(t - s)$ for all $t \in [s, s + \tau]$. -/
theorem firstTheo_of_linfty_bound
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S_lin.IsPositive)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ : ℝ} {a : ℝ → ℝ → ℝ} {φInv : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ}
    {fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hfL2 : ∀ (r : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        fL2 r u x = f x r (wkp0ValueL2 N m Ω u x))
    {gAux1 gAux0 : ℝ → ℝ}
    {gAux1L2 gAux0L2 : TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hgAux1 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux1L2 u x = gAux1 (wkp0ValueL2 N m Ω u x))
    (hgAux0 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux0L2 u x = gAux0 (wkp0ValueL2 N m Ω u x))
    {u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m} (hu₀₁ : u₀ ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    {s τ R : ℝ} {z₁ w z₀ : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hz₁ : IsAuxMildSolution N m Ω S_lin gAux1L2 τ z₁) (hz₁_init : z₁ 0 = u₀)
    (hw : IsRescaledNonlocalMildSolution N m Ω S_lin pA lam₀ a φInv fL2 s τ w)
    (hw_init : w s = u₁)
    (hz₀ : IsAuxMildSolution N m Ω S_lin gAux0L2 τ z₀) (hz₀_init : z₀ 0 = u₂)
    (hz₁_bdd : ∀ ξ ∈ Set.Icc 0 τ,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |wkp0ValueL2 N m Ω (z₁ ξ) x| ≤ R)
    (hw_bdd : ∀ ξ ∈ Set.Icc 0 τ,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |wkp0ValueL2 N m Ω (w (s + ξ)) x| ≤ R)
    (hz₀_bdd : ∀ ξ ∈ Set.Icc 0 τ,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        |wkp0ValueL2 N m Ω (z₀ ξ) x| ≤ R)
    {γ L : ℝ} (hL : 0 ≤ L) {h_lo h_hi : ℝ → ℝ}
    (hh_lo_mono : MonotoneOn h_lo (Set.Icc (-R) R))
    (hh_hi_mono : MonotoneOn h_hi (Set.Icc (-R) R))
    (hh_lo_lip : ∀ y₁ ∈ Set.Icc (-R) R, ∀ y₂ ∈ Set.Icc (-R) R,
      |h_lo y₁ - h_lo y₂| ≤ L * |y₁ - y₂|)
    (hh_hi_lip : ∀ y₁ ∈ Set.Icc (-R) R, ∀ y₂ ∈ Set.Icc (-R) R,
      |h_hi y₁ - h_hi y₂| ≤ L * |y₁ - y₂|)
    (hsandwich_lo : ∀ t ∈ Set.Icc s (s + τ), ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y ∈ Set.Icc (-R) R,
        γ * y + gAux1 y ≤ h_lo y ∧
          h_lo y ≤ γ * y + (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ * f x (φInv t) y)
    (hsandwich_hi : ∀ t ∈ Set.Icc s (s + τ), ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y ∈ Set.Icc (-R) R,
        γ * y + (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ * f x (φInv t) y ≤ h_hi y ∧
          h_hi y ≤ γ * y + gAux0 y) :
    ∀ t ∈ Set.Icc s (s + τ), z₁ (t - s) ≤ w t ∧ w t ≤ z₀ (t - s) := by
  by_cases hR : 0 ≤ R
  · have hresc_ae : ∀ t (u : TauCeti.Wkp0 volume Ω 2 m),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          rescaledNonlocalReaction N m Ω pA lam₀ a φInv fL2 t u x =
            (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ *
              f x (φInv t) (wkp0ValueL2 N m Ω u x) := fun t u ↦ by
      rw [rescaledNonlocalReaction_apply]
      filter_upwards [Lp.coeFn_smul (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ (fL2 (φInv t) u),
        hfL2 (φInv t) u] with x hsmul hfx
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hfx]
    have hwB : ∀ t ∈ Set.Icc s (s + τ),
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
          |wkp0ValueL2 N m Ω (w t) x| ≤ R := fun t ht ↦ by
      have h := hw_bdd (t - s) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      rwa [add_sub_cancel] at h
    have hlo := le_of_embedded_ae_sandwich_linfty hΩ hS (fun _ _ ↦ wkp0ValueL2_le_iff)
      hresc_ae (fun _ u ↦ hgAux1 u) hR
      (isRescaledNonlocalMildSolution_iff.mp hw)
      (isAbstractNonlocalMildSolution_iff.mp (isAbstractNonlocalMildSolution_sub_right hz₁ s))
      hwB (fun t ht ↦ hz₁_bdd (t - s) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩)
      (by rw [sub_self, hz₁_init, hw_init]; exact hu₀₁)
      hL hh_lo_mono hh_lo_lip hsandwich_lo
    have hhi := le_of_embedded_ae_sandwich_linfty hΩ hS (fun _ _ ↦ wkp0ValueL2_le_iff)
      (fun _ u ↦ hgAux0 u) hresc_ae hR
      (isAbstractNonlocalMildSolution_iff.mp (isAbstractNonlocalMildSolution_sub_right hz₀ s))
      (isRescaledNonlocalMildSolution_iff.mp hw)
      (fun t ht ↦ hz₀_bdd (t - s) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩) hwB
      (by rw [sub_self, hz₀_init, hw_init]; exact hu₁₂)
      hL hh_hi_mono hh_hi_lip hsandwich_hi
    exact fun t ht ↦ ⟨hlo t ht, hhi t ht⟩
  · intro t ht
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 τ := ⟨le_rfl, by linarith [ht.1, ht.2]⟩
    have hfalse : ∀ᵐ _ ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), False :=
      (hz₁_bdd 0 h0_mem).mono fun _ hx ↦ hR ((abs_nonneg _).trans hx)
    exact ⟨wkp0ValueL2_le_iff.mpr ((Lp.coeFn_le _ _).mp (hfalse.mono fun _ h ↦ h.elim)),
      wkp0ValueL2_le_iff.mpr ((Lp.coeFn_le _ _).mp (hfalse.mono fun _ h ↦ h.elim))⟩

/-- Two-sided autonomous comparison for globally Lipschitz auxiliary reactions on $\mathbb{R}$
(holding for all spatial dimensions $N$ and orders $m$, including $N > 2m$, with no $L^\infty$
trajectory bound): if $g_{\mathrm{aux},1}, g_{\mathrm{aux},0} : \mathbb{R} \to \mathbb{R}$ are
globally $K$-Lipschitz on $\mathbb{R}$ and sandwich the rescaled nonlocal reaction
$g_{\mathrm{aux},1}(y) \le a(\langle (A + \lambda_0 I)u, u \rangle, t)^{-1} f(x, \phi^{-1}(t), y)
\le g_{\mathrm{aux},0}(y)$, then $u_0 \le u_1 \le u_2$ implies $z_1(t - s) \le w(t) \le z_0(t - s)$
for all $t \in [s, s + \tau]$. -/
theorem firstTheo_of_global_lipschitz_aux
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S_lin.IsPositive)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ s τ K : ℝ} {a : ℝ → ℝ → ℝ} {φInv : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ}
    {fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hfL2 : ∀ (r : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        fL2 r u x = f x r (wkp0ValueL2 N m Ω u x))
    {gAux1 gAux0 : ℝ → ℝ}
    {gAux1L2 gAux0L2 : TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hgAux1 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux1L2 u x = gAux1 (wkp0ValueL2 N m Ω u x))
    (hgAux0 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux0L2 u x = gAux0 (wkp0ValueL2 N m Ω u x))
    (hK : 0 ≤ K)
    (hgAux1_lip : ∀ y₁ y₂ : ℝ, |gAux1 y₁ - gAux1 y₂| ≤ K * |y₁ - y₂|)
    (hgAux0_lip : ∀ y₁ y₂ : ℝ, |gAux0 y₁ - gAux0 y₂| ≤ K * |y₁ - y₂|)
    (hsandwich : ∀ t ∈ Set.Icc s (s + τ), ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y : ℝ,
        gAux1 y ≤ (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ * f x (φInv t) y ∧
          (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ * f x (φInv t) y ≤ gAux0 y)
    {u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m} (hu₀₁ : u₀ ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    {z₁ w z₀ : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hz₁ : IsAuxMildSolution N m Ω S_lin gAux1L2 τ z₁) (hz₁_init : z₁ 0 = u₀)
    (hw : IsRescaledNonlocalMildSolution N m Ω S_lin pA lam₀ a φInv fL2 s τ w)
    (hw_init : w s = u₁)
    (hz₀ : IsAuxMildSolution N m Ω S_lin gAux0L2 τ z₀) (hz₀_init : z₀ 0 = u₂) :
    ∀ t ∈ Set.Icc s (s + τ), z₁ (t - s) ≤ w t ∧ w t ≤ z₀ (t - s) := by
  have h2K : 0 ≤ 2 * K := by linarith
  have hshift_mono : ∀ g : ℝ → ℝ, (∀ y₁ y₂ : ℝ, |g y₁ - g y₂| ≤ K * |y₁ - y₂|) →
      Monotone (fun y ↦ K * y + g y) := fun g hg y₁ y₂ hy ↦ by
    have hdiff := (abs_le.mp (hg y₁ y₂)).2
    rw [abs_of_nonpos (sub_nonpos.mpr hy)] at hdiff
    linarith
  have hshift_lip : ∀ g : ℝ → ℝ, (∀ y₁ y₂ : ℝ, |g y₁ - g y₂| ≤ K * |y₁ - y₂|) →
      ∀ y₁ y₂ : ℝ, |(K * y₁ + g y₁) - (K * y₂ + g y₂)| ≤ (2 * K) * |y₁ - y₂| :=
    fun g hg y₁ y₂ ↦ by
      calc |(K * y₁ + g y₁) - (K * y₂ + g y₂)|
          = |K * (y₁ - y₂) + (g y₁ - g y₂)| := by ring_nf
        _ ≤ |K * (y₁ - y₂)| + |g y₁ - g y₂| := abs_add_le _ _
        _ ≤ K * |y₁ - y₂| + K * |y₁ - y₂| := by
            rw [abs_mul, abs_of_nonneg hK]
            exact add_le_add le_rfl (hg y₁ y₂)
        _ = (2 * K) * |y₁ - y₂| := by ring
  have hresc_ae : ∀ t (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        rescaledNonlocalReaction N m Ω pA lam₀ a φInv fL2 t u x =
          (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ *
            f x (φInv t) (wkp0ValueL2 N m Ω u x) := fun t u ↦ by
    rw [rescaledNonlocalReaction_apply]
    filter_upwards [Lp.coeFn_smul (a (ellipticForm N m Ω pA lam₀ u u) t)⁻¹ (fL2 (φInv t) u),
      hfL2 (φInv t) u] with x hsmul hfx
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hfx]
  have hlo := le_of_embedded_ae_sandwich_global hΩ hS (fun _ _ ↦ wkp0ValueL2_le_iff)
    hresc_ae (fun _ u ↦ hgAux1 u)
    (isRescaledNonlocalMildSolution_iff.mp hw)
    (isAbstractNonlocalMildSolution_iff.mp (isAbstractNonlocalMildSolution_sub_right hz₁ s))
    (by rw [sub_self, hz₁_init, hw_init]; exact hu₀₁)
    h2K (hshift_mono gAux1 hgAux1_lip) (hshift_lip gAux1 hgAux1_lip)
    (fun t ht u x hx y ↦ ⟨le_rfl, add_le_add le_rfl (hsandwich t ht u x hx y).1⟩)
  have hhi := le_of_embedded_ae_sandwich_global hΩ hS (fun _ _ ↦ wkp0ValueL2_le_iff)
    (fun _ u ↦ hgAux0 u) hresc_ae
    (isAbstractNonlocalMildSolution_iff.mp (isAbstractNonlocalMildSolution_sub_right hz₀ s))
    (isRescaledNonlocalMildSolution_iff.mp hw)
    (by rw [sub_self, hz₀_init, hw_init]; exact hu₁₂)
    h2K (hshift_mono gAux0 hgAux0_lip) (hshift_lip gAux0 hgAux0_lip)
    (fun t ht u x hx y ↦ ⟨add_le_add le_rfl (hsandwich t ht u x hx y).2, le_rfl⟩)
  exact fun t ht ↦ ⟨hlo t ht, hhi t ht⟩

/-- Unconditional two-sided comparison for globally Lipschitz bounding reactions $f_0, f_1$ on
$\mathbb{R}$ (valid for all $N > 2m$ without any $L^\infty$ bound and without sign restrictions on
$f_0, f_1$): if $0 < a_0 \le a(\langle (A + \lambda_0 I)u, u \rangle, t) \le a_1$,
$b_0 f_0(y) \le f(x, \phi^{-1}(t), y) \le b_1 f_1(y)$ for all $y \in \mathbb{R}$, and $z_1, z_0$
solve the autonomous auxiliary problems with sign-unrestricted reactions
$y \mapsto \min((b_0 / a_1) f_0(y), (b_0 / a_0) f_0(y))$ and
$y \mapsto \max((b_1 / a_1) f_1(y), (b_1 / a_0) f_1(y))$, then $u_0 \le u_1 \le u_2$ implies
$z_1(t - s) \le w(t) \le z_0(t - s)$ on $[s, s + \tau]$. -/
theorem firstTheo_of_global_lipschitz
    {N m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {S_lin : TauCeti.Semigroups.StronglyContinuousSemigroup
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))}
    (hS : S_lin.IsPositive)
    {pA : TauCeti.Wkp0 volume Ω 2 m →L[ℝ] TauCeti.Wkp0 volume Ω 2 m →L[ℝ] ℝ}
    {lam₀ a₀ a₁ b₀ b₁ s τ K : ℝ} {a : ℝ → ℝ → ℝ} {φInv f₀ f₁ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ → ℝ}
    {fL2 : ℝ → TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hfL2 : ∀ (r : ℝ) (u : TauCeti.Wkp0 volume Ω 2 m),
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        fL2 r u x = f x r (wkp0ValueL2 N m Ω u x))
    {gAux1L2 gAux0L2 : TauCeti.Wkp0 volume Ω 2 m →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))}
    (hgAux1 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux1L2 u x = min ((b₀ / a₁) * f₀ (wkp0ValueL2 N m Ω u x))
          ((b₀ / a₀) * f₀ (wkp0ValueL2 N m Ω u x)))
    (hgAux0 : ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
        gAux0L2 u x = max ((b₁ / a₁) * f₁ (wkp0ValueL2 N m Ω u x))
          ((b₁ / a₀) * f₁ (wkp0ValueL2 N m Ω u x)))
    (ha₀ : 0 < a₀)
    (ha_bounds : ∀ t ∈ Set.Icc s (s + τ), ∀ u : TauCeti.Wkp0 volume Ω 2 m,
      a₀ ≤ a (ellipticForm N m Ω pA lam₀ u u) t ∧ a (ellipticForm N m Ω pA lam₀ u u) t ≤ a₁)
    (hf_bounds : ∀ t ∈ Set.Icc s (s + τ), ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ y : ℝ,
      b₀ * f₀ y ≤ f x (φInv t) y ∧ f x (φInv t) y ≤ b₁ * f₁ y)
    (hK : 0 ≤ K)
    (hf₀_lip : ∀ y₁ y₂ : ℝ, |f₀ y₁ - f₀ y₂| ≤ K * |y₁ - y₂|)
    (hf₁_lip : ∀ y₁ y₂ : ℝ, |f₁ y₁ - f₁ y₂| ≤ K * |y₁ - y₂|)
    {u₀ u₁ u₂ : TauCeti.Wkp0 volume Ω 2 m} (hu₀₁ : u₀ ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    {z₁ w z₀ : ℝ → TauCeti.Wkp0 volume Ω 2 m}
    (hz₁ : IsAuxMildSolution N m Ω S_lin gAux1L2 τ z₁) (hz₁_init : z₁ 0 = u₀)
    (hw : IsRescaledNonlocalMildSolution N m Ω S_lin pA lam₀ a φInv fL2 s τ w)
    (hw_init : w s = u₁)
    (hz₀ : IsAuxMildSolution N m Ω S_lin gAux0L2 τ z₀) (hz₀_init : z₀ 0 = u₂) :
    ∀ t ∈ Set.Icc s (s + τ), z₁ (t - s) ≤ w t ∧ w t ≤ z₀ (t - s) := by
  let M : ℝ := max (max |b₀ / a₁| |b₀ / a₀|) (max |b₁ / a₁| |b₁ / a₀|)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMK : 0 ≤ M * K := mul_nonneg hM_nn hK
  have hmul_lip : ∀ (c : ℝ) (hc : |c| ≤ M) (g : ℝ → ℝ)
      (hg : ∀ y₁ y₂ : ℝ, |g y₁ - g y₂| ≤ K * |y₁ - y₂|) (y₁ y₂ : ℝ),
      |c * g y₁ - c * g y₂| ≤ (M * K) * |y₁ - y₂| := fun c hc g hg y₁ y₂ ↦ by
    calc |c * g y₁ - c * g y₂| = |c| * |g y₁ - g y₂| := by rw [← mul_sub, abs_mul]
      _ ≤ M * (K * |y₁ - y₂|) := mul_le_mul hc (hg y₁ y₂) (abs_nonneg _) hM_nn
      _ = (M * K) * |y₁ - y₂| := by ring
  refine firstTheo_of_global_lipschitz_aux (φInv := φInv) (f := f)
    (gAux1 := fun y ↦ min ((b₀ / a₁) * f₀ y) ((b₀ / a₀) * f₀ y))
    (gAux0 := fun y ↦ max ((b₁ / a₁) * f₁ y) ((b₁ / a₀) * f₁ y))
    hΩ hS hfL2 hgAux1 hgAux0 hMK
    (fun y₁ y₂ ↦ (abs_min_sub_min_le_max _ _ _ _).trans (max_le
      (hmul_lip (b₀ / a₁) ((le_max_left _ _).trans (le_max_left _ _)) f₀ hf₀_lip y₁ y₂)
      (hmul_lip (b₀ / a₀) ((le_max_right _ _).trans (le_max_left _ _)) f₀ hf₀_lip y₁ y₂)))
    (fun y₁ y₂ ↦ (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      (hmul_lip (b₁ / a₁) ((le_max_left _ _).trans (le_max_right _ _)) f₁ hf₁_lip y₁ y₂)
      (hmul_lip (b₁ / a₀) ((le_max_right _ _).trans (le_max_right _ _)) f₁ hf₁_lip y₁ y₂)))
    (fun t ht u x hx y ↦ rescaledReaction_pointwise_min_max_sandwich
      (φInv := φInv) (f₀ := f₀) (f₁ := f₁) (f := f) (b₀ := b₀) (b₁ := b₁)
      ha₀ (ha_bounds t ht u).1 (ha_bounds t ht u).2
      (hf_bounds t ht x hx y).1 (hf_bounds t ht x hx y).2)
    hu₀₁ hu₁₂ hz₁ hz₁_init hw hw_init hz₀ hz₀_init

end NonlocalComparison

end Papers.arxiv_2507_20257
