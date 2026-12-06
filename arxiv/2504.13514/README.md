# Torqued and Anti-Torqued Vector Fields on Hyperbolic Spaces (`arXiv:2504.13514v1`)

Lean 4 formalization of *Torqued and anti-torqued vector fields on hyperbolic spaces* by Muhittin
Evren Aydin, Adela Mihai, and Cihan Özgür (`arXiv:2504.13514v1`, 2025-06-12), verified under standard
Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero external megatheorems and
zero open-conjecture hypotheses. All results in Sections 1–3 and all local curvature, gradient,
and submersion-flow steps in Section 4 are formalized faithfully; however, the literal global
non-existence statements of Section 4 (Theorem 4.1, `torq-hyp-nonexis`, and Theorem 4.2,
`anti-hyp-nonexis`) omit properness of the conformal scalar (`IsProperMap f`, plus `n ≥ 2` in
Theorem 4.2) and are formally refuted by smooth global counterexamples on both hyperbolic models
(`## Formalization Notes`), alongside sharp repaired non-existence theorems proved under those
hypotheses.

## Formalization Notes

Source: Muhittin Evren Aydin, Adela Mihai, and Cihan Özgür, *Torqued and anti-torqued vector fields
on hyperbolic spaces*, `arXiv:2504.13514v1` (`Manuscript-Aydin-Mihai-Ozgur.tex`,
staged version dated 2025-06-12).

All results in Sections 1–3 hold as stated under the standing convention that manifolds are nonempty
(see Note 3 below for the pointwise vs. open-subset readings of properness). Below we record two
statement discrepancies in Section 4 concerning compactness of level sets on non-compact hyperbolic
space `ℍⁿ` (and the one-dimensional boundary case `n = 1` in Theorem 4.2), together with their
compiling counterexamples and sharp repairs on both canonical models `TauCeti.UpperHalfSpace E` and
`TauCeti.hyperboloid F`, followed by the Section 1 / Section 3 convention notes.

---

### 1. Theorem 4.1 (label `torq-hyp-nonexis`, `Manuscript-Aydin-Mihai-Ozgur.tex:364`, lines 364–442)

- **Compiled statement**: *"There is not a proper torqued vector field globally defined on $\mathbb{H}^n$
  with a conformal scalar $f$ that is nowhere zero."*
- **Note**: At lines 406–417, after showing $\nabla f \neq 0$ everywhere so that
  $f : \mathbb{H}^n \to \mathbb{R}$ is a smooth submersion, the proof asserts that every level set
  $\Sigma_x = f^{-1}\{f(p)\}$ is a *compact* submanifold of dimension $n - 1$, and applies the
  Escape Lemma along $f(\varphi_t(p)) = f(p) + t$ to conclude that the normalized gradient field
  $\mathcal{T} = \nabla f / \langle \nabla f, \nabla f\rangle$ is complete. Because $\mathbb{H}^n$ is
  non-compact, a smooth submersion $f : \mathbb{H}^n \to \mathbb{R}$ need not be a proper map: its
  level sets can be non-compact (e.g., horospheres or tilted horospheres diffeomorphic to
  $\mathbb{R}^{n-1}$) and its image can be a proper open interval such as $(-\infty, 0)$, allowing
  integral curves of $\mathcal{T}$ to escape to infinity in finite parameter time.
- **Explicit global counterexample (`n ≥ 2`)**: On the upper half-space model
  $\mathbb{H}^n = \{(x, t) \in E \times \mathbb{R} : t > 0\}$ with any unit vector $e_0 \in E$
  ($\dim_{\mathbb{R}} E \ge 1$, so $n = \dim \mathbb{H}^n \ge 2$), define
  $$\mathcal{V}(x, t) = e^{\langle x, e_0\rangle}\,\partial_t, \qquad
    f(x, t) = -\frac{e^{\langle x, e_0\rangle}}{t}, \qquad
    \omega = d\langle x, e_0\rangle.$$
  Then $\mathcal{V}$, $f$, and $\omega$ are smooth and nowhere zero on all of $\mathbb{H}^n$,
  $\omega(\mathcal{V}) = 0$, and $\nabla_X \mathcal{V} = f X + \omega(X)\mathcal{V}$ holds globally
  on $\mathbb{H}^n$.
  - Upper half-space counterexamples:
    `Papers.arxiv_2504_13514.isProperTorqued_torquedCounterexample`,
    `Papers.arxiv_2504_13514.exists_isProperTorqued_upperHalfSpace`, and
    `Papers.arxiv_2504_13514.exists_isProperTorqued_upperHalfSpace_real` (on `ℍ²`).
  - Hyperboloid counterexamples (transported via `horosphericalIsometry`):
    `Papers.arxiv_2504_13514.exists_isProperTorqued_hyperboloid` and
    `Papers.arxiv_2504_13514.exists_isProperTorqued_hyperboloid_fin2` (on `ℍ²`).
- **Formalization**: Assuming `IsProperMap f` (preimages of compact sets in $\mathbb{R}$ are compact in
  $\mathbb{H}^n$) guarantees both compactness of every level set $\Sigma_{x_0} = f^{-1}\{f(x_0)\}$
  and Escape-Lemma completeness of $\mathcal{T}$, so the paper's product-flow and topological
  obstruction argument rules out global proper torqued vector fields in every dimension $n \ge 1$
  (with `n = 1` ruled out unconditionally by `not_isProperTorqued_of_finrank_le_one`):
  - `Papers.arxiv_2504_13514.not_isProperTorqued_upperHalfSpace_of_isProperMap` and
    `Papers.arxiv_2504_13514.not_isTorqued_upperHalfSpace_of_isProperMap`.
  - `Papers.arxiv_2504_13514.not_isProperTorqued_hyperboloid_of_isProperMap` and
    `Papers.arxiv_2504_13514.not_isTorqued_hyperboloid_of_isProperMap`.

---

### 2. Theorem 4.2 (label `anti-hyp-nonexis`, `Manuscript-Aydin-Mihai-Ozgur.tex:448`, lines 448–476)

- **Compiled statement**: *"There is not an anti-torqued vector field globally defined on $\mathbb{H}^n$
  whose conformal scalar is non-constant and nowhere takes values $-1, 0$, or $1$."*
- **Note**:
  1. *Omitted properness of $f$ (all $n \ge 1$)*: Line 475 invokes the same level-set and
     Escape-Lemma argument as Theorem 4.1. Without `IsProperMap f`, horospherical functions $f(t)$
     solving $t f'(t) = -f(t)(1 - f(t)^2)$ produce global smooth anti-torqued vector fields on all
     of $\mathbb{H}^n$ whose conformal scalar $f$ is non-constant and takes values strictly in
     $(0, 1)$.
  2. *Dimension $n = 1$ boundary case (even when `IsProperMap f` holds)*: When $n = 1$, tangent
     spaces are one-dimensional, so for the global unit geodesic field $e_1 = -t\,\partial_t$ the
     projection $X - \langle \mathcal{V}, X\rangle \mathcal{V}$ vanishes identically and the
     Riemannian curvature tensor is zero; hence $\nabla_X e_1 = 0 = f(X - \langle e_1, X\rangle e_1)$
     holds for *every* smooth nowhere-zero scalar $f : \mathbb{H}^1 \to \mathbb{R}$, without
     forcing $\nabla f = (1 - f^2)\mathcal{V}$.
- **Explicit global counterexamples**:
  1. *All dimensions $n \ge 1$ (non-proper $f$)*: On $\mathbb{H}^n = \{(x, t) \in E \times \mathbb{R} : t > 0\}$,
     set
     $$\mathcal{V}(x, t) = -\frac{t}{\sqrt{1 + t^2}}\,\partial_t, \qquad
       f(x, t) = \frac{1}{\sqrt{1 + t^2}}.$$
     Then $\mathcal{V}$ is globally anti-torqued on $\mathbb{H}^n$, while $f$ is smooth,
     non-constant, and satisfies $0 < f(x, t) < 1$ everywhere (hence avoids $-1$, $0$, and $1$):
     - Upper half-space: `Papers.arxiv_2504_13514.isAntiTorqued_antiTorquedCounterexample`,
       `Papers.arxiv_2504_13514.exists_isAntiTorqued_nonconst_upperHalfSpace`, and
       `Papers.arxiv_2504_13514.exists_isAntiTorqued_nonconst_upperHalfSpace_real`.
     - Hyperboloid: `Papers.arxiv_2504_13514.exists_isAntiTorqued_nonconst_hyperboloid` and
       `Papers.arxiv_2504_13514.exists_isAntiTorqued_nonconst_hyperboloid_fin2`.
  2. *Dimension $n = 1$ with `IsProperMap f`*: On $\mathbb{H}^1$, set $\mathcal{V}(t) = -t\,\partial_t$
     and $f(t) = t + t^{-1} + 1 \ge 3$. Then $f$ is smooth, proper (`IsProperMap f`), non-constant,
     and nowhere takes values $-1$, $0$, or $1$, while $\mathcal{V}$ is globally anti-torqued with
     conformal scalar $f$:
     - Upper half-space: `Papers.arxiv_2504_13514.isAntiTorqued_verticalAntiTorquedField_oneDim`,
       `Papers.arxiv_2504_13514.exists_isAntiTorqued_isProperMap_upperHalfSpace_oneDim`, and
       `Papers.arxiv_2504_13514.exists_isAntiTorqued_isProperMap_upperHalfSpace_unit`.
     - Hyperboloid: `Papers.arxiv_2504_13514.exists_isAntiTorqued_isProperMap_hyperboloid_dim_one`
       and `Papers.arxiv_2504_13514.exists_isAntiTorqued_isProperMap_hyperboloid_real`.
- **Formalization**: For $n \ge 2$ (`[Nontrivial E]` on `UpperHalfSpace E`, `2 ≤ Module.finrank ℝ F`
  on `hyperboloid F`), assuming `IsProperMap f` rules out any global anti-torqued vector field whose
  conformal scalar avoids $-1$, $0$, and $1$ (indeed, properness on $\mathbb{H}^n$ automatically
  implies non-constancy via `exists_ne_of_isProperMap_upperHalfSpace` and
  `exists_ne_of_isProperMap_hyperboloid`):
  - `Papers.arxiv_2504_13514.not_isAntiTorqued_upperHalfSpace_of_isProperMap`.
  - `Papers.arxiv_2504_13514.not_isAntiTorqued_hyperboloid_of_isProperMap`.

---

### 3. Section 1, Proposition 3.2 (label `torq-nonconst`, `Manuscript-Aydin-Mihai-Ozgur.tex:85,208`), and Proposition 3.6 (label `tors-cons`, `Manuscript-Aydin-Mihai-Ozgur.tex:347`)

- **Pointwise vs. open-subset properness**: Line 85 defines *proper* torse-forming vector fields
  first as having nowhere-zero generating form $\omega$ and conformal scalar $f$, and then adds
  that there is no open subset of $M$ on which $\omega$ and $f$ are identically zero.
  `IsProperTorseForming` adopts the pointwise nowhere-zero reading (`∀ x, f x ≠ 0` and
  `∀ x, ω.1 x ≠ 0`), matching the pointwise verification in Example 3.1 (`Manuscript-Aydin-Mihai-Ozgur.tex:196–201`),
  while our constant-length characterizations also cover the weaker open-subset and existential
  readings (and non-proper torse-forming fields):
  - **Proposition 3.2 (`torq-nonconst`)**: `eq_zero_of_isTorqued_const_norm` shows that constant
    length forces `f` and `ω` to vanish identically everywhere; hence `not_const_norm_of_isProperTorqued`
    (pointwise proper), `not_const_norm_of_isTorqued_nonvanish_opens` (no nonempty open subset where
    `f` and `ω` both vanish identically), and `not_const_norm_of_isTorqued_exists_ne_zero` (merely
    `∃ x, f x ≠ 0 ∨ ω.1 x ≠ 0`) all hold.
  - **Proposition 3.6 (`tors-cons`)**: `generative_eq_of_isTorseForming_const_norm`,
    `not_linearIndependent_of_isTorseForming_const_norm`, and
    `eq_antiTorqued_of_isTorseForming_norm_eq_one` hold for arbitrary torse-forming vector fields
    of constant length without properness; `isAntiTorqued_of_isTorseForming_norm_eq_one` and
    `isAntiTorqued_of_isProperTorseForming_norm_eq_one` yield `IsAntiTorqued V f` when `f` is
    nowhere zero.
- **Explicit `[Nonempty M]` binder**: Because Lean quantifies over arbitrary manifold types
  `M : Type*` (and universal statements over `Empty` hold vacuously), `[Nonempty M]` is made
  explicit in global non-existence theorems on arbitrary manifolds (`not_const_norm_of_isProperTorqued`,
  `not_forall_norm_eq_of_isProperTorqued`, `not_const_norm_of_isTorqued_nonvanish_opens`,
  `not_isUnitGeodesic_of_isProperTorqued`, `not_isProperTorqued_of_finrank_le_one`), reflecting
  the standing differential-geometric convention that $M$ is nonempty. The pointwise/existential
  variants `not_const_norm_of_isTorqued_exists_ne_zero` and
  `not_isTorqued_of_finrank_le_one_of_exists_form_ne_zero` omit `[Nonempty M]`.

---

### Minor Proof-Display Notes (No Statement Modification Required)

- **Equation `(8)` (label `local`, lines 413–415)**: Prints $\mathcal{T}(\varphi_t(p)) = f(p) + t$ for
  the scalar flow identity $f(\varphi_t(p)) = f(p) + t$ subsequently used at lines 431–432;
  formalized as `apply_integralCurve_normalizedGradient` and `apply_globalFlow_normalizedGradient`.
- **Unnumbered curvature display in the proof of Theorem 4.2 (line 455)**: Expanding $d(-f\nu)$
  gives a coefficient $-f\,d\nu(X, Y)\mathcal{V}$ rather than $+d\nu(X, Y)\mathcal{V}$; because the
  dual 1-form $\nu$ of any anti-torqued vector field is closed (`mextDeriv_vectorFieldFlatForm_isAntiTorqued`,
  $d\nu = 0$), both expressions vanish identically (`curvatureTensor_isAntiTorqued`).
- **Dimension $n = 2$ in the curvature-to-gradient step (lines 391–404 and 464–473)**: Selecting a
  linearly independent triple $\{X, Y, \mathcal{V}\}$ requires $n \ge 3$
  (`mgradient_eq_of_isTorqued_of_three_le_finrank`,
  `mgradient_eq_of_isAntiTorqued_of_three_le_finrank`). On $\mathbb{H}^n$, `CurvatureGradient.lean`
  additionally proves $\nabla f = \mathcal{V} + f\mathcal{W}$ and $\nabla f = (1 - f^2)\mathcal{V}$
  for all $n \ge 2$ (including $\mathbb{H}^2$) by combining bounded-norm flow completeness with the
  global Riccati equation $h' = 1 - h^2$ along unit-speed integral curves of $\mathcal{V}/\|\mathcal{V}\|$.

## Source & Attribution

- **Title**: *Torqued and Anti-Torqued Vector Fields on Hyperbolic Spaces*
- **Author(s)**: Muhittin Evren Aydin, Adela Mihai, Cihan Özgür
- **Copyright**: Copyright © 2025 Muhittin Evren Aydin, Adela Mihai, Cihan Özgür (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13514 (`arXiv:2504.13514v1`, 2025-06-12); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Both terminal non-existence theorems in Section 4 are formally refuted as literally stated (under
standard Lean axioms only) and amended on both `TauCeti.UpperHalfSpace` and
`TauCeti.hyperboloid`:

- **Theorem 4.1 (`torq-hyp-nonexis`, `Manuscript-Aydin-Mihai-Ozgur.tex:364`, `arXiv:2504.13514v1`)**:
  Refuted by `Papers.arxiv_2504_13514.exists_isProperTorqued_upperHalfSpace_real` (on `ℍ²`),
  `Papers.arxiv_2504_13514.exists_isProperTorqued_upperHalfSpace` (all `n ≥ 2`),
  `Papers.arxiv_2504_13514.exists_isProperTorqued_hyperboloid_fin2` (on `ℍ²`), and
  `Papers.arxiv_2504_13514.exists_isProperTorqued_hyperboloid` (all `n ≥ 2`), logged in
  `## Formalization Notes` (Section 1). Each disproof inhabits genuine hyperbolic space directly (and
  `Papers.arxiv_2504_13514.isProperTorqued_exTorq_fin2` /
  `Papers.arxiv_2504_13514.nonempty_exTorqDomain_fin2` inhabit the open-domain setup). Adding
  `IsProperMap f` yields the sharp amended theorems for all `n ≥ 1`:
  `Papers.arxiv_2504_13514.not_isProperTorqued_upperHalfSpace_of_isProperMap` and
  `Papers.arxiv_2504_13514.not_isProperTorqued_hyperboloid_of_isProperMap`.
  Downstream results not formalized (depend on refuted `torq-hyp-nonexis`): None —
  `torq-hyp-nonexis` is a terminal theorem in Section 4; all intermediate curvature, gradient,
  submersion, and flow results and the amended theorems under `IsProperMap f` are formalized.

- **Theorem 4.2 (`anti-hyp-nonexis`, `Manuscript-Aydin-Mihai-Ozgur.tex:448`, `arXiv:2504.13514v1`)**:
  Refuted by `Papers.arxiv_2504_13514.exists_isAntiTorqued_nonconst_upperHalfSpace_real`,
  `Papers.arxiv_2504_13514.exists_isAntiTorqued_nonconst_upperHalfSpace`,
  `Papers.arxiv_2504_13514.exists_isAntiTorqued_nonconst_hyperboloid_fin2`, and
  `Papers.arxiv_2504_13514.exists_isAntiTorqued_nonconst_hyperboloid` (all `n ≥ 1`, non-proper
  `f`), together with one-dimensional proper-scalar counterexamples
  `Papers.arxiv_2504_13514.exists_isAntiTorqued_isProperMap_upperHalfSpace_unit`,
  `Papers.arxiv_2504_13514.exists_isAntiTorqued_isProperMap_upperHalfSpace_oneDim`,
  `Papers.arxiv_2504_13514.exists_isAntiTorqued_isProperMap_hyperboloid_real`, and
  `Papers.arxiv_2504_13514.exists_isAntiTorqued_isProperMap_hyperboloid_dim_one` (`n = 1` with
  `IsProperMap f`), logged in `## Formalization Notes` (Section 2). Adding `IsProperMap f` and `n ≥ 2` yields
  the sharp amended theorems `Papers.arxiv_2504_13514.not_isAntiTorqued_upperHalfSpace_of_isProperMap`
  and `Papers.arxiv_2504_13514.not_isAntiTorqued_hyperboloid_of_isProperMap`.
  Downstream results not formalized (depend on refuted `anti-hyp-nonexis`): None —
  `anti-hyp-nonexis` is the final theorem of Section 4; all upstream curvature and gradient steps
  and the amended theorems under `IsProperMap f` and `n ≥ 2` are formalized.

## Scope & Mathematical Overview

All declarations live inside `namespace Papers.arxiv_2504_13514` and are stated on canonical
Riemannian manifold carriers, including both models of real hyperbolic space studied in the paper:
the upper half-space model `TauCeti.UpperHalfSpace E` and the Lorentzian hyperboloid model
`TauCeti.hyperboloid F`.

- **Sections 1–3 (General Riemannian theory and hyperbolic examples)**:
  - Metric duality between smooth vector fields and smooth 1-forms
    (`TauCeti.Manifold.vectorFieldFlatForm`, `generative`), defining predicates for torse-forming,
    proper torse-forming, concircular, recurrent, torqued, proper torqued, anti-torqued, and unit
    geodesic vector fields, and restriction along open submanifolds (`TorseForming.lean`).
  - Constant-length characterizations on arbitrary smooth Riemannian manifolds: Proposition 3.2
    (`eq_zero_of_isTorqued_const_norm`, `not_const_norm_of_isProperTorqued`,
    `not_const_norm_of_isTorqued_nonvanish_opens`, `not_const_norm_of_isTorqued_exists_ne_zero`),
    Proposition 3.5 (`isUnitGeodesic_of_isAntiTorqued_const_norm`), the geodesic-potential remark
    (`IsTorqued.covariantDerivative_self_eq`,
    `leviCivitaConnection_self_ne_zero_of_isProperTorqued`), and Proposition 3.6
    (`generative_eq_of_isTorseForming_const_norm`,
    `generative_eq_of_isProperTorseForming_const_norm`,
    `not_linearIndependent_of_isTorseForming_const_norm`,
    `not_linearIndependent_of_isProperTorseForming_const_norm`,
    `isAntiTorqued_of_isTorseForming_norm_eq_one`,
    `isAntiTorqued_of_isProperTorseForming_norm_eq_one`).
  - Analytic Riemannian manifold structure, Lorentzian Gauss formula
    (`mvfderiv_hyperboloidAmbientTangent_eq`), concircular projected fields
    (`leviCivitaConnection_hyperboloidProjectedField`), Example 3.1 (`isProperTorqued_exTorq`,
    `isProperTorqued_exTorq_fin2`), and Example 3.4 (`isAntiTorqued_exAntitorq`,
    `isAntiTorqued_exAntitorq_fin2`) on `TauCeti.hyperboloid E` (`Hyperboloid.lean`).
  - Global orthonormal frame, Levi-Civita connection formulas, and Example 3.3
    (`isAntiTorqued_verticalAntiTorquedField`, `isUnitGeodesic_verticalAntiTorquedField`) on
    `TauCeti.UpperHalfSpace E` (`UpperHalfSpace.lean`).
- **Section 4 (Curvature identities, submersion flow, global counterexamples, and adjusted formulations)**:
  - All local and global curvature/gradient steps of Section 4 are formalized (`CurvatureGradient`,
    `SubmersionFlow`), including an extension from `n ≥ 3` (where linearly independent triples
    `{X, Y, V}` exist) to all `n ≥ 2` (`ℍ²` included) via bounded-norm vector field completeness on
    `UpperHalfSpace E` and global classification of nowhere-zero solutions to the Riccati ODE
    `h' = 1 - h²`.
  - In Section 4 (Theorems 4.1 and 4.2), the proof uses compactness of level sets `Σ_x = f⁻¹{f(p)}`
    and Escape-Lemma completeness of `T = ‖∇f‖⁻² ∇f` on the non-compact manifold `ℍⁿ` without
    assuming that the conformal scalar `f : ℍⁿ → ℝ` is a proper map (`IsProperMap f`), and omits
    `n ≥ 2` in Theorem 4.2. As documented in `## Formalization Notes`, explicit smooth global counterexamples
    exist on both `UpperHalfSpace E` and `hyperboloid F` when `f` is not proper (and for `n = 1` in
    Theorem 4.2 even when `f` is proper). Adding `IsProperMap f` (and `n ≥ 2` for Theorem 4.2)
    restores compact level sets and Escape-Lemma completeness, yielding the repaired global
    non-existence theorems on both models (`NonExistence.lean`, transported between models via the
    explicit `horosphericalIsometry`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2504_13514/TorseForming.lean` | Metric duality, torse-forming/torqued/anti-torqued definitions, Propositions 3.2, 3.5, 3.6, and open-submanifold restrictions |
| `Papers/arxiv_2504_13514/Hyperboloid.lean` | Induced Riemannian metric and Lorentzian Gauss formula on `TauCeti.hyperboloid E`, concircular projections, and Examples 3.1 and 3.4 |
| `Papers/arxiv_2504_13514/UpperHalfSpace.lean` | Global orthonormal frame and Example 3.3 on `TauCeti.UpperHalfSpace E`, plus explicit global counterexample fields for Section 4 |
| `Papers/arxiv_2504_13514/CurvatureGradient.lean` | Levi-Civita curvature expansions, closedness of dual/generating 1-forms, bounded-norm completeness, Riccati ODE lemma, and `∇f` formulas for `n ≥ 2` |
| `Papers/arxiv_2504_13514/SubmersionFlow.lean` | Submersion regularity, normalized gradient `T = ‖∇f‖⁻² ∇f`, Escape-Lemma completeness under `IsProperMap f`, product flow homeomorphism `ℝ × Σ_{x₀} ≃ₜ M`, and Euclidean complement-of-ball obstruction |
| `Papers/arxiv_2504_13514/NonExistence.lean` | Pullback invariance along Riemannian isometries, `horosphericalIsometry`, amended Theorems 4.1 and 4.2 under `IsProperMap f`, and global counterexamples on both models |
