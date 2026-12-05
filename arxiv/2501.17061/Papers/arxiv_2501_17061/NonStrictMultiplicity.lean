module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianfeng Feng, Tianqi Xiao, Yu Wang,
   Shengshi Pang, Farhan Hanif, Xiaoqi Zhou, Qi Zhao, M. S. Kim, Jinzhao Sun, "Two measurement
   bases are asymptotically informationally complete for any pure state tomography",
   arXiv:2501.17061 (v1), https://arxiv.org/abs/2501.17061v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17061.LocalTomography

import PaperLib.NumberTheory.Transcendental.ElementaryValues

/-!
# Non-Strict Informational Completeness and Transcendental Multiplicity for Multi-Qubit Schemes

This module formalizes Theorem 3 of Feng et al. (`arXiv:2501.17061v1`)
for the multi-qubit scheme `qubitTwoBases` and the two-local-basis scheme `localTwoBases`, proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using
`Real.transcendental_rat_cos_of_isAlgebraic`:

1. **Conjugate-reflected GHZ partners**: defines `ghzReflectedState`, proves measurement
   indistinguishability under `qubitTwoBases n θ`, proves transcendence
   (`¬ IsAlgebraicState`) and phase non-equivalence (`¬ GlobalPhaseEquiv`) via Lindemann–Weierstrass
   (`Real.transcendental_rat_cos_of_isAlgebraic`), and derives the exact overlap formula
   $\|\langle \psi', \psi \rangle\|^2 = 1 - 2 r_0^2 r_1^2 (1 - \cos(2\varphi - 2\Delta))$.
2. **Failure of strict informational completeness**: proves
   `not_isStrictlyInfoCompleteWrt_qubitTwoBases` and
   `not_isStrictlyInfoCompleteWrt_localTwoBases_ghz`.
3. **Uniform overlap separation across infinitely many algebraic states**: proves
   `qubitTwoBases_exists_infinite_nonStrict_with_overlap_bound` and
   `localTwoBases_exists_infinite_nonStrict_with_overlap_bound`, exhibiting $\beta > 0$ and an
   infinite family of pairwise non-phase-equivalent algebraic pure states $\psi_m \in \mathbb{P}_A$
   paired with transcendental states $\psi'_m \in \mathbb{P}_{\overline{A}}$ satisfying
   $\|\langle \psi'_m, \psi_m \rangle\| < 1 - \beta$.
4. **Exponential multiplicity under two local bases**: proves
   `localTwoBases_exists_many_nonEquiv_transcendental`, exhibiting for every $n \ge 1$ an algebraic
   $n$-qubit product state $\psi \in \mathbb{P}_A$ admitting $2^n - 1$ pairwise non-phase-equivalent
   genuinely transcendental pure states $\psi'_S \in \mathbb{P}_{\overline{A}}$ (none
   phase-equivalent to $\psi$ or to any algebraic pure state) with identical measurement outcomes
   under `localTwoBases n α`.

## Main declarations

- `Papers.arxiv_2501_17061.ghzReflectedState`: conjugate-reflected GHZ-like partner state.
- `Papers.arxiv_2501_17061.not_isStrictlyInfoCompleteWrt_qubitTwoBases`: failure of strict
  informational completeness for `qubitTwoBases n θ` ($n \ge 1$).
- `Papers.arxiv_2501_17061.not_isStrictlyInfoCompleteWrt_localTwoBases_ghz`: failure of strict
  informational completeness for `localTwoBases n α` on GHZ-like algebraic states.
- `Papers.arxiv_2501_17061.qubitTwoBases_exists_infinite_nonStrict_with_overlap_bound`:
  infinitely many algebraic states admitting transcendental duplicates with overlap $< 1 - \beta$
  for `qubitTwoBases n θ`.
- `Papers.arxiv_2501_17061.localTwoBases_exists_infinite_nonStrict_with_overlap_bound`:
  infinitely many GHZ-like algebraic states admitting genuinely transcendental duplicates with
  overlap $< 1 - \beta$ for `localTwoBases n α`.
- `Papers.arxiv_2501_17061.localTwoBases_exists_many_nonEquiv_transcendental`: exponential
  family of $2^n - 1$ non-equivalent genuinely transcendental duplicates for `localTwoBases n α`.

## Source correspondence

- `main_arxiv_r1.tex` (`arXiv:2501.17061v1`):
  - Methods (`\label{thm:many_solution}`, lines 1154–1197) and Supplementary Information §4
    (lines 2328–2384): `ghzReflectedState`, `not_isStrictlyInfoCompleteWrt_qubitTwoBases`,
    `not_isStrictlyInfoCompleteWrt_localTwoBases_ghz`,
    `qubitTwoBases_exists_infinite_nonStrict_with_overlap_bound`,
    `localTwoBases_exists_infinite_nonStrict_with_overlap_bound`,
    `localTwoBases_exists_many_nonEquiv_transcendental`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_17061

open scoped BigOperators InnerProductSpace

section MultiQubitNonStrictness

private lemma norm_eq_one_of_sq_q {H : Type*} [SeminormedAddCommGroup H] {x : H}
    (hx : ‖x‖ ^ 2 = 1) : ‖x‖ = 1 := by
  nlinarith [norm_nonneg x]

/-- Conjugate-reflected GHZ-like state
$|\psi'\rangle = r_0 |0\rangle^{\otimes n} + r_1 e^{i(-\varphi + 2\Delta)}
|1\rangle^{\otimes n}$. -/
noncomputable def ghzReflectedState (n : ℕ) (r₀ r₁ φ Δ : ℝ) : QuantumInformation.QubitSpace n :=
  ghzLikeState n r₀ r₁ (-φ + 2 * Δ)

private lemma ghzLikeState_same_stdBasis {n : ℕ} (hn : 0 < n) (r₀ r₁ φ₁ φ₂ : ℝ)
    (j : Fin n → Bool) :
    basisProb (stdBasis (Fin n → Bool)) (ghzLikeState n r₀ r₁ φ₁) j =
      basisProb (stdBasis (Fin n → Bool)) (ghzLikeState n r₀ r₁ φ₂) j := by
  simp only [basisProb_apply, stdBasis_def, EuclideanSpace.basisFun_inner]
  by_cases hj0 : j = fun _ ↦ false
  · subst hj0; rw [ghzLikeState_apply_false hn, ghzLikeState_apply_false hn]
  · by_cases hj1 : j = fun _ ↦ true
    · subst hj1; rw [ghzLikeState_apply_true hn, ghzLikeState_apply_true hn,
        norm_mul, norm_mul, mul_comm Complex.I (φ₁ : ℂ), mul_comm Complex.I (φ₂ : ℂ),
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    · rw [ghzLikeState_apply_of_ne n _ _ _ hj0 hj1, ghzLikeState_apply_of_ne n _ _ _ hj0 hj1]

private lemma ghzLikeState_secondBasis_prob {n : ℕ} (hn : 0 < n)
    (θ : (Fin n → Bool) → ℝ) (r₀ r₁ φ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) (j : Fin n → Bool) :
    basisProb (qubitSecondBasis n θ) (ghzLikeState n r₀ r₁ φ) j =
      1 / (2 ^ n : ℝ) +
        (2 / (2 ^ n : ℝ)) * ((-1 : ℝ) ^ (bitDot j (fun _ ↦ false) + bitDot j (fun _ ↦ true)) *
          r₀ * r₁ *
          Real.cos (φ - (θ (fun _ ↦ true) - θ (fun _ ↦ false)))) := by
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  let r : (Fin n → Bool) → ℝ := fun x ↦ if x = x₀ then r₀ else if x = x₁ then r₁ else 0
  let φf : (Fin n → Bool) → ℝ := fun x ↦ if x = x₁ then φ else 0
  have hxne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  have hvec : ghzLikeState n r₀ r₁ φ =
      WithLp.toLp 2 (fun x ↦ (r x : ℂ) * Complex.exp (Complex.I * (φf x : ℂ))) := by
    ext x
    by_cases hx0 : x = x₀
    · subst hx0; rw [ghzLikeState_apply_false hn]; simp [r, φf, hxne]
    · by_cases hx1 : x = x₁
      · subst hx1; rw [ghzLikeState_apply_true hn]; simp [r, φf, hxne.symm]
      · rw [ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]; simp [r, φf, hx0, hx1]
  let instLO : LinearOrder (Fin n → Bool) :=
    LinearOrder.lift' (finBoolEquivFinPow n) (finBoolEquivFinPow n).injective
  have hx0_lt_x1 : @LT.lt (Fin n → Bool) instLO.toLT x₀ x₁ := by
    change finBoolEquivFinPow n x₀ < finBoolEquivFinPow n x₁
    rw [finBoolEquivFinPow_false]
    have hne0 : finBoolEquivFinPow n x₁ ≠ 0 := fun h0 ↦
      hxne ((finBoolEquivFinPow n).injective ((finBoolEquivFinPow_false n).trans h0.symm))
    exact Fin.pos_iff_ne_zero.mpr hne0
  have hr_nn : ∀ x, 0 ≤ r x := fun x ↦ by dsimp [r]; split_ifs <;> linarith
  have hsum_r : ∑ x : Fin n → Bool, r x ^ 2 = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
      ← Finset.add_sum_erase (Finset.univ.erase x₀) _
        (Finset.mem_erase.mpr ⟨hxne.symm, Finset.mem_univ x₁⟩)]
    have hz : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, r x ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx1 := (Finset.mem_erase.mp hx).1
        have hx0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [r, hx0, hx1]
    rw [hz, add_zero]
    simp only [r, ite_true, hxne.symm, ite_false]
    linarith [hsum]
  rw [hvec, basisProb_qubitSecondBasis_polar n instLO θ r φf hr_nn hsum_r j]
  have hsum_eq :
      ∑ p ∈ qubitOrderedPairs instLO Finset.univ,
        (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) * r p.1 * r p.2 *
          Real.cos (φf p.1 - φf p.2 - (θ p.1 - θ p.2)) =
      (-1 : ℝ) ^ (bitDot j x₀ + bitDot j x₁) * r₀ * r₁ *
        Real.cos (φ - (θ x₁ - θ x₀)) := by
    have hsingle : ∀ p ∈ qubitOrderedPairs instLO Finset.univ, p ≠ (x₀, x₁) →
        (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) * r p.1 * r p.2 *
          Real.cos (φf p.1 - φf p.2 - (θ p.1 - θ p.2)) = 0 := by
      intro p hp hne
      have hlt : @LT.lt (Fin n → Bool) instLO.toLT p.1 p.2 :=
        ((mem_qubitOrderedPairs_iff instLO Finset.univ p).mp hp).2.2
      have hp_ne : p.1 ≠ p.2 := @ne_of_lt _ instLO.toPreorder _ _ hlt
      have hr0 : r p.1 * r p.2 = 0 := by
        by_cases h1 : p.1 = x₀
        · have h2 : p.2 ≠ x₁ := fun h2 ↦ hne (Prod.ext h1 h2)
          have h20 : p.2 ≠ x₀ := fun h20 ↦ hp_ne (h1.trans h20.symm)
          simp [r, h1, h20, h2]
        · by_cases h1' : p.1 = x₁
          · by_cases h2 : p.2 = x₀
            · exact False.elim (@lt_asymm _ instLO.toPreorder _ _ hx0_lt_x1 (h1' ▸ h2 ▸ hlt))
            · have h2' : p.2 ≠ x₁ := fun h2' ↦ hp_ne (h1'.trans h2'.symm)
              simp [r, h1', h2, h2']
          · simp [r, h1, h1']
      calc (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) * r p.1 * r p.2 *
            Real.cos (φf p.1 - φf p.2 - (θ p.1 - θ p.2))
        _ = (-1 : ℝ) ^ (bitDot j p.1 + bitDot j p.2) * (r p.1 * r p.2) *
              Real.cos (φf p.1 - φf p.2 - (θ p.1 - θ p.2)) := by ring
        _ = 0 := by rw [hr0, mul_zero, zero_mul]
    rw [Finset.sum_eq_single (x₀, x₁) hsingle]
    · have hr01 : r x₀ * r x₁ = r₀ * r₁ := by simp [r, hxne.symm]
      have hφ01 : φf x₀ - φf x₁ = -φ := by simp [φf, hxne]
      rw [mul_assoc ((-1 : ℝ) ^ (bitDot j x₀ + bitDot j x₁)) (r x₀) (r x₁), hr01]
      change (-1 : ℝ) ^ (bitDot j x₀ + bitDot j x₁) * (r₀ * r₁) *
          Real.cos (φf x₀ - φf x₁ - (θ x₀ - θ x₁)) =
        (-1 : ℝ) ^ (bitDot j x₀ + bitDot j x₁) * r₀ * r₁ * Real.cos (φ - (θ x₁ - θ x₀))
      rw [hφ01, ← Real.cos_neg]
      have harg : -( -φ - (θ x₀ - θ x₁)) = φ - (θ x₁ - θ x₀) := by ring
      rw [harg]
      ring
    · intro hmem
      exact False.elim (hmem ((mem_qubitOrderedPairs_iff instLO Finset.univ (x₀, x₁)).mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, hx0_lt_x1⟩))
  rw [hsum_eq]

private lemma ghzReflectedState_same_outcomes {n : ℕ} (hn : 0 < n) (θ : (Fin n → Bool) → ℝ)
    (r₀ r₁ φ : ℝ) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) :
    SameMeasurementOutcomes (qubitTwoBases n θ) (ghzLikeState n r₀ r₁ φ)
      (ghzReflectedState n r₀ r₁ φ (θ (fun _ ↦ true) - θ (fun _ ↦ false))) := by
  intro k j
  fin_cases k
  · exact ghzLikeState_same_stdBasis hn r₀ r₁ φ _ j
  · change basisProb (qubitSecondBasis n θ) (ghzLikeState n r₀ r₁ φ) j =
      basisProb (qubitSecondBasis n θ)
        (ghzReflectedState n r₀ r₁ φ (θ (fun _ ↦ true) - θ (fun _ ↦ false))) j
    rw [ghzReflectedState, ghzLikeState_secondBasis_prob hn θ r₀ r₁ φ hr₀ hr₁ hsum j,
      ghzLikeState_secondBasis_prob hn θ r₀ r₁
        (-φ + 2 * (θ (fun _ ↦ true) - θ (fun _ ↦ false))) hr₀ hr₁ hsum j]
    have hcos : Real.cos (-φ + 2 * (θ (fun _ ↦ true) - θ (fun _ ↦ false)) -
        (θ (fun _ ↦ true) - θ (fun _ ↦ false))) =
        Real.cos (φ - (θ (fun _ ↦ true) - θ (fun _ ↦ false))) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos]

private lemma ghzReflectedState_transcendental {n : ℕ} (hn : 0 < n) (r₀ r₁ φ Δ : ℝ)
    (hr₁ : r₁ ≠ 0) (hcos_alg : IsAlgebraic ℚ (Real.cos φ))
    (hsin_alg : IsAlgebraic ℚ (Real.sin φ)) (hΔ_alg : IsAlgebraic ℚ Δ) (hΔ_ne : Δ ≠ 0) :
    ¬ IsAlgebraicState (ghzReflectedState n r₀ r₁ φ Δ) := by
  intro halg
  have halg1 := halg (fun _ ↦ true)
  rw [ghzReflectedState, ghzLikeState_apply_true hn] at halg1
  have hr₁C : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁
  have hr₁_alg : IsAlgebraic ℚ (r₁ : ℂ) := by
    have := isAlgebraic_norm_of_isAlgebraic halg1
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs] at this
    rcases abs_cases r₁ with ⟨habs, _⟩ | ⟨habs, _⟩
    · exact (habs ▸ this).algebraMap (A := ℂ)
    · exact ((neg_neg r₁ ▸ (habs ▸ this).neg).algebraMap (A := ℂ))
  have hexp_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ))) := by
    have heq : Complex.exp (Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ)) =
        ((r₁ : ℂ) * Complex.exp (Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ))) * (r₁ : ℂ)⁻¹ := by
      rw [mul_comm (r₁ : ℂ), mul_assoc, mul_inv_cancel₀ hr₁C, mul_one]
    exact heq ▸ halg1.mul hr₁_alg.inv
  have hcos_p_alg : IsAlgebraic ℚ (Real.cos (-φ + 2 * Δ)) := by
    have hre := (isAlgebraic_iff_re_im.mp hexp_alg).1
    have hre_eq : (Complex.exp (Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ))).re =
        Real.cos (-φ + 2 * Δ) := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    exact hre_eq ▸ hre
  have hsin_p_alg : IsAlgebraic ℚ (Real.sin (-φ + 2 * Δ)) := by
    have him := (isAlgebraic_iff_re_im.mp hexp_alg).2
    have him_eq : (Complex.exp (Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ))).im =
        Real.sin (-φ + 2 * Δ) := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    exact him_eq ▸ him
  have hcos_2Δ : Real.cos (2 * Δ) =
      Real.cos (-φ + 2 * Δ) * Real.cos φ - Real.sin (-φ + 2 * Δ) * Real.sin φ := by
    have hadd : 2 * Δ = (-φ + 2 * Δ) + φ := by ring
    conv_lhs => rw [hadd, Real.cos_add]
  have hcos_2Δ_alg : IsAlgebraic ℚ (Real.cos (2 * Δ)) :=
    hcos_2Δ ▸ (hcos_p_alg.mul hcos_alg).sub (hsin_p_alg.mul hsin_alg)
  have h2Δ_alg : IsAlgebraic ℚ (2 * Δ) := (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul hΔ_alg
  have h2Δ_ne : 2 * Δ ≠ 0 := mul_ne_zero two_ne_zero hΔ_ne
  exact Real.transcendental_rat_cos_of_isAlgebraic h2Δ_ne h2Δ_alg hcos_2Δ_alg

private lemma ghzReflectedState_inner_norm_sq {n : ℕ} (hn : 0 < n) (r₀ r₁ φ Δ : ℝ)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) :
    ‖⟪ghzReflectedState n r₀ r₁ φ Δ, ghzLikeState n r₀ r₁ φ⟫_ℂ‖ ^ 2 =
      1 - 2 * r₀ ^ 2 * r₁ ^ 2 * (1 - Real.cos (2 * φ - 2 * Δ)) := by
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hxne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  have hsum_2 : (∑ x : Fin n → Bool,
      ⟪(ghzReflectedState n r₀ r₁ φ Δ).ofLp x, (ghzLikeState n r₀ r₁ φ).ofLp x⟫_ℂ) =
      ⟪(ghzReflectedState n r₀ r₁ φ Δ).ofLp x₀, (ghzLikeState n r₀ r₁ φ).ofLp x₀⟫_ℂ +
        ⟪(ghzReflectedState n r₀ r₁ φ Δ).ofLp x₁, (ghzLikeState n r₀ r₁ φ).ofLp x₁⟫_ℂ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
      ← Finset.add_sum_erase (Finset.univ.erase x₀) _
        (Finset.mem_erase.mpr ⟨hxne.symm, Finset.mem_univ x₁⟩)]
    have hzero : ∑ x ∈ (Finset.univ.erase x₀).erase x₁,
        ⟪(ghzReflectedState n r₀ r₁ φ Δ).ofLp x, (ghzLikeState n r₀ r₁ φ).ofLp x⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x ≠ x₁ := (Finset.mem_erase.mp hx).1
      have hx0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      rw [ghzReflectedState, ghzLikeState_apply_of_ne n _ _ _ hx0 hx1,
        ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]
      simp
    rw [hzero, add_zero]
  have hinner : ⟪ghzReflectedState n r₀ r₁ φ Δ, ghzLikeState n r₀ r₁ φ⟫_ℂ =
      ((r₀ ^ 2 : ℝ) : ℂ) +
        ((r₁ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * φ - 2 * Δ : ℝ) : ℂ)) := by
    rw [PiLp.inner_apply, hsum_2]
    change (ghzLikeState n r₀ r₁ φ).ofLp x₀ *
        starRingEnd ℂ ((ghzLikeState n r₀ r₁ (-φ + 2 * Δ)).ofLp x₀) +
      (ghzLikeState n r₀ r₁ φ).ofLp x₁ *
        starRingEnd ℂ ((ghzLikeState n r₀ r₁ (-φ + 2 * Δ)).ofLp x₁) = _
    rw [ghzLikeState_apply_false hn, ghzLikeState_apply_false hn,
      ghzLikeState_apply_true hn, ghzLikeState_apply_true hn,
      Complex.conj_ofReal, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hstar : Complex.exp (-(Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (φ : ℂ)) =
        Complex.exp (Complex.I * ((2 * φ - 2 * Δ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hconj_arg : starRingEnd ℂ (Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ)) =
        -(Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ)) := by
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hconj_arg]
    calc (r₀ : ℂ) * (r₀ : ℂ) +
          (r₁ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
            ((r₁ : ℂ) * Complex.exp (-(Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ))))
      _ = ((r₀ ^ 2 : ℝ) : ℂ) + ((r₁ ^ 2 : ℝ) : ℂ) *
            (Complex.exp (-(Complex.I * ((-φ + 2 * Δ : ℝ) : ℂ))) *
              Complex.exp (Complex.I * (φ : ℂ))) := by push_cast; ring
      _ = ((r₀ ^ 2 : ℝ) : ℂ) +
            ((r₁ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * φ - 2 * Δ : ℝ) : ℂ)) := by
          rw [hstar]
  rw [hinner, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hexp_eq : Complex.exp (Complex.I * ((2 * φ - 2 * Δ : ℝ) : ℂ)) =
      (Real.cos (2 * φ - 2 * Δ) : ℂ) + (Real.sin (2 * φ - 2 * Δ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hexp_eq]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im, mul_zero, zero_mul,
    mul_one, sub_zero, add_zero, zero_add]
  have h1 : (r₀ ^ 2 + r₁ ^ 2) ^ 2 = 1 := by rw [hsum, one_pow]
  have h2 := Real.cos_sq_add_sin_sq (2 * φ - 2 * Δ)
  have h3 : (r₀ ^ 2 + r₁ ^ 2 * Real.cos (2 * φ - 2 * Δ)) ^ 2 +
      (r₁ ^ 2 * Real.sin (2 * φ - 2 * Δ)) ^ 2 =
      1 - 2 * r₀ ^ 2 * r₁ ^ 2 * (1 - Real.cos (2 * φ - 2 * Δ)) := by
    calc (r₀ ^ 2 + r₁ ^ 2 * Real.cos (2 * φ - 2 * Δ)) ^ 2 +
          (r₁ ^ 2 * Real.sin (2 * φ - 2 * Δ)) ^ 2
      _ = r₀ ^ 4 + 2 * r₀ ^ 2 * r₁ ^ 2 * Real.cos (2 * φ - 2 * Δ) +
            r₁ ^ 4 * (Real.cos (2 * φ - 2 * Δ) ^ 2 + Real.sin (2 * φ - 2 * Δ) ^ 2) := by ring
      _ = r₀ ^ 4 + 2 * r₀ ^ 2 * r₁ ^ 2 * Real.cos (2 * φ - 2 * Δ) + r₁ ^ 4 * 1 := by rw [h2]
      _ = (r₀ ^ 2 + r₁ ^ 2) ^ 2 - 2 * r₀ ^ 2 * r₁ ^ 2 * (1 - Real.cos (2 * φ - 2 * Δ)) := by ring
      _ = 1 - 2 * r₀ ^ 2 * r₁ ^ 2 * (1 - Real.cos (2 * φ - 2 * Δ)) := by rw [h1]
  nlinarith [h3]

private lemma sum_ghzLike_erase_two_eq_zero {n : ℕ} (r₀ r₁ φ : ℝ) :
    ∑ x ∈ (Finset.univ.erase (fun _ : Fin n ↦ false)).erase (fun _ : Fin n ↦ true),
      ‖(ghzLikeState n r₀ r₁ φ).ofLp x‖ ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hx1 : x ≠ fun _ ↦ true := (Finset.mem_erase.mp hx).1
  have hx0 : x ≠ fun _ ↦ false := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
  rw [ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]
  simp

private lemma ghzLikeState_norm_sq {n : ℕ} (hn : 0 < n) (r₀ r₁ φ : ℝ) :
    ‖ghzLikeState n r₀ r₁ φ‖ ^ 2 = r₀ ^ 2 + r₁ ^ 2 := by
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hxne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
    ← Finset.add_sum_erase (Finset.univ.erase x₀) _
      (Finset.mem_erase.mpr ⟨hxne.symm, Finset.mem_univ x₁⟩),
    sum_ghzLike_erase_two_eq_zero, add_zero,
    ghzLikeState_apply_false hn, ghzLikeState_apply_true hn]
  simp [Real.norm_eq_abs, sq_abs, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]

private lemma ghzReflectedState_not_globalPhaseEquiv {n : ℕ} (hn : 0 < n) (r₀ r₁ φ Δ : ℝ)
    (hr₀ : r₀ ≠ 0) (hr₁ : r₁ ≠ 0) (hcos_lt : Real.cos (2 * φ - 2 * Δ) < 1) :
    ¬ GlobalPhaseEquiv (ghzLikeState n r₀ r₁ φ) (ghzReflectedState n r₀ r₁ φ Δ) := by
  intro heq
  have hsum_pos : 0 < r₀ ^ 2 + r₁ ^ 2 := by positivity
  obtain ⟨α, hα⟩ := (globalPhaseEquiv_def _ _).mp heq
  have hnorm_eq : ‖⟪ghzReflectedState n r₀ r₁ φ Δ, ghzLikeState n r₀ r₁ φ⟫_ℂ‖ =
      ‖ghzLikeState n r₀ r₁ φ‖ ^ 2 := by
    rw [hα, inner_smul_left, norm_mul, mul_comm Complex.I _, Complex.norm_conj,
      Complex.norm_exp_ofReal_mul_I, one_mul, inner_self_eq_norm_sq_to_K]
    simp
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hxne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  have hnorm_sq : ‖ghzLikeState n r₀ r₁ φ‖ ^ 2 = r₀ ^ 2 + r₁ ^ 2 :=
    ghzLikeState_norm_sq hn r₀ r₁ φ
  let a := r₀ / Real.sqrt (r₀ ^ 2 + r₁ ^ 2)
  let b := r₁ / Real.sqrt (r₀ ^ 2 + r₁ ^ 2)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    dsimp [a, b]; rw [div_pow, div_pow, Real.sq_sqrt hsum_pos.le, ← add_div, div_self hsum_pos.ne']
  have hscale :
      ‖⟪ghzReflectedState n r₀ r₁ φ Δ, ghzLikeState n r₀ r₁ φ⟫_ℂ‖ ^ 2 =
        (r₀ ^ 2 + r₁ ^ 2) ^ 2 *
          ‖⟪ghzReflectedState n a b φ Δ, ghzLikeState n a b φ⟫_ℂ‖ ^ 2 := by
    have ha_ne : Real.sqrt (r₀ ^ 2 + r₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
    have hinner_scale :
        ⟪ghzReflectedState n r₀ r₁ φ Δ, ghzLikeState n r₀ r₁ φ⟫_ℂ =
          ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) *
            ⟪ghzReflectedState n a b φ Δ, ghzLikeState n a b φ⟫_ℂ := by
      have hsplit : ∀ (u v : QuantumInformation.QubitSpace n)
          (h01 : ∀ x, x ≠ x₀ → x ≠ x₁ → u.ofLp x = 0 ∧ v.ofLp x = 0),
          ⟪u, v⟫_ℂ = ⟪u.ofLp x₀, v.ofLp x₀⟫_ℂ + ⟪u.ofLp x₁, v.ofLp x₁⟫_ℂ := by
        intro u v h01
        rw [PiLp.inner_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
          ← Finset.add_sum_erase (Finset.univ.erase x₀) _
            (Finset.mem_erase.mpr ⟨hxne.symm, Finset.mem_univ x₁⟩)]
        have hz : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, ⟪u.ofLp x, v.ofLp x⟫_ℂ = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx1 : x ≠ x₁ := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [(h01 x hx0 hx1).1, (h01 x hx0 hx1).2]
        rw [hz, add_zero]
      rw [hsplit (ghzReflectedState n r₀ r₁ φ Δ) (ghzLikeState n r₀ r₁ φ)
          (fun x hx0 hx1 ↦ ⟨ghzLikeState_apply_of_ne n _ _ _ hx0 hx1,
            ghzLikeState_apply_of_ne n _ _ _ hx0 hx1⟩),
        hsplit (ghzReflectedState n a b φ Δ) (ghzLikeState n a b φ)
          (fun x hx0 hx1 ↦ ⟨ghzLikeState_apply_of_ne n _ _ _ hx0 hx1,
            ghzLikeState_apply_of_ne n _ _ _ hx0 hx1⟩)]
      change (ghzLikeState n r₀ r₁ φ).ofLp x₀ *
            starRingEnd ℂ ((ghzLikeState n r₀ r₁ (-φ + 2 * Δ)).ofLp x₀) +
          (ghzLikeState n r₀ r₁ φ).ofLp x₁ *
            starRingEnd ℂ ((ghzLikeState n r₀ r₁ (-φ + 2 * Δ)).ofLp x₁) =
        ((r₀ ^ 2 + r₁ ^ 2 : ℝ) : ℂ) *
          ((ghzLikeState n a b φ).ofLp x₀ *
            starRingEnd ℂ ((ghzLikeState n a b (-φ + 2 * Δ)).ofLp x₀) +
          (ghzLikeState n a b φ).ofLp x₁ *
            starRingEnd ℂ ((ghzLikeState n a b (-φ + 2 * Δ)).ofLp x₁))
      rw [ghzLikeState_apply_false hn, ghzLikeState_apply_false hn,
        ghzLikeState_apply_true hn, ghzLikeState_apply_true hn,
        ghzLikeState_apply_false hn, ghzLikeState_apply_false hn,
        ghzLikeState_apply_true hn, ghzLikeState_apply_true hn]
      simp only [a, b, map_mul, Complex.conj_ofReal]
      push_cast; field_simp [ha_ne]
      have hsq_C : ((Real.sqrt (r₀ ^ 2 + r₁ ^ 2) : ℝ) : ℂ) ^ 2 = (r₀ : ℂ) ^ 2 + (r₁ : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt hsum_pos.le]; push_cast; ring
      rw [hsq_C]
    rw [hinner_scale, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hsum_pos.le]
  rw [hnorm_eq, hnorm_sq, ghzReflectedState_inner_norm_sq hn a b φ Δ hab] at hscale
  have ha_ne : a ≠ 0 := div_ne_zero hr₀ (Real.sqrt_pos.mpr hsum_pos).ne'
  have hb_ne : b ≠ 0 := div_ne_zero hr₁ (Real.sqrt_pos.mpr hsum_pos).ne'
  have hlt_one : 1 - 2 * a ^ 2 * b ^ 2 * (1 - Real.cos (2 * φ - 2 * Δ)) < 1 := by
    have h1 : 0 < 1 - Real.cos (2 * φ - 2 * Δ) := sub_pos.mpr hcos_lt
    have hpos : 0 < 2 * a ^ 2 * b ^ 2 * (1 - Real.cos (2 * φ - 2 * Δ)) := by positivity
    linarith
  nlinarith [sq_pos_of_pos hsum_pos]

/-- **Failure of Strict Informational Completeness for `qubitTwoBases`**: for every $n \ge 1$ and
non-degenerate phase assignment $\theta$, `qubitTwoBases n θ` is not strictly informationally
complete on $\mathbb{P}_A$ relative to $\mathbb{P}$. -/
theorem not_isStrictlyInfoCompleteWrt_qubitTwoBases (n : ℕ) [NeZero n]
    (θ : (Fin n → Bool) → ℝ) (hθ : NonDegeneratePairwiseAngles θ) :
    ¬ IsStrictlyInfoCompleteWrt (qubitTwoBases n θ) (algebraicPureStates (Fin n → Bool))
      (pureStates (Fin n → Bool)) := by
  intro hstrict
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hxne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  obtain ⟨hθ_alg, hθ_ne, _⟩ := (nonDegeneratePairwiseAngles_iff θ).mp hθ
  let Δ : ℝ := θ x₁ - θ x₀
  have hΔ_alg : IsAlgebraic ℚ Δ := (hθ_alg x₁).sub (hθ_alg x₀)
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr (hθ_ne x₁ x₀ hxne.symm)
  let ψ := ghzLikeState n (3 / 5) (4 / 5) 0
  let ψ' := ghzReflectedState n (3 / 5) (4 / 5) 0 Δ
  have hψ_alg : ψ ∈ algebraicPureStates (Fin n → Bool) := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [QuantumInformation.isNormalizedState_iff]
      apply norm_eq_one_of_sq_q
      rw [ghzLikeState_norm_sq hn]
      norm_num
    · by_cases hx0 : x = x₀
      · subst hx0; rw [ghzLikeState_apply_false hn]
        refine isAlgebraic_iff_re_im.mpr ⟨?_, by simp [isAlgebraic_zero]⟩
        rw [Complex.ofReal_re, show (3 / 5 : ℝ) = ((3 / 5 : ℚ) : ℝ) by norm_num]
        exact isAlgebraic_ratCast ℚ (3 / 5)
      · by_cases hx1 : x = x₁
        · subst hx1; rw [ghzLikeState_apply_true hn]
          rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
          refine isAlgebraic_iff_re_im.mpr ⟨?_, by simp [isAlgebraic_zero]⟩
          rw [Complex.ofReal_re, show (4 / 5 : ℝ) = ((4 / 5 : ℚ) : ℝ) by norm_num]
          exact isAlgebraic_ratCast ℚ (4 / 5)
        · rw [ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]; exact isAlgebraic_zero
  have hψ'_pure : ψ' ∈ pureStates (Fin n → Bool) := by
    rw [mem_pureStates_iff, isPureState_iff]
    apply norm_eq_one_of_sq_q
    have hsum_prob :
        ∑ j : Fin n → Bool, basisProb (stdBasis (Fin n → Bool)) ψ' j =
          ∑ j : Fin n → Bool, basisProb (stdBasis (Fin n → Bool)) ψ j :=
      Finset.sum_congr rfl fun j _ ↦
        (ghzReflectedState_same_outcomes hn θ (3 / 5) (4 / 5) 0 (by norm_num) (by norm_num)
          (by norm_num) 0 j).symm
    rw [sum_basisProb_eq_norm_sq, sum_basisProb_eq_norm_sq, hψ_alg.1.norm_eq_one, one_pow]
      at hsum_prob
    exact hsum_prob
  have heq := hstrict ψ hψ_alg ψ' hψ'_pure
    (ghzReflectedState_same_outcomes hn θ (3 / 5) (4 / 5) 0 (by norm_num) (by norm_num)
      (by norm_num))
  have hcos_lt : Real.cos (2 * 0 - 2 * Δ) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ ?_
    have h1' : Real.cos (2 * Δ) = 1 := by
      rw [← Real.cos_neg]; convert h1 using 2; ring
    exact Real.transcendental_rat_cos_of_isAlgebraic (mul_ne_zero two_ne_zero hΔ_ne)
      ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul hΔ_alg) (h1' ▸ isAlgebraic_one)
  exact ghzReflectedState_not_globalPhaseEquiv hn (3 / 5) (4 / 5) 0 Δ
    (by norm_num) (by norm_num) hcos_lt heq

/-- **Failure of Strict Informational Completeness for `localTwoBases`**: for every $n \ge 1$ and
$\alpha : \mathrm{Fin}\,n \to \mathbb{R}$ with nonzero algebraic total phase $\sum_j \alpha_j$,
`localTwoBases n α` is not strictly informationally complete on GHZ-like algebraic states
relative to $\mathbb{P}$. -/
theorem not_isStrictlyInfoCompleteWrt_localTwoBases_ghz (n : ℕ) [NeZero n]
    (α : Fin n → ℝ) (hα_alg : IsAlgebraic ℚ (∑ j : Fin n, α j))
    (hα_ne : ∑ j : Fin n, α j ≠ 0) :
    ¬ IsStrictlyInfoCompleteWrt (localTwoBases n α) (ghzLikeAlgebraicStates n)
      (pureStates (Fin n → Bool)) := by
  intro hstrict
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hxne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  let Δ : ℝ := ∑ j : Fin n, α j
  have hΔ_eq : localInducedAngles α x₁ - localInducedAngles α x₀ = Δ := by
    simp [localInducedAngles_apply, x₁, x₀, Δ]
  let ψ := ghzLikeState n (3 / 5) (4 / 5) 0
  let ψ' := ghzReflectedState n (3 / 5) (4 / 5) 0 Δ
  have hψ_ghz : ψ ∈ ghzLikeAlgebraicStates n := by
    refine ⟨⟨?_, fun x ↦ ?_⟩, isGHZLikeState_ghzLikeState n (3 / 5) (4 / 5) 0⟩
    · rw [QuantumInformation.isNormalizedState_iff]
      apply norm_eq_one_of_sq_q
      rw [ghzLikeState_norm_sq hn]
      norm_num
    · by_cases hx0 : x = x₀
      · subst hx0; rw [ghzLikeState_apply_false hn]
        refine isAlgebraic_iff_re_im.mpr ⟨?_, by simp [isAlgebraic_zero]⟩
        rw [Complex.ofReal_re, show (3 / 5 : ℝ) = ((3 / 5 : ℚ) : ℝ) by norm_num]
        exact isAlgebraic_ratCast ℚ (3 / 5)
      · by_cases hx1 : x = x₁
        · subst hx1; rw [ghzLikeState_apply_true hn]
          rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
          refine isAlgebraic_iff_re_im.mpr ⟨?_, by simp [isAlgebraic_zero]⟩
          rw [Complex.ofReal_re, show (4 / 5 : ℝ) = ((4 / 5 : ℚ) : ℝ) by norm_num]
          exact isAlgebraic_ratCast ℚ (4 / 5)
        · rw [ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]; exact isAlgebraic_zero
  have hsame : SameMeasurementOutcomes (localTwoBases n α) ψ ψ' := by
    intro k j
    have h0 := ghzReflectedState_same_outcomes hn (localInducedAngles α) (3 / 5) (4 / 5) 0
      (by norm_num) (by norm_num) (by norm_num) k j
    rw [hΔ_eq] at h0
    fin_cases k
    · exact h0
    · rw [localTwoBases_eq_qubitTwoBases]
      exact h0
  have hψ'_pure : ψ' ∈ pureStates (Fin n → Bool) := by
    rw [mem_pureStates_iff, isPureState_iff]
    apply norm_eq_one_of_sq_q
    have hsum_prob :
        ∑ j : Fin n → Bool, basisProb (stdBasis (Fin n → Bool)) ψ' j =
          ∑ j : Fin n → Bool, basisProb (stdBasis (Fin n → Bool)) ψ j :=
      Finset.sum_congr rfl fun j _ ↦ (hsame 0 j).symm
    rw [sum_basisProb_eq_norm_sq, sum_basisProb_eq_norm_sq, hψ_ghz.1.1.norm_eq_one, one_pow]
      at hsum_prob
    exact hsum_prob
  have heq := hstrict ψ hψ_ghz ψ' hψ'_pure hsame
  have hcos_lt : Real.cos (2 * 0 - 2 * Δ) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ ?_
    have h1' : Real.cos (2 * Δ) = 1 := by
      rw [← Real.cos_neg]; convert h1 using 2; ring
    exact Real.transcendental_rat_cos_of_isAlgebraic (mul_ne_zero two_ne_zero hα_ne)
      ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul hα_alg) (h1' ▸ isAlgebraic_one)
  exact ghzReflectedState_not_globalPhaseEquiv hn (3 / 5) (4 / 5) 0 Δ
    (by norm_num) (by norm_num) hcos_lt heq

/-- Rational parameter sequence $t_m = \frac{1}{3} + \frac{1}{3(m + 4)} \in (\frac{1}{3},
\frac{5}{12}]$ used to generate infinitely many pairwise non-equivalent algebraic pure states
with uniformly bounded overlap against their transcendental reflected partners. -/
def pythRatParam (m : ℕ) : ℚ :=
  1 / 3 + 1 / (3 * ((m : ℚ) + 4))

/-- Uniform interval bounds $\frac{1}{3} < t_m \le \frac{5}{12}$ for `pythRatParam`. -/
lemma pythRatParam_bounds (m : ℕ) :
    (1 / 3 : ℝ) < (pythRatParam m : ℝ) ∧ (pythRatParam m : ℝ) ≤ 5 / 12 := by
  have hm : (4 : ℝ) ≤ (m : ℝ) + 4 := by linarith
  have hpos : (0 : ℝ) < 3 * ((m : ℝ) + 4) := by positivity
  simp only [pythRatParam, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_natCast]
  refine ⟨by linarith [div_pos (one_pos : (0 : ℝ) < 1) hpos], ?_⟩
  have hle : (1 : ℝ) / (3 * ((m : ℝ) + 4)) ≤ 1 / 12 := by
    rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  linarith

/-- Injectivity of the rational parameter sequence `pythRatParam`. -/
lemma pythRatParam_injective : Function.Injective pythRatParam := by
  intro m₁ m₂ h
  simp only [pythRatParam] at h
  have h1 : (3 * ((m₁ : ℚ) + 4))⁻¹ = (3 * ((m₂ : ℚ) + 4))⁻¹ := by
    have hsub : (1 : ℚ) / (3 * ((m₁ : ℚ) + 4)) = (1 : ℚ) / (3 * ((m₂ : ℚ) + 4)) := by linarith
    simpa [one_div] using hsub
  have h2 : (3 : ℚ) * ((m₁ : ℚ) + 4) = 3 * ((m₂ : ℚ) + 4) := inv_injective h1
  exact Nat.cast_injective (by linarith : (m₁ : ℚ) = (m₂ : ℚ))

private def pythCosRat (t : ℚ) : ℚ := (1 - t ^ 2) / (1 + t ^ 2)
private def pythSinRat (t : ℚ) : ℚ := (2 * t) / (1 + t ^ 2)

private lemma pythCosSinRat_sq (t : ℚ) : pythCosRat t ^ 2 + pythSinRat t ^ 2 = 1 := by
  have hd : (1 : ℚ) + t ^ 2 ≠ 0 := by positivity
  simp only [pythCosRat, pythSinRat]
  field_simp [hd]; ring

private lemma qubitTwoBases_exists_infinite_nonStrict_of_diff (n : ℕ) [NeZero n]
    (θ : (Fin n → Bool) → ℝ)
    (hΔ_alg : IsAlgebraic ℚ (θ (fun _ ↦ true) - θ (fun _ ↦ false)))
    (hΔ_ne : θ (fun _ ↦ true) - θ (fun _ ↦ false) ≠ 0) :
    ∃ (β : ℝ) (ψ ψ' : ℕ → QuantumInformation.QubitSpace n),
      0 < β ∧
      (∀ m, ψ m ∈ ghzLikeAlgebraicStates n) ∧
      (∀ m, ψ' m ∈ transcendentalPureStates (Fin n → Bool)) ∧
      (∀ m, ∀ φ ∈ algebraicPureStates (Fin n → Bool), ¬ GlobalPhaseEquiv φ (ψ' m)) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ¬ GlobalPhaseEquiv (ψ m₁) (ψ m₂)) ∧
      (∀ m, SameMeasurementOutcomes (qubitTwoBases n θ) (ψ m) (ψ' m)) ∧
      (∀ m, ‖⟪ψ' m, ψ m⟫_ℂ‖ < 1 - β) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hxne : x₀ ≠ x₁ := fun h ↦ Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  let Δ : ℝ := θ x₁ - θ x₀
  have hcos_lt : Real.cos (2 * Δ) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 ↦ ?_
    exact Real.transcendental_rat_cos_of_isAlgebraic (mul_ne_zero two_ne_zero hΔ_ne)
      ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul hΔ_alg) (h1 ▸ isAlgebraic_one)
  let r₀ : ℕ → ℝ := fun m ↦ (pythCosRat (pythRatParam m) : ℝ)
  let r₁ : ℕ → ℝ := fun m ↦ (pythSinRat (pythRatParam m) : ℝ)
  let ψ : ℕ → QuantumInformation.QubitSpace n := fun m ↦ ghzLikeState n (r₀ m) (r₁ m) 0
  let ψ' : ℕ → QuantumInformation.QubitSpace n := fun m ↦ ghzReflectedState n (r₀ m) (r₁ m) 0 Δ
  have hr₀_bounds : ∀ m, (95 / 169 : ℝ) < r₀ m ∧ r₀ m ≤ 1 := fun m ↦ by
    obtain ⟨hlt, hle⟩ := pythRatParam_bounds m
    have hd_pos : (0 : ℝ) < 1 + (pythRatParam m : ℝ) ^ 2 := by positivity
    have hnum : (1 - (5 / 12 : ℝ) ^ 2) ≤ 1 - (pythRatParam m : ℝ) ^ 2 := by nlinarith
    have hden : 1 + (pythRatParam m : ℝ) ^ 2 ≤ 1 + (5 / 12 : ℝ) ^ 2 := by nlinarith
    have hq1 : (95 / 169 : ℝ) * (1 + (5 / 12 : ℝ) ^ 2) < 1 - (5 / 12 : ℝ) ^ 2 := by norm_num
    have hr₀_eq : r₀ m = (1 - (pythRatParam m : ℝ) ^ 2) / (1 + (pythRatParam m : ℝ) ^ 2) := by
      dsimp [r₀, pythCosRat]; push_cast; rfl
    rw [hr₀_eq]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hd_pos]; nlinarith [hnum, hden, hq1]
    · rw [div_le_one hd_pos]; nlinarith [sq_nonneg (pythRatParam m : ℝ)]
  have hr₁_bounds : ∀ m, (96 / 169 : ℝ) ≤ r₁ m := fun m ↦ by
    obtain ⟨hlt, hle⟩ := pythRatParam_bounds m
    have hd_pos : (0 : ℝ) < 1 + (pythRatParam m : ℝ) ^ 2 := by positivity
    have hden : 1 + (pythRatParam m : ℝ) ^ 2 ≤ 1 + (5 / 12 : ℝ) ^ 2 := by nlinarith
    have hq1 : (96 / 169 : ℝ) * (1 + (5 / 12 : ℝ) ^ 2) ≤ 2 * (1 / 3 : ℝ) := by norm_num
    have hr₁_eq : r₁ m = (2 * (pythRatParam m : ℝ)) / (1 + (pythRatParam m : ℝ) ^ 2) := by
      dsimp [r₁, pythSinRat]; push_cast; rfl
    rw [hr₁_eq, le_div_iff₀ hd_pos]
    nlinarith [hlt, hden, hq1]
  have hsum_sq : ∀ m, r₀ m ^ 2 + r₁ m ^ 2 = 1 := fun m ↦ by
    have hq := congr_arg (Rat.cast (K := ℝ)) (pythCosSinRat_sq (pythRatParam m))
    simpa [r₀, r₁] using hq
  let c : ℝ := 2 * (95 / 169) ^ 2 * (96 / 169) ^ 2 * (1 - Real.cos (2 * Δ))
  have hc_pos : 0 < c := by have h1 := sub_pos.mpr hcos_lt; positivity
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    have hcos_ge : -1 ≤ Real.cos (2 * Δ) := Real.neg_one_le_cos _
    have h2 : 1 - Real.cos (2 * Δ) ≤ 2 := by linarith
    have hval : 2 * (95 / 169 : ℝ) ^ 2 * (96 / 169 : ℝ) ^ 2 * 2 ≤ 1 := by norm_num
    nlinarith [hval, h2]
  let β : ℝ := 1 - Real.sqrt (1 - c)
  have hβ_pos : 0 < β := by
    dsimp [β]
    have hlt : Real.sqrt (1 - c) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    linarith
  refine ⟨β, ψ, ψ', hβ_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    refine ⟨⟨?_, fun x ↦ ?_⟩, isGHZLikeState_ghzLikeState n (r₀ m) (r₁ m) 0⟩
    · rw [QuantumInformation.isNormalizedState_iff]
      apply norm_eq_one_of_sq_q
      rw [ghzLikeState_norm_sq hn]
      exact hsum_sq m
    · by_cases hx0 : x = x₀
      · subst hx0; rw [ghzLikeState_apply_false hn]
        exact isAlgebraic_iff_re_im.mpr
          ⟨by rw [Complex.ofReal_re]; exact isAlgebraic_ratCast ℚ (pythCosRat (pythRatParam m)),
           by simp [isAlgebraic_zero]⟩
      · by_cases hx1 : x = x₁
        · subst hx1; rw [ghzLikeState_apply_true hn]
          rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
          exact isAlgebraic_iff_re_im.mpr
            ⟨by rw [Complex.ofReal_re]; exact isAlgebraic_ratCast ℚ (pythSinRat (pythRatParam m)),
             by simp [isAlgebraic_zero]⟩
        · rw [ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]; exact isAlgebraic_zero
  · intro m
    have hsame_m := ghzReflectedState_same_outcomes hn θ (r₀ m) (r₁ m) 0
      (by linarith [(hr₀_bounds m).1]) (by linarith [hr₁_bounds m]) (hsum_sq m)
    refine ⟨?_, ?_⟩
    · rw [QuantumInformation.isNormalizedState_iff]
      apply norm_eq_one_of_sq_q
      have hsum_prob :
          ∑ j : Fin n → Bool, basisProb (stdBasis (Fin n → Bool)) (ψ' m) j =
            ∑ j : Fin n → Bool, basisProb (stdBasis (Fin n → Bool)) (ψ m) j :=
        Finset.sum_congr rfl fun j _ ↦ (hsame_m 0 j).symm
      have hψ_norm : ‖ψ m‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀),
          ← Finset.add_sum_erase (Finset.univ.erase x₀) _
            (Finset.mem_erase.mpr ⟨hxne.symm, Finset.mem_univ x₁⟩)]
        have hzero : ∑ x ∈ (Finset.univ.erase x₀).erase x₁, ‖(ψ m).ofLp x‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hx1 : x ≠ x₁ := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ x₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          rw [ghzLikeState_apply_of_ne n _ _ _ hx0 hx1]; simp
        rw [hzero, add_zero, ghzLikeState_apply_false hn, ghzLikeState_apply_true hn]
        simpa [Real.norm_eq_abs, sq_abs] using hsum_sq m
      rw [sum_basisProb_eq_norm_sq, sum_basisProb_eq_norm_sq, hψ_norm] at hsum_prob
      exact hsum_prob
    · exact ghzReflectedState_transcendental hn (r₀ m) (r₁ m) 0 Δ
        (by linarith [hr₁_bounds m])
        (by simp [isAlgebraic_one]) (by simp [isAlgebraic_zero]) hΔ_alg hΔ_ne
  · intro m φ hφ heq
    obtain ⟨γ, hγ⟩ := (globalPhaseEquiv_def φ (ψ' m)).mp heq
    have h0_eq := congr_fun (congrArg WithLp.ofLp hγ) x₀
    have h1_eq := congr_fun (congrArg WithLp.ofLp hγ) x₁
    simp only [PiLp.smul_apply, smul_eq_mul, ψ', ghzReflectedState] at h0_eq h1_eq
    have h0_val : (ghzLikeState n (r₀ m) (r₁ m) (-0 + 2 * Δ)).ofLp x₀ = ((r₀ m : ℝ) : ℂ) :=
      ghzLikeState_apply_false hn _ _ _
    have h1_val : (ghzLikeState n (r₀ m) (r₁ m) (-0 + 2 * Δ)).ofLp x₁ =
        ((r₁ m : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) := by
      simpa [neg_zero, zero_add] using ghzLikeState_apply_true hn (r₀ m) (r₁ m) (-0 + 2 * Δ)
    rw [h0_val] at h0_eq
    rw [h1_val] at h1_eq
    have hr0_ne : ((r₀ m : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [(hr₀_bounds m).1])
    have hr1_ne : ((r₁ m : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [hr₁_bounds m])
    have hexp_ne : Complex.exp (Complex.I * (γ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hratio : ((r₁ m : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) /
        ((r₀ m : ℝ) : ℂ) = φ.ofLp x₁ / φ.ofLp x₀ := by
      rw [h1_eq, h0_eq, mul_div_mul_left _ _ hexp_ne]
    have hexp_eq : Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ)) =
        (((pythCosRat (pythRatParam m) / pythSinRat (pythRatParam m) : ℚ) : ℂ)) *
          (φ.ofLp x₁ / φ.ofLp x₀) := by
      rw [← hratio]
      have hcast : ((pythCosRat (pythRatParam m) / pythSinRat (pythRatParam m) : ℚ) : ℂ) =
          ((r₀ m : ℝ) : ℂ) / ((r₁ m : ℝ) : ℂ) := by
        dsimp [r₀, r₁]; push_cast; rfl
      rw [hcast]; field_simp [hr0_ne, hr1_ne]
    have hexp_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ))) := by
      rw [hexp_eq]
      exact (isAlgebraic_ratCast ℚ _).mul ((hφ.2 x₁).mul (hφ.2 x₀).inv)
    have hcos_alg := (isAlgebraic_iff_re_im.mp hexp_alg).1
    have hre_eq : (Complex.exp (Complex.I * ((2 * Δ : ℝ) : ℂ))).re = Real.cos (2 * Δ) := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    exact Real.transcendental_rat_cos_of_isAlgebraic (mul_ne_zero two_ne_zero hΔ_ne)
      ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul hΔ_alg) (hre_eq ▸ hcos_alg)
  · intro m₁ m₂ hm heq
    have hx0 := basisProb_eq_of_globalPhaseEquiv (stdBasis (Fin n → Bool)) heq x₀
    rw [basisProb_apply, basisProb_apply, stdBasis_def, EuclideanSpace.basisFun_inner,
      EuclideanSpace.basisFun_inner, ghzLikeState_apply_false hn,
      ghzLikeState_apply_false hn] at hx0
    have hr_sq : r₀ m₁ ^ 2 = r₀ m₂ ^ 2 := by simpa [Real.norm_eq_abs, sq_abs] using hx0
    have hr_eq : r₀ m₁ = r₀ m₂ :=
      (sq_eq_sq₀ (by linarith [(hr₀_bounds m₁).1]) (by linarith [(hr₀_bounds m₂).1])).mp hr_sq
    have hq_eq : pythCosRat (pythRatParam m₁) = pythCosRat (pythRatParam m₂) :=
      Rat.cast_injective hr_eq
    have ht1_nn : (0 : ℚ) ≤ pythRatParam m₁ := by
      exact_mod_cast (by linarith [(pythRatParam_bounds m₁).1] : (0 : ℝ) ≤ pythRatParam m₁)
    have ht2_nn : (0 : ℚ) ≤ pythRatParam m₂ := by
      exact_mod_cast (by linarith [(pythRatParam_bounds m₂).1] : (0 : ℝ) ≤ pythRatParam m₂)
    have hsq_eq : pythRatParam m₁ ^ 2 = pythRatParam m₂ ^ 2 := by
      have hd1 : (1 : ℚ) + pythRatParam m₁ ^ 2 ≠ 0 := by positivity
      have hd2 : (1 : ℚ) + pythRatParam m₂ ^ 2 ≠ 0 := by positivity
      simp only [pythCosRat] at hq_eq
      rw [div_eq_div_iff hd1 hd2] at hq_eq
      linarith
    exact hm (pythRatParam_injective ((sq_eq_sq₀ ht1_nn ht2_nn).mp hsq_eq))
  · intro m
    exact ghzReflectedState_same_outcomes hn θ (r₀ m) (r₁ m) 0
      (by linarith [(hr₀_bounds m).1]) (by linarith [hr₁_bounds m]) (hsum_sq m)
  · intro m
    have hsq_ip := ghzReflectedState_inner_norm_sq hn (r₀ m) (r₁ m) 0 Δ (hsum_sq m)
    have hcos_eq : Real.cos (2 * 0 - 2 * Δ) = Real.cos (2 * Δ) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos_eq] at hsq_ip
    have h1 : 0 < 1 - Real.cos (2 * Δ) := sub_pos.mpr hcos_lt
    have hr0_sq : (95 / 169 : ℝ) ^ 2 < r₀ m ^ 2 :=
      sq_lt_sq' (by linarith [(hr₀_bounds m).1]) (hr₀_bounds m).1
    have hr1_sq : (96 / 169 : ℝ) ^ 2 ≤ r₁ m ^ 2 := by have := hr₁_bounds m; nlinarith
    have hprod_gt : 2 * (95 / 169 : ℝ) ^ 2 * (96 / 169 : ℝ) ^ 2 < 2 * r₀ m ^ 2 * r₁ m ^ 2 := by
      nlinarith [hr0_sq, hr1_sq]
    have hsub_gt : c < 2 * r₀ m ^ 2 * r₁ m ^ 2 * (1 - Real.cos (2 * Δ)) := by
      dsimp [c]; exact mul_lt_mul_of_pos_right hprod_gt h1
    have hsq_lt : ‖⟪ψ' m, ψ m⟫_ℂ‖ ^ 2 < 1 - c := by linarith [hsq_ip]
    have hsqrt : ‖⟪ψ' m, ψ m⟫_ℂ‖ < Real.sqrt (1 - c) :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
        (by rw [Real.sq_sqrt (by linarith [hc_le_one])]; exact hsq_lt)
    dsimp [β]; linarith

/-- **Theorem 3 (Part 2) for `qubitTwoBases`**: for every $n \ge 1$ and non-degenerate angle
assignment $\theta$, there exist $\beta > 0$ and infinitely many pairwise non-phase-equivalent
algebraic pure states $\psi_m \in \mathbb{P}_A$ each paired with a transcendental pure state
$\psi'_m \in \mathbb{P}_{\overline{A}}$ having identical measurement outcomes under
`qubitTwoBases n θ` and overlap $\|\langle \psi'_m, \psi_m \rangle\| < 1 - \beta$. -/
theorem qubitTwoBases_exists_infinite_nonStrict_with_overlap_bound (n : ℕ) [NeZero n]
    (θ : (Fin n → Bool) → ℝ) (hθ : NonDegeneratePairwiseAngles θ) :
    ∃ (β : ℝ) (ψ ψ' : ℕ → QuantumInformation.QubitSpace n),
      0 < β ∧
      (∀ m, ψ m ∈ algebraicPureStates (Fin n → Bool)) ∧
      (∀ m, ψ' m ∈ transcendentalPureStates (Fin n → Bool)) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ¬ GlobalPhaseEquiv (ψ m₁) (ψ m₂)) ∧
      (∀ m, SameMeasurementOutcomes (qubitTwoBases n θ) (ψ m) (ψ' m)) ∧
      (∀ m, ‖⟪ψ' m, ψ m⟫_ℂ‖ < 1 - β) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hxne : (fun _ : Fin n ↦ false) ≠ (fun _ : Fin n ↦ true) := fun h ↦
    Bool.false_ne_true (congr_fun h ⟨0, hn⟩)
  obtain ⟨hθ_alg, hθ_ne, _⟩ := (nonDegeneratePairwiseAngles_iff θ).mp hθ
  obtain ⟨β, ψ, ψ', hβ, hghz, htr, _, hneq, hsame, hov⟩ :=
    qubitTwoBases_exists_infinite_nonStrict_of_diff n θ
      ((hθ_alg _).sub (hθ_alg _)) (sub_ne_zero.mpr (hθ_ne _ _ hxne.symm))
  exact ⟨β, ψ, ψ', hβ, fun m ↦ (hghz m).1, htr, hneq, hsame, hov⟩

/-- **Theorem 3 (Part 2) for `localTwoBases`**: for every $n \ge 1$ and local angle assignment
$\alpha : \mathrm{Fin}\,n \to \mathbb{R}$ with nonzero algebraic total phase $\sum_j \alpha_j$,
there exist $\beta > 0$ and infinitely many pairwise non-phase-equivalent GHZ-like algebraic pure
states $\psi_m$ each paired with a genuinely transcendental pure state $\psi'_m \in
\mathbb{P}_{\overline{A}}$ (not phase-equivalent to any algebraic pure state) having identical
measurement outcomes under `localTwoBases n α` and overlap
$\|\langle \psi'_m, \psi_m \rangle\| < 1 - \beta$. -/
theorem localTwoBases_exists_infinite_nonStrict_with_overlap_bound (n : ℕ) [NeZero n]
    (α : Fin n → ℝ) (hα_alg : IsAlgebraic ℚ (∑ j : Fin n, α j))
    (hα_ne : ∑ j : Fin n, α j ≠ 0) :
    ∃ (β : ℝ) (ψ ψ' : ℕ → QuantumInformation.QubitSpace n),
      0 < β ∧
      (∀ m, ψ m ∈ ghzLikeAlgebraicStates n) ∧
      (∀ m, ψ' m ∈ transcendentalPureStates (Fin n → Bool)) ∧
      (∀ m, ∀ φ ∈ algebraicPureStates (Fin n → Bool), ¬ GlobalPhaseEquiv φ (ψ' m)) ∧
      (∀ m₁ m₂, m₁ ≠ m₂ → ¬ GlobalPhaseEquiv (ψ m₁) (ψ m₂)) ∧
      (∀ m, SameMeasurementOutcomes (localTwoBases n α) (ψ m) (ψ' m)) ∧
      (∀ m, ‖⟪ψ' m, ψ m⟫_ℂ‖ < 1 - β) := by
  have hdiff : localInducedAngles α (fun _ ↦ true) - localInducedAngles α (fun _ ↦ false) =
      ∑ j : Fin n, α j := by
    simp [localInducedAngles_apply]
  obtain ⟨β, ψ, ψ', hβ, hghz, htr, hnotalg, hneq, hsame, hov⟩ :=
    qubitTwoBases_exists_infinite_nonStrict_of_diff n (localInducedAngles α)
      (hdiff ▸ hα_alg) (hdiff ▸ hα_ne)
  exact ⟨β, ψ, ψ', hβ, hghz, htr, hnotalg, hneq,
    fun m ↦ by simpa [localTwoBases_eq_qubitTwoBases] using hsame m, hov⟩

private noncomputable def productQubitState (n : ℕ) (r₀ r₁ : ℝ) (φ : Fin n → ℝ) :
    QuantumInformation.QubitSpace n :=
  WithLp.toLp 2 (fun x : Fin n → Bool ↦
    ∏ i : Fin n, if x i then ((r₁ : ℂ) * Complex.exp (Complex.I * (φ i : ℂ))) else (r₀ : ℂ))

private lemma productQubitState_isNormalized {n : ℕ} (r₀ r₁ : ℝ) (φ : Fin n → ℝ)
    (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) :
    QuantumInformation.IsNormalizedState (productQubitState n r₀ r₁ φ) := by
  rw [QuantumInformation.isNormalizedState_iff]
  apply norm_eq_one_of_sq_q
  rw [EuclideanSpace.norm_sq_eq]
  have hnorm_prod : ∀ x : Fin n → Bool,
      ‖(productQubitState n r₀ r₁ φ).ofLp x‖ ^ 2 =
        ∏ i : Fin n, if x i then r₁ ^ 2 else r₀ ^ 2 := fun x ↦ by
    simp only [productQubitState, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> simp [Real.norm_eq_abs, sq_abs, mul_comm Complex.I _,
      Complex.norm_exp_ofReal_mul_I]
  simp_rw [hnorm_prod]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b then r₁ ^ 2 else r₀ ^ 2)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.sum_bool,
    Bool.false_eq_true, ite_true, ite_false]
  rw [add_comm, hsum, one_pow]

private lemma localSecondBasis_productQubitState (n : ℕ) (α : Fin n → ℝ)
    (r₀ r₁ : ℝ) (hsum : r₀ ^ 2 + r₁ ^ 2 = 1) (φ : Fin n → ℝ) (j : Fin n → Bool) :
    basisProb (localSecondBasis n α) (productQubitState n r₀ r₁ φ) j =
      ∏ i : Fin n, (1 / 2 + (if j i then (-1 : ℝ) else 1) * r₀ * r₁ * Real.cos (φ i - α i)) := by
  have hprob_eq : basisProb (localSecondBasis n α) (productQubitState n r₀ r₁ φ) j =
      ‖⟪stdBasis (Fin n → Bool) j,
        (localSecondUnitary n α).symm (productQubitState n r₀ r₁ φ)⟫_ℂ‖ ^ 2 :=
    basisProb_unitaryBasis _ _ _ _
  have hsymm : (localSecondUnitary n α).symm (productQubitState n r₀ r₁ φ) =
      hadamardTensorEquiv n
        (localPhaseTensorEquiv n (fun i ↦ -α i) (productQubitState n r₀ r₁ φ)) := rfl
  have hphase : localPhaseTensorEquiv n (fun i ↦ -α i) (productQubitState n r₀ r₁ φ) =
      productQubitState n r₀ r₁ (fun i ↦ φ i - α i) := by
    ext x
    change (localPhaseTensorLinearMap n (fun i ↦ -α i) (productQubitState n r₀ r₁ φ)).ofLp x = _
    rw [localPhaseTensorLinearMap_eq_diagPhaseLinearMap, diagPhaseLinearMap_apply]
    simp only [productQubitState, localInducedAngles_apply]
    have hexp_prod :
        Complex.exp (Complex.I * ((∑ p : Fin n, if x p then -α p else 0 : ℝ) : ℂ)) =
          ∏ p : Fin n, if x p then Complex.exp (-(Complex.I * (α p : ℂ))) else 1 := by
      push_cast; rw [Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      cases x p <;> simp
    rw [hexp_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    cases x p
    · simp
    · simp only [ite_true]
      have hexp : Complex.exp (-(Complex.I * (α p : ℂ))) * Complex.exp (Complex.I * (φ p : ℂ)) =
          Complex.exp (Complex.I * ((φ p - α p : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (-(Complex.I * (α p : ℂ))) *
            ((r₁ : ℂ) * Complex.exp (Complex.I * (φ p : ℂ)))
        _ = (r₁ : ℂ) * (Complex.exp (-(Complex.I * (α p : ℂ))) *
              Complex.exp (Complex.I * (φ p : ℂ))) := by ring
        _ = (r₁ : ℂ) * Complex.exp (Complex.I * ((φ p - α p : ℝ) : ℂ)) := by rw [hexp]
  have hhad :
      (hadamardTensorEquiv n (productQubitState n r₀ r₁ (fun i ↦ φ i - α i))).ofLp j =
        ((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ) *
          ∏ i : Fin n,
            ((r₀ : ℂ) + (if j i then (-1 : ℂ) else 1) *
              ((r₁ : ℂ) * Complex.exp (Complex.I * ((φ i - α i : ℝ) : ℂ)))) := by
    rw [hadamardTensorEquiv_apply, hadamardTensorLinearMap_apply]
    congr 1
    let g : Fin n → Bool → ℂ := fun i b ↦
      (if j i && b then (-1 : ℂ) else 1) *
        (if b then (r₁ : ℂ) * Complex.exp (Complex.I * ((φ i - α i : ℝ) : ℂ)) else (r₀ : ℂ))
    have hterm : ∀ y : Fin n → Bool,
        ((-1 : ℂ) ^ bitDot j y) * (productQubitState n r₀ r₁ (fun i ↦ φ i - α i)).ofLp y =
          ∏ i : Fin n, g i (y i) := fun y ↦ by
      have hpow : (-1 : ℂ) ^ bitDot j y = ∏ i : Fin n, if j i && y i then (-1 : ℂ) else 1 := by
        rw [bitDot_apply]
        have h1 : ∀ s : Finset (Fin n),
            (-1 : ℂ) ^ (∑ i ∈ s, if j i && y i then 1 else 0) =
              ∏ i ∈ s, if j i && y i then (-1 : ℂ) else 1 := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, pow_add, ih, Finset.prod_insert ha]
            congr 1; split_ifs <;> simp
        exact h1 Finset.univ
      rw [hpow, productQubitState, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum g]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    cases hj : j i <;> simp [g, hj, add_comm]
  rw [hprob_eq, hsymm, hphase, stdBasis_def, EuclideanSpace.basisFun_inner, hhad, norm_mul,
    mul_pow]
  have hpref : ‖((Real.sqrt (2 ^ n : ℝ) : ℝ)⁻¹ : ℂ)‖ ^ 2 = 1 / (2 ^ n : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity), one_div]
  have h2n : (1 / (2 ^ n : ℝ)) = ∏ _i : Fin n, (1 / 2 : ℝ) := by simp [one_div]
  rw [hpref, h2n, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hexp : Complex.exp (Complex.I * ((φ i - α i : ℝ) : ℂ)) =
      (Real.cos (φ i - α i) : ℂ) + (Real.sin (φ i - α i) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hnorm_fac :
      ‖(r₀ : ℂ) + (if j i then (-1 : ℂ) else 1) *
        ((r₁ : ℂ) * Complex.exp (Complex.I * ((φ i - α i : ℝ) : ℂ)))‖ ^ 2 =
      r₀ ^ 2 + r₁ ^ 2 + 2 * (if j i then (-1 : ℝ) else 1) * r₀ * r₁ * Real.cos (φ i - α i) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hexp]
    cases hj : j i
    · simp only [Bool.false_eq_true, ite_false, one_mul, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]
      nlinarith [Real.cos_sq_add_sin_sq (φ i - α i)]
    · simp only [ite_true, neg_mul, one_mul, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      nlinarith [Real.cos_sq_add_sin_sq (φ i - α i)]
  rw [hnorm_fac, hsum]
  ring

private lemma isAlgebraic_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsAlgebraic ℚ (f i)) : IsAlgebraic ℚ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isAlgebraic_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Theorem 3 (Part 1, Exponential Multiplicity for `localTwoBases`)**: for every $n \ge 1$ and
nonzero algebraic local angles $\alpha : \mathrm{Fin}\,n \to \mathbb{R}$, there exists an
algebraic pure state $\psi \in \mathbb{P}_A$ admitting $2^n - 1$ pairwise non-phase-equivalent
genuinely transcendental pure states $\psi'_S \in \mathbb{P}_{\overline{A}}$ (indexed by nonempty
subsets $S \subseteq \mathrm{Fin}\,n$) — none phase-equivalent to $\psi$ or to any algebraic pure
state — with identical measurement outcomes under `localTwoBases n α`. -/
theorem localTwoBases_exists_many_nonEquiv_transcendental (n : ℕ) [NeZero n] (α : Fin n → ℝ)
    (hα_alg : ∀ i, IsAlgebraic ℚ (α i)) (hα_ne : ∀ i, α i ≠ 0) :
    ∃ (ψ : QuantumInformation.QubitSpace n)
      (ψ' : {S : Finset (Fin n) // S.Nonempty} → QuantumInformation.QubitSpace n),
      Nonempty {S : Finset (Fin n) // S.Nonempty} ∧
      ψ ∈ algebraicPureStates (Fin n → Bool) ∧
      (∀ S, ψ' S ∈ transcendentalPureStates (Fin n → Bool)) ∧
      (∀ S, ¬ GlobalPhaseEquiv ψ (ψ' S)) ∧
      (∀ S, ∀ φ ∈ algebraicPureStates (Fin n → Bool), ¬ GlobalPhaseEquiv φ (ψ' S)) ∧
      (∀ S₁ S₂, S₁ ≠ S₂ → ¬ GlobalPhaseEquiv (ψ' S₁) (ψ' S₂)) ∧
      (∀ S, SameMeasurementOutcomes (localTwoBases n α) ψ (ψ' S)) := by
  let ψ := productQubitState n (3 / 5) (4 / 5) (fun _ ↦ 0)
  let φS : {S : Finset (Fin n) // S.Nonempty} → Fin n → ℝ := fun S i ↦
    if i ∈ S.1 then 2 * α i else 0
  let ψ' : {S : Finset (Fin n) // S.Nonempty} → QuantumInformation.QubitSpace n := fun S ↦
    productQubitState n (3 / 5) (4 / 5) (φS S)
  have hsum : (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 := by norm_num
  have hcos_ne_one : ∀ i : Fin n, Real.cos (2 * α i) ≠ 1 := fun i h1 ↦
    Real.transcendental_rat_cos_of_isAlgebraic (mul_ne_zero two_ne_zero (hα_ne i))
      ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul (hα_alg i)) (h1 ▸ isAlgebraic_one)
  have hψ_alg : ψ ∈ algebraicPureStates (Fin n → Bool) := by
    refine ⟨productQubitState_isNormalized (3 / 5) (4 / 5) _ hsum, fun x ↦ ?_⟩
    simp only [ψ, productQubitState]
    refine isAlgebraic_prod Finset.univ _ fun i _ ↦ ?_
    cases hx : x i
    · simp only [Bool.false_eq_true, ite_false]
      refine isAlgebraic_iff_re_im.mpr ⟨?_, by simp [isAlgebraic_zero]⟩
      rw [Complex.ofReal_re, show (3 / 5 : ℝ) = ((3 / 5 : ℚ) : ℝ) by norm_num]
      exact isAlgebraic_ratCast ℚ (3 / 5)
    · simp only [ite_true, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      refine isAlgebraic_iff_re_im.mpr ⟨?_, by simp [isAlgebraic_zero]⟩
      rw [Complex.ofReal_re, show (4 / 5 : ℝ) = ((4 / 5 : ℚ) : ℝ) by norm_num]
      exact isAlgebraic_ratCast ℚ (4 / 5)
  have hnot_equiv_alg : ∀ S, ∀ φ ∈ algebraicPureStates (Fin n → Bool),
      ¬ GlobalPhaseEquiv φ (ψ' S) := by
    intro S φ hφ heq
    obtain ⟨γ, hγ⟩ := (globalPhaseEquiv_def φ (ψ' S)).mp heq
    obtain ⟨i₀, hi₀⟩ := S.2
    have hval0 : (ψ' S).ofLp (fun _ ↦ false) = ∏ _i : Fin n, ((3 / 5 : ℝ) : ℂ) := by
      simp [ψ', productQubitState]
    have hval1 : (ψ' S).ofLp (oneHotBitstring i₀) =
        ∏ i : Fin n, if i = i₀ then
          ((4 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * α i₀ : ℝ) : ℂ))
        else ((3 / 5 : ℝ) : ℂ) := by
      simp only [ψ', productQubitState, oneHotBitstring_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [φS, hi₀]
      · simp [hi]
    have hdiv : ((ψ' S).ofLp (oneHotBitstring i₀)) / ((ψ' S).ofLp (fun _ ↦ false)) =
        ((4 / 3 : ℚ) : ℂ) * Complex.exp (Complex.I * ((2 * α i₀ : ℝ) : ℂ)) := by
      rw [hval1, hval0, ← Finset.prod_div_distrib, ← Finset.mul_prod_erase Finset.univ _
        (Finset.mem_univ i₀)]
      have hrest : (∏ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then ((4 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * α i₀ : ℝ) : ℂ))
            else ((3 / 5 : ℝ) : ℂ)) / ((3 / 5 : ℝ) : ℂ)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        simp only [Finset.mem_erase.mp hi |>.1, ite_false]
        exact div_self (by norm_num)
      rw [hrest, mul_one]
      simp only [ite_true]
      push_cast; ring
    have h0_eq := congr_fun (congrArg WithLp.ofLp hγ) (fun _ ↦ false)
    have h1_eq := congr_fun (congrArg WithLp.ofLp hγ) (oneHotBitstring i₀)
    simp only [PiLp.smul_apply, smul_eq_mul] at h0_eq h1_eq
    have hratio_eq : ((ψ' S).ofLp (oneHotBitstring i₀)) / ((ψ' S).ofLp (fun _ ↦ false)) =
        φ.ofLp (oneHotBitstring i₀) / φ.ofLp (fun _ ↦ false) := by
      rw [h1_eq, h0_eq, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    have hratio_alg : IsAlgebraic ℚ (Complex.exp (Complex.I * ((2 * α i₀ : ℝ) : ℂ))) := by
      have hq : Complex.exp (Complex.I * ((2 * α i₀ : ℝ) : ℂ)) =
          ((3 / 4 : ℚ) : ℂ) * (φ.ofLp (oneHotBitstring i₀) / φ.ofLp (fun _ ↦ false)) := by
        rw [← hratio_eq, hdiv]; push_cast; ring
      exact hq ▸ (isAlgebraic_ratCast ℚ (3 / 4)).mul
        ((hφ.2 (oneHotBitstring i₀)).mul (hφ.2 (fun _ ↦ false)).inv)
    have hcos_alg := (isAlgebraic_iff_re_im.mp hratio_alg).1
    have hre_eq : (Complex.exp (Complex.I * ((2 * α i₀ : ℝ) : ℂ))).re = Real.cos (2 * α i₀) := by
      rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    exact Real.transcendental_rat_cos_of_isAlgebraic (mul_ne_zero two_ne_zero (hα_ne i₀))
      ((isAlgebraic_natCast (R := ℚ) (A := ℝ) 2).mul (hα_alg i₀)) (hre_eq ▸ hcos_alg)
  have hne_idx : Nonempty {S : Finset (Fin n) // S.Nonempty} :=
    ⟨⟨{⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩}, Finset.singleton_nonempty _⟩⟩
  refine ⟨ψ, ψ', hne_idx, hψ_alg, ?_, fun S ↦ hnot_equiv_alg S ψ hψ_alg, hnot_equiv_alg, ?_, ?_⟩
  · intro S
    have hnorm := productQubitState_isNormalized (3 / 5) (4 / 5) (φS S) hsum
    exact ⟨hnorm, fun halg ↦ hnot_equiv_alg S (ψ' S) ⟨hnorm, halg⟩ (globalPhaseEquiv_refl _)⟩
  · intro S₁ S₂ hne heq
    obtain ⟨γ, hγ⟩ := (globalPhaseEquiv_def _ _).mp heq
    have h0_eq := congr_fun (congrArg WithLp.ofLp hγ) (fun _ ↦ false)
    have hprod_ne : (∏ _i : Fin n, ((3 / 5 : ℝ) : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num
    have hval0_1 : (ψ' S₁).ofLp (fun _ ↦ false) = ∏ _i : Fin n, ((3 / 5 : ℝ) : ℂ) := by
      simp [ψ', productQubitState]
    have hval0_2 : (ψ' S₂).ofLp (fun _ ↦ false) = ∏ _i : Fin n, ((3 / 5 : ℝ) : ℂ) := by
      simp [ψ', productQubitState]
    simp only [PiLp.smul_apply, smul_eq_mul, hval0_1, hval0_2] at h0_eq
    have hexpγ : Complex.exp (Complex.I * (γ : ℂ)) = 1 := by
      have h1 : (1 : ℂ) * (∏ _i : Fin n, ((3 / 5 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (γ : ℂ)) * (∏ _i : Fin n, ((3 / 5 : ℝ) : ℂ)) := by
        simpa using h0_eq
      exact (mul_right_cancel₀ hprod_ne h1).symm
    have hvec_eq : ψ' S₂ = ψ' S₁ := by
      ext x
      have hx := congr_fun (congrArg WithLp.ofLp hγ) x
      simpa [hexpγ] using hx
    have hdiff : ∃ i₀, (i₀ ∈ S₁.1 ∧ i₀ ∉ S₂.1) ∨ (i₀ ∈ S₂.1 ∧ i₀ ∉ S₁.1) := by
      by_contra hnone; push Not at hnone
      apply hne; apply Subtype.ext; ext i
      exact ⟨fun hi ↦ (hnone i).1 hi, fun hi ↦ (hnone i).2 hi⟩
    have hprod_cancel : ∀ (i₀ : Fin n),
        (ψ' S₂).ofLp (oneHotBitstring i₀) = (ψ' S₁).ofLp (oneHotBitstring i₀) →
        Complex.exp (Complex.I * (φS S₂ i₀ : ℂ)) = Complex.exp (Complex.I * (φS S₁ i₀ : ℂ)) := by
      intro i₀ h1
      simp only [ψ', productQubitState, oneHotBitstring_apply] at h1
      have hprod_eq :
          (∏ i : Fin n, if i = i₀ then ((4 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (φS S₂ i : ℂ))
            else ((3 / 5 : ℝ) : ℂ)) =
          (∏ i : Fin n, if i = i₀ then ((4 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (φS S₁ i : ℂ))
            else ((3 / 5 : ℝ) : ℂ)) := by
        simpa [decide_eq_true_eq] using h1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)] at hprod_eq
      have htail : ∀ (S : {S : Finset (Fin n) // S.Nonempty}),
          (∏ i ∈ Finset.univ.erase i₀,
            if i = i₀ then ((4 / 5 : ℝ) : ℂ) * Complex.exp (Complex.I * (φS S i : ℂ))
            else ((3 / 5 : ℝ) : ℂ)) =
          ∏ _i ∈ Finset.univ.erase i₀, ((3 / 5 : ℝ) : ℂ) := fun S ↦
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
      rw [htail S₂, htail S₁] at hprod_eq
      simp only [ite_true] at hprod_eq
      have htail_ne : (∏ _i ∈ Finset.univ.erase i₀, ((3 / 5 : ℝ) : ℂ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by norm_num
      have h45 : ((4 / 5 : ℝ) : ℂ) ≠ 0 := by norm_num
      exact mul_left_cancel₀ h45 (mul_right_cancel₀ htail_ne hprod_eq)
    obtain ⟨i₀, ⟨hi1, hi2⟩ | ⟨hi2, hi1⟩⟩ := hdiff
    · have hexp_eq :=
        hprod_cancel i₀ (congr_fun (congrArg WithLp.ofLp hvec_eq) (oneHotBitstring i₀))
      simp only [φS, hi2, hi1, ite_false, ite_true, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero] at hexp_eq
      have hcos1 : Real.cos (2 * α i₀) = 1 := by
        have hre := congr_arg Complex.re hexp_eq.symm
        rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.one_re] at hre
        linarith
      exact hcos_ne_one i₀ hcos1
    · have hexp_eq :=
        hprod_cancel i₀ (congr_fun (congrArg WithLp.ofLp hvec_eq) (oneHotBitstring i₀))
      simp only [φS, hi2, hi1, ite_false, ite_true, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero] at hexp_eq
      have hcos1 : Real.cos (2 * α i₀) = 1 := by
        have hre := congr_arg Complex.re hexp_eq
        rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.one_re] at hre
        linarith
      exact hcos_ne_one i₀ hcos1
  · intro S k j
    fin_cases k
    · change basisProb (stdBasis (Fin n → Bool)) ψ j =
        basisProb (stdBasis (Fin n → Bool)) (ψ' S) j
      simp only [basisProb_apply, stdBasis_def, EuclideanSpace.basisFun_inner,
        ψ, ψ', productQubitState, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases j i <;> simp [mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    · change basisProb (localSecondBasis n α) ψ j =
        basisProb (localSecondBasis n α) (ψ' S) j
      simp only [ψ, ψ']
      rw [localSecondBasis_productQubitState n α (3 / 5) (4 / 5) hsum _ j,
        localSecondBasis_productQubitState n α (3 / 5) (4 / 5) hsum _ j]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ S.1
      · simp only [φS, hi, ite_true, zero_sub]
        have hcos : Real.cos (-α i) = Real.cos (2 * α i - α i) := by
          rw [← Real.cos_neg]; congr 1; ring
        rw [hcos]
      · simp [φS, hi]

end MultiQubitNonStrictness

end Papers.arxiv_2501_17061
