module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Dubovets'ka, Mykhailo Moklyachuk,
   "Filtering of periodically correlated processes", arXiv:2511.00990,
   https://arxiv.org/abs/2511.00990. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00990.MinimaxFiltering

/-!
# Least Favorable Spectral Densities in the Second-Moment Class `D_{0,0}`

Formalization of Section 5 of Iryna Dubovets'ka and Mykhailo Moklyachuk,
*Filtering of periodically correlated processes* (`arXiv:2511.00990`):

- **Moment class `D_{0,0}` and Lagrange multiplier transformations**:
  `mem_momentClassD00_iff_mem_momentDensityClass`, `outer_invOpTranspose_eq`,
  `lagrange_eq23_of_outer_diag`, `lagrange_eq24_of_outer_diag`,
  `integral_spectralQuadForm_of_rankOne_eq_diagSqOp`.
- **Theorem 5.1 & Corollary 5.1**: `theorem_5_1`,
  `corollary_5_1_known_signal`, `corollary_5_1_known_noise`, and the concrete single-mode
  Lagrange solution `d00_single_mode_lagrange_solution`.
- **PSD-cone KKT saddle-point criterion & three-mode analysis**: `theorem_5_1_psd_kkt`,
  `d00_three_mode_saddlePoint`, and `d00_diagonal_lagrange_three_mode_counterexample`.

## Source correspondence

- `\label{eq23}`, `\label{eq24}`: `lagrange_eq23_of_outer_diag`, `lagrange_eq24_of_outer_diag`
- `\label{thm2}`: `theorem_5_1`, `d00_single_mode_lagrange_solution`, `theorem_5_1_psd_kkt`
- `\label{corr3}`: `corollary_5_1_known_signal`, `corollary_5_1_known_noise`

## Formalization notes

- Section 5 (`New-Dubov-Appl_Stat-ArXiv-2025.tex`, lines 361–362): the unconstrained Lagrange
  multiplier stationarity equations equate two rank-at-most-one outer products to diagonal
  operators `{α_k² δ_{kn}}` and `{β_k² δ_{kn}}`. Whenever solvable, they are sufficient for
  minimax optimality on `D_{0,0}` (`theorem_5_1`, witnessed by
  `d00_single_mode_lagrange_solution`); however, for targets supported on three or more harmonics
  they admit no solution by pigeonhole, whereas the PSD-cone KKT condition yields the exact
  rank-one saddle point (`d00_diagonal_lagrange_three_mode_counterexample` and
  `d00_three_mode_saddlePoint`; see `Papers/arxiv_2511_00990/README.md`).
-/

@[expose] public section

open scoped ComplexConjugate ENNReal
open MeasureTheory

namespace Papers.arxiv_2511_00990

/-! ### 1. Moment Class `D_{0,0}`, Theorem 5.1 & Corollary 5.1 (Section 5) -/

/-- Cartesian-product decomposition
`momentClassD00 p q = momentDensityClass p ×ˢ momentDensityClass q` (`Section 5`, line 357). -/
theorem mem_momentClassD00_iff_mem_momentDensityClass {p q : ℕ → ℝ}
    {fg : (ℝ → (SeqL2 →L[ℂ] SeqL2)) × (ℝ → (SeqL2 →L[ℂ] SeqL2))} :
    fg ∈ momentClassD00 p q ↔ fg.1 ∈ momentDensityClass p ∧ fg.2 ∈ momentDensityClass q := by
  rw [mem_momentClassD00_iff, mem_momentDensityClass_iff, mem_momentDensityClass_iff]
  tauto

/-- Outer-product conjugation identity
`Bᵀ (s s^*) conj(B) = (Bᵀ s) (Bᵀ s)^*` (`Section 5`, lines 361–362). -/
theorem outer_invOpTranspose_eq {M : ℕ}
    (B : SeqL2 →L[ℂ] InnovSpace M) (s : InnovSpace M) :
    (invOpTranspose B).comp ((rankOneOp s s).comp (invOpConj B)) =
      rankOneOp (invOpTranspose B s) (invOpTranspose B s) := by
  ext x : 1
  simp only [ContinuousLinearMap.comp_apply, rankOneOp_apply, map_smul]
  rw [← adjoint_invOpTranspose, ContinuousLinearMap.adjoint_inner_right]

/-- Transformation of the first Lagrange multiplier relation into Equation (23) (`\label{eq23}`,
lines 361, 365–367). -/
theorem lagrange_eq23_of_outer_diag {M : ℕ}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    {Sg0Lam : ℝ → InnovSpace M} {α : ℕ → ℝ}
    {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    {lam : ℝ}
    (h_outer :
      (invOpTranspose (BLam0 lam)).comp
          ((rankOneOp (Sg0Lam lam) (Sg0Lam lam)).comp (invOpConj (BLam0 lam))) =
        diagSqOp α hα) :
    rankOneOp (Sg0Lam lam) (Sg0Lam lam) =
      (opTranspose (DLam0 lam)).comp ((diagSqOp α hα).comp (opConj (DLam0 lam))) := by
  have hL := opTranspose_comp_invOpTranspose (DLam0 lam) (BLam0 lam) (hb0.left_inv_eq lam)
  have hR : (invOpConj (BLam0 lam)).comp (opConj (DLam0 lam)) =
      ContinuousLinearMap.id ℂ (InnovSpace M) := by
    rw [← adjoint_invOpTranspose, ← adjoint_opTranspose, ← ContinuousLinearMap.adjoint_comp, hL]
    ext v : 1
    refine ext_inner_left ℂ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp
  rw [← h_outer]
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply]
  have hvR : invOpConj (BLam0 lam) (opConj (DLam0 lam) v) = v := by
    simpa using congrArg (fun T ↦ T v) hR
  have hvL : ∀ w : InnovSpace M,
      opTranspose (DLam0 lam) (invOpTranspose (BLam0 lam) w) = w := fun w ↦ by
    simpa using congrArg (fun T ↦ T w) hL
  rw [hvR, hvL]

/-- Transformation of the second Lagrange multiplier relation into Equation (24) (`\label{eq24}`,
lines 362, 370–372). -/
theorem lagrange_eq24_of_outer_diag {M : ℕ}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    {Sf0Lam : ℝ → InnovSpace M} {β : ℕ → ℝ}
    {hβ : BddAbove (Set.range fun k : ℕ ↦ (β k) ^ 2)}
    {lam : ℝ}
    (h_outer :
      (invOpTranspose (BLam0 lam)).comp
          ((rankOneOp (Sf0Lam lam) (Sf0Lam lam)).comp (invOpConj (BLam0 lam))) =
        diagSqOp β hβ) :
    rankOneOp (Sf0Lam lam) (Sf0Lam lam) =
      (opTranspose (DLam0 lam)).comp ((diagSqOp β hβ).comp (opConj (DLam0 lam))) :=
  lagrange_eq23_of_outer_diag hb0 h_outer

private lemma spectralQuadForm_of_rankOne_eq_diagSqOp
    {v : ℝ → SeqL2} {α : ℕ → ℝ}
    {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    (hdiag : ∀ lam : ℝ, rankOneOp (v lam) (v lam) = diagSqOp α hα) :
    (∀ k : ℕ, α k = 0 ∧ ∀ lam : ℝ, v lam = 0) ∨
      ∃ k₀ : ℕ, α k₀ ≠ 0 ∧ (∀ k : ℕ, k ≠ k₀ → α k = 0) ∧
        ∀ (f : ℝ → (SeqL2 →L[ℂ] SeqL2)) (lam : ℝ),
          spectralQuadForm f v lam =
            (α k₀) ^ 2 * (inner ℂ (seqBasis k₀) (f lam (seqBasis k₀))).re := by
  have hentry : ∀ (lam : ℝ) (k n : ℕ),
      v lam k * starRingEnd ℂ (v lam n) =
        if k = n then (((α k) ^ 2 : ℝ) : ℂ) else 0 := by
    intro lam k n
    have h := congrArg (fun T : SeqL2 →L[ℂ] SeqL2 ↦ inner ℂ (seqBasis k) (T (seqBasis n)))
      (hdiag lam)
    rw [inner_seqBasis_diagSqOp] at h
    simp only [rankOneOp_apply, inner_smul_right, inner_seqBasis_right, inner_seqBasis_left] at h
    rw [mul_comm] at h
    exact h
  have hnorm_sq : ∀ (lam : ℝ) (k : ℕ), ‖v lam k‖ ^ 2 = (α k) ^ 2 := by
    intro lam k
    have h := hentry lam k k
    simp only [↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
    exact_mod_cast h
  by_cases hex : ∃ k₀ : ℕ, α k₀ ≠ 0
  · right
    rcases hex with ⟨k₀, hk₀⟩
    have hother_α : ∀ k : ℕ, k ≠ k₀ → α k = 0 := by
      intro k hk
      have h0 := hentry 0 k k₀
      simp only [hk, ↓reduceIte] at h0
      have hv0 : v 0 k₀ ≠ 0 := by
        intro hz
        have hsq := hnorm_sq 0 k₀
        rw [hz, norm_zero, zero_pow two_ne_zero] at hsq
        exact hk₀ (sq_eq_zero_iff.mp hsq.symm)
      have hvk0 : v 0 k = 0 := by
        rcases mul_eq_zero.mp h0 with hvk | hconj
        · exact hvk
        · exact False.elim (hv0 (starRingEnd_self_apply (v 0 k₀) ▸
            congrArg (starRingEnd ℂ) hconj |>.trans (map_zero _)))
      have hsqk := hnorm_sq 0 k
      rw [hvk0, norm_zero, zero_pow two_ne_zero] at hsqk
      exact sq_eq_zero_iff.mp hsqk.symm
    refine ⟨k₀, hk₀, hother_α, fun f lam ↦ ?_⟩
    have hconj_eq : conjSeqL2 (v lam) = starRingEnd ℂ (v lam k₀) • seqBasis k₀ := by
      ext n
      rw [conjSeqL2_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, seqBasis_apply]
      by_cases hn : n = k₀
      · subst hn
        simp
      · simp only [hn, ↓reduceIte, mul_zero]
        have hsqn := hnorm_sq lam n
        rw [hother_α n hn, zero_pow two_ne_zero] at hsqn
        have hvn : v lam n = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsqn)
        simp [hvn]
    rw [spectralQuadForm_def, hconj_eq, map_smul, inner_smul_left, inner_smul_right,
      starRingEnd_self_apply, ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcast : ((‖v lam k₀‖ ^ 2 : ℝ) : ℂ) = (((α k₀) ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hnorm_sq lam k₀
    rw [hcast, Complex.re_ofReal_mul]
  · left
    push Not at hex
    refine fun k ↦ ⟨hex k, fun lam ↦ ?_⟩
    ext n
    have hsqn := hnorm_sq lam n
    rw [hex n, zero_pow two_ne_zero] at hsqn
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsqn)

/-- Exact evaluation of `(2π)^{-1} ∫_{-π}^{π} v(λ)ᵀ f(λ) conj(v(λ)) dλ = ∑' k, α_k² p_k` for
any `f ∈ momentDensityClass p` whenever `v(λ) v(λ)^* = diagSqOp α hα` (`Section 5`). -/
theorem integral_spectralQuadForm_of_rankOne_eq_diagSqOp
    {v : ℝ → SeqL2} {α p : ℕ → ℝ}
    {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    (hdiag : ∀ lam : ℝ, rankOneOp (v lam) (v lam) = diagSqOp α hα)
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} (hf : f ∈ momentDensityClass p) :
    ((2 * Real.pi)⁻¹) * ∫ lam in (-Real.pi)..Real.pi, spectralQuadForm f v lam =
      ∑' k : ℕ, (α k) ^ 2 * p k := by
  rcases spectralQuadForm_of_rankOne_eq_diagSqOp hdiag with hall | ⟨k₀, _, hother, hquad⟩
  · have hv0 : ∀ lam : ℝ, spectralQuadForm f v lam = 0 := by
      intro lam
      rw [spectralQuadForm_def, (hall 0).2 lam, conjSeqL2_zero, map_zero, inner_zero_left,
        Complex.zero_re]
    simp_rw [hv0, (hall _).1]
    simp
  · simp_rw [hquad f]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi)⁻¹), mul_assoc,
      hf.2.2 k₀, tsum_eq_single k₀]
    intro k hk
    rw [hother k hk, zero_pow two_ne_zero, zero_mul]

/-- Every `ℓ₁`-summable causal sequence `h` belongs to `commonCausalClass` for a pair of
second-moment classes `momentDensityClass p × momentDensityClass q` (`Section 5`). -/
lemma mem_commonCausalClass_momentDensityClass {p q : ℕ → ℝ} {h : ℕ → SeqL2}
    (hh : Summable (fun j : ℕ ↦ ‖h j‖)) :
    h ∈ commonCausalClass (momentDensityClass p) (momentDensityClass q) := by
  intro f hf g hg
  refine ⟨hh, ?_⟩
  have hcont : Continuous (fun lam ↦ conjSeqL2 (causalSpecEval h lam)) :=
    continuous_conjSeqL2.comp (continuous_causalSpecEval hh)
  have hfn : (fun lam ↦ spectralQuadForm (fun l ↦ f l + g l) (causalSpecEval h) lam) =
      fun lam ↦ (inner ℂ (conjSeqL2 (causalSpecEval h lam))
        (f lam (conjSeqL2 (causalSpecEval h lam)))).re +
        (inner ℂ (conjSeqL2 (causalSpecEval h lam))
          (g lam (conjSeqL2 (causalSpecEval h lam)))).re := by
    ext lam
    rw [spectralQuadForm_add_right, spectralQuadForm_def, spectralQuadForm_def]
  rw [hfn]
  exact (hf.2.1 _ hcont).add (hg.2.1 _ hcont)

private lemma intervalIntegrable_spectralQuadForm_of_fac {M : ℕ}
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    {h : ℕ → SeqL2} (hh : Summable (fun j : ℕ ↦ ‖h j‖)) :
    IntervalIntegrable (fun lam ↦ spectralQuadForm f (causalSpecEval h) lam)
      volume (-Real.pi) Real.pi := by
  have hf0 : AdmitsCanonicalFactorization (fun lam ↦ f lam + 0) phi PhiLam := by
    simpa only [add_zero] using hf
  simpa only [add_zero] using (isCausalAdmissible_of_canonicalFactorization hf0 hphi_l1 hh).2

/-- Every `ℓ₁`-summable causal sequence `h` belongs to
`commonCausalClass {f} (momentDensityClass q)` whenever `f` admits an `ℓ₁`-summable canonical
factorization. -/
lemma mem_commonCausalClass_singleton_left {M : ℕ} {q : ℕ → ℝ}
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {phi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {PhiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hphi_l1 : Summable (fun u : ℕ ↦ ‖phi u‖))
    {h : ℕ → SeqL2} (hh : Summable (fun j : ℕ ↦ ‖h j‖)) :
    h ∈ commonCausalClass {f} (momentDensityClass q) := by
  intro f' hf' g hg
  rw [Set.mem_singleton_iff.mp hf']
  refine ⟨hh, ?_⟩
  have hcont : Continuous (fun lam ↦ conjSeqL2 (causalSpecEval h lam)) :=
    continuous_conjSeqL2.comp (continuous_causalSpecEval hh)
  have hfn : (fun lam ↦ spectralQuadForm (fun l ↦ f l + g l) (causalSpecEval h) lam) =
      fun lam ↦ spectralQuadForm f (causalSpecEval h) lam +
        (inner ℂ (conjSeqL2 (causalSpecEval h lam))
          (g lam (conjSeqL2 (causalSpecEval h lam)))).re := by
    ext lam
    rw [spectralQuadForm_add_right, spectralQuadForm_def (f := g)]
  rw [hfn]
  exact (intervalIntegrable_spectralQuadForm_of_fac hf hphi_l1 hh).add (hg.2.1 _ hcont)

/-- Every `ℓ₁`-summable causal sequence `h` belongs to
`commonCausalClass (momentDensityClass p) {g}` whenever `g` admits an `ℓ₁`-summable canonical
factorization. -/
lemma mem_commonCausalClass_singleton_right {M : ℕ} {p : ℕ → ℝ}
    {g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hpsi_l1 : Summable (fun u : ℕ ↦ ‖psi u‖))
    {h : ℕ → SeqL2} (hh : Summable (fun j : ℕ ↦ ‖h j‖)) :
    h ∈ commonCausalClass (momentDensityClass p) {g} := by
  intro f hf g' hg'
  rw [Set.mem_singleton_iff.mp hg']
  refine ⟨hh, ?_⟩
  have hcont : Continuous (fun lam ↦ conjSeqL2 (causalSpecEval h lam)) :=
    continuous_conjSeqL2.comp (continuous_causalSpecEval hh)
  have hfn : (fun lam ↦ spectralQuadForm (fun l ↦ f l + g l) (causalSpecEval h) lam) =
      fun lam ↦ (inner ℂ (conjSeqL2 (causalSpecEval h lam))
        (f lam (conjSeqL2 (causalSpecEval h lam)))).re +
        spectralQuadForm g (causalSpecEval h) lam := by
    ext lam
    rw [spectralQuadForm_add_right, spectralQuadForm_def (f := f)]
  rw [hfn]
  exact (hf.2.1 _ hcont).add (intervalIntegrable_spectralQuadForm_of_fac hg hpsi_l1 hh)

private lemma rankOne_sub_eq_diagSqOp_of_lagrange {M : ℕ}
    {α : ℕ → ℝ} {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    {g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {phi psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hb : IsInverseCausalFilter b BLam DLam)
    (hpsi_l1 : Summable (fun u ↦ ‖psi u‖)) (hb_l1 : Summable (fun u ↦ ‖b u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (heq_char : optSpecCharSignal a b phi = optSpecCharNoise a b psi)
    (hlag_g : ∀ lam : ℝ,
      (invOpTranspose (BLam lam)).comp
        ((rankOneOp
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) l)
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) l)).comp
          (invOpConj (BLam lam))) = diagSqOp α hα) :
    ∀ lam : ℝ,
      rankOneOp (causalSpecEval a lam - causalSpecEval (optSpecCharSignal a b phi) lam)
        (causalSpecEval a lam - causalSpecEval (optSpecCharSignal a b phi) lam) =
        diagSqOp α hα := by
  have hSg_l1 : Summable (fun l ↦
      ‖invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) l‖) :=
    summable_norm_invFilterAdjConv b _ hb_l1
      (summable_norm_adjCausalConv psi _ hpsi_l1
        (hasCausalConvSpec_of_summable_norm hg hpsi_l1 ha.1).summable)
  intro lam
  have hsub : causalSpecEval a lam - causalSpecEval (optSpecCharSignal a b phi) lam =
      invOpTranspose (BLam lam)
        (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
          invFilterAdjConv b (adjCausalConv psi (causalConv psi a)) l) := by
    rw [heq_char]
    have hpart := summable_norm_optSpecCharSignal a b psi hb_l1 hpsi_l1 ha.1
    have hnoi : causalSpecEval (optSpecCharNoise a b psi) lam =
        causalSpecEval a lam - causalSpecEval (optSpecCharSignal a b psi) lam := by
      rw [causalSpecEval_def, causalSpecEval_def, causalSpecEval_def]
      have hfn : ∀ j : ℕ,
          Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • optSpecCharNoise a b psi j =
            Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) • a j -
              Complex.exp (-Complex.I * (j : ℂ) * (lam : ℂ)) •
                optSpecCharSignal a b psi j := fun j ↦ by
        rw [optSpecCharNoise_eq_sub, smul_sub]
      simp_rw [hfn]
      exact (summable_exp_neg_I_smul ha.1 lam).tsum_sub (summable_exp_neg_I_smul hpart lam)
    rw [hnoi, sub_sub_cancel]
    simpa [optSpecCharSignal_def] using
      causalSpecEval_invOpTranspose_conv hb hb_l1 hSg_l1 lam
  rw [hsub, ← outer_invOpTranspose_eq]
  exact hlag_g lam

/-- **Theorem 5.1 (`\label{thm2}`, lines 381–385)**:
In the second-moment class `D_{0,0}`, if `(f⁰, g⁰) ∈ D_{0,0}` admits canonical factorizations
(7)–(9) and satisfies the Lagrange multiplier equations of Section 5, then Equations (23) and
(24) hold, `h(f⁰, g⁰)` is given identically by (15) and (12), `(h(f⁰, g⁰); f⁰, g⁰)` is a saddle
point on `D_{0,0}`, `h(f⁰, g⁰)` is minimax, `(f⁰, g⁰)` is least favorable in `D_{0,0}`, and
`Δ(f⁰, g⁰)` is given by (16) and (13). -/
theorem theorem_5_1 {M : ℕ}
    {p q α β : ℕ → ℝ}
    {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    {hβ : BddAbove (Set.range fun k : ℕ ↦ (β k) ^ 2)}
    {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 phi0 psi0 : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PhiLam0 PsiLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hmem0 : (f0, g0) ∈ momentClassD00 p q)
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + g0 lam) d0 DLam0)
    (hf0 : AdmitsCanonicalFactorization f0 phi0 PhiLam0)
    (hg0 : AdmitsCanonicalFactorization g0 psi0 PsiLam0)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom_phi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam0 lam)) = PhiLam0 lam)
    (hdom_psi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PsiLam0 lam)) = PsiLam0 lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hphi0_l1 : Summable (fun u ↦ ‖phi0 u‖))
    (hpsi0_l1 : Summable (fun u ↦ ‖psi0 u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hcov : ∀ lam : ℝ,
      invOpTranspose (BLam0 lam) (opTranspose (DLam0 lam) (causalSpecEval a lam)) =
        causalSpecEval a lam)
    (hlag_g : ∀ lam : ℝ,
      (invOpTranspose (BLam0 lam)).comp
        ((rankOneOp
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv psi0 (causalConv psi0 a)) l)
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv psi0 (causalConv psi0 a)) l)).comp
          (invOpConj (BLam0 lam))) = diagSqOp α hα)
    (hlag_f : ∀ lam : ℝ,
      (invOpTranspose (BLam0 lam)).comp
        ((rankOneOp
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l)
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l)).comp
          (invOpConj (BLam0 lam))) = diagSqOp β hβ) :
    let Sf0Lam : ℝ → InnovSpace M := fun lam ↦
      ∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
        invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l
    let Sg0Lam : ℝ → InnovSpace M := fun lam ↦
      ∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
        invFilterAdjConv b0 (adjCausalConv psi0 (causalConv psi0 a)) l
    let h0 := optSpecCharSignal a b0 phi0
    (∀ lam : ℝ, rankOneOp (Sg0Lam lam) (Sg0Lam lam) =
      (opTranspose (DLam0 lam)).comp ((diagSqOp α hα).comp (opConj (DLam0 lam)))) ∧
    (∀ lam : ℝ, rankOneOp (Sf0Lam lam) (Sf0Lam lam) =
      (opTranspose (DLam0 lam)).comp ((diagSqOp β hβ).comp (opConj (DLam0 lam)))) ∧
    h0 = optSpecCharNoise a b0 psi0 ∧
    (∀ (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)), (f, g) ∈ momentClassD00 p q →
      meanSquareError f g a h0 =
        (∑' k : ℕ, (α k) ^ 2 * p k) + (∑' k : ℕ, (β k) ^ 2 * q k)) ∧
    IsSaddlePoint (momentDensityClass p) (momentDensityClass q) a h0 f0 g0 ∧
    IsMinimaxSpecChar (momentDensityClass p) (momentDensityClass q) a h0 ∧
    IsLeastFavorable (momentDensityClass p) (momentDensityClass q) f0 g0
      (fun f g ↦ optimalMSE f g a) ∧
    (optimalMSE f0 g0 a = optMSESignal a b0 phi0 ∧
      optimalMSE f0 g0 a = optMSENoise a b0 psi0) := by
  intro Sf0Lam Sg0Lam h0
  have hmem_prod := mem_momentClassD00_iff_mem_momentDensityClass.mp hmem0
  have heq_char := optSpecCharSignal_eq_optSpecCharNoise hfg0 hf0 hg0 hb0 hdom_phi0 hdom_psi0
    hd0_l1 hphi0_l1 hpsi0_l1 hb0_l1 ha hcov
  have hSf_l1 : Summable (fun l ↦
      ‖invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l‖) :=
    summable_norm_invFilterAdjConv b0 _ hb0_l1
      (summable_norm_adjCausalConv phi0 _ hphi0_l1
        (hasCausalConvSpec_of_summable_norm hf0 hphi0_l1 ha.1).summable)
  have hv_diag := rankOne_sub_eq_diagSqOp_of_lagrange hg0 hb0 hpsi0_l1 hb0_l1 ha heq_char hlag_g
  have hw_diag : ∀ lam : ℝ,
      rankOneOp (causalSpecEval h0 lam) (causalSpecEval h0 lam) = diagSqOp β hβ := by
    intro lam
    have hsig : causalSpecEval h0 lam = invOpTranspose (BLam0 lam) (Sf0Lam lam) := by
      simpa [h0, Sf0Lam, optSpecCharSignal_def] using
        causalSpecEval_invOpTranspose_conv hb0 hb0_l1 hSf_l1 lam
    rw [hsig, ← outer_invOpTranspose_eq]
    exact hlag_f lam
  have hmse_const : ∀ (f g : ℝ → (SeqL2 →L[ℂ] SeqL2)), (f, g) ∈ momentClassD00 p q →
      meanSquareError f g a h0 =
        (∑' k : ℕ, (α k) ^ 2 * p k) + (∑' k : ℕ, (β k) ^ 2 * q k) := by
    intro f g hfg_m
    rcases mem_momentClassD00_iff_mem_momentDensityClass.mp hfg_m with ⟨hf_m, hg_m⟩
    rw [meanSquareError_def,
      integral_spectralQuadForm_of_rankOne_eq_diagSqOp hv_diag hf_m,
      integral_spectralQuadForm_of_rankOne_eq_diagSqOp hw_diag hg_m]
  have hopt_sig0 := optimalMSE_eq_optMSESignal hfg0 hf0 hb0 hdom_phi0 hd0_l1 hphi0_l1 hb0_l1 ha
  have hopt_noi0 := optimalMSE_eq_optMSENoise hfg0 hg0 hb0 hdom_psi0 hd0_l1 hpsi0_l1 hb0_l1 ha
  have ht_sig := theorem_3_1_signal hfg0 hf0 hb0 hdom_phi0 hd0_l1 hphi0_l1 hb0_l1 ha
  have hh0_l1 := summable_norm_optSpecCharSignal a b0 phi0 hb0_l1 hphi0_l1 ha.1
  have hsad : IsSaddlePoint (momentDensityClass p) (momentDensityClass q) a h0 f0 g0 := by
    refine saddlePoint_of_sup_mse (mem_commonCausalClass_momentDensityClass hh0_l1)
      hmem_prod.1 hmem_prod.2 (fun h hh ↦ ?_) (fun f hf_m g hg_m ↦ ?_)
    · rw [ht_sig.2.1]
      exact ht_sig.1 h (hh f0 hmem_prod.1 g0 hmem_prod.2).1
    · have hfg_m : (f, g) ∈ momentClassD00 p q :=
        mem_momentClassD00_iff_mem_momentDensityClass.mpr ⟨hf_m, hg_m⟩
      rw [hmse_const f g hfg_m, hmse_const f0 g0 hmem0]
  refine ⟨fun lam ↦ lagrange_eq23_of_outer_diag hb0 (hlag_g lam),
    fun lam ↦ lagrange_eq24_of_outer_diag hb0 (hlag_f lam),
    heq_char, hmse_const, hsad, saddlePoint_implies_minimax hsad,
    saddlePoint_implies_leastFavorable hsad (fun _ hf l x ↦ (hf.1 l x).1)
      (fun _ hg l x ↦ (hg.1 l x).1) (ht_sig.2.1.trans hopt_sig0.symm),
    ⟨hopt_sig0, hopt_noi0⟩⟩

/-- **Corollary 5.1 (Known signal density `f`)**:
When `f` is known and admits canonical factorization (8), any `g⁰ ∈ momentDensityClass q`
admitting canonical factorizations (7), (9) and satisfying the noise Lagrange multiplier relation
satisfies Equation (24), yields a minimax saddle point `(h⁰; f, g⁰)`, is least favorable in
`{f} × momentDensityClass q`, and yields optimal MSE given by (16) and (13). -/
theorem corollary_5_1_known_signal {M : ℕ}
    {q β : ℕ → ℝ}
    {hβ : BddAbove (Set.range fun k : ℕ ↦ (β k) ^ 2)}
    {f g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 phi psi0 : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PhiLam PsiLam0 : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hf_psd : ∀ (lam : ℝ) (x : SeqL2), 0 ≤ (inner ℂ x (f lam x)).re)
    (hg0_mem : g0 ∈ momentDensityClass q)
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f lam + g0 lam) d0 DLam0)
    (hf : AdmitsCanonicalFactorization f phi PhiLam)
    (hg0 : AdmitsCanonicalFactorization g0 psi0 PsiLam0)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom_phi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam lam)) = PhiLam lam)
    (hdom_psi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PsiLam0 lam)) = PsiLam0 lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hphi_l1 : Summable (fun u ↦ ‖phi u‖))
    (hpsi0_l1 : Summable (fun u ↦ ‖psi0 u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hcov : ∀ lam : ℝ,
      invOpTranspose (BLam0 lam) (opTranspose (DLam0 lam) (causalSpecEval a lam)) =
        causalSpecEval a lam)
    (hlag_f : ∀ lam : ℝ,
      (invOpTranspose (BLam0 lam)).comp
        ((rankOneOp
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv phi (causalConv phi a)) l)
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv phi (causalConv phi a)) l)).comp
          (invOpConj (BLam0 lam))) = diagSqOp β hβ) :
    let Sf0Lam : ℝ → InnovSpace M := fun lam ↦
      ∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
        invFilterAdjConv b0 (adjCausalConv phi (causalConv phi a)) l
    let h0 := optSpecCharSignal a b0 phi
    (∀ lam : ℝ, rankOneOp (Sf0Lam lam) (Sf0Lam lam) =
      (opTranspose (DLam0 lam)).comp ((diagSqOp β hβ).comp (opConj (DLam0 lam)))) ∧
    h0 = optSpecCharNoise a b0 psi0 ∧
    IsSaddlePoint {f} (momentDensityClass q) a h0 f g0 ∧
    IsMinimaxSpecChar {f} (momentDensityClass q) a h0 ∧
    IsLeastFavorable {f} (momentDensityClass q) f g0 (fun f' g' ↦ optimalMSE f' g' a) ∧
    (optimalMSE f g0 a = optMSESignal a b0 phi ∧
      optimalMSE f g0 a = optMSENoise a b0 psi0) := by
  intro Sf0Lam h0
  have heq_char := optSpecCharSignal_eq_optSpecCharNoise hfg0 hf hg0 hb0 hdom_phi0 hdom_psi0
    hd0_l1 hphi_l1 hpsi0_l1 hb0_l1 ha hcov
  have hSf_l1 : Summable (fun l ↦
      ‖invFilterAdjConv b0 (adjCausalConv phi (causalConv phi a)) l‖) :=
    summable_norm_invFilterAdjConv b0 _ hb0_l1
      (summable_norm_adjCausalConv phi _ hphi_l1
        (hasCausalConvSpec_of_summable_norm hf hphi_l1 ha.1).summable)
  have hw_diag : ∀ lam : ℝ,
      rankOneOp (causalSpecEval h0 lam) (causalSpecEval h0 lam) = diagSqOp β hβ := by
    intro lam
    have hsig : causalSpecEval h0 lam = invOpTranspose (BLam0 lam) (Sf0Lam lam) := by
      simpa [h0, Sf0Lam, optSpecCharSignal_def] using
        causalSpecEval_invOpTranspose_conv hb0 hb0_l1 hSf_l1 lam
    rw [hsig, ← outer_invOpTranspose_eq]
    exact hlag_f lam
  have hopt_sig0 := optimalMSE_eq_optMSESignal hfg0 hf hb0 hdom_phi0 hd0_l1 hphi_l1 hb0_l1 ha
  have hopt_noi0 := optimalMSE_eq_optMSENoise hfg0 hg0 hb0 hdom_psi0 hd0_l1 hpsi0_l1 hb0_l1 ha
  have ht_sig := theorem_3_1_signal hfg0 hf hb0 hdom_phi0 hd0_l1 hphi_l1 hb0_l1 ha
  have hh0_l1 := summable_norm_optSpecCharSignal a b0 phi hb0_l1 hphi_l1 ha.1
  have hsad : IsSaddlePoint {f} (momentDensityClass q) a h0 f g0 := by
    refine saddlePoint_of_sup_mse (mem_commonCausalClass_singleton_left hf hphi_l1 hh0_l1)
      (Set.mem_singleton f) hg0_mem (fun h hh ↦ ?_) (fun f' hf' g hg_m ↦ ?_)
    · rw [ht_sig.2.1]
      exact ht_sig.1 h (hh f (Set.mem_singleton f) g0 hg0_mem).1
    · rw [Set.mem_singleton_iff.mp hf', meanSquareError_def, meanSquareError_def,
        integral_spectralQuadForm_of_rankOne_eq_diagSqOp hw_diag hg_m,
        integral_spectralQuadForm_of_rankOne_eq_diagSqOp hw_diag hg0_mem]
  refine ⟨fun lam ↦ lagrange_eq24_of_outer_diag hb0 (hlag_f lam), heq_char,
    hsad, saddlePoint_implies_minimax hsad,
    saddlePoint_implies_leastFavorable hsad
      (fun f' hf' ↦ Set.mem_singleton_iff.mp hf' ▸ hf_psd)
      (fun _ hg l x ↦ (hg.1 l x).1) (ht_sig.2.1.trans hopt_sig0.symm),
    ⟨hopt_sig0, hopt_noi0⟩⟩

/-- **Corollary 5.1 (Known noise density `g`)**:
When `g` is known and admits canonical factorization (9), any `f⁰ ∈ momentDensityClass p`
admitting canonical factorizations (7), (8) and satisfying the signal Lagrange multiplier relation
satisfies Equation (23), yields a minimax saddle point `(h⁰; f⁰, g)`, is least favorable in
`momentDensityClass p × {g}`, and yields optimal MSE given by (16) and (13). -/
theorem corollary_5_1_known_noise {M : ℕ}
    {p α : ℕ → ℝ}
    {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    {f0 g : ℝ → (SeqL2 →L[ℂ] SeqL2)}
    {d0 phi0 psi : ℕ → (InnovSpace M →L[ℂ] SeqL2)}
    {b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace M)}
    {DLam0 PhiLam0 PsiLam : ℝ → (InnovSpace M →L[ℂ] SeqL2)}
    {BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace M)}
    (hf0_mem : f0 ∈ momentDensityClass p)
    (hg_psd : ∀ (lam : ℝ) (x : SeqL2), 0 ≤ (inner ℂ x (g lam x)).re)
    (hfg0 : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + g lam) d0 DLam0)
    (hf0 : AdmitsCanonicalFactorization f0 phi0 PhiLam0)
    (hg : AdmitsCanonicalFactorization g psi PsiLam)
    (hb0 : IsInverseCausalFilter b0 BLam0 DLam0)
    (hdom_phi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam0 lam)) = PhiLam0 lam)
    (hdom_psi0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PsiLam lam)) = PsiLam lam)
    (hd0_l1 : Summable (fun u ↦ ‖d0 u‖))
    (hphi0_l1 : Summable (fun u ↦ ‖phi0 u‖))
    (hpsi_l1 : Summable (fun u ↦ ‖psi u‖))
    (hb0_l1 : Summable (fun u ↦ ‖b0 u‖))
    {a : ℕ → SeqL2} (ha : CoeffDecayCond a)
    (hcov : ∀ lam : ℝ,
      invOpTranspose (BLam0 lam) (opTranspose (DLam0 lam) (causalSpecEval a lam)) =
        causalSpecEval a lam)
    (hlag_g : ∀ lam : ℝ,
      (invOpTranspose (BLam0 lam)).comp
        ((rankOneOp
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv psi (causalConv psi a)) l)
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv psi (causalConv psi a)) l)).comp
          (invOpConj (BLam0 lam))) = diagSqOp α hα) :
    let Sg0Lam : ℝ → InnovSpace M := fun lam ↦
      ∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
        invFilterAdjConv b0 (adjCausalConv psi (causalConv psi a)) l
    let h0 := optSpecCharSignal a b0 phi0
    (∀ lam : ℝ, rankOneOp (Sg0Lam lam) (Sg0Lam lam) =
      (opTranspose (DLam0 lam)).comp ((diagSqOp α hα).comp (opConj (DLam0 lam)))) ∧
    h0 = optSpecCharNoise a b0 psi ∧
    IsSaddlePoint (momentDensityClass p) {g} a h0 f0 g ∧
    IsMinimaxSpecChar (momentDensityClass p) {g} a h0 ∧
    IsLeastFavorable (momentDensityClass p) {g} f0 g (fun f' g' ↦ optimalMSE f' g' a) ∧
    (optimalMSE f0 g a = optMSESignal a b0 phi0 ∧
      optimalMSE f0 g a = optMSENoise a b0 psi) := by
  intro Sg0Lam h0
  have heq_char := optSpecCharSignal_eq_optSpecCharNoise hfg0 hf0 hg hb0 hdom_phi0 hdom_psi0
    hd0_l1 hphi0_l1 hpsi_l1 hb0_l1 ha hcov
  have hv_diag := rankOne_sub_eq_diagSqOp_of_lagrange hg hb0 hpsi_l1 hb0_l1 ha heq_char hlag_g
  have hopt_sig0 := optimalMSE_eq_optMSESignal hfg0 hf0 hb0 hdom_phi0 hd0_l1 hphi0_l1 hb0_l1 ha
  have hopt_noi0 := optimalMSE_eq_optMSENoise hfg0 hg hb0 hdom_psi0 hd0_l1 hpsi_l1 hb0_l1 ha
  have ht_sig := theorem_3_1_signal hfg0 hf0 hb0 hdom_phi0 hd0_l1 hphi0_l1 hb0_l1 ha
  have hh0_l1 := summable_norm_optSpecCharSignal a b0 phi0 hb0_l1 hphi0_l1 ha.1
  have hsad : IsSaddlePoint (momentDensityClass p) {g} a h0 f0 g := by
    refine saddlePoint_of_sup_mse (mem_commonCausalClass_singleton_right hg hpsi_l1 hh0_l1)
      hf0_mem (Set.mem_singleton g) (fun h hh ↦ ?_) (fun f hf_m g' hg' ↦ ?_)
    · rw [ht_sig.2.1]
      exact ht_sig.1 h (hh f0 hf0_mem g (Set.mem_singleton g)).1
    · rw [Set.mem_singleton_iff.mp hg', meanSquareError_def, meanSquareError_def,
        integral_spectralQuadForm_of_rankOne_eq_diagSqOp hv_diag hf_m,
        integral_spectralQuadForm_of_rankOne_eq_diagSqOp hv_diag hf0_mem]
  refine ⟨fun lam ↦ lagrange_eq23_of_outer_diag hb0 (hlag_g lam), heq_char,
    hsad, saddlePoint_implies_minimax hsad,
    saddlePoint_implies_leastFavorable hsad (fun _ hf l x ↦ (hf.1 l x).1)
      (fun g' hg' ↦ Set.mem_singleton_iff.mp hg' ▸ hg_psd)
      (ht_sig.2.1.trans hopt_sig0.symm),
    ⟨hopt_sig0, hopt_noi0⟩⟩

private lemma singleMode_emb_props :
    let e₀ : SeqL2 := seqBasis 0
    let v₀ : InnovSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
    let emb0 : InnovSpace 1 →L[ℂ] SeqL2 := ContinuousLinearMap.smulRight (innerSL ℂ v₀) e₀
    let proj0 : SeqL2 →L[ℂ] InnovSpace 1 := ContinuousLinearMap.smulRight (innerSL ℂ e₀) v₀
    ‖v₀‖ = 1 ∧
      ContinuousLinearMap.adjoint emb0 = proj0 ∧
      emb0.comp proj0 = rankOneOp e₀ e₀ ∧
      proj0.comp emb0 = ContinuousLinearMap.id ℂ (InnovSpace 1) ∧
      opTranspose emb0 = proj0 ∧
      opConj emb0 = emb0 ∧
      invOpTranspose proj0 = emb0 ∧
      invOpConj proj0 = proj0 := by
  intro e₀ v₀ emb0 proj0
  have hv0_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [v₀]
    nlinarith [norm_nonneg v₀]
  have hv0_inner : inner ℂ v₀ v₀ = (1 : ℂ) := by simp [hv0_norm]
  have he0_norm : ‖e₀‖ = 1 := norm_seqBasis 0
  have he0_conj : conjSeqL2 e₀ = e₀ := by
    ext k; simp only [conjSeqL2_apply, e₀, seqBasis_apply]; split_ifs <;> simp
  have hv0_conj : conjInnov v₀ = v₀ := by ext m; simp [v₀]
  have hadj_emb0 : ContinuousLinearMap.adjoint emb0 = proj0 := by
    ext x : 1
    refine ext_inner_left ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    dsimp only [emb0, proj0]
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      inner_smul_left, inner_smul_right, innerSL_apply_apply, innerSL_apply_apply,
      ← inner_conj_symm v v₀, mul_comm]
  have hadj_proj0 : ContinuousLinearMap.adjoint proj0 = emb0 := by
    rw [← hadj_emb0, ContinuousLinearMap.adjoint_adjoint]
  have hemb_proj : emb0.comp proj0 = rankOneOp e₀ e₀ := by
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, emb0, proj0, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_smul_right, hv0_inner, mul_one, rankOneOp_apply]
  have hproj_emb : proj0.comp emb0 = ContinuousLinearMap.id ℂ (InnovSpace 1) := by
    ext v m
    have hm : m = 0 := Subsingleton.elim m 0
    subst hm
    simp [emb0, proj0, he0_norm, v₀, PiLp.inner_apply]
  have hinvC_proj0 : invOpConj proj0 = proj0 := by
    ext x : 1
    rw [invOpConj_apply]
    dsimp only [proj0]
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, innerSL_apply_apply, conjInnov_smul, hv0_conj]
    have hinner_c : star (inner ℂ e₀ (conjSeqL2 x)) = inner ℂ e₀ x := by simp [e₀]
    rw [hinner_c]
  have hopC_emb0 : opConj emb0 = emb0 := by
    ext v : 1
    rw [opConj_apply]
    dsimp only [emb0]
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, innerSL_apply_apply, conjSeqL2_smul, he0_conj, ← hv0_conj,
      inner_conjInnov, hv0_conj, RCLike.star_def, starRingEnd_self_apply]
  refine ⟨hv0_norm, hadj_emb0, hemb_proj, hproj_emb, ?_, hopC_emb0, ?_, hinvC_proj0⟩
  · ext x : 1; rw [opTranspose_apply, hadj_emb0]; exact congrArg (fun T ↦ T x) hinvC_proj0
  · ext v : 1; rw [invOpTranspose_apply, hadj_proj0]; exact congrArg (fun T ↦ T v) hopC_emb0

/-- Concrete single-harmonic (`M = 1`) instantiation of `theorem_5_1` satisfying all canonical
factorization and diagonal Lagrange multiplier hypotheses of Section 5 with optimal MSE `1 / 2`. -/
theorem d00_single_mode_lagrange_solution :
    let e₀ : SeqL2 := seqBasis 0
    let p : ℕ → ℝ := Pi.single 0 1
    let a : ℕ → SeqL2 := Pi.single 0 e₀
    let f0 : ℝ → (SeqL2 →L[ℂ] SeqL2) := fun _ ↦ rankOneOp e₀ e₀
    (f0, f0) ∈ momentClassD00 p p ∧
      IsSaddlePoint (momentDensityClass p) (momentDensityClass p) a
        (Pi.single 0 ((1 / 2 : ℂ) • e₀)) f0 f0 ∧
      IsMinimaxSpecChar (momentDensityClass p) (momentDensityClass p) a
        (Pi.single 0 ((1 / 2 : ℂ) • e₀)) ∧
      IsLeastFavorable (momentDensityClass p) (momentDensityClass p) f0 f0
        (fun f g ↦ optimalMSE f g a) ∧
      optimalMSE f0 f0 a = 1 / 2 := by
  intro e₀ p a f0
  let v₀ : InnovSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
  let emb0 : InnovSpace 1 →L[ℂ] SeqL2 := ContinuousLinearMap.smulRight (innerSL ℂ v₀) e₀
  let proj0 : SeqL2 →L[ℂ] InnovSpace 1 := ContinuousLinearMap.smulRight (innerSL ℂ e₀) v₀
  have hsm :
      ‖v₀‖ = 1 ∧
        ContinuousLinearMap.adjoint emb0 = proj0 ∧
        emb0.comp proj0 = rankOneOp e₀ e₀ ∧
        proj0.comp emb0 = ContinuousLinearMap.id ℂ (InnovSpace 1) ∧
        opTranspose emb0 = proj0 ∧
        opConj emb0 = emb0 ∧
        invOpTranspose proj0 = emb0 ∧
        invOpConj proj0 = proj0 := singleMode_emb_props
  rcases hsm with
    ⟨hv0_norm, hadj_emb0, hemb_proj, hproj_emb, hopT_emb0, hopC_emb0, hinvT_proj0, hinvC_proj0⟩
  let c : ℂ := (Real.sqrt 2 : ℂ)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by positivity))
  have hc_conj : starRingEnd ℂ c = c := Complex.conj_ofReal _
  have he0_norm : ‖e₀‖ = 1 := norm_seqBasis 0
  have hc2 : c * c = (2 : ℂ) := by
    dsimp only [c]; norm_cast; exact Real.mul_self_sqrt (by positivity)
  let phi0 : ℕ → (InnovSpace 1 →L[ℂ] SeqL2) := Pi.single 0 emb0
  let d0 : ℕ → (InnovSpace 1 →L[ℂ] SeqL2) := Pi.single 0 (c • emb0)
  let b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace 1) := Pi.single 0 (c⁻¹ • proj0)
  let PhiLam0 : ℝ → (InnovSpace 1 →L[ℂ] SeqL2) := fun _ ↦ emb0
  let DLam0 : ℝ → (InnovSpace 1 →L[ℂ] SeqL2) := fun _ ↦ c • emb0
  let BLam0 : ℝ → (SeqL2 →L[ℂ] InnovSpace 1) := fun _ ↦ c⁻¹ • proj0
  let α : ℕ → ℝ := Pi.single 0 (1 / 2)
  have hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = 0
    · subst hk; norm_num [α]
    · simp [α, hk]
  have hf0_mem : f0 ∈ momentDensityClass p := by
    refine ⟨fun lam x ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [f0]
      rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm e₀ x, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      exact ⟨by simp only [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩
    · exact (Complex.continuous_re.comp
        (hv.inner ((rankOneOp e₀ e₀).continuous.comp hv))).intervalIntegrable _ _
    · dsimp only [f0, p]
      simp_rw [rankOneOp_apply, inner_smul_right, inner_seqBasis_right, inner_seqBasis_left,
        mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
      by_cases hk : k = 0
      · subst hk; simp [e₀, seqBasis_apply]
      · simp [e₀, seqBasis_apply, hk]
  have hmem0 : (f0, f0) ∈ momentClassD00 p p :=
    mem_momentClassD00_iff_mem_momentDensityClass.mpr ⟨hf0_mem, hf0_mem⟩
  have hf0_fac : AdmitsCanonicalFactorization f0 phi0 PhiLam0 :=
    { summable_sq := (hasSum_single 0 fun u hu ↦ by simp [phi0, hu]).summable
      hasSum_freq := fun lam ↦ by
        simpa [phi0, PhiLam0] using hasSum_single (f := fun u : ℕ ↦
          Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • phi0 u) 0
          (fun u hu ↦ by simp [phi0, hu])
      factor_eq := fun _ ↦ by dsimp only [f0, PhiLam0]; rw [hadj_emb0, hemb_proj] }
  have hfg0_fac : AdmitsCanonicalFactorization (fun lam ↦ f0 lam + f0 lam) d0 DLam0 :=
    { summable_sq := (hasSum_single 0 fun u hu ↦ by simp [d0, hu]).summable
      hasSum_freq := fun lam ↦ by
        simpa [d0, DLam0] using hasSum_single (f := fun u : ℕ ↦
          Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • d0 u) 0
          (fun u hu ↦ by simp [d0, hu])
      factor_eq := fun lam ↦ by
        dsimp only [DLam0, f0]
        rw [ContinuousLinearMap.adjoint.map_smulₛₗ, hc_conj, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, smul_smul, hadj_emb0, hemb_proj, hc2, two_smul] }
  have hb0_inv : IsInverseCausalFilter b0 BLam0 DLam0 :=
    { summable_sq := (hasSum_single 0 fun u hu ↦ by simp [b0, hu]).summable
      hasSum_freq := fun lam ↦ by
        simpa [b0, BLam0] using hasSum_single (f := fun u : ℕ ↦
          Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • b0 u) 0
          (fun u hu ↦ by simp [b0, hu])
      left_inv_eq := fun lam ↦ by
        dsimp only [BLam0, DLam0]
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
          inv_mul_cancel₀ hc_ne, one_smul, hproj_emb] }
  have hdom0 : ∀ lam : ℝ, (DLam0 lam).comp ((BLam0 lam).comp (PhiLam0 lam)) = PhiLam0 lam := by
    intro lam; ext v : 1; simp [DLam0, BLam0, PhiLam0, emb0, proj0, he0_norm, hv0_norm, hc_ne]
  have hd0_l1 : Summable (fun u ↦ ‖d0 u‖) :=
    (hasSum_single 0 fun u hu ↦ by simp [d0, hu]).summable
  have hphi0_l1 : Summable (fun u ↦ ‖phi0 u‖) :=
    (hasSum_single 0 fun u hu ↦ by simp [phi0, hu]).summable
  have hb0_l1 : Summable (fun u ↦ ‖b0 u‖) :=
    (hasSum_single 0 fun u hu ↦ by simp [b0, hu]).summable
  have ha_dec : CoeffDecayCond a := coeffDecayCond_single 0 e₀
  have ha_eval : ∀ lam : ℝ, causalSpecEval a lam = e₀ := fun lam ↦ by
    rw [causalSpecEval_def]; dsimp only; rw [tsum_eq_single 0] <;> simp_all [a]
  have hopT_D : ∀ lam : ℝ, opTranspose (DLam0 lam) = c • proj0 := fun lam ↦ by
    ext x : 1; dsimp only [DLam0]
    rw [opTranspose_apply, ContinuousLinearMap.adjoint.map_smulₛₗ, hc_conj, smul_apply,
      conjInnov_smul, RCLike.star_def, hc_conj, ← opTranspose_apply, hopT_emb0, smul_apply]
  have hinvT_B : ∀ lam : ℝ, invOpTranspose (BLam0 lam) = c⁻¹ • emb0 := fun lam ↦ by
    ext v : 1; dsimp only [BLam0]
    rw [invOpTranspose_apply, ContinuousLinearMap.adjoint.map_smulₛₗ, map_inv₀, hc_conj, smul_apply,
      conjSeqL2_smul, RCLike.star_def, map_inv₀, hc_conj, ← invOpTranspose_apply, hinvT_proj0,
      smul_apply]
  have hcov : ∀ lam : ℝ,
      invOpTranspose (BLam0 lam) (opTranspose (DLam0 lam) (causalSpecEval a lam)) =
        causalSpecEval a lam := fun lam ↦ by
    rw [ha_eval lam, hopT_D lam, hinvT_B lam]; simp [emb0, proj0, he0_norm, hv0_norm, hc_ne]
  have hconv_a : causalConv phi0 a = Pi.single 0 v₀ := by
    ext q : 1; rw [causalConv_apply]
    by_cases hq : q = 0
    · subst hq; simp [phi0, a, hopT_emb0, proj0, he0_norm]
    · rw [Finset.sum_eq_zero]
      · simp [hq]
      · intro l _; by_cases hl0 : l = 0
        · subst hl0; simp [phi0, hq, opTranspose_apply]
        · simp [a, hl0]
  have hadj_a : adjCausalConv phi0 (causalConv phi0 a) = Pi.single 0 e₀ := by
    ext j : 1; rw [hconv_a, adjCausalConv_apply]
    by_cases hj : j = 0
    · subst hj; rw [tsum_eq_single 0]; · simp [phi0, hopC_emb0, emb0, hv0_norm]
      · intro u hu; simp [hu]
    · rw [tsum_eq_single 0]; · simp [hj]
      · intro u _; simp [hj]
  have hinv_a :
      invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) = Pi.single 0 (c⁻¹ • v₀) := by
    ext l : 1; rw [hadj_a, invFilterAdjConv_apply]
    by_cases hl : l = 0
    · subst hl; rw [tsum_eq_single 0]
      · simp only [zero_add, Pi.single_eq_same, b0]
        rw [invOpConj_apply, smul_apply, conjInnov_smul, RCLike.star_def, map_inv₀,
          hc_conj, ← invOpConj_apply, hinvC_proj0]
        simp [proj0, he0_norm]
      · intro u hu; simp [hu]
    · rw [tsum_eq_single 0]; · simp [hl]
      · intro u _; simp [hl]
  have hhalf : c⁻¹ * c⁻¹ = (1 / 2 : ℂ) := by rw [← mul_inv, hc2]; ring
  have hemb_v0 : emb0 v₀ = e₀ := by simp [emb0, hv0_norm]
  have hlag : ∀ lam : ℝ,
      (invOpTranspose (BLam0 lam)).comp
        ((rankOneOp
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l)
            (∑' l : ℕ, Complex.exp (-Complex.I * (l : ℂ) * (lam : ℂ)) •
              invFilterAdjConv b0 (adjCausalConv phi0 (causalConv phi0 a)) l)).comp
          (invOpConj (BLam0 lam))) = diagSqOp α hα := by
    intro lam
    rw [outer_invOpTranspose_eq, hinv_a, tsum_eq_single 0]
    · simp only [Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, Pi.single_eq_same]
      rw [hinvT_B lam, smul_apply, map_smul, smul_smul, hhalf, hemb_v0]
      ext x k
      rw [rankOneOp_apply, inner_smul_left, smul_smul, diagSqOp_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, e₀, seqBasis_apply, α,
        inner_seqBasis_left, one_div, map_inv₀, map_ofNat]
      by_cases hk : k = 0
      · subst hk; norm_num; ring
      · simp [hk]
    · intro l hl; simp [hl]
  have hopt_char : optSpecCharSignal a b0 phi0 = Pi.single 0 ((1 / 2 : ℂ) • e₀) := by
    funext j
    rw [optSpecCharSignal_def, hinv_a]
    dsimp only
    by_cases hj : j = 0
    · subst hj
      simp only [Nat.reduceAdd, Finset.range_one, Finset.sum_singleton, tsub_zero,
        Pi.single_eq_same]
      change invOpTranspose (BLam0 0) (c⁻¹ • v₀) = _
      rw [hinvT_B 0, smul_apply, map_smul, smul_smul, hhalf, hemb_v0]
    · rw [Finset.sum_eq_zero]
      · simp [hj]
      · intro l _; by_cases hl : l = 0
        · subst hl; simp [b0, hj, invOpTranspose_apply]
        · simp [hl]
  have ht5 := theorem_5_1 hmem0 hfg0_fac hf0_fac hf0_fac hb0_inv hdom0 hdom0
    hd0_l1 hphi0_l1 hphi0_l1 hb0_l1 ha_dec hcov hlag hlag
  have hsad := ht5.2.2.2.2.1
  have hmin := ht5.2.2.2.2.2.1
  rw [hopt_char] at hsad hmin
  refine ⟨hmem0, hsad, hmin, ht5.2.2.2.2.2.2.1, ?_⟩
  rw [ht5.2.2.2.2.2.2.2.1, optMSESignal_def, hinv_a, hconv_a]
  have hn1 : seqNormSq (Pi.single 0 v₀ : ℕ → InnovSpace 1) = 1 := by
    rw [seqNormSq_def, tsum_eq_single 0]; · simp [hv0_norm]
    · intro q hq; simp [hq]
  have hn2 : seqNormSq (Pi.single 0 (c⁻¹ • v₀) : ℕ → InnovSpace 1) = 1 / 2 := by
    rw [seqNormSq_def, tsum_eq_single 0]
    · have hcn : ‖c‖ ^ 2 = 2 := by
        dsimp only [c]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          Real.sq_sqrt (by positivity)]
      rw [Pi.single_eq_same, norm_smul, norm_inv, hv0_norm, mul_one, inv_pow, hcn]; norm_num
    · intro q hq; simp [hq]
  rw [hn1, hn2]; norm_num

/-! ### 2. PSD-Cone KKT Saddle Point & Three-Mode Diagonal Lagrange Counterexample -/

private lemma lp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → SeqL2) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

private lemma hermitian_of_inner_im_zero {A : SeqL2 →L[ℂ] SeqL2}
    (hA : ∀ x : SeqL2, (inner ℂ x (A x)).im = 0) (x y : SeqL2) :
    inner ℂ y (A x) = starRingEnd ℂ (inner ℂ x (A y)) := by
  have h1 := hA (x + y)
  have h2 := hA (x + Complex.I • y)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_I, Complex.add_im, Complex.add_re, Complex.mul_im,
    Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    hA x, hA y] at h1 h2
  apply Complex.ext
  · simp only [Complex.conj_re]; linarith
  · simp only [Complex.conj_im]; linarith

private lemma psd_cauchy_schwarz {A : SeqL2 →L[ℂ] SeqL2}
    (hA : ∀ x : SeqL2, 0 ≤ (inner ℂ x (A x)).re ∧ (inner ℂ x (A x)).im = 0) (x y : SeqL2) :
    ‖inner ℂ x (A y)‖ ≤
      Real.sqrt (inner ℂ x (A x)).re * Real.sqrt (inner ℂ y (A y)).re := by
  set z : ℂ := inner ℂ x (A y)
  by_cases hz : z = 0
  · rw [hz, norm_zero]; positivity
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    let c : ℂ := starRingEnd ℂ z / (‖z‖ : ℂ)
    have hcz : c * z = (‖z‖ : ℂ) := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ z), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast; field_simp
    have hcc : starRingEnd ℂ c * c = 1 := by
      dsimp only [c]
      rw [map_div₀, starRingEnd_self_apply, Complex.conj_ofReal, div_mul_div_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; field_simp
    have hquad : ∀ t : ℝ, 0 ≤ (inner ℂ x (A x)).re + 2 * t * ‖z‖ +
        t ^ 2 * (inner ℂ y (A y)).re := by
      intro t
      have h0 := (hA (x + ((t : ℂ) * c) • y)).1
      have hsym : inner ℂ y (A x) = starRingEnd ℂ z :=
        hermitian_of_inner_im_zero (fun u ↦ (hA u).2) x y
      have h1 : (t : ℂ) * c * z = ((t * ‖z‖ : ℝ) : ℂ) := by
        rw [mul_assoc, hcz]; push_cast; ring
      have h2 : starRingEnd ℂ ((t : ℂ) * c) * starRingEnd ℂ z = ((t * ‖z‖ : ℝ) : ℂ) := by
        rw [← map_mul, h1, Complex.conj_ofReal]
      have h3 : starRingEnd ℂ ((t : ℂ) * c) * ((t : ℂ) * c) = ((t ^ 2 : ℝ) : ℂ) := by
        rw [map_mul, Complex.conj_ofReal]
        have : (t : ℂ) * starRingEnd ℂ c * ((t : ℂ) * c) =
            ((t : ℂ) ^ 2) * (starRingEnd ℂ c * c) := by ring
        rw [this, hcc, mul_one]; push_cast; ring
      have hexp : inner ℂ (x + ((t : ℂ) * c) • y) (A (x + ((t : ℂ) * c) • y)) =
          inner ℂ x (A x) + ((2 * t * ‖z‖ : ℝ) : ℂ) +
            ((t ^ 2 : ℝ) : ℂ) * inner ℂ y (A y) := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right, hsym]
        change inner ℂ x (A x) + starRingEnd ℂ ((t : ℂ) * c) * starRingEnd ℂ z +
          (t : ℂ) * c * (z + starRingEnd ℂ ((t : ℂ) * c) * inner ℂ y (A y)) = _
        push_cast at h1 h2 h3 ⊢
        linear_combination h1 + h2 + h3 * inner ℂ y (A y)
      rw [hexp, Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h0
      exact h0
    have hsq : ‖z‖ ^ 2 ≤ (inner ℂ x (A x)).re * (inner ℂ y (A y)).re := by
      by_cases hd : (inner ℂ y (A y)).re = 0
      · have hlin := hquad (-((inner ℂ x (A x)).re + 1) / (2 * ‖z‖))
        rw [hd, mul_zero, add_zero] at hlin
        have hval : 2 * (-((inner ℂ x (A x)).re + 1) / (2 * ‖z‖)) * ‖z‖ =
            -((inner ℂ x (A x)).re + 1) := by field_simp
        linarith
      · have hd_pos : 0 < (inner ℂ y (A y)).re := lt_of_le_of_ne (hA y).1 (Ne.symm hd)
        have hmin := hquad (-(‖z‖ / (inner ℂ y (A y)).re))
        have hval : 2 * (-(‖z‖ / (inner ℂ y (A y)).re)) * ‖z‖ +
            (-(‖z‖ / (inner ℂ y (A y)).re)) ^ 2 * (inner ℂ y (A y)).re =
            -(‖z‖ ^ 2 / (inner ℂ y (A y)).re) := by field_simp; ring
        exact (div_le_iff₀ hd_pos).mp (by linarith)
    calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
      _ ≤ Real.sqrt ((inner ℂ x (A x)).re * (inner ℂ y (A y)).re) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (inner ℂ x (A x)).re * Real.sqrt (inner ℂ y (A y)).re :=
        Real.sqrt_mul (hA x).1 _

private lemma spectralQuadForm_le_diagSqOp_sum {A : SeqL2 →L[ℂ] SeqL2}
    (hA : ∀ x : SeqL2, 0 ≤ (inner ℂ x (A x)).re ∧ (inner ℂ x (A x)).im = 0)
    {w : SeqL2} {α : ℕ → ℝ} (S : Finset ℕ) (hα_supp : ∀ k ∉ S, α k = 0)
    {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    (hpsd : ∀ z : SeqL2,
      (inner ℂ z (rankOneOp w w z)).re ≤ (inner ℂ z (diagSqOp α hα z)).re) :
    (inner ℂ (conjSeqL2 w) (A (conjSeqL2 w))).re ≤
      ∑ k ∈ S, (α k) ^ 2 * (inner ℂ (seqBasis k) (A (seqBasis k))).re := by
  have hrank_re : ∀ z : SeqL2, (inner ℂ z (rankOneOp w w z)).re = ‖inner ℂ w z‖ ^ 2 := fun z ↦ by
    rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm z w, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hw_zero : ∀ k : ℕ, α k = 0 → w k = 0 := by
    intro k hk
    have h := hpsd (seqBasis k)
    rw [hrank_re, inner_seqBasis_right, Complex.norm_conj, inner_seqBasis_diagSqOp] at h
    simp only [↓reduceIte, hk, zero_pow two_ne_zero, Complex.ofReal_zero, Complex.zero_re] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  have hconj_eq : conjSeqL2 w = ∑ k ∈ S, starRingEnd ℂ (w k) • seqBasis k := by
    ext n
    rw [conjSeqL2_apply, lp_sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, seqBasis_apply]
    by_cases hn : n ∈ S
    · rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn; simp [Ne.symm hkn]
      · intro hni; exact False.elim (hni hn)
    · rw [Finset.sum_eq_zero, hw_zero n (hα_supp n hn), map_zero]
      intro k hk; simp [show n ≠ k from fun h ↦ hn (h ▸ hk)]
  set R : ℝ := ∑ k ∈ S, if α k = 0 then (0 : ℝ) else ‖w k‖ ^ 2 / (α k) ^ 2
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity
  have hR_le : R ≤ 1 := by
    let c : ℕ → ℂ := fun k ↦ if α k = 0 then 0 else w k / (((α k) ^ 2 : ℝ) : ℂ)
    let z₀ : SeqL2 := ∑ k ∈ S, c k • seqBasis k
    have hinner_w : inner ℂ w z₀ = (R : ℂ) := by
      dsimp only [z₀, R]; rw [inner_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, inner_seqBasis_right]
      dsimp only [c]; split_ifs with hk
      · simp
      · rw [div_mul_eq_mul_div, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hdiag_z0 : diagSqOp α hα z₀ = ∑ k ∈ S, w k • seqBasis k := by
      dsimp only [z₀]; rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext n
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, diagSqOp_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, seqBasis_apply]
      by_cases hnk : n = k
      · subst hnk; simp only [↓reduceIte, mul_one, c]; split_ifs with hk
        · rw [hw_zero n hk, zero_mul]
        · have hne : (((α n) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hk
          field_simp
      · simp [hnk]
    have hinner_d : inner ℂ z₀ (diagSqOp α hα z₀) = (R : ℂ) := by
      rw [hdiag_z0]; dsimp only [z₀, R]; rw [sum_inner, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, inner_seqBasis_left, seqBasis_apply]
        simp only [↓reduceIte, mul_one, c]; split_ifs with hαk
        · simp
        · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _),
            Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      · intro j _ hjk
        rw [inner_smul_left, inner_smul_right, inner_seqBasis_left, seqBasis_apply]
        simp [Ne.symm hjk]
      · intro hki; exact False.elim (hki hk)
    have hle := hpsd z₀
    rw [hrank_re, hinner_w, hinner_d, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg hR_nonneg] at hle
    nlinarith
  have hexpand : (inner ℂ (conjSeqL2 w) (A (conjSeqL2 w))).re ≤
      (∑ k ∈ S, ‖w k‖ * Real.sqrt (inner ℂ (seqBasis k) (A (seqBasis k))).re) ^ 2 := by
    rw [hconj_eq, map_sum, sum_inner, Complex.re_sum, sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [inner_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    calc (w k * (starRingEnd ℂ (w j) * inner ℂ (seqBasis k) (A (seqBasis j)))).re
        ≤ ‖w k * (starRingEnd ℂ (w j) * inner ℂ (seqBasis k) (A (seqBasis j)))‖ :=
          Complex.re_le_norm _
      _ = ‖w k‖ * (‖w j‖ * ‖inner ℂ (seqBasis k) (A (seqBasis j))‖) := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ ‖w k‖ * (‖w j‖ *
            (Real.sqrt (inner ℂ (seqBasis k) (A (seqBasis k))).re *
              Real.sqrt (inner ℂ (seqBasis j) (A (seqBasis j))).re)) := by
          gcongr; exact psd_cauchy_schwarz hA (seqBasis k) (seqBasis j)
      _ = ‖w k‖ * Real.sqrt (inner ℂ (seqBasis k) (A (seqBasis k))).re *
            (‖w j‖ * Real.sqrt (inner ℂ (seqBasis j) (A (seqBasis j))).re) := by ring
  let u : ℕ → ℝ := fun k ↦ if α k = 0 then 0 else ‖w k‖ / |α k|
  let v : ℕ → ℝ := fun k ↦ |α k| * Real.sqrt (inner ℂ (seqBasis k) (A (seqBasis k))).re
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S u v
  have huv : ∑ k ∈ S, u k * v k =
      ∑ k ∈ S, ‖w k‖ * Real.sqrt (inner ℂ (seqBasis k) (A (seqBasis k))).re := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [u, v]; split_ifs with hk
    · rw [hw_zero k hk, norm_zero, zero_mul, zero_mul]
    · have habs : |α k| ≠ 0 := abs_ne_zero.mpr hk
      field_simp
  have hu2 : ∑ k ∈ S, (u k) ^ 2 = R := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [u]; split_ifs with hk
    · simp
    · rw [div_pow, sq_abs]
  have hv2 : ∑ k ∈ S, (v k) ^ 2 =
      ∑ k ∈ S, (α k) ^ 2 * (inner ℂ (seqBasis k) (A (seqBasis k))).re := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [v]; rw [mul_pow, sq_abs, Real.sq_sqrt (hA (seqBasis k)).1]
  rw [huv, hu2, hv2] at hcs
  have hsum_nonneg : 0 ≤ ∑ k ∈ S, (α k) ^ 2 * (inner ℂ (seqBasis k) (A (seqBasis k))).re :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (hA (seqBasis k)).1
  exact hexpand.trans (hcs.trans (by nlinarith))

private lemma integral_spectralQuadForm_le_diagSqOp
    {p α : ℕ → ℝ} (S : Finset ℕ) (hα_supp : ∀ k ∉ S, α k = 0)
    {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    {v : ℝ → SeqL2} (hv : Continuous v)
    (hpsd : ∀ (lam : ℝ) (z : SeqL2),
      (inner ℂ z (rankOneOp (v lam) (v lam) z)).re ≤ (inner ℂ z (diagSqOp α hα z)).re)
    {f : ℝ → (SeqL2 →L[ℂ] SeqL2)} (hf : f ∈ momentDensityClass p) :
    ((2 * Real.pi)⁻¹) * ∫ lam in (-Real.pi)..Real.pi, spectralQuadForm f v lam ≤
      ∑ k ∈ S, (α k) ^ 2 * p k := by
  have hint_lhs : IntervalIntegrable (fun lam ↦ spectralQuadForm f v lam)
      volume (-Real.pi) Real.pi := by
    simpa only [spectralQuadForm_def] using
      hf.2.1 (fun lam ↦ conjSeqL2 (v lam)) (continuous_conjSeqL2.comp hv)
  have hint_term : ∀ k ∈ S, IntervalIntegrable
      (fun lam ↦ (α k) ^ 2 * (inner ℂ (seqBasis k) (f lam (seqBasis k))).re)
      volume (-Real.pi) Real.pi := fun k _ ↦
    (hf.2.1 (fun _ ↦ seqBasis k) continuous_const).const_mul ((α k) ^ 2)
  have hint_rhs : IntervalIntegrable
      (fun lam ↦ ∑ k ∈ S, (α k) ^ 2 * (inner ℂ (seqBasis k) (f lam (seqBasis k))).re)
      volume (-Real.pi) Real.pi := by
    convert IntervalIntegrable.sum S hint_term using 1
    ext lam; simp
  have hsum_int : ∀ T : Finset ℕ,
      (∀ k ∈ T, IntervalIntegrable
        (fun lam ↦ (α k) ^ 2 * (inner ℂ (seqBasis k) (f lam (seqBasis k))).re)
        volume (-Real.pi) Real.pi) →
      (∫ lam in (-Real.pi)..Real.pi,
          ∑ k ∈ T, (α k) ^ 2 * (inner ℂ (seqBasis k) (f lam (seqBasis k))).re) =
        ∑ k ∈ T, ∫ lam in (-Real.pi)..Real.pi,
          (α k) ^ 2 * (inner ℂ (seqBasis k) (f lam (seqBasis k))).re := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert k T hk ih =>
      intro hT
      have h2 : ∀ j ∈ T, _ := fun j hj ↦ hT j (Finset.mem_insert_of_mem hj)
      have hT_int : IntervalIntegrable
          (fun lam ↦ ∑ j ∈ T, (α j) ^ 2 * (inner ℂ (seqBasis j) (f lam (seqBasis j))).re)
          volume (-Real.pi) Real.pi := by
        convert IntervalIntegrable.sum T h2 using 1
        ext lam; simp
      simp_rw [Finset.sum_insert hk]
      rw [intervalIntegral.integral_add (hT k (Finset.mem_insert_self k T)) hT_int, ih h2]
  have hle_int := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_lhs hint_rhs
    fun lam _ ↦ spectralQuadForm_le_diagSqOp_sum (hf.1 lam) S hα_supp (hpsd lam)
  have hrhs_eq :
      ((2 * Real.pi)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi,
          ∑ k ∈ S, (α k) ^ 2 * (inner ℂ (seqBasis k) (f lam (seqBasis k))).re =
        ∑ k ∈ S, (α k) ^ 2 * p k := by
    rw [hsum_int S hint_term, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((2 * Real.pi)⁻¹), mul_assoc,
      hf.2.2 k]
  calc ((2 * Real.pi)⁻¹) * ∫ lam in (-Real.pi)..Real.pi, spectralQuadForm f v lam
      ≤ ((2 * Real.pi)⁻¹) *
          ∫ lam in (-Real.pi)..Real.pi,
            ∑ k ∈ S, (α k) ^ 2 * (inner ℂ (seqBasis k) (f lam (seqBasis k))).re :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
    _ = ∑ k ∈ S, (α k) ^ 2 * p k := hrhs_eq

/-- Genuine Loewner PSD-cone KKT saddle-point theorem on `momentClassD00 p q` (`\label{thm2}`,
Section 5): if the rank-one spectral outer products `(A - h⁰)(A - h⁰)^*` and `h⁰ (h⁰)^*` are
Loewner-dominated by finitely supported diagonal multiplier operators `diagSqOp α` and
`diagSqOp β`, complementary slackness holds at `(f⁰, g⁰) ∈ D_{0,0}`, and `h⁰` minimizes
`Δ(·; f⁰, g⁰)` over `L₂⁻(f⁰ + g⁰)`, then `(h⁰; f⁰, g⁰)` is a saddle point on `D_{0,0}`, `h⁰` is
minimax, `(f⁰, g⁰)` is least favorable, and `Δ(f⁰, g⁰) = ∑ α_k² p_k + ∑ β_k² q_k`. -/
theorem theorem_5_1_psd_kkt
    {p q α β : ℕ → ℝ} (S_α S_β : Finset ℕ)
    (hα_supp : ∀ k ∉ S_α, α k = 0) (hβ_supp : ∀ k ∉ S_β, β k = 0)
    {hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2)}
    {hβ : BddAbove (Set.range fun k : ℕ ↦ (β k) ^ 2)}
    {f0 g0 : ℝ → (SeqL2 →L[ℂ] SeqL2)} (hmem0 : (f0, g0) ∈ momentClassD00 p q)
    {a h0 : ℕ → SeqL2}
    (ha_l1 : Summable (fun j ↦ ‖a j‖)) (hh0_l1 : Summable (fun j ↦ ‖h0 j‖))
    (hpsd_f : ∀ (lam : ℝ) (z : SeqL2),
      (inner ℂ z (rankOneOp (causalSpecEval a lam - causalSpecEval h0 lam)
        (causalSpecEval a lam - causalSpecEval h0 lam) z)).re ≤
        (inner ℂ z (diagSqOp α hα z)).re)
    (hpsd_g : ∀ (lam : ℝ) (z : SeqL2),
      (inner ℂ z (rankOneOp (causalSpecEval h0 lam) (causalSpecEval h0 lam) z)).re ≤
        (inner ℂ z (diagSqOp β hβ z)).re)
    (hcs_f : ((2 * Real.pi)⁻¹) *
      ∫ lam in (-Real.pi)..Real.pi,
        spectralQuadForm f0 (fun l ↦ causalSpecEval a l - causalSpecEval h0 l) lam =
        ∑ k ∈ S_α, (α k) ^ 2 * p k)
    (hcs_g : ((2 * Real.pi)⁻¹) *
      ∫ lam in (-Real.pi)..Real.pi, spectralQuadForm g0 (causalSpecEval h0) lam =
        ∑ k ∈ S_β, (β k) ^ 2 * q k)
    (h_opt0 : ∀ h : ℕ → SeqL2, IsCausalAdmissible (fun lam ↦ f0 lam + g0 lam) h →
      meanSquareError f0 g0 a h0 ≤ meanSquareError f0 g0 a h) :
    IsSaddlePoint (momentDensityClass p) (momentDensityClass q) a h0 f0 g0 ∧
      IsMinimaxSpecChar (momentDensityClass p) (momentDensityClass q) a h0 ∧
      IsLeastFavorable (momentDensityClass p) (momentDensityClass q) f0 g0
        (fun f g ↦ optimalMSE f g a) ∧
      optimalMSE f0 g0 a = (∑ k ∈ S_α, (α k) ^ 2 * p k) + (∑ k ∈ S_β, (β k) ^ 2 * q k) := by
  have hmem_prod := mem_momentClassD00_iff_mem_momentDensityClass.mp hmem0
  have hh0_adm : h0 ∈ commonCausalClass (momentDensityClass p) (momentDensityClass q) :=
    mem_commonCausalClass_momentDensityClass hh0_l1
  have hcont_sub : Continuous (fun l ↦ causalSpecEval a l - causalSpecEval h0 l) :=
    (continuous_causalSpecEval ha_l1).sub (continuous_causalSpecEval hh0_l1)
  have hcont_h0 : Continuous (causalSpecEval h0) := continuous_causalSpecEval hh0_l1
  have hmse0_eq : meanSquareError f0 g0 a h0 =
      (∑ k ∈ S_α, (α k) ^ 2 * p k) + (∑ k ∈ S_β, (β k) ^ 2 * q k) := by
    rw [meanSquareError_def, hcs_f, hcs_g]
  have hsad : IsSaddlePoint (momentDensityClass p) (momentDensityClass q) a h0 f0 g0 := by
    refine saddlePoint_of_sup_mse hh0_adm hmem_prod.1 hmem_prod.2
      (fun h hh ↦ h_opt0 h (hh f0 hmem_prod.1 g0 hmem_prod.2)) fun f hf g hg ↦ ?_
    rw [meanSquareError_def, hmse0_eq]
    exact add_le_add
      (integral_spectralQuadForm_le_diagSqOp S_α hα_supp hcont_sub hpsd_f hf)
      (integral_spectralQuadForm_le_diagSqOp S_β hβ_supp hcont_h0 hpsd_g hg)
  have hopt_eq : meanSquareError f0 g0 a h0 = optimalMSE f0 g0 a := by
    rw [optimalMSE_def]
    symm
    refine IsLeast.csInf_eq ⟨⟨h0, hh0_adm f0 hmem_prod.1 g0 hmem_prod.2, rfl⟩, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact h_opt0 h hh
  exact ⟨hsad, saddlePoint_implies_minimax hsad,
    saddlePoint_implies_leastFavorable hsad (fun _ hf l x ↦ (hf.1 l x).1)
      (fun _ hg l x ↦ (hg.1 l x).1) hopt_eq,
    hopt_eq.symm.trans hmse0_eq⟩

/-- Explicit counterexample (`a = Pi.single 0 (e_0 + e_1 + e_2)`) showing that the unconstrained
diagonal Lagrange equations of Section 5 (`New-Dubov-Appl_Stat-ArXiv-2025.tex`, lines 361–362)
admit no causal solution `h` when three or more harmonics are active. -/
theorem d00_diagonal_lagrange_three_mode_counterexample :
    let u : SeqL2 := seqBasis 0 + seqBasis 1 + seqBasis 2
    let a : ℕ → SeqL2 := Pi.single 0 u
    ¬ ∃ (h : ℕ → SeqL2) (α β : ℕ → ℝ)
        (hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2))
        (hβ : BddAbove (Set.range fun k : ℕ ↦ (β k) ^ 2)),
        rankOneOp (causalSpecEval a 0 - causalSpecEval h 0)
          (causalSpecEval a 0 - causalSpecEval h 0) = diagSqOp α hα ∧
        rankOneOp (causalSpecEval h 0) (causalSpecEval h 0) = diagSqOp β hβ := by
  intro u a
  rintro ⟨h, α, β, hα, hβ, hv_eq, hw_eq⟩
  set v : SeqL2 := causalSpecEval a 0 - causalSpecEval h 0
  set w : SeqL2 := causalSpecEval h 0
  have ha0 : causalSpecEval a 0 = u := by
    rw [causalSpecEval_def]; dsimp only; rw [tsum_eq_single 0] <;> simp_all [a]
  have hsum : v + w = u := by dsimp only [v, w]; rw [sub_add_cancel, ha0]
  have horth : ∀ {x : SeqL2} {γ : ℕ → ℝ} {hγ : BddAbove (Set.range fun k : ℕ ↦ (γ k) ^ 2)},
      rankOneOp x x = diagSqOp γ hγ → ∀ i j : ℕ, i ≠ j → x i = 0 ∨ x j = 0 := by
    intro x γ hγ heq i j hij
    have hm := congrArg (fun T : SeqL2 →L[ℂ] SeqL2 ↦ inner ℂ (seqBasis i) (T (seqBasis j))) heq
    rw [inner_seqBasis_diagSqOp] at hm
    simp only [rankOneOp_apply, inner_smul_right, inner_seqBasis_right, inner_seqBasis_left,
      hij, ↓reduceIte] at hm
    rcases mul_eq_zero.mp hm with hcj | hxi
    · exact Or.inr (starRingEnd_self_apply (x j) ▸
        (congrArg (starRingEnd ℂ) hcj).trans (map_zero _))
    · exact Or.inl hxi
  have hcoord : ∀ i : ℕ, i < 3 → v i ≠ 0 ∨ w i ≠ 0 := by
    intro i hi
    have hi_eq : v i + w i = 1 := by
      have happ := congrArg (fun x : SeqL2 ↦ x i) hsum
      simp only [lp.coeFn_add, Pi.add_apply, u, seqBasis_apply] at happ
      interval_cases i <;> simpa using happ
    by_contra hboth; push Not at hboth
    rw [hboth.1, hboth.2, add_zero] at hi_eq; exact zero_ne_one hi_eq
  rcases hcoord 0 (by omega) with hv0 | hw0 <;>
    rcases hcoord 1 (by omega) with hv1 | hw1 <;>
    rcases hcoord 2 (by omega) with hv2 | hw2
  · exact (horth hv_eq 0 1 (by omega)).elim hv0 hv1
  · exact (horth hv_eq 0 1 (by omega)).elim hv0 hv1
  · exact (horth hv_eq 0 2 (by omega)).elim hv0 hv2
  · exact (horth hw_eq 1 2 (by omega)).elim hw1 hw2
  · exact (horth hv_eq 1 2 (by omega)).elim hv1 hv2
  · exact (horth hw_eq 0 2 (by omega)).elim hw0 hw2
  · exact (horth hw_eq 0 1 (by omega)).elim hw0 hw1
  · exact (horth hw_eq 0 1 (by omega)).elim hw0 hw1

/-- Explicit rank-one least-favorable pair `(f⁰, g⁰)` and minimax filter `h⁰` with optimal value
`9 / 2` for the three-mode target `a = Pi.single 0 (e_0 + e_1 + e_2)` on `momentClassD00 p p`
with `p_k = 1` (`k < 3`) and `0` (`k ≥ 3`), proved via `theorem_5_1_psd_kkt` (`Section 5`). -/
theorem d00_three_mode_saddlePoint :
    let u : SeqL2 := seqBasis 0 + seqBasis 1 + seqBasis 2
    let p : ℕ → ℝ := fun k ↦ if k < 3 then 1 else 0
    let a : ℕ → SeqL2 := Pi.single 0 u
    let h0 : ℕ → SeqL2 := Pi.single 0 ((1 / 2 : ℂ) • u)
    let f0 : ℝ → (SeqL2 →L[ℂ] SeqL2) := fun _ ↦ rankOneOp u u
    (f0, f0) ∈ momentClassD00 p p ∧
      meanSquareError f0 f0 a h0 = 9 / 2 ∧
      optimalMSE f0 f0 a = 9 / 2 ∧
      IsSaddlePoint (momentDensityClass p) (momentDensityClass p) a h0 f0 f0 ∧
      IsMinimaxSpecChar (momentDensityClass p) (momentDensityClass p) a h0 ∧
      IsLeastFavorable (momentDensityClass p) (momentDensityClass p) f0 f0
        (fun f g ↦ optimalMSE f g a) := by
  intro u p a h0 f0
  have hu_conj : conjSeqL2 u = u := by
    ext k; simp only [conjSeqL2_apply, u, lp.coeFn_add, Pi.add_apply, seqBasis_apply]
    by_cases hk : k < 3
    · interval_cases k <;> norm_num
    · have h0' : k ≠ 0 := by omega
      have h1' : k ≠ 1 := by omega
      have h2' : k ≠ 2 := by omega
      simp [h0', h1', h2']
  have hu_inner : inner ℂ u u = 3 := by
    dsimp only [u]; simp only [inner_add_left, inner_add_right, inner_seqBasis_left, seqBasis_apply]
    norm_num
  have hf0_mem_p : f0 ∈ momentDensityClass p := by
    refine ⟨fun lam x ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [f0]
      rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm u x, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      exact ⟨by simp only [Complex.ofReal_re]; positivity, Complex.ofReal_im _⟩
    · exact (Complex.continuous_re.comp
        (hv.inner ((rankOneOp u u).continuous.comp hv))).intervalIntegrable _ _
    · dsimp only [f0, p]
      simp_rw [rankOneOp_apply, inner_smul_right, inner_seqBasis_right, inner_seqBasis_left,
        mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
      dsimp only [u]; simp only [lp.coeFn_add, Pi.add_apply, seqBasis_apply]
      by_cases hk : k < 3
      · interval_cases k <;> simp
      · have h0' : k ≠ 0 := by omega
        have h1' : k ≠ 1 := by omega
        have h2' : k ≠ 2 := by omega
        simp [hk, h0', h1', h2']
  have hmem0 : (f0, f0) ∈ momentClassD00 p p :=
    mem_momentClassD00_iff_mem_momentDensityClass.mpr ⟨hf0_mem_p, hf0_mem_p⟩
  have ha_eval : ∀ lam : ℝ, causalSpecEval a lam = u := fun lam ↦ by
    rw [causalSpecEval_def]; dsimp only; rw [tsum_eq_single 0] <;> simp_all [a]
  have hh0_eval : ∀ lam : ℝ, causalSpecEval h0 lam = (1 / 2 : ℂ) • u := fun lam ↦ by
    rw [causalSpecEval_def]; dsimp only; rw [tsum_eq_single 0] <;> simp_all [h0]
  have hsub_eval : ∀ lam : ℝ, causalSpecEval a lam - causalSpecEval h0 lam = (1 / 2 : ℂ) • u :=
    fun lam ↦ by
      rw [ha_eval lam, hh0_eval lam]; ext k
      simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hconj_half : conjSeqL2 ((1 / 2 : ℂ) • u) = (1 / 2 : ℂ) • u := by
    rw [conjSeqL2_smul, hu_conj]; norm_num
  have hhalf_f0 :
      ((2 * Real.pi)⁻¹) *
        ∫ lam in (-Real.pi)..Real.pi, spectralQuadForm f0 (fun _ ↦ (1 / 2 : ℂ) • u) lam =
          9 / 4 := by
    have hpt : ∀ lam : ℝ, spectralQuadForm f0 (fun _ ↦ (1 / 2 : ℂ) • u) lam = 9 / 4 := fun lam ↦ by
      rw [spectralQuadForm_def, hconj_half]; dsimp only [f0]
      rw [rankOneOp_apply, inner_smul_right, inner_smul_left, inner_smul_right, hu_inner]; norm_num
    simp_rw [hpt]; rw [intervalIntegral.integral_const, smul_eq_mul]
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
  have hh0_fn : causalSpecEval h0 = fun _ ↦ (1 / 2 : ℂ) • u := funext hh0_eval
  have hsub_fn : (fun l ↦ causalSpecEval a l - causalSpecEval h0 l) = fun _ ↦ (1 / 2 : ℂ) • u :=
    funext hsub_eval
  have hmse0_eq : meanSquareError f0 f0 a h0 = 9 / 2 := by
    rw [meanSquareError_def, hsub_fn, hh0_fn]; linarith [hhalf_f0]
  let S : Finset ℕ := {0, 1, 2}
  let α : ℕ → ℝ := fun k ↦ if k < 3 then Real.sqrt 3 / 2 else 0
  have hα_supp : ∀ k ∉ S, α k = 0 := fun k hk ↦ by
    have hge : ¬ k < 3 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hk; omega
    simp [α, hge]
  have hα_sq : ∀ k : ℕ, (α k) ^ 2 = if k < 3 then 3 / 4 else 0 := fun k ↦ by
    dsimp only [α]; split_ifs
    · rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    · norm_num
  have hα : BddAbove (Set.range fun k : ℕ ↦ (α k) ^ 2) := by
    refine ⟨1, ?_⟩; rintro _ ⟨k, rfl⟩; dsimp only; rw [hα_sq]; split_ifs <;> norm_num
  have hsum_val : ∑ k ∈ S, (α k) ^ 2 * p k = 9 / 4 := by simp [S, hα_sq, p]; norm_num
  have hpsd_half : ∀ z : SeqL2,
      (inner ℂ z (rankOneOp ((1 / 2 : ℂ) • u) ((1 / 2 : ℂ) • u) z)).re ≤
        (inner ℂ z (diagSqOp α hα z)).re := by
    intro z
    have hdiag_re : (inner ℂ z (diagSqOp α hα z)).re =
        (3 / 4 : ℝ) * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) := by
      have hterm : ∀ k : ℕ, inner ℂ (z k) (diagSqOp α hα z k) =
          (((α k) ^ 2 * ‖z k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
        rw [diagSqOp_apply, RCLike.inner_apply, mul_assoc, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast; ring
      rw [lp.inner_eq_tsum]; simp_rw [hterm]
      rw [tsum_eq_sum (s := S)]
      · rw [Complex.re_sum]; simp_rw [Complex.ofReal_re, hα_sq]; simp [S]; ring
      · intro k hk; rw [hα_supp k hk]; simp
    rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm z ((1 / 2 : ℂ) • u),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re, hdiag_re]
    have hin : inner ℂ ((1 / 2 : ℂ) • u) z = (1 / 2 : ℂ) * (z 0 + z 1 + z 2) := by
      simp only [u, inner_smul_left, inner_add_left, inner_seqBasis_left, one_div, map_inv₀,
        map_ofNat]
    rw [hin, norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 by norm_num]
    have htri : ‖z 0 + z 1 + z 2‖ ≤ ‖z 0‖ + ‖z 1‖ + ‖z 2‖ := by
      linarith [norm_add_le (z 0 + z 1) (z 2), norm_add_le (z 0) (z 1)]
    have hsq1 : ‖z 0 + z 1 + z 2‖ ^ 2 ≤ (‖z 0‖ + ‖z 1‖ + ‖z 2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z 0‖ - ‖z 1‖), sq_nonneg (‖z 0‖ - ‖z 2‖),
      sq_nonneg (‖z 1‖ - ‖z 2‖)]
  have ha_l1 : Summable (fun j ↦ ‖a j‖) := (coeffDecayCond_single 0 u).1
  have hh0_l1 : Summable (fun j ↦ ‖h0 j‖) := (coeffDecayCond_single 0 ((1 / 2 : ℂ) • u)).1
  have h_opt0 : ∀ h : ℕ → SeqL2, IsCausalAdmissible (fun lam ↦ f0 lam + f0 lam) h →
      meanSquareError f0 f0 a h0 ≤ meanSquareError f0 f0 a h := by
    intro h hh
    rw [hmse0_eq, meanSquareError_def]
    have hcont_h : Continuous (causalSpecEval h) := continuous_causalSpecEval hh.1
    have hcont_a : Continuous (causalSpecEval a) := continuous_causalSpecEval ha_l1
    have hint1 : IntervalIntegrable
        (fun lam ↦ spectralQuadForm f0 (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam)
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_re.comp ((continuous_conjSeqL2.comp (hcont_a.sub hcont_h)).inner
        ((rankOneOp u u).continuous.comp
          (continuous_conjSeqL2.comp (hcont_a.sub hcont_h))))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun lam ↦ spectralQuadForm f0 (causalSpecEval h) lam) volume (-Real.pi) Real.pi :=
      (Complex.continuous_re.comp ((continuous_conjSeqL2.comp hcont_h).inner
        ((rankOneOp u u).continuous.comp
          (continuous_conjSeqL2.comp hcont_h)))).intervalIntegrable _ _
    rw [← mul_add, ← intervalIntegral.integral_add hint1 hint2]
    have hpt_lb : ∀ lam : ℝ,
        (9 / 2 : ℝ) ≤
          spectralQuadForm f0 (fun l ↦ causalSpecEval a l - causalSpecEval h l) lam +
            spectralQuadForm f0 (causalSpecEval h) lam := by
      intro lam
      rw [spectralQuadForm_def, spectralQuadForm_def, ha_eval lam]; dsimp only [f0]
      rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right, inner_smul_right,
        conjSeqL2_sub, hu_conj, inner_sub_right, hu_inner]
      set z : ℂ := inner ℂ u (conjSeqL2 (causalSpecEval h lam))
      have hz1 :
          (inner ℂ (u - conjSeqL2 (causalSpecEval h lam)) u * ((3 : ℂ) - z)).re =
            (3 - z.re) ^ 2 + z.im ^ 2 := by
        rw [← inner_conj_symm (u - conjSeqL2 (causalSpecEval h lam)) u, inner_sub_right, hu_inner]
        change (starRingEnd ℂ ((3 : ℂ) - z) * ((3 : ℂ) - z)).re = _
        simp only [map_sub, map_ofNat, Complex.mul_re, Complex.sub_re, Complex.sub_im,
          Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]; ring
      have hz2 :
          (inner ℂ (conjSeqL2 (causalSpecEval h lam)) u * z).re = z.re ^ 2 + z.im ^ 2 := by
        rw [← inner_conj_symm (conjSeqL2 (causalSpecEval h lam)) u]
        change (starRingEnd ℂ z * z).re = _
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [mul_comm ((3 : ℂ) - z), hz1, mul_comm z, hz2]
      nlinarith [sq_nonneg (z.re - 3 / 2), sq_nonneg z.im]
    have hle_int := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      intervalIntegrable_const (hint1.add hint2) fun lam _ ↦ hpt_lb lam
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
    have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hconst_val : ((2 * Real.pi)⁻¹) * ((Real.pi - -Real.pi) * (9 / 2)) = 9 / 2 := by
      rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    linarith [mul_le_mul_of_nonneg_left hle_int (by positivity : 0 ≤ (2 * Real.pi)⁻¹)]
  have hkkt := theorem_5_1_psd_kkt S S hα_supp hα_supp (hα := hα) (hβ := hα) hmem0 ha_l1 hh0_l1
    (fun lam z ↦ by rw [hsub_eval lam]; exact hpsd_half z)
    (fun lam z ↦ by rw [hh0_eval lam]; exact hpsd_half z)
    (by rw [hsub_fn, hhalf_f0, hsum_val])
    (by rw [hh0_fn, hhalf_f0, hsum_val])
    h_opt0
  refine ⟨hmem0, hmse0_eq, ?_, hkkt.1, hkkt.2.1, hkkt.2.2.1⟩
  rw [hkkt.2.2.2, hsum_val]; norm_num

/-- Explicit single-harmonic (`M = 1`) producer witness for `AdmitsCanonicalFactorization`
(`Equations (7)–(9)` in Section 3). -/
theorem admitsCanonicalFactorization_singleMode :
    let e₀ : SeqL2 := seqBasis 0
    let v₀ : InnovSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
    let emb0 : InnovSpace 1 →L[ℂ] SeqL2 := ContinuousLinearMap.smulRight (innerSL ℂ v₀) e₀
    AdmitsCanonicalFactorization (fun _ ↦ rankOneOp e₀ e₀) (Pi.single 0 emb0) (fun _ ↦ emb0) := by
  intro e₀ v₀ emb0
  rcases singleMode_emb_props with ⟨_, hadj_emb0, hemb_proj, _, _, _, _, _⟩
  let phi0 : ℕ → (InnovSpace 1 →L[ℂ] SeqL2) := Pi.single 0 emb0
  exact
    { summable_sq := (hasSum_single 0 fun u hu ↦ by simp [hu]).summable
      hasSum_freq := fun lam ↦ by
        simpa [phi0] using hasSum_single (f := fun u : ℕ ↦
          Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • phi0 u) 0
          (fun u hu ↦ by simp [phi0, hu])
      factor_eq := fun _ ↦ by rw [hadj_emb0, hemb_proj] }

/-- Explicit single-harmonic (`M = 1`) producer witness for `IsInverseCausalFilter`
(`Equation (9)` in Section 3). -/
theorem isInverseCausalFilter_singleMode :
    let e₀ : SeqL2 := seqBasis 0
    let v₀ : InnovSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
    let emb0 : InnovSpace 1 →L[ℂ] SeqL2 := ContinuousLinearMap.smulRight (innerSL ℂ v₀) e₀
    let proj0 : SeqL2 →L[ℂ] InnovSpace 1 := ContinuousLinearMap.smulRight (innerSL ℂ e₀) v₀
    IsInverseCausalFilter (Pi.single 0 proj0) (fun _ ↦ proj0) (fun _ ↦ emb0) := by
  intro e₀ v₀ emb0 proj0
  rcases singleMode_emb_props with ⟨_, _, _, hproj_emb, _, _, _, _⟩
  let b0 : ℕ → (SeqL2 →L[ℂ] InnovSpace 1) := Pi.single 0 proj0
  exact
    { summable_sq := (hasSum_single 0 fun u hu ↦ by simp [hu]).summable
      hasSum_freq := fun lam ↦ by
        simpa [b0] using hasSum_single (f := fun u : ℕ ↦
          Complex.exp (-Complex.I * (u : ℂ) * (lam : ℂ)) • b0 u) 0
          (fun u hu ↦ by simp [b0, hu])
      left_inv_eq := fun _ ↦ hproj_emb }

end Papers.arxiv_2511_00990
