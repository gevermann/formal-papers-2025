module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Armstrong-Goodall, Yvain Bruned,
   "Birkhoff normal form via decorated trees", arXiv:2505.04547 (arXiv:2505.04547v1),
   https://arxiv.org/abs/2505.04547. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04547.ConcreteEval

/-!
# Concrete `d = 1` Cubic NLS Non-Vacuity and Source Discrepancy Witnesses

Provides explicit `d = 1, N = 0` Fourier coefficient evaluations proving non-vacuity of
`main_theorem` and compiling counterexamples to literal formulas in `arXiv:2505.04547v1`, under
standard Lean axioms.

## Main declarations

* `cubicNLS_main_theorem_nonvacuous`: nontriviality of `bnfGenerator 1 0 1`, `bnfGenerator 1 0 2`,
  `bnfHamiltonian 1 0 1 3`, `bnfHamiltonian 1 0 2 4`, and instantiation of `main_theorem`.
* `eq_F1_literal_minus_sign_counterexample`, `canonicalPoissonBracket_nlsH0_counterexample`:
  witnesses that `Eq.` (`Birkhoff_paper.tex:955`) has an inverted overall
  minus sign relative to `{H₀, F₁} = -H₁^{non-res}` and that `\label{def:poisson-brackets}`
  (`Birkhoff_paper.tex:829`) carries an `i` factor omitted in `Birkhoff_paper.tex:978`.
* `hamiltonian_H2_literal_counterexample`: witnesses that the `\mathscr{H}_2` reduction
  (`Birkhoff_paper.tex:1032`) omits `(1/2){{H₀, F₁}, F₁}^{res}` and the `F₁`-cubed bracket.
* `bnf_definition_index_counterexample`: witnesses that `Birkhoff_paper.tex:1068` omits
  `R_n^n(H₁)` (already at `n = 1, ℓ = 3`).
* `bnfGenerator_two_literal_1073_counterexample`: witnesses the sign, factor `4`, and missing `1/i`
  in the literal recursive `F_n` formula (`Birkhoff_paper.tex:1073`).
* `generator_F3_literal_1077_counterexample`, `generator_F3_literal_1082_counterexample`:
  witnesses for the two `F₃` expansion formulas (`Birkhoff_paper.tex:1077-1078, 1082-1084`).
* `main_theorem_boundary_succ_counterexample`: witnesses that at `ℓ = m + 1` (`m = 1, ℓ = 2`,
  permitted by `m < ℓ` in `Birkhoff_paper.tex:1820`), `\mathscr{H}_1^2` omits `\mathcal{T}_\circ^3`.

## Formalization Notes

* See `README.md#formalization-notes` for full mathematical context and references to
  `arXiv:2505.04547v1`.
-/

public section

namespace Papers.arxiv_2505_04547

open scoped BigOperators

private lemma coeff_mon1_eq_zero_of_deg_ne {D : ℕ} (a b : List ℤ) {f : FourierSeries 1}
    (hf : IsHomogeneousOfDeg D f) (hne : a.length + b.length ≠ D) :
    MvPowerSeries.coeff (mon1 a b) f = 0 := by
  by_contra hnz
  have hd := (isHomogeneousOfDeg_iff _ _).mp hf _ hnz
  rw [monomialDeg_mon1] at hd
  exact hne hd

/-- Joint non-vacuity witness for `main_theorem` (`d = 1, N = 0, m = 1, ℓ = 4, i = 2`): verifies
non-vanishing explicit Fourier coefficients for `F₁`, `F₂`, `\mathscr{H}_1^3`, `\mathscr{H}_2^4`,
and `main_theorem` evaluated on non-resonant and resonant sextic monomials. -/
theorem cubicNLS_main_theorem_nonvacuous :
    let m4 : FourierVar 1 →₀ ℕ := mon1 [1, -1] [0, 0]
    let m_nr6 : FourierVar 1 →₀ ℕ := mon1 [0, 0, 0] [-1, 0, 1]
    let m_res6 : FourierVar 1 →₀ ℕ := mon1 [0, 0, 1] [0, 0, 1]
    MvPowerSeries.coeff m4 (bnfGenerator 1 0 1) = 1 / 2 ∧
      MvPowerSeries.coeff m_nr6 (bnfGenerator 1 0 2) = 1 / 2 ∧
      MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 1 3) = -(Complex.I / 4) ∧
      MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 2 4) = -(Complex.I / 4) ∧
      (MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 1 4) =
          MvPowerSeries.coeff m_res6
            (nlsH0 1 + treeSum 1 0 (treesResLt 3) + treeSum 1 0 (treesCircleEq 3) +
              treeSum 1 0 (treesCircleRange 3 4)) ∧
        MvPowerSeries.coeff m_nr6 (bnfGenerator 1 0 2) =
          MvPowerSeries.coeff m_nr6 (treeSum 1 0 (treesNonResEq 3)) ∧
        MvPowerSeries.coeff m_nr6 (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 2)) =
          MvPowerSeries.coeff m_nr6 (-nonResPart 0 (treeSum 1 0 (treesCircleEq 3)))) := by
  intro m4 m_nr6 m_res6
  have hm4 : MvPowerSeries.coeff m4 (bnfGenerator 1 0 1) = 1 / 2 := by
    dsimp only [m4]; rw [evalF1Q_eq_coeff, evalF1Q_m4]; push_cast; ring
  have hmnr6 : MvPowerSeries.coeff m_nr6 (bnfGenerator 1 0 2) = 1 / 2 := by
    dsimp only [m_nr6]; rw [evalF2Q_eq_coeff, evalF2Q_m_nr6]; push_cast; ring
  have h0_res6 : MvPowerSeries.coeff m_res6 (nlsH0 1) = 0 := by
    dsimp only [m_res6]; rw [coeff_nlsH0_mon1, evalH0Q_m_res6]; simp
  have hr1_res6 : MvPowerSeries.coeff m_res6 (resPart 0 (nlsH1 1)) = 0 := by
    dsimp only [m_res6]; rw [evalH1ResQ_eq_coeff, evalH1ResQ_m_res6]; simp
  have h13_res6 : MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 1 3) = -(Complex.I / 4) := by
    dsimp only [m_res6]
    rw [bnfHamiltonian_one_three 1 (le_refl 0)]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [h0_res6, hr1_res6, evalH1F1Q_eq_coeff, evalH0F1_F1Q_eq_coeff,
      evalH1F1Q_m_res6, evalH0F1_F1Q_m_res6]
    push_cast; ring
  have h24_res6 : MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 2 4) = -(Complex.I / 4) := by
    dsimp only [m_res6]
    rw [bnfHamiltonian_two_four 1 (le_refl 0)]
    simp only [map_add, map_smul, smul_eq_mul, resBracket_def]
    have ha1 := coeff_mon1_eq_zero_of_deg_ne [0, 0, 1] [0, 0, 1]
      (isHomogeneousOfDeg_fourierPoissonBracket
        (isHomogeneousOfDeg_fourierPoissonBracket (isHomogeneousOfDeg_nlsH1 1)
          (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
        (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1))) (by decide)
    have ha2 := coeff_mon1_eq_zero_of_deg_ne [0, 0, 1] [0, 0, 1]
      (isHomogeneousOfDeg_fourierPoissonBracket
        (isHomogeneousOfDeg_resPart 0 (isHomogeneousOfDeg_nlsH1 1))
        (isHomogeneousOfDeg_bnfGenerator 1 0 (by decide : 1 ≤ 2))) (by decide)
    have ha3 := coeff_mon1_eq_zero_of_deg_ne [0, 0, 1] [0, 0, 1]
      (isHomogeneousOfDeg_fourierPoissonBracket
        (isHomogeneousOfDeg_fourierPoissonBracket
          (isHomogeneousOfDeg_fourierPoissonBracket (isHomogeneousOfDeg_nlsH0 1)
            (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
          (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
        (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1))) (by decide)
    rw [h0_res6, hr1_res6, ha1, ha2, ha3, coeff_resPart0_mon1 _ evalH1F1Q_eq_coeff,
      coeff_resPart0_mon1 _ evalH0F1_F1Q_eq_coeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd listPhase1_m_res6 h,
      ite_eq_left_iff.mpr fun h ↦ absurd listPhase1_m_res6 h,
      evalH1F1Q_m_res6, evalH0F1_F1Q_m_res6]
    push_cast; ring
  have hmain := main_theorem 1 (le_refl 0) (by decide : 1 ≤ 1) (by decide : 1 + 2 ≤ 4)
    (by decide : 1 ≤ 2)
  exact ⟨hm4, hmnr6, h13_res6, h24_res6,
    congrArg (MvPowerSeries.coeff m_res6) hmain.1,
    congrArg (MvPowerSeries.coeff m_nr6) hmain.2.1,
    congrArg (MvPowerSeries.coeff m_nr6) hmain.2.2⟩

/-- Counterexample witnessing that literal Eq. (`Birkhoff_paper.tex:955`), which
carries an extra overall minus sign `-H_{1,\Phi}^{non-res}`, fails `{H₀, F₁} = -H₁^{non-res}`
already at `d = 1, N = 0` on `u₁ u_{-1} ū₀²`. -/
theorem eq_F1_literal_minus_sign_counterexample :
    let m4 : FourierVar 1 →₀ ℕ := mon1 [1, -1] [0, 0]
    let literalF1 : FourierSeries 1 := -nonResPhaseFilter 0 (nlsH1 1)
    MvPowerSeries.coeff m4 (bnfGenerator 1 0 1) = 1 / 2 ∧
      MvPowerSeries.coeff m4 literalF1 = -(1 / 2) ∧
      MvPowerSeries.coeff m4 (fourierPoissonBracket (nlsH0 1) literalF1) ≠
        MvPowerSeries.coeff m4 (-nonResPart 0 (nlsH1 1)) := by
  intro m4 literalF1
  have hf1 : MvPowerSeries.coeff m4 (bnfGenerator 1 0 1) = 1 / 2 := by
    dsimp only [m4]; rw [evalF1Q_eq_coeff, evalF1Q_m4]; push_cast; ring
  have hlit : MvPowerSeries.coeff m4 literalF1 = -(1 / 2) := by
    dsimp only [literalF1]; rw [map_neg, ← bnfGenerator_one_eq_nonResPhaseFilter, hf1]
  have hne : MvPowerSeries.coeff m4 (fourierPoissonBracket (nlsH0 1) literalF1) ≠
      MvPowerSeries.coeff m4 (-nonResPart 0 (nlsH1 1)) := by
    have hbr : fourierPoissonBracket (nlsH0 1) literalF1 = nonResPart 0 (nlsH1 1) := by
      dsimp only [literalF1]; rw [fourierPoissonBracket_neg_right,
        fourierPoissonBracket_nlsH0_nonResPhaseFilter (le_refl 0), neg_neg]
    rw [hbr, map_neg]
    dsimp only [m4]; rw [evalH1NrQ_eq_coeff, evalH1NrQ_m4]
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at him
    norm_num at him
  exact ⟨hf1, hlit, hne⟩

/-- Counterexample witnessing that the literal `\mathscr{H}_2` display (`Birkhoff_paper.tex:1032`)
omits `(1/2){{H₀, F₁}, F₁}^{res}` at degree `6` (differing on `m_res6` by `-I/4 ≠ -I/2`) and omits
`(1/6){{{H₀, F₁}, F₁}, F₁}` at degree `8` (differing on `m_res8` by `I/4 ≠ I/2`). -/
theorem hamiltonian_H2_literal_counterexample :
    let m_res6 : FourierVar 1 →₀ ℕ := mon1 [0, 0, 1] [0, 0, 1]
    let m_res8 : FourierVar 1 →₀ ℕ := mon1 [0, 0, 1, 1] [0, 0, 1, 1]
    let literalH2 : FourierSeries 1 :=
      nlsH0 1 + resPart 0 (nlsH1 1) + resBracket 0 (nlsH1 1) (bnfGenerator 1 0 1) +
        (2 : ℂ)⁻¹ • fourierPoissonBracket (fourierPoissonBracket (nlsH1 1) (bnfGenerator 1 0 1))
          (bnfGenerator 1 0 1) +
        fourierPoissonBracket (resPart 0 (nlsH1 1)) (bnfGenerator 1 0 2)
    MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 2 4) = -(Complex.I / 4) ∧
      MvPowerSeries.coeff m_res6 literalH2 = -(Complex.I / 2) ∧
      MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 2 4) ≠
        MvPowerSeries.coeff m_res6 literalH2 ∧
      MvPowerSeries.coeff m_res8 (bnfHamiltonian 1 0 2 4) = Complex.I / 4 ∧
      MvPowerSeries.coeff m_res8 literalH2 = Complex.I / 2 ∧
      MvPowerSeries.coeff m_res8 (bnfHamiltonian 1 0 2 4) ≠
        MvPowerSeries.coeff m_res8 literalH2 := by
  intro m_res6 m_res8 literalH2
  have h24_res6 : MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 2 4) = -(Complex.I / 4) :=
    cubicNLS_main_theorem_nonvacuous.2.2.2.1
  have hlit_res6 : MvPowerSeries.coeff m_res6 literalH2 = -(Complex.I / 2) := by
    dsimp only [literalH2, m_res6]
    simp only [map_add, map_smul, smul_eq_mul, resBracket_def]
    rw [coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_nlsH0 1) (by decide),
      coeff_mon1_eq_zero_of_deg_ne _ _
        (isHomogeneousOfDeg_resPart 0 (isHomogeneousOfDeg_nlsH1 1)) (by decide),
      coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_fourierPoissonBracket
        (isHomogeneousOfDeg_fourierPoissonBracket (isHomogeneousOfDeg_nlsH1 1)
          (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
        (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1))) (by decide),
      coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_fourierPoissonBracket
        (isHomogeneousOfDeg_resPart 0 (isHomogeneousOfDeg_nlsH1 1))
        (isHomogeneousOfDeg_bnfGenerator 1 0 (by decide : 1 ≤ 2))) (by decide),
      coeff_resPart0_mon1 _ evalH1F1Q_eq_coeff]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd listPhase1_m_res6 h, evalH1F1Q_m_res6]
    push_cast; ring
  have h24_res8 : MvPowerSeries.coeff m_res8 (bnfHamiltonian 1 0 2 4) = Complex.I / 4 := by
    dsimp only [m_res8]
    rw [bnfHamiltonian_two_four 1 (le_refl 0)]
    simp only [map_add, map_smul, smul_eq_mul, resBracket_def]
    rw [coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_nlsH0 1) (by decide),
      coeff_mon1_eq_zero_of_deg_ne _ _
        (isHomogeneousOfDeg_resPart 0 (isHomogeneousOfDeg_nlsH1 1)) (by decide),
      coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_resPart 0
        (isHomogeneousOfDeg_fourierPoissonBracket
          (isHomogeneousOfDeg_nlsH1 1) (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1))))
        (by decide),
      coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_resPart 0
        (isHomogeneousOfDeg_fourierPoissonBracket
          (isHomogeneousOfDeg_fourierPoissonBracket (isHomogeneousOfDeg_nlsH0 1)
            (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))
          (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1)))) (by decide),
      evalH1F1_F1Q_eq_coeff, evalH1ResF2Q_eq_coeff, evalH0F1_F1_F1Q_eq_coeff]
    have hc : (2 : ℂ)⁻¹ * ((evalH1F1_F1Q [0, 0, 1, 1] [0, 0, 1, 1] : ℂ) * Complex.I) +
        (evalH1ResF2Q [0, 0, 1, 1] [0, 0, 1, 1] : ℂ) * Complex.I +
        (6 : ℂ)⁻¹ * ((evalH0F1_F1_F1Q [0, 0, 1, 1] [0, 0, 1, 1] : ℂ) * Complex.I) =
        (evalC4Q [0, 0, 1, 1] [0, 0, 1, 1] : ℂ) * Complex.I := by
      rw [evalC4Q_def]; push_cast; ring
    simp only [mul_zero, zero_add]; rw [hc, evalC4Q_m_res8]; push_cast; ring
  have hlit_res8 : MvPowerSeries.coeff m_res8 literalH2 = Complex.I / 2 := by
    dsimp only [literalH2, m_res8]
    simp only [map_add, map_smul, smul_eq_mul, resBracket_def]
    rw [coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_nlsH0 1) (by decide),
      coeff_mon1_eq_zero_of_deg_ne _ _
        (isHomogeneousOfDeg_resPart 0 (isHomogeneousOfDeg_nlsH1 1)) (by decide),
      coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_resPart 0
        (isHomogeneousOfDeg_fourierPoissonBracket
          (isHomogeneousOfDeg_nlsH1 1) (isHomogeneousOfDeg_bnfGenerator 1 0 (le_refl 1))))
        (by decide),
      evalH1F1_F1Q_eq_coeff, evalH1ResF2Q_eq_coeff,
      evalH1F1_F1Q_m_res8, evalH1ResF2Q_m_res8]
    push_cast; ring
  refine ⟨h24_res6, hlit_res6, ?_, h24_res8, hlit_res8, ?_⟩
  · rw [h24_res6, hlit_res6]; intro h
    have him := congrArg Complex.im h; simp at him
  · rw [h24_res8, hlit_res8]; intro h
    have him := congrArg Complex.im h; simp at him

/-- Counterexample witnessing that the unshifted `∑_{m=n+1}^ℓ (R_n^m(H₀) + R_n^m(H₁))` formula
in Definition (`Birkhoff_paper.tex:1068`) omits `R_n^n(H₁)` at degree `2n + 4` (for `n = 1, ℓ = 3`,
missing `R_1^1(H₁) = {H₁, F₁}` at `m_nr6`). -/
theorem bnf_definition_index_counterexample :
    let m_nr6 : FourierVar 1 →₀ ℕ := mon1 [0, 0, 0] [-1, 0, 1]
    let literalTruncDef : FourierSeries 1 :=
      bnfResonantPart 1 0 1 + ∑ m ∈ Finset.Icc 2 3,
        (truncationTerm (bnfGenerator 1 0) 1 m (nlsH0 1) +
         truncationTerm (bnfGenerator 1 0) 1 m (nlsH1 1))
    MvPowerSeries.coeff m_nr6 (bnfHamiltonian 1 0 1 3) = -(Complex.I / 2) ∧
      MvPowerSeries.coeff m_nr6 literalTruncDef = 0 ∧
      MvPowerSeries.coeff m_nr6 (bnfHamiltonian 1 0 1 3) ≠
        MvPowerSeries.coeff m_nr6 literalTruncDef := by
  intro m_nr6 literalTruncDef
  have h13 : MvPowerSeries.coeff m_nr6 (bnfHamiltonian 1 0 1 3) = -(Complex.I / 2) := by
    dsimp only [m_nr6]
    rw [bnfHamiltonian_one_three 1 (le_refl 0)]
    simp only [map_add, map_smul, smul_eq_mul]
    have h0 : MvPowerSeries.coeff (mon1 [0, 0, 0] [-1, 0, 1]) (nlsH0 1) = 0 := by
      rw [coeff_nlsH0_mon1, evalH0Q_m_nr6]; simp
    have h1r : MvPowerSeries.coeff (mon1 [0, 0, 0] [-1, 0, 1]) (resPart 0 (nlsH1 1)) = 0 := by
      rw [evalH1ResQ_eq_coeff, evalH1ResQ_m_nr6]; simp
    rw [h0, h1r, evalH1F1Q_eq_coeff, evalH0F1_F1Q_eq_coeff,
      evalH1F1Q_m_nr6, evalH0F1_F1Q_m_nr6]
    simp; ring
  have hlit : MvPowerSeries.coeff m_nr6 literalTruncDef = 0 := by
    dsimp only [literalTruncDef, m_nr6]
    have hnr : MvPowerSeries.coeff (mon1 [0, 0, 0] [-1, 0, 1]) (bnfResonantPart 1 0 1) = 0 := by
      have h0 := congrArg (MvPowerSeries.coeff (mon1 [0, 0, 0] [-1, 0, 1]))
        (nonResPart_bnfResonantPart (d := 1) (le_refl 0) 1)
      rw [coeff_nonResPart0_mon1 _ (fun _ _ ↦ rfl), MvPowerSeries.coeff_zero,
        listPhase1_m_nr6] at h0
      simpa using h0
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    have hs12 : truncSeqSet 1 2 = {[1, 1]} := by
      ext z; rw [mem_truncSeqSet_iff, Finset.mem_singleton]; constructor
      · rintro ⟨hp, hx, hs⟩
        have hlen : z.length = 2 := by
          have hs1 : z.sum = z.length := by
            clear hp hs; induction z with
            | nil => simp
            | cons a tl ih =>
              have ha := hx a List.mem_cons_self
              have ha1 : a = 1 := by omega
              rw [List.sum_cons, ha1, List.length_cons,
                ih fun x hmem ↦ hx x (List.mem_cons_of_mem a hmem)]
              omega
          omega
        rcases z with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
        have ha : a = 1 := by have := hx a (by simp); omega
        have hb : b = 1 := by have := hx b (by simp); omega
        simp [ha, hb]
      · rintro rfl; simp
    have hc11 : seqMultFactorial [1, 1] = 2 := by
      rw [seqMultFactorial_eq_prod_toFinset, show ([1, 1] : List ℕ).toFinset = {1} by decide,
        Finset.prod_singleton, show ([1, 1] : List ℕ).count 1 = 2 by decide]
      decide
    have hR0_2 : MvPowerSeries.coeff (mon1 [0, 0, 0] [-1, 0, 1])
        (truncationTerm (bnfGenerator 1 0) 1 2 (nlsH0 1)) = 0 := by
      have h0 : truncationTerm (bnfGenerator 1 0) 1 2 (nlsH0 1) = (2 : ℂ)⁻¹ •
          fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1))
            (bnfGenerator 1 0 1) := by
        simp [truncationTerm_def, hs12, hc11]
      rw [h0, map_smul, smul_eq_mul, evalH0F1_F1Q_eq_coeff, evalH0F1_F1Q_m_nr6]
      simp
    have hR1_2 : MvPowerSeries.coeff (mon1 [0, 0, 0] [-1, 0, 1])
        (truncationTerm (bnfGenerator 1 0) 1 2 (nlsH1 1)) = 0 :=
      coeff_mon1_eq_zero_of_deg_ne _ _
        (isHomogeneousOfDeg_truncationTerm (by decide : 2 ≤ 4) (isHomogeneousOfDeg_nlsH1 1)
          fun _ h1 _ ↦ isHomogeneousOfDeg_bnfGenerator 1 0 h1) (by decide)
    have hR0_3 : MvPowerSeries.coeff (mon1 [0, 0, 0] [-1, 0, 1])
        (truncationTerm (bnfGenerator 1 0) 1 3 (nlsH0 1)) = 0 :=
      coeff_mon1_eq_zero_of_deg_ne _ _
        (isHomogeneousOfDeg_truncationTerm (le_refl 2) (isHomogeneousOfDeg_nlsH0 1)
          fun _ h1 _ ↦ isHomogeneousOfDeg_bnfGenerator 1 0 h1) (by decide)
    have hR1_3 : MvPowerSeries.coeff (mon1 [0, 0, 0] [-1, 0, 1])
        (truncationTerm (bnfGenerator 1 0) 1 3 (nlsH1 1)) = 0 :=
      coeff_mon1_eq_zero_of_deg_ne _ _
        (isHomogeneousOfDeg_truncationTerm (by decide : 2 ≤ 4) (isHomogeneousOfDeg_nlsH1 1)
          fun _ h1 _ ↦ isHomogeneousOfDeg_bnfGenerator 1 0 h1) (by decide)
    rw [map_add, hnr, zero_add, hIcc, Finset.sum_pair (by decide), map_add, map_add, map_add,
      hR0_2, hR1_2, hR0_3, hR1_3]
    simp
  refine ⟨h13, hlit, ?_⟩
  rw [h13, hlit]; intro h
  have him := congrArg Complex.im h; simp at him

/-- Counterexample witnessing that the intermediate `F₃` expansion (`Birkhoff_paper.tex:1077-1078`),
which adds the already-cancelled `{{H₀, F₁}, F₂}_Φ^{non-res}` bracket alongside `{H₁^{res}, F₂}`,
disagrees with `bnfGenerator 1 0 3` on `m8_l = u₁⁴ ū₀³ ū₄` (`-23 / 864 ≠ -19 / 432`). -/
theorem generator_F3_literal_1077_counterexample :
    let m8_l : FourierVar 1 →₀ ℕ := mon1 [1, 1, 1, 1] [0, 0, 0, 4]
    let literalF3_1077 : FourierSeries 1 :=
      (2 : ℂ)⁻¹ • nonResPhiBracket 0 (fourierPoissonBracket (nlsH1 1) (bnfGenerator 1 0 1))
          (bnfGenerator 1 0 1) +
        nonResPhiBracket 0 (resPart 0 (nlsH1 1)) (bnfGenerator 1 0 2) +
        (6 : ℂ)⁻¹ • nonResPhiBracket 0
          (fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1))
            (bnfGenerator 1 0 1)) (bnfGenerator 1 0 1) +
        nonResPhiBracket 0 (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1))
          (bnfGenerator 1 0 2)
    MvPowerSeries.coeff m8_l (bnfGenerator 1 0 3) = -(19 : ℂ) / 432 ∧
      MvPowerSeries.coeff m8_l literalF3_1077 = -(23 : ℂ) / 864 ∧
      MvPowerSeries.coeff m8_l (bnfGenerator 1 0 3) ≠
        MvPowerSeries.coeff m8_l literalF3_1077 := by
  intro m8_l literalF3_1077
  have hF3 : MvPowerSeries.coeff m8_l (bnfGenerator 1 0 3) = -(19 : ℂ) / 432 := by
    dsimp only [m8_l]; rw [evalF3Q_eq_coeff, evalF3Q_m8l]; push_cast; ring
  have hlit : MvPowerSeries.coeff m8_l literalF3_1077 = -(23 : ℂ) / 864 := by
    have hdiff : literalF3_1077 = bnfGenerator 1 0 3 +
        nonResPhiBracket 0 (fourierPoissonBracket (nlsH0 1) (bnfGenerator 1 0 1))
          (bnfGenerator 1 0 2) := by
      dsimp only [literalF3_1077]; rw [bnfGenerator_three 1 (le_refl 0)]
    rw [hdiff]; dsimp only [m8_l]
    rw [map_add, evalF3Q_eq_coeff, nonResPhiBracket_def,
      coeff_nonResPhaseFilter0_mon1 _ evalH0F1_F2Q_eq_coeff]
    rw [listPhase1_m8l, evalF3Q_m8l, evalH0F1_F2Q_m8l]
    have h12 : ((-12 : ℤ) : ℂ) ≠ 0 := by norm_num
    simp only [ne_eq, OfNat.ofNat_ne_zero, neg_eq_zero, not_false_eq_true, ↓reduceIte]
    push_cast; field_simp [Complex.I_ne_zero, h12]; ring
  refine ⟨hF3, hlit, ?_⟩
  rw [hF3, hlit]; norm_num

/-- Counterexample witnessing that the substituted `F₃` display (`Birkhoff_paper.tex:1082-1084`)
drops the `(1/2){{H₀, F₁}, F₁}_Φ^{non-res}` half of `F₂` while retaining `{{H₀, F₁}, F₂}_Φ^{nr}`,
giving `-(1 / 108) ≠ -(19 / 432)` on `m8_l = u₁⁴ ū₀³ ū₄`. -/
theorem generator_F3_literal_1082_counterexample :
    let m8_l : FourierVar 1 →₀ ℕ := mon1 [1, 1, 1, 1] [0, 0, 0, 4]
    let F₁ := nonResPhaseFilter 0 (nlsH1 1)
    let F₂_half := nonResPhiBracket 0 (nlsH1 1) F₁
    let literalF3_1082 : FourierSeries 1 :=
      (2 : ℂ)⁻¹ • nonResPhiBracket 0 (fourierPoissonBracket (nlsH1 1) F₁) F₁ +
        nonResPhiBracket 0 (resPart 0 (nlsH1 1)) F₂_half +
        (6 : ℂ)⁻¹ • nonResPhiBracket 0
          (fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) F₁) F₁) F₁ +
        nonResPhiBracket 0 (fourierPoissonBracket (nlsH0 1) F₁) F₂_half
    MvPowerSeries.coeff m8_l (bnfGenerator 1 0 3) = -(19 : ℂ) / 432 ∧
      MvPowerSeries.coeff m8_l literalF3_1082 = -(1 : ℂ) / 108 ∧
      MvPowerSeries.coeff m8_l (bnfGenerator 1 0 3) ≠
        MvPowerSeries.coeff m8_l literalF3_1082 := by
  intro m8_l F₁ F₂_half literalF3_1082
  have hF3 : MvPowerSeries.coeff m8_l (bnfGenerator 1 0 3) = -(19 : ℂ) / 432 := by
    dsimp only [m8_l]; rw [evalF3Q_eq_coeff, evalF3Q_m8l]; push_cast; ring
  have hF1_eq : F₁ = bnfGenerator 1 0 1 := (bnfGenerator_one_eq_nonResPhaseFilter 1 0).symm
  have hlit : MvPowerSeries.coeff m8_l literalF3_1082 = -(1 : ℂ) / 108 := by
    have hl1 : ∀ l r, MvPowerSeries.coeff (mon1 l r)
        ((2 : ℂ)⁻¹ • fourierPoissonBracket (fourierPoissonBracket (nlsH1 1) F₁) F₁ +
          fourierPoissonBracket (resPart 0 (nlsH1 1)) F₂_half +
          (6 : ℂ)⁻¹ • fourierPoissonBracket
            (fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) F₁) F₁) F₁ +
          fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) F₁) F₂_half) =
        (((1 / 2 : ℚ) * evalH1F1_F1Q l r + evalH1ResF2HalfQ l r +
          (1 / 6 : ℚ) * evalH0F1_F1_F1Q l r +
          evalH0F1_F2HalfQ l r : ℚ) : ℂ) * Complex.I := fun l r ↦ by
      dsimp only [F₂_half]
      simp only [hF1_eq, map_add, map_smul, smul_eq_mul, evalH1F1_F1Q_eq_coeff,
        evalH0F1_F1_F1Q_eq_coeff, evalH1ResF2HalfQ_eq_coeff, evalH0F1_F2HalfQ_eq_coeff]
      push_cast; ring
    have hsum : literalF3_1082 = nonResPhaseFilter 0
        ((2 : ℂ)⁻¹ • fourierPoissonBracket (fourierPoissonBracket (nlsH1 1) F₁) F₁ +
          fourierPoissonBracket (resPart 0 (nlsH1 1)) F₂_half +
          (6 : ℂ)⁻¹ • fourierPoissonBracket
            (fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) F₁) F₁) F₁ +
          fourierPoissonBracket (fourierPoissonBracket (nlsH0 1) F₁) F₂_half) := by
      simp only [literalF3_1082, nonResPhiBracket_def, nonResPhaseFilter_add,
        nonResPhaseFilter_smul]
    rw [hsum]; dsimp only [m8_l]
    rw [coeff_nonResPhaseFilter0_mon1 _ hl1]
    have hv : ((1 / 2 : ℚ) * evalH1F1_F1Q [1, 1, 1, 1] [0, 0, 0, 4] +
        evalH1ResF2HalfQ [1, 1, 1, 1] [0, 0, 0, 4] +
        (1 / 6 : ℚ) * evalH0F1_F1_F1Q [1, 1, 1, 1] [0, 0, 0, 4] +
        evalH0F1_F2HalfQ [1, 1, 1, 1] [0, 0, 0, 4] : ℚ) = 1 / 18 := by
      rw [evalH1F1_F1Q_m8l, evalH1ResF2HalfQ_m8l, evalH0F1_F1_F1Q_m8l, evalH0F1_F2HalfQ_m8l]
      norm_num
    rw [hv, listPhase1_m8l]
    have h12 : ((-12 : ℤ) : ℂ) ≠ 0 := by norm_num
    simp only [ne_eq, OfNat.ofNat_ne_zero, neg_eq_zero, not_false_eq_true, ↓reduceIte]
    push_cast; field_simp [Complex.I_ne_zero, h12]; ring
  refine ⟨hF3, hlit, ?_⟩
  rw [hF3, hlit]; norm_num

/-- Counterexample witnessing that Theorem 1 (`\label{main_theorem}`, `Birkhoff_paper.tex:1820`)
requires `m + 2 ≤ ℓ` rather than `m < ℓ`: at `(d, N, m, ℓ) = (1, 0, 1, 2)`, `\mathscr{H}_1^2`
has degree-`6` coefficient `0` on `m_res6`, while `H₀ + treeSum 𝒯_r^{<3} + treeSum 𝒯_∘^3 +
treeSum 𝒯_∘^{3,2}` equals `-(I / 4)`. -/
theorem main_theorem_boundary_succ_counterexample :
    let m_res6 : FourierVar 1 →₀ ℕ := mon1 [0, 0, 1] [0, 0, 1]
    let literalRHS : FourierSeries 1 :=
      nlsH0 1 + treeSum 1 0 (treesResLt 3) + treeSum 1 0 (treesCircleEq 3) +
        treeSum 1 0 (treesCircleRange 3 2)
    MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 1 2) = 0 ∧
      MvPowerSeries.coeff m_res6 literalRHS = -(Complex.I / 4) ∧
      MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 1 2) ≠
        MvPowerSeries.coeff m_res6 literalRHS := by
  intro m_res6 literalRHS
  have h12 : MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 1 2) = 0 := by
    dsimp only [m_res6]
    rw [main_theorem_hamiltonian_at_succ 1 (le_refl 0) (le_refl 1), map_add,
      coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_nlsH0 1) (by decide),
      treeSum_def, treesResLt_three, Finset.sum_singleton, symmFactor_leaf, Nat.cast_one,
      inv_one, one_smul, evalTree_leaf_r,
      coeff_mon1_eq_zero_of_deg_ne _ _
        (isHomogeneousOfDeg_resPart 0 (isHomogeneousOfDeg_nlsH1 1)) (by decide),
      zero_add]
  have hlit : MvPowerSeries.coeff m_res6 literalRHS = -(Complex.I / 4) := by
    have hrng : treesCircleRange 3 2 = ∅ := by
      ext T; simp only [mem_treesCircleRange_iff, Finset.notMem_empty, iff_false, not_and]
      intro _ _ hgt hle _; omega
    have hzero : treeSum 1 0 (treesCircleRange 3 2) = 0 := by
      rw [hrng, treeSum_def, Finset.sum_empty]
    have hdeg6 : monomialDeg (mon1 [0, 0, 1] [0, 0, 1]) ≤ 2 * 3 := by
      rw [monomialDeg_mon1]; decide
    have h14' : bnfHamiltonian 1 0 1 4 = nlsH0 1 + treeSum 1 0 (treesResLt 3) +
        treeSum 1 0 (treesCircleEq 3) + treeSum 1 0 (treesCircleRange 3 4) :=
      main_theorem_hamiltonian 1 (le_refl 0) (le_refl 1) (by decide : 1 + 2 ≤ 4)
    have htrunc := congrArg (MvPowerSeries.coeff m_res6 ∘ truncDeg 3) h14'
    have hl : MvPowerSeries.coeff m_res6 (truncDeg 3 (bnfHamiltonian 1 0 1 4)) =
        MvPowerSeries.coeff m_res6 (bnfHamiltonian 1 0 1 3) := by
      simp only [bnfHamiltonian_def, truncDeg_truncDeg, show min 3 4 = 3 by decide]
    have hr34 :
        MvPowerSeries.coeff m_res6 (truncDeg 3 (treeSum 1 0 (treesCircleRange 3 4))) = 0 := by
      dsimp only [Function.comp_apply, m_res6]
      rw [coeff_truncDeg, ite_eq_left_iff.mpr fun h ↦ absurd hdeg6 h, treeSum_def, map_sum]
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hgt := (mem_treesCircleRange_iff.mp hT).2.2.1
      rw [coeff_mon1_eq_zero_of_deg_ne _ _ (isHomogeneousOfDeg_evalTree 1 0 T)
        (by simp; omega), mul_zero]
    have hr : MvPowerSeries.coeff m_res6 (truncDeg 3 (nlsH0 1 + treeSum 1 0 (treesResLt 3) +
        treeSum 1 0 (treesCircleEq 3) + treeSum 1 0 (treesCircleRange 3 4))) =
        MvPowerSeries.coeff m_res6 literalRHS := by
      dsimp only [Function.comp_apply, literalRHS, m_res6]
      rw [truncDeg_add, map_add, hr34, add_zero, hzero, add_zero, coeff_truncDeg,
        ite_eq_left_iff.mpr fun h ↦ absurd hdeg6 h]
    dsimp only [Function.comp_apply] at htrunc
    rw [hl, hr] at htrunc
    rw [← htrunc]
    exact cubicNLS_main_theorem_nonvacuous.2.2.1
  refine ⟨h12, hlit, ?_⟩
  rw [h12, hlit]; intro h
  have him := congrArg Complex.im h; simp at him

/-- Counterexample witnessing the factor-`i` mismatch between `\label{def:poisson-brackets}`
(`Birkhoff_paper.tex:829`, `canonicalPoissonBracket` with leading `i`) and the homological
calculation (`Birkhoff_paper.tex:978`, `fourierPoissonBracket` without `i`): on
`m4 = u₁ u_{-1} ū₀²`, `canonicalPoissonBracket (nlsH0 1) (+H_{1,Φ}^{non-res})` gives `1 / 2`
(and `-H_{1,Φ}^{non-res}` gives `-1 / 2`), whereas `-H₁^{non-res}` equals `-(Complex.I / 2)`. -/
theorem canonicalPoissonBracket_nlsH0_counterexample :
    let m4 : FourierVar 1 →₀ ℕ := mon1 [1, -1] [0, 0]
    let F₁_plus : FourierSeries 1 := nonResPhaseFilter 0 (nlsH1 1)
    let F₁_minus : FourierSeries 1 := -nonResPhaseFilter 0 (nlsH1 1)
    MvPowerSeries.coeff m4 (-nonResPart 0 (nlsH1 1)) = -(Complex.I / 2) ∧
      MvPowerSeries.coeff m4 (canonicalPoissonBracket (nlsH0 1) F₁_plus) = 1 / 2 ∧
      MvPowerSeries.coeff m4 (canonicalPoissonBracket (nlsH0 1) F₁_minus) = -(1 / 2) ∧
      MvPowerSeries.coeff m4 (canonicalPoissonBracket (nlsH0 1) F₁_plus) ≠
        MvPowerSeries.coeff m4 (-nonResPart 0 (nlsH1 1)) ∧
      MvPowerSeries.coeff m4 (canonicalPoissonBracket (nlsH0 1) F₁_minus) ≠
        MvPowerSeries.coeff m4 (-nonResPart 0 (nlsH1 1)) := by
  intro m4 F₁_plus F₁_minus
  have hnr : MvPowerSeries.coeff m4 (-nonResPart 0 (nlsH1 1)) = -(Complex.I / 2) := by
    dsimp only [m4]; rw [map_neg, evalH1NrQ_eq_coeff, evalH1NrQ_m4]; push_cast; ring
  have hfb : MvPowerSeries.coeff m4 (fourierPoissonBracket (nlsH0 1) F₁_plus) =
      -(Complex.I / 2) := by
    dsimp only [F₁_plus]
    rw [fourierPoissonBracket_nlsH0_nonResPhaseFilter (le_refl 0), hnr]
  have hp : MvPowerSeries.coeff m4 (canonicalPoissonBracket (nlsH0 1) F₁_plus) = 1 / 2 := by
    rw [coeff_canonicalPoissonBracket, hfb]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ring_nf; rw [Complex.I_sq]; ring
  have hm : MvPowerSeries.coeff m4 (canonicalPoissonBracket (nlsH0 1) F₁_minus) = -(1 / 2) := by
    dsimp only [F₁_minus]
    rw [coeff_canonicalPoissonBracket, fourierPoissonBracket_neg_right, map_neg, mul_neg,
      ← coeff_canonicalPoissonBracket, hp]
  refine ⟨hnr, hp, hm, ?_, ?_⟩
  · rw [hp, hnr]; intro h
    have him := congrArg Complex.im h; simp at him
  · rw [hm, hnr]; intro h
    have him := congrArg Complex.im h; simp at him

/-- Counterexample witnessing that literal Eq. (`Birkhoff_paper.tex:1073`), which multiplies
`R_{n-1}^n(H₀) + R_{n-1}^{n-1}(H₁)` by real `-ℱ_{n+1,N}(k) = -1 / (2 Φ_{n+1})` on non-resonant
modes rather than dividing by `(i / 2) Φ`, differs from `bnfGenerator 1 0 2` on
`m_nr6 = u₀³ ū_{-1} ū₀ ū₁` (`-(Complex.I / 8) ≠ 1 / 2`). -/
theorem bnfGenerator_two_literal_1073_counterexample :
    let m_nr6 : FourierVar 1 →₀ ℕ := mon1 [0, 0, 0] [-1, 0, 1]
    let Rsum : FourierSeries 1 :=
      truncationTerm (bnfGenerator 1 0) 1 2 (nlsH0 1) +
        truncationTerm (bnfGenerator 1 0) 1 1 (nlsH1 1)
    let literalF2_1073 : FourierSeries 1 := fun m ↦
      if |(monomialPhase m : ℝ)| > 0 then
        -(1 / (2 * (monomialPhase m : ℂ))) * MvPowerSeries.coeff m Rsum else 0
    MvPowerSeries.coeff m_nr6 (bnfGenerator 1 0 2) = 1 / 2 ∧
      MvPowerSeries.coeff m_nr6 literalF2_1073 = -(Complex.I / 8) ∧
      MvPowerSeries.coeff m_nr6 (bnfGenerator 1 0 2) ≠
        MvPowerSeries.coeff m_nr6 literalF2_1073 := by
  intro m_nr6 Rsum literalF2_1073
  have hf2 : MvPowerSeries.coeff m_nr6 (bnfGenerator 1 0 2) = 1 / 2 :=
    cubicNLS_main_theorem_nonvacuous.2.1
  have hR : MvPowerSeries.coeff m_nr6 Rsum = -(Complex.I / 2) := by
    have hph : monomialPhase m_nr6 = -2 := by
      dsimp only [m_nr6]; rw [monomialPhase_mon1]; decide
    have hfn := congrArg (MvPowerSeries.coeff m_nr6)
      (bnfGenerator_eq_nonResPhaseFilter_truncationTerm (d := 1) 0 (by decide : 2 ≤ 2))
    change MvPowerSeries.coeff m_nr6 (bnfGenerator 1 0 2) =
      MvPowerSeries.coeff m_nr6 (nonResPhaseFilter 0 Rsum) at hfn
    rw [hfn, coeff_nonResPhaseFilter, hph,
      ite_eq_left_iff.mpr fun h ↦ by norm_num at h] at hf2
    have hden : (Complex.I / 2) * ((-2 : ℤ) : ℂ) ≠ 0 := by norm_num [Complex.I_ne_zero]
    rw [div_eq_iff hden] at hf2
    rw [hf2]; push_cast; ring
  have hlit : MvPowerSeries.coeff m_nr6 literalF2_1073 = -(Complex.I / 8) := by
    have hph : monomialPhase m_nr6 = -2 := by
      dsimp only [m_nr6]; rw [monomialPhase_mon1]; decide
    change (if |(monomialPhase m_nr6 : ℝ)| > 0 then
        -(1 / (2 * (monomialPhase m_nr6 : ℂ))) * MvPowerSeries.coeff m_nr6 Rsum else 0) = _
    rw [hph, ite_eq_left_iff.mpr fun h ↦ by norm_num at h, hR]
    push_cast; ring
  refine ⟨hf2, hlit, ?_⟩
  rw [hf2, hlit]; intro h
  have him := congrArg Complex.im h; simp at him

end Papers.arxiv_2505_04547

end
