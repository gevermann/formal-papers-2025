module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: D
Bhanu Prakash and D K K Vamsi, "Dynamics and Control of Additional Food Provided Prey-Predator
Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition among
Predators", arXiv:2504.18035 (v1), https://arxiv.org/abs/2504.18035. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2504_18035.Bifurcation
public import Papers.arxiv_2504_18035.HopfHysteresis
public import Papers.arxiv_2504_18035.GlobalDynamics
public import Papers.arxiv_2504_18035.OptimalControl

/-!
# Formalization Notes Counterexamples (`arXiv:2504.18035v1`)

Machine-checked counterexamples on genuine parameter tuples satisfying every standing and local
assumption of D Bhanu Prakash and D K K Vamsi, *Dynamics and Control of Additional Food Provided
Prey-Predator Systems exhibiting Holling Type-III Functional Response and Intra-specific Competition
among Predators* (`arXiv:2504.18035v1`), corresponding to the six items documented in
`README.md#formalization-notes`:

1. `erratum_lemma_3iscdintcond_lower_bound`: Section 4, Lemma `\ref{3iscdintcond}` (lines 322, 393)
   omits `(δ - m)` from the denominator of the lower bound on `x^*`.
2. `erratum_thm_inteqstab3iscd_part_b`: Subsection 5.1, Theorem `\ref{inteqstab3iscd}`(b) (line 399)
   claims an interior equilibrium is `"saddle otherwise"`, failing both when `x^* ≥ √(1 + αξ)`
   (unstable focus/node via Hopf) and when `x^* ≤ ε / (1 + ε/γ)` (locally asymptotically stable).
3. `erratum_sec6_1_W_dot_D2H_denominator`: Subsection 6.1, line 466 omits the denominator
   `γ^4 (1 + αξ + γ^2)` present in line 457 when computing `W^T [D^2 H(E_1; ξ^*)(V, V)]`.
4. `erratum_sec6_2_saddle_node_at_eqTwo`: Subsection 6.2, Theorem on lines 484–486, proof lines 509
   and 533, and line 540 claim `W^T H_ξ(E_2; ξ^*) ≠ 0` (saddle-node bifurcation) and collision
   `E^* = E_2` at `ξ^* = m / (δ - m α)`, whereas `E_2(ξ^*) = E_0 = (0, 0)` and `W^T H_ξ = 0`.
5. `erratum_sec7_8_bistability_when_phiTwo_neg`: Sections 7–8 (lines 616, 632, 640) state that
   both `E_1` and `E^*` are stable in `A_{13}, A_{14}, A_{25}, A_{35}` (`φ_2(α, ξ) < 0`),
   whereas no positive interior equilibrium `E^*` exists when `φ_2(α, ξ) < 0` and `(δ - m)γ^2 +
   δξ - m(1 + αξ) < 0` with `x^2 ≤ γ^2`.
6. `erratum_sec9_1_singular_arc_alpha_second_eq`: Subsection 9.1, `\eqref{3iscdapbyq2}` (line 778)
   writes `-2ε` instead of `-ε y` inside `(δ - m - ε y)` and retains redundant `(1 + αξ)` factors.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2504_18035

/-- **Erratum 1 (`arXiv:2504.18035v1`, Section 4, Lemma `\ref{3iscdintcond}`, lines 322 & 393)**:
at the genuine parameter tuple `γ = 1, α = 1, ξ = 1, δ = 20, m = 1, ε = 1` (all strictly positive,
`m < δ`, and `δ ξ - m (1 + α ξ) = 18 > -19 = -γ^2 (δ - m)`), an interior equilibrium
`(x^*, y^*) ∈ posQuad` exists and every such equilibrium satisfies `1/20 < x^* < 1/2`, violating
the paper's printed lower bound `ε / (1 + ε / γ) = 1 / 2 < x^*`. -/
theorem erratum_lemma_3iscdintcond_lower_bound :
    (∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField 1 20 1 1 1 1 (x, y) = 0) ∧
    ∀ x y : ℝ, (x, y) ∈ posQuad → rescaledField 1 20 1 1 1 1 (x, y) = 0 →
      (1 : ℝ) / 20 < x ∧ x < (1 : ℝ) / (1 + 1 / 1) := by
  refine ⟨?_, fun x y hxy heq ↦ ?_⟩
  · obtain ⟨x, y, hx, _, hy, _, _, _, heq⟩ :=
      exists_interiorEquilibrium (γ := 1) (δ := 20) (m := 1) (ε := 1) (α := 1) (ξ := 1)
        one_pos one_pos zero_le_one zero_le_one (by norm_num)
    exact ⟨x, y, ⟨hx, hy⟩, heq⟩
  · rw [mem_posQuad_iff] at hxy
    have hlb := (interiorEquilibrium_fst_gt_of_one_le_alpha (γ := 1) (δ := 20) (m := 1)
      (ε := 1) (α := 1) (ξ := 1) one_pos (by norm_num) one_pos le_rfl zero_le_one (by norm_num)
      hxy.1 hxy.2 heq).1
    have hden : 0 < 1 + x ^ 2 + 1 := by positivity
    have hfst : x * (1 - x) - x ^ 2 * y / (1 + x ^ 2 + 1) = 0 := by
      have hf := congrArg Prod.fst heq
      simpa [rescaledField_apply, rescaledFst_def] using hf
    have hsnd : 20 * (x ^ 2 + 1) * y / (1 + x ^ 2 + 1) - y - y ^ 2 = 0 := by
      have hs := congrArg Prod.snd heq
      simpa [rescaledField_apply, rescaledSnd_def] using hs
    have hy_eq : x * y = (1 - x) * (1 + x ^ 2 + 1) := by
      have hmul : x * (x * y - (1 - x) * (1 + x ^ 2 + 1)) = 0 := by
        field_simp [hden.ne'] at hfst
        linarith
      rcases mul_eq_zero.mp hmul with hx0 | hlin
      · exact absurd hx0 hxy.1.ne'
      · linarith
    have hy_val : y = (19 * x ^ 2 + 18) / (1 + x ^ 2 + 1) := by
      have hmul : y * (y * (1 + x ^ 2 + 1) - (19 * x ^ 2 + 18)) = 0 := by
        field_simp [hden.ne'] at hsnd
        linarith
      rcases mul_eq_zero.mp hmul with hy0 | hlin
      · exact absurd hy0 hxy.2.ne'
      · rw [eq_div_iff hden.ne']; linarith
    have hx_lt_half : x < 1 / 2 := by
      by_contra hge; push Not at hge
      have hxy_le : x * y ≤ 9 / 4 := by
        rw [hy_eq]; nlinarith [sq_nonneg x]
      have hy_gt : 7 < y := by
        rw [hy_val, lt_div_iff₀ hden]; nlinarith [sq_nonneg x]
      nlinarith
    refine ⟨?_, ?_⟩
    · norm_num at hlb ⊢; exact hlb
    · norm_num; exact hx_lt_half

/-- **Erratum 2 (`arXiv:2504.18035v1`, Subsection 5.1, Theorem `\ref{inteqstab3iscd}`(b),
line 399)**: Theorem `\ref{inteqstab3iscd}`(b) asserts that an interior equilibrium is a saddle
whenever part (a) fails. In fact:
1. At `γ = 15, α = 1/10, ξ = 9/20, δ = 9/20, m = 7/25, ε = 7/200`, an interior equilibrium
   `(x^*, y^*) ∈ posQuad` exists with `x^* > 8/5 > √(209/200) = √(1 + αξ)` (violating part (a)),
   yet `Det J(x^*, y^*) > 0` and `Tr J(x^*, y^*) > 0` (unstable focus/node, not a saddle).
2. At `γ = 1, α = 1, ξ = 1, δ = 20, m = 1, ε = 1`, an interior equilibrium `(x^*, y^*) ∈ posQuad`
   exists with `x^* < 1/2 = ε / (1 + ε / γ)` (violating part (a)), yet `Det J(x^*, y^*) > 0` and
   `Tr J(x^*, y^*) < 0` (locally asymptotically stable, not a saddle). -/
theorem erratum_thm_inteqstab3iscd_part_b :
    (∃ x y : ℝ, (x, y) ∈ posQuad ∧
      rescaledField 15 (9 / 20) (7 / 25) (7 / 200) (1 / 10) (9 / 20) (x, y) = 0 ∧
      1 + (1 / 10 : ℝ) * (9 / 20) < x ^ 2 ∧
      0 < (rescaledJacobian 15 (9 / 20) (7 / 25) (7 / 200) (1 / 10) (9 / 20) x y).det ∧
      0 < (rescaledJacobian 15 (9 / 20) (7 / 25) (7 / 200) (1 / 10) (9 / 20) x y).trace) ∧
    (∃ x y : ℝ, (x, y) ∈ posQuad ∧
      rescaledField 1 20 1 1 1 1 (x, y) = 0 ∧
      x < (1 : ℝ) / (1 + 1 / 1) ∧
      0 < (rescaledJacobian 1 20 1 1 1 1 x y).det ∧
      (rescaledJacobian 1 20 1 1 1 1 x y).trace < 0 ∧
      ODE.IsLocallyAsymptoticallyStable (rescaledField 1 20 1 1 1 1) (x, y)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, hxy, heq, htr, hdet, _⟩ := hopf_benchmark_unstable_at_035
    rw [mem_posQuad_iff] at hxy
    have htr_eq := rescaledJacobian_trace_eq_of_interior (by norm_num) (by norm_num)
      (by norm_num) hxy.1.ne' hxy.2.ne' heq
    rw [htr_eq] at htr
    have h1 : 0 < x * y * (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) /
        (1 + x ^ 2 + (1 / 10 : ℝ) * (9 / 20)) ^ 2 := by
      have : 0 < x / 15 + (7 / 200 : ℝ) * y :=
        add_pos (div_pos hxy.1 (by norm_num)) (mul_pos (by norm_num) hxy.2)
      linarith
    have h2 : 0 < x * y * (x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20)) :=
      (div_pos_iff_of_pos_right (by positivity)).mp h1
    have h3 : 0 < x ^ 2 - 1 - (1 / 10 : ℝ) * (9 / 20) :=
      pos_of_mul_pos_right h2 (mul_pos hxy.1 hxy.2).le
    exact ⟨x, y, hxy, heq, by linarith, hdet, htr_eq ▸ htr⟩
  · obtain ⟨⟨x, y, hxy, heq⟩, hbounds⟩ := erratum_lemma_3iscdintcond_lower_bound
    obtain ⟨hlb, hub⟩ := hbounds x y hxy heq
    rw [mem_posQuad_iff] at hxy
    have hden : 0 < 1 + x ^ 2 + 1 * 1 := by positivity
    have htr : (rescaledJacobian 1 20 1 1 1 1 x y).trace < 0 := by
      rw [rescaledJacobian_trace_eq_of_interior one_ne_zero zero_le_one zero_le_one
        hxy.1.ne' hxy.2.ne' heq]
      have hneg : x * y * (x ^ 2 - 1 - 1 * 1) / (1 + x ^ 2 + 1 * 1) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hxy.1.le hxy.2.le) (by nlinarith))
          (sq_nonneg _)
      linarith [hxy.1, hxy.2]
    have hdet : 0 < (rescaledJacobian 1 20 1 1 1 1 x y).det := by
      rw [rescaledJacobian_det_eq_of_interior one_ne_zero zero_le_one zero_le_one
        hxy.1.ne' hxy.2.ne' heq]
      have hnum : 0 < 1 / 1 + (1 + 1 * 1 - x ^ 2) * y / (1 + 1 * 1 + x ^ 2) ^ 2 := by
        have hpos : 0 ≤ (1 + 1 * 1 - x ^ 2) * y / (1 + 1 * 1 + x ^ 2) ^ 2 :=
          div_nonneg (mul_nonneg (by nlinarith) hxy.2.le) (sq_nonneg _)
        linarith
      have ht1 : 0 < 2 * 20 * x ^ 3 * y * (1 + 1 * 1 - 1) / (1 + x ^ 2 + 1 * 1) ^ 3 :=
        div_pos (by nlinarith [pow_pos hxy.1 3, hxy.2]) (pow_pos hden 3)
      have ht2 : 0 < 1 * x * y *
          (1 / 1 + (1 + 1 * 1 - x ^ 2) * y / (1 + 1 * 1 + x ^ 2) ^ 2) :=
        mul_pos (mul_pos (mul_pos one_pos hxy.1) hxy.2) hnum
      exact add_pos ht1 (by simpa only [add_right_comm] using ht2)
    exact ⟨x, y, hxy, heq, hub, hdet, htr,
      ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz heq
        (hasFDerivAt_rescaledField (by simpa using hden.ne')) htr hdet⟩

/-- **Erratum 3 (`arXiv:2504.18035v1`, Subsection 6.1, line 466)**:
at `γ = 1, α = 1, ε = 1/2, δ = 8, m = 6, ξ = 2`, the true value of `W ⬝ᵥ D²H(E₁; ξ^*)(V, V)`
(with the denominator `γ^4 (1 + αξ + γ^2) = 4` from line 457) is `-24`, whereas the expression
on line 466 omitting that denominator equals `-96 ≠ -24`. -/
theorem erratum_sec6_1_W_dot_D2H_denominator :
    let d2HVV : Fin 2 → ℝ :=
      ![2 * (1 + 1 * 2 - 1 ^ 2) / (1 * (1 + 1 * 2 + 1 ^ 2)),
        (-2 * (1 / 2) * (1 + 1 * 2 + 1 ^ 2) ^ 3 - 4 * 8 * 1 ^ 3 * (1 + 1 * 2 - 2)) /
          (1 ^ 4 * (1 + 1 * 2 + 1 ^ 2))]
    transcriticalVecW ⬝ᵥ d2HVV = -24 ∧
    -2 * (1 / 2 : ℝ) * (1 + 1 * 2 + 1 ^ 2) ^ 3 - 4 * 8 * 1 ^ 3 * (1 + 1 * 2 - 2) = -96 ∧
    transcriticalVecW ⬝ᵥ d2HVV ≠
      -2 * (1 / 2 : ℝ) * (1 + 1 * 2 + 1 ^ 2) ^ 3 - 4 * 8 * 1 ^ 3 * (1 + 1 * 2 - 2) := by
  dsimp only
  simp only [transcriticalVecW_def, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-- **Erratum 4 (`arXiv:2504.18035v1`, Subsection 6.2, lines 484–486, 509, 533, 540)**:
at `γ = 1, α = 1, ε = 1/2, δ = 8, m = 6` and `ξ^* = m / (δ - m α) = 3`:
1. `δ ξ^* - m (1 + α ξ^*) = 0`, so `E_2(3) = (0, 0) = E_0` and the true partial derivative
   `W ⬝ᵥ ∂_ξ H(E_2(3); 3)` is `0` (not nonzero as claimed on lines 509 and 533).
2. Every positive interior equilibrium `(x^*, y^*) ∈ posQuad` at `ξ = 3` satisfies
   `1 / 5 < x^* < 1`, so `E^*` is bounded away from `E_2(3) = (0, 0)` and does not collide with
   `E_2` at `ξ = 3` (contrary to line 540). -/
theorem erratum_sec6_2_saddle_node_at_eqTwo :
    criticalXiTwo 8 6 1 = 3 ∧
    eqTwo 8 6 (1 / 2) 1 3 = eqZero ∧
    HasDerivAt (fun u : ℝ ↦ rescaledField 1 8 6 (1 / 2) 1 u (eqTwo 8 6 (1 / 2) 1 3)) (0, 0) 3 ∧
    (∃ x y : ℝ, (x, y) ∈ posQuad ∧ rescaledField 1 8 6 (1 / 2) 1 3 (x, y) = 0) ∧
    ∀ x y : ℝ, (x, y) ∈ posQuad → rescaledField 1 8 6 (1 / 2) 1 3 (x, y) = 0 →
      (1 : ℝ) / 5 < x ∧ x < 1 := by
  obtain ⟨hxi, hcol, _, _, _⟩ := criticalXiTwo_benchmark_witness
  refine ⟨hxi, hcol, ?_, ?_, fun x y hxy heq ↦ ?_⟩
  · rw [hcol, eqZero_def]
    exact (hasDerivAt_const (3 : ℝ) ((0 : ℝ), (0 : ℝ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by
        ext <;> simp [rescaledField_def, rescaledFst_def, rescaledSnd_def])
  · obtain ⟨x, y, hx, _, hy, _, _, _, heq⟩ :=
      exists_interiorEquilibrium (γ := 1) (δ := 8) (m := 6) (ε := 1 / 2) (α := 1) (ξ := 3)
        one_pos (by norm_num) zero_le_one (by norm_num) (by norm_num)
    exact ⟨x, y, ⟨hx, hy⟩, heq⟩
  · rw [mem_posQuad_iff] at hxy
    have hb := interiorEquilibrium_fst_gt_of_one_le_alpha (γ := 1) (δ := 8) (m := 6)
      (ε := 1 / 2) (α := 1) (ξ := 3) one_pos (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) hxy.1 hxy.2 heq
    norm_num at hb ⊢
    exact hb

/-- **Erratum 5 (`arXiv:2504.18035v1`, Sections 7–8, lines 616, 632, 640)**:
at `γ = 1, δ = 2, m = 1, ε = 1, α = 3, ξ = 1`, we have `φ_2(3, 1) = -1 < 0` so `E_1 = (1, 0)` is
locally asymptotically stable (matching regions `A_{13}, A_{14}, A_{25}, A_{35}`), yet **zero**
positive interior equilibria `(x^*, y^*) ∈ posQuad` exist (contrary to the paper's claim that both
`E_1` and `E^*` are stable in those regions). -/
theorem erratum_sec7_8_bistability_when_phiTwo_neg :
    phiTwo 1 2 1 3 1 < 0 ∧
    ODE.IsLocallyAsymptoticallyStable (rescaledField 1 2 1 1 3 1) (eqOne 1) ∧
    ∀ x y : ℝ, (x, y) ∈ posQuad → rescaledField 1 2 1 1 3 1 (x, y) ≠ 0 := by
  have hφ₂ : phiTwo 1 2 1 3 1 < 0 := by rw [phiTwo_def]; norm_num
  refine ⟨hφ₂,
    (phiTwo_neg_imp_eqOne_stable_and_no_eqTwo one_pos (by norm_num) (by norm_num)
      zero_le_one hφ₂).1, fun x y hxy heq ↦ ?_⟩
  rw [mem_posQuad_iff] at hxy
  obtain ⟨hpy, -, -⟩ := (interiorEquilibrium_iff one_pos one_pos (by norm_num) zero_le_one
    hxy.1 hxy.2).mp heq
  have hx_lt : x < 1 := (preyNullcline_pos_iff one_pos (by norm_num) zero_le_one hxy.1).mp
    (hpy ▸ hxy.2)
  have hsnd : 2 * (x ^ 2 + 1) * y / (1 + x ^ 2 + 3 * 1) - 1 * y - 1 * y ^ 2 = 0 := by
    simpa [rescaledField_apply, rescaledSnd_def] using congrArg Prod.snd heq
  have hden : 0 < 1 + x ^ 2 + 3 * 1 := by positivity
  have hmul : y * (x ^ 2 - 2 - y * (1 + x ^ 2 + 3 * 1)) = 0 := by
    field_simp [hden.ne'] at hsnd
    linarith
  rcases mul_eq_zero.mp hmul with hy0 | hlin
  · exact hy0.not_gt hxy.2
  · nlinarith [sq_pos_of_pos hxy.1, mul_pos hxy.2 hden]

/-- **Erratum 6 (`arXiv:2504.18035v1`, Subsection 9.1, `\eqref{3iscdapbyq2}`, line 778)**:
along a singular `α`-arc at `γ = 2, δ = 2, m = 1, ε = 1, α = 1, ξ = 1, x = 1, y = 1`, the exact
numerator coefficient `(δ - m - ε y)` in `singularArc_alpha_second_eq_repaired` equals `0`, whereas
the paper's printed coefficient `(δ - m - 2 ε)` equals `-1 ≠ 0` (and the denominator retains
redundant `(1 + αξ)` factors that cancel identically). -/
theorem erratum_sec9_1_singular_arc_alpha_second_eq :
    let δ : ℝ := 2; let m : ℝ := 1; let ε : ℝ := 1; let y : ℝ := 1
    (δ - m - ε * y) = 0 ∧
    (δ - m - 2 * ε) = -1 ∧
    (δ - m - ε * y) ≠ (δ - m - 2 * ε) := by
  norm_num

end Papers.arxiv_2504_18035

end
