module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yarden As, Ilyas Fatkhullin,
   "Safe-EF: Error Feedback for Nonsmooth Constrained Optimization", arXiv:2505.06053 (v1),
   https://arxiv.org/abs/2505.06053v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06053.SafeEF
public import Papers.arxiv_2505_06053.StochasticConcentration

/-!
# Stochastic Safe-EF Dynamics, Lemma F.2, and Two-Stage Measurability

Formalization of the stochastic `Safe-EF` dynamics, deterministic error bounds (Appendix F,
Lemma F.2), clamped finite filtrations, and two-stage adaptedness/measurability results of
`arXiv:2505.06053v1`, building on `SafeEF` and `StochasticConcentration`:

1. **Stochastic `Safe-EF` dynamics and deterministic error bounds (Lemma F.2)**:
   `stochSafeEFIter`, `stochSafeEFIter_w_eq_x`, `stochSafeEFGHat`, `stochSafeEFVirtualIter`,
   `stochSafeEFVirtualIter_succ`, `stochSafeEFFeasibleSteps`, `stochSafeEFInfeasibleSteps`,
   `stochSafeEFAvgIter`, `convexOn_apply_stochSafeEFAvgIter_le`,
   `distAverage_g_stochSafeEFAvgIter_le`, `norm_stochSafeEFIter_workerError_sq_le`,
   `norm_stochSafeEFIter_workerError_le`, `norm_stochSafeEFWorkerErrorAvg_le`,
   `norm_stochSafeEFVirtualIter_sub_le`, and `norm_stochSafeEFIter_x_sub_le`.
2. **Clamped finite filtrations and two-stage measurability**:
   `clampFiltration`, `clampFiltration_apply_lt`, `clampFiltration_apply_succ_lt`,
   `continuous_of_isConvexSubgradOracle_bounded`, `stronglyMeasurable_comp_joint`, and
   `stronglyMeasurable_stochSafeEFIter`.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{lem:bound_et}` (Appendix F, Lemma F.2, lines 1778–1797):
  `norm_stochSafeEFIter_workerError_sq_le`, `norm_stochSafeEFIter_workerError_le`,
  `norm_stochSafeEFWorkerErrorAvg_le`.
- Adaptedness and measurability setup for `\label{th:theorem_stoch}` (Appendix F, lines
  1802–2091): `clampFiltration`, `stronglyMeasurable_comp_joint`,
  `stronglyMeasurable_stochSafeEFIter`.

## Formalization Notes

None for Lemma F.2 or the trajectory measurability setup; see `README.md#formalization-notes`
and `StochasticSafeEF.lean` for Theorem F.3's $\widetilde{A}_t$ bias repair.
-/

public section

open MeasureTheory Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Stochastic `Safe-EF` dynamics, virtual iterates, and Lemma F.2 -/

section StochasticDynamics

variable {Ω E : Type*}

/-- State trajectory $(x^t, x^t, (e_i^t)_{i=1}^n)$ of stochastic `Safe-EF` with unidirectional
compression ($\mathcal{C}_0 = \mathrm{id}$) driven by stochastic constraint oracles `gStoch` and
stochastic subgradient oracles `fStochGrad`, `gStochGrad`. -/
noncomputable def stochSafeEFIter [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ c : ℝ)
    (Ci : Fin n → E → E) (gStoch : ℕ → Fin n → Ω → E → ℝ)
    (fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E) (x0 : E) : ℕ → Ω → SafeEFState n E
  | 0, _ => safeEFInit n x0
  | t + 1, ω => safeEFStep n γ c id (g := fun i x ↦ gStoch t i ω x) Ci
      (fun i x ↦ fStochGrad t i ω x) (fun i x ↦ gStochGrad t i ω x)
      (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω)

@[simp, grind =] theorem stochSafeEFIter_zero [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ c : ℝ)
    (Ci : Fin n → E → E) (gStoch : ℕ → Fin n → Ω → E → ℝ)
    (fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E) (x0 : E) (ω : Ω) :
    stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 0 ω = safeEFInit n x0 := by rfl

@[simp, grind =] theorem stochSafeEFIter_succ [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ c : ℝ)
    (Ci : Fin n → E → E) (gStoch : ℕ → Fin n → Ω → E → ℝ)
    (fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E) (x0 : E) (t : ℕ) (ω : Ω) :
    stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 (t + 1) ω =
      safeEFStep n γ c id Ci (fun i x ↦ gStoch t i ω x) (fun i x ↦ fStochGrad t i ω x)
        (fun i x ↦ gStochGrad t i ω x)
        (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω) := by rfl

/-- Because server compression is the identity ($\mathcal{C}_0 = \mathrm{id}$), the broadcast
model $x^t$ and server model $w^t$ coincide at every step $t$ along `stochSafeEFIter`. -/
theorem stochSafeEFIter_w_eq_x [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ c : ℝ)
    (Ci : Fin n → E → E) (gStoch : ℕ → Fin n → Ω → E → ℝ)
    (fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E) (x0 : E) (t : ℕ) (ω : Ω) :
    (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).w =
      (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x := by
  induction t with
  | zero => simp
  | succ t _ => simp only [stochSafeEFIter_succ, safeEFStep_x, id_eq]; abel

/-- Empirical constraint average $\hat{g}^t(\omega) = \frac{1}{n} \sum_{i=1}^n
g_i(x^t(\omega), \xi_i^t(\omega))$ evaluated along an iterate sequence `x`. -/
noncomputable def stochSafeEFGHat (n : ℕ) (gStoch : ℕ → Fin n → Ω → E → ℝ)
    (x : ℕ → Ω → E) (t : ℕ) (ω : Ω) : ℝ := distAverage n (fun i y ↦ gStoch t i ω y) (x t ω)

/-- Definitional unfolding of `stochSafeEFGHat`. -/
theorem stochSafeEFGHat_def (n : ℕ) (gStoch : ℕ → Fin n → Ω → E → ℝ) (x : ℕ → Ω → E)
    (t : ℕ) (ω : Ω) :
    stochSafeEFGHat n gStoch x t ω = distAverage n (fun i y ↦ gStoch t i ω y) (x t ω) := by rfl

@[simp, grind =] theorem stochSafeEFGHat_apply (n : ℕ) (gStoch : ℕ → Fin n → Ω → E → ℝ)
    (x : ℕ → Ω → E) (t : ℕ) (ω : Ω) :
    stochSafeEFGHat n gStoch x t ω = (n : ℝ)⁻¹ * ∑ i : Fin n, gStoch t i ω (x t ω) := by rfl

/-- Virtual iterate $\widetilde{x}^t = x^t - \gamma e^t$ for unidirectional `Safe-EF`. -/
noncomputable def stochSafeEFVirtualIter {n : ℕ} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (s : SafeEFState n E) : E := s.x - γ • safeEFWorkerErrorAvg s

/-- Definitional unfolding of `stochSafeEFVirtualIter`. -/
theorem stochSafeEFVirtualIter_def {n : ℕ} [AddCommGroup E] [Module ℝ E]
    (γ : ℝ) (s : SafeEFState n E) :
    stochSafeEFVirtualIter γ s = s.x - γ • safeEFWorkerErrorAvg s := by rfl

@[simp, grind =] theorem stochSafeEFVirtualIter_init [AddCommGroup E] [Module ℝ E]
    (n : ℕ) (γ : ℝ) (x0 : E) : stochSafeEFVirtualIter γ (safeEFInit n x0) = x0 := by
  simp [stochSafeEFVirtualIter_def]

/-- Whenever `s.w = s.x`, `stochSafeEFVirtualIter γ s` coincides with `safeEFVirtualIter γ s`. -/
theorem stochSafeEFVirtualIter_eq_safeEFVirtualIter {n : ℕ} [AddCommGroup E] [Module ℝ E]
    {γ : ℝ} {s : SafeEFState n E} (h : s.w = s.x) :
    stochSafeEFVirtualIter γ s = safeEFVirtualIter γ s := by
  rw [stochSafeEFVirtualIter_def, safeEFVirtualIter_def, h]

/-- Virtual iterate recursion $\widetilde{x}^{t+1} = \widetilde{x}^t - \gamma h^t$ along
`stochSafeEFIter`. -/
theorem stochSafeEFVirtualIter_succ [AddCommGroup E] [Module ℝ E] (n : ℕ) (γ c : ℝ)
    (Ci : Fin n → E → E) (gStoch : ℕ → Fin n → Ω → E → ℝ)
    (fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E) (x0 : E) (t : ℕ) (ω : Ω) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    stochSafeEFVirtualIter γ (iter (t + 1) ω) = stochSafeEFVirtualIter γ (iter t ω) -
      γ • safeEFDirAvg n c (fun i x ↦ gStoch t i ω x) (fun i x ↦ fStochGrad t i ω x)
        (fun i x ↦ gStochGrad t i ω x) (iter t ω).x := by
  intro iter
  rw [stochSafeEFVirtualIter_eq_safeEFVirtualIter (stochSafeEFIter_w_eq_x ..),
    stochSafeEFVirtualIter_eq_safeEFVirtualIter (stochSafeEFIter_w_eq_x ..)]
  exact safeEFVirtualIter_step n γ c id Ci (fun i x ↦ gStoch t i ω x)
    (fun i x ↦ fStochGrad t i ω x) (fun i x ↦ gStochGrad t i ω x) (iter t ω)

/-- Stochastic feasible step indices $\mathcal{B}_{\mathrm{stoch}}(\omega) =
\{t \in \{0, \dots, T - 1\} \mid \hat{g}^t(\omega) \le c\}$. -/
noncomputable def stochSafeEFFeasibleSteps (c : ℝ) (gHat : ℕ → Ω → ℝ) (T : ℕ)
    (ω : Ω) : Finset ℕ := (Finset.range T).filter (fun t ↦ gHat t ω ≤ c)

/-- Definitional unfolding of `stochSafeEFFeasibleSteps`. -/
theorem stochSafeEFFeasibleSteps_def (c : ℝ) (gHat : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    stochSafeEFFeasibleSteps c gHat T ω = (Finset.range T).filter (fun t ↦ gHat t ω ≤ c) := by
  rfl

@[simp, grind =] theorem mem_stochSafeEFFeasibleSteps_iff {c : ℝ} {gHat : ℕ → Ω → ℝ}
    {T t : ℕ} {ω : Ω} : t ∈ stochSafeEFFeasibleSteps c gHat T ω ↔ t < T ∧ gHat t ω ≤ c := by
  simp only [stochSafeEFFeasibleSteps_def, Finset.mem_filter, Finset.mem_range]

/-- Stochastic infeasible step indices $\mathcal{N}_{\mathrm{stoch}}(\omega) =
\{t \in \{0, \dots, T - 1\} \mid c < \hat{g}^t(\omega)\}$. -/
noncomputable def stochSafeEFInfeasibleSteps (c : ℝ) (gHat : ℕ → Ω → ℝ) (T : ℕ)
    (ω : Ω) : Finset ℕ := (Finset.range T).filter (fun t ↦ c < gHat t ω)

/-- Definitional unfolding of `stochSafeEFInfeasibleSteps`. -/
theorem stochSafeEFInfeasibleSteps_def (c : ℝ) (gHat : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    stochSafeEFInfeasibleSteps c gHat T ω =
      (Finset.range T).filter (fun t ↦ c < gHat t ω) := by rfl

@[simp, grind =] theorem mem_stochSafeEFInfeasibleSteps_iff {c : ℝ} {gHat : ℕ → Ω → ℝ}
    {T t : ℕ} {ω : Ω} : t ∈ stochSafeEFInfeasibleSteps c gHat T ω ↔ t < T ∧ c < gHat t ω := by
  simp only [stochSafeEFInfeasibleSteps_def, Finset.mem_filter, Finset.mem_range]

/-- The stochastic index sets $\mathcal{B}_{\mathrm{stoch}}(\omega)$ and
$\mathcal{N}_{\mathrm{stoch}}(\omega)$ are disjoint. -/
theorem disjoint_stochSafeEFFeasibleSteps_infeasibleSteps (c : ℝ) (gHat : ℕ → Ω → ℝ)
    (T : ℕ) (ω : Ω) :
    Disjoint (stochSafeEFFeasibleSteps c gHat T ω) (stochSafeEFInfeasibleSteps c gHat T ω) := by
  rw [Finset.disjoint_left]; intro t htB htN
  exact (mem_stochSafeEFInfeasibleSteps_iff.mp htN).2.not_ge
    (mem_stochSafeEFFeasibleSteps_iff.mp htB).2

/-- The stochastic index sets $\mathcal{B}_{\mathrm{stoch}}(\omega)$ and
$\mathcal{N}_{\mathrm{stoch}}(\omega)$ partition `Finset.range T`. -/
theorem stochSafeEFFeasibleSteps_union_infeasibleSteps (c : ℝ) (gHat : ℕ → Ω → ℝ)
    (T : ℕ) (ω : Ω) :
    stochSafeEFFeasibleSteps c gHat T ω ∪ stochSafeEFInfeasibleSteps c gHat T ω =
      Finset.range T := by
  ext t; simp only [Finset.mem_union, mem_stochSafeEFFeasibleSteps_iff,
    mem_stochSafeEFInfeasibleSteps_iff, Finset.mem_range]
  exact ⟨fun h ↦ h.elim And.left And.left, fun ht ↦ (le_or_gt (gHat t ω) c).elim
    (fun hle ↦ Or.inl ⟨ht, hle⟩) (fun hgt ↦ Or.inr ⟨ht, hgt⟩)⟩

/-- Cardinality partition $|\mathcal{B}_{\mathrm{stoch}}(\omega)| +
|\mathcal{N}_{\mathrm{stoch}}(\omega)| = T$. -/
theorem card_stochSafeEFFeasibleSteps_add_card_infeasibleSteps (c : ℝ) (gHat : ℕ → Ω → ℝ)
    (T : ℕ) (ω : Ω) :
    #(stochSafeEFFeasibleSteps c gHat T ω) + #(stochSafeEFInfeasibleSteps c gHat T ω) = T := by
  rw [← Finset.card_union_of_disjoint (disjoint_stochSafeEFFeasibleSteps_infeasibleSteps ..),
    stochSafeEFFeasibleSteps_union_infeasibleSteps, Finset.card_range]

/-- Any sum over `Finset.range T` splits across $\mathcal{B}_{\mathrm{stoch}}(\omega)$ and
$\mathcal{N}_{\mathrm{stoch}}(\omega)$. -/
theorem sum_range_eq_sum_stochSafeEFFeasible_add_infeasible {M : Type*} [AddCommMonoid M]
    (c : ℝ) (gHat : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) (φ : ℕ → M) :
    ∑ t ∈ Finset.range T, φ t =
      (∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, φ t) +
        ∑ t ∈ stochSafeEFInfeasibleSteps c gHat T ω, φ t := by
  rw [← Finset.sum_union (disjoint_stochSafeEFFeasibleSteps_infeasibleSteps ..),
    stochSafeEFFeasibleSteps_union_infeasibleSteps]

/-- Ergodic iterate $\overline{x}^T(\omega) = \frac{1}{|\mathcal{B}_{\mathrm{stoch}}(\omega)|}
\sum_{t \in \mathcal{B}_{\mathrm{stoch}}(\omega)} x^t(\omega)$ of stochastic `Safe-EF`. -/
noncomputable def stochSafeEFAvgIter [AddCommMonoid E] [Module ℝ E] (c : ℝ)
    (gHat : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (T : ℕ) (ω : Ω) : E :=
  (#(stochSafeEFFeasibleSteps c gHat T ω) : ℝ)⁻¹ •
    ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, x t ω

/-- Definitional unfolding of `stochSafeEFAvgIter`. -/
theorem stochSafeEFAvgIter_def [AddCommMonoid E] [Module ℝ E] (c : ℝ)
    (gHat : ℕ → Ω → ℝ) (x : ℕ → Ω → E) (T : ℕ) (ω : Ω) :
    stochSafeEFAvgIter c gHat x T ω = (#(stochSafeEFFeasibleSteps c gHat T ω) : ℝ)⁻¹ •
      ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, x t ω := by rfl

/-- Jensen inequality for `stochSafeEFAvgIter`: when $\mathcal{B}_{\mathrm{stoch}}(\omega)$ is
nonempty and $\varphi$ is convex on `Set.univ`, $\varphi(\overline{x}^T(\omega))$ is bounded by
the $\mathcal{B}_{\mathrm{stoch}}(\omega)$-average of $\varphi(x^t(\omega))$. -/
theorem convexOn_apply_stochSafeEFAvgIter_le [AddCommGroup E] [Module ℝ E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {c : ℝ} {gHat : ℕ → Ω → ℝ} {x : ℕ → Ω → E} {T : ℕ}
    {ω : Ω} (hB : (stochSafeEFFeasibleSteps c gHat T ω).Nonempty) :
    φ (stochSafeEFAvgIter c gHat x T ω) ≤
      (#(stochSafeEFFeasibleSteps c gHat T ω) : ℝ)⁻¹ *
        ∑ t ∈ stochSafeEFFeasibleSteps c gHat T ω, φ (x t ω) := by
  set B := stochSafeEFFeasibleSteps c gHat T ω
  have hcard : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  rw [stochSafeEFAvgIter_def, Finset.smul_sum, Finset.mul_sum]
  exact (hφ.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hcard.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
    (fun _ _ ↦ Set.mem_univ _)).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul])

/-- When $|\hat{g}^t(\omega) - g(x^t(\omega))| \le c/2$ for all $t < T$ and
$\mathcal{B}_{\mathrm{stoch}}(\omega)$ is nonempty, the ergodic output satisfies
$g(\overline{x}^T(\omega)) \le \frac{3}{2} c$. -/
theorem distAverage_g_stochSafeEFAvgIter_le [AddCommGroup E] [Module ℝ E] {n : ℕ} {c : ℝ}
    {g : Fin n → E → ℝ} (hg : ∀ i : Fin n, ConvexOn ℝ Set.univ (g i))
    {gHat : ℕ → Ω → ℝ} {x : ℕ → Ω → E} {T : ℕ} {ω : Ω}
    (hB : (stochSafeEFFeasibleSteps c gHat T ω).Nonempty)
    (hconc : ∀ t < T, |gHat t ω - distAverage n g (x t ω)| ≤ c / 2) :
    distAverage n g (stochSafeEFAvgIter c gHat x T ω) ≤ 3 / 2 * c := by
  set B := stochSafeEFFeasibleSteps c gHat T ω
  have hcard : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hsum : ∑ t ∈ B, distAverage n g (x t ω) ≤ (#B : ℝ) * (3 / 2 * c) := by
    calc ∑ t ∈ B, distAverage n g (x t ω)
      _ ≤ ∑ _t ∈ B, (3 / 2 * c) := Finset.sum_le_sum fun t ht ↦ by
          obtain ⟨htT, _⟩ := mem_stochSafeEFFeasibleSteps_iff.mp ht
          linarith [(abs_le.mp (hconc t htT)).1]
      _ = (#B : ℝ) * (3 / 2 * c) := by simp [Finset.sum_const]
  exact (convexOn_apply_stochSafeEFAvgIter_le (x := x) (convexOn_distAverage convex_univ hg)
    hB).trans ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)).trans_eq
    (inv_mul_cancel_left₀ hcard.ne' _))

/-- **Lemma F.2** of `arXiv:2505.06053v1` (stochastic worker error
memory squared-norm bound): if worker $i$ uses a deterministic $\delta$-contractive compressor
$\mathcal{C}_i$ and $M$-bounded stochastic subgradient oracles for $s < t$, then
$\|e_i^t(\omega)\|^2 \le \frac{4(1 - \delta)}{\delta^2} M^2$. -/
theorem norm_stochSafeEFIter_workerError_sq_le [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} {γ c δ M : ℝ} {Ci : Fin n → E → E} {gStoch : ℕ → Fin n → Ω → E → ℝ}
    {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E} {i : Fin n}
    (hCi : IsContractiveCompressor δ (Ci i)) (x0 : E) (ω : Ω) {t : ℕ}
    (hfStoch : ∀ s < t, HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s < t, HasBoundedSubgradOracle M (gStochGrad s i ω)) :
    ‖(stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).e i‖ ^ 2 ≤
      4 * (1 - δ) / δ ^ 2 * M ^ 2 := by
  have hδ := hCi.delta_pos; have h1δ := hCi.one_sub_delta_nonneg
  induction t with
  | zero => simp only [stochSafeEFIter_zero, safeEFInit_e, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity
  | succ t ih =>
      have ih' := ih (fun s hs ↦ hfStoch s (Nat.lt_succ_of_lt hs))
        (fun s hs ↦ hgStoch s (Nat.lt_succ_of_lt hs))
      set st := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω
      set h := safeEFDir n c (fun j x ↦ gStoch t j ω x) (fun j x ↦ fStochGrad t j ω x)
        (fun j x ↦ gStochGrad t j ω x) st.x i
      simp only [stochSafeEFIter_succ, safeEFStep_e]
      have hstep := hCi.norm_add_sub_sq_le (st.e i) h
      have hh : ‖h‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg h) (norm_safeEFDir_le
        (hfStoch t (Nat.lt_succ_self t)) (hgStoch t (Nat.lt_succ_self t)) st.x) 2
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left ih' (by linarith [hCi.delta_le_one] :
        0 ≤ 1 - δ / 2)) (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2 * (1 - δ) / δ))
      have hid : (1 - δ / 2) * (4 * (1 - δ) / δ ^ 2 * M ^ 2) + (2 * (1 - δ) / δ) * M ^ 2 =
          4 * (1 - δ) / δ ^ 2 * M ^ 2 := by field_simp [hδ.ne']; ring
      linarith

/-- Worker error norm bound $\|e_i^t(\omega)\| \le \frac{2\sqrt{1-\delta}}{\delta} M$. -/
theorem norm_stochSafeEFIter_workerError_le [NormedAddCommGroup E] [Module ℝ E]
    {n : ℕ} {γ c δ M : ℝ} {Ci : Fin n → E → E} {gStoch : ℕ → Fin n → Ω → E → ℝ}
    {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E} {i : Fin n}
    (hCi : IsContractiveCompressor δ (Ci i)) (hM : 0 ≤ M) (x0 : E) (ω : Ω) {t : ℕ}
    (hfStoch : ∀ s < t, HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s < t, HasBoundedSubgradOracle M (gStochGrad s i ω)) :
    ‖(stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).e i‖ ≤
      2 * Real.sqrt (1 - δ) / δ * M := by
  have hδ := hCi.delta_pos; have h1δ := hCi.one_sub_delta_nonneg
  have hsq := norm_stochSafeEFIter_workerError_sq_le (γ := γ) (c := c) (gStoch := gStoch)
    hCi x0 ω hfStoch hgStoch
  rw [← show (2 * Real.sqrt (1 - δ) / δ * M) ^ 2 = 4 * (1 - δ) / δ ^ 2 * M ^ 2 by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt h1δ]; ring] at hsq
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Averaged worker error norm bound $\|e^t(\omega)\| \le \frac{2\sqrt{1-\delta}}{\delta} M$. -/
theorem norm_stochSafeEFWorkerErrorAvg_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c δ M : ℝ} {Ci : Fin n → E → E} {gStoch : ℕ → Fin n → Ω → E → ℝ}
    {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i)) (hM : 0 ≤ M) (x0 : E) (ω : Ω)
    {t : ℕ} (hfStoch : ∀ s < t, ∀ i : Fin n, HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s < t, ∀ i : Fin n, HasBoundedSubgradOracle M (gStochGrad s i ω)) :
    ‖safeEFWorkerErrorAvg (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω)‖ ≤
      2 * Real.sqrt (1 - δ) / δ * M := by
  rw [safeEFWorkerErrorAvg_def]
  exact HasBoundedSubgradOracle.avg_norm_le hn
    (f' := fun i (_ : E) ↦ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).e i)
    (fun i _ ↦ norm_stochSafeEFIter_workerError_le (hCi i) hM x0 ω
      (fun s hs ↦ hfStoch s hs i) (fun s hs ↦ hgStoch s hs i)) x0

/-- Deterministic drift bound on the virtual iterate:
$\|\widetilde{x}^t(\omega) - x^*\| \le \|x^0 - x^*\| + t \gamma M$. -/
theorem norm_stochSafeEFVirtualIter_sub_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c M : ℝ} (hγ : 0 ≤ γ) {Ci : Fin n → E → E}
    {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (x0 xStar : E) (ω : Ω) {t : ℕ}
    (hfStoch : ∀ s < t, ∀ i : Fin n, HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s < t, ∀ i : Fin n, HasBoundedSubgradOracle M (gStochGrad s i ω)) :
    ‖stochSafeEFVirtualIter γ (stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω) -
        xStar‖ ≤ ‖x0 - xStar‖ + (t : ℝ) * γ * M := by
  induction t with
  | zero => simp
  | succ t ih =>
      have ih' := ih (fun s hs i ↦ hfStoch s (Nat.lt_succ_of_lt hs) i)
        (fun s hs i ↦ hgStoch s (Nat.lt_succ_of_lt hs) i)
      set iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
      have hsmul : ‖γ • safeEFDirAvg n c (fun i x ↦ gStoch t i ω x) (fun i x ↦ fStochGrad t i ω x)
          (fun i x ↦ gStochGrad t i ω x) (iter t ω).x‖ ≤ γ * M := by
        rw [norm_smul, Real.norm_of_nonneg hγ]
        exact mul_le_mul_of_nonneg_left (norm_safeEFDirAvg_le (c := c)
          (g := fun i x ↦ gStoch t i ω x) hn (fun i ↦ hfStoch t (Nat.lt_succ_self t) i)
          (fun i ↦ hgStoch t (Nat.lt_succ_self t) i) (iter t ω).x) hγ
      have htri : ‖stochSafeEFVirtualIter γ (iter (t + 1) ω) - xStar‖ ≤
          ‖stochSafeEFVirtualIter γ (iter t ω) - xStar‖ + γ * M := by
        rw [stochSafeEFVirtualIter_succ, sub_right_comm]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hsmul)
      calc ‖stochSafeEFVirtualIter γ (iter (t + 1) ω) - xStar‖
        _ ≤ (‖x0 - xStar‖ + (t : ℝ) * γ * M) + γ * M := htri.trans (add_le_add ih' le_rfl)
        _ = ‖x0 - xStar‖ + ((t + 1 : ℕ) : ℝ) * γ * M := by push_cast; ring

/-- Deterministic drift bound on the actual iterate:
$\|x^t(\omega) - x^0\| \le t \gamma M + \gamma \frac{2\sqrt{1-\delta}}{\delta} M$. -/
theorem norm_stochSafeEFIter_x_sub_le [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {γ c δ M : ℝ} (hγ : 0 ≤ γ) {Ci : Fin n → E → E}
    (hCi : ∀ i : Fin n, IsContractiveCompressor δ (Ci i)) (hM : 0 ≤ M)
    {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (x0 : E) (ω : Ω) {t : ℕ}
    (hfStoch : ∀ s < t, ∀ i : Fin n, HasBoundedSubgradOracle M (fStochGrad s i ω))
    (hgStoch : ∀ s < t, ∀ i : Fin n, HasBoundedSubgradOracle M (gStochGrad s i ω)) :
    ‖(stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω).x - x0‖ ≤
      (t : ℝ) * γ * M + γ * (2 * Real.sqrt (1 - δ) / δ * M) := by
  set st := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0 t ω
  have hv := norm_stochSafeEFVirtualIter_sub_le (γ := γ) (c := c) (Ci := Ci) (gStoch := gStoch)
    hn hγ x0 x0 ω hfStoch hgStoch; rw [sub_self, norm_zero, zero_add] at hv
  have he := norm_stochSafeEFWorkerErrorAvg_le (γ := γ) (c := c) (gStoch := gStoch)
    hn hCi hM x0 ω hfStoch hgStoch
  rw [show st.x - x0 = (stochSafeEFVirtualIter γ st - x0) + γ • safeEFWorkerErrorAvg st by
    rw [stochSafeEFVirtualIter_def]; abel]
  refine (norm_add_le _ _).trans (add_le_add hv ?_)
  rw [norm_smul, Real.norm_of_nonneg hγ]; exact mul_le_mul_of_nonneg_left he hγ

end StochasticDynamics

/-! ### 2. Clamped finite filtrations and two-stage measurability -/

section FiltrationAndMeasurability

/-- Extend a finite sequential sub-filtration `𝒦 : Fin (n + 1) → MeasurableSpace Ω` up to
`mΩ` to a full `Filtration ℕ mΩ` by clamping indices at `n`. -/
def clampFiltration {Ω : Type*} (mΩ : MeasurableSpace Ω) (n : ℕ)
    (𝒦 : Fin (n + 1) → MeasurableSpace Ω) (hmono : Monotone 𝒦)
    (hle : 𝒦 (Fin.last n) ≤ mΩ) : Filtration ℕ mΩ where
  seq k := 𝒦 ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  mono' _ _ hjk := hmono (Fin.mk_le_mk.mpr (min_le_min_right n hjk))
  le' k := (hmono (Fin.mk_le_mk.mpr (min_le_right k n))).trans hle

/-- Evaluation of `clampFiltration` at index $k < n$. -/
@[simp] theorem clampFiltration_apply_lt {Ω : Type*} (mΩ : MeasurableSpace Ω) (n : ℕ)
    (𝒦 : Fin (n + 1) → MeasurableSpace Ω) (hmono : Monotone 𝒦)
    (hle : 𝒦 (Fin.last n) ≤ mΩ) {k : ℕ} (hk : k < n) :
    clampFiltration mΩ n 𝒦 hmono hle k = 𝒦 ⟨k, Nat.lt_succ_of_lt hk⟩ := by
  simp [clampFiltration, min_eq_left hk.le]

/-- Evaluation of `clampFiltration` at index $k + 1$ when $k < n$. -/
@[simp] theorem clampFiltration_apply_succ_lt {Ω : Type*} (mΩ : MeasurableSpace Ω) (n : ℕ)
    (𝒦 : Fin (n + 1) → MeasurableSpace Ω) (hmono : Monotone 𝒦)
    (hle : 𝒦 (Fin.last n) ≤ mΩ) {k : ℕ} (hk : k < n) :
    clampFiltration mΩ n 𝒦 hmono hle (k + 1) = 𝒦 ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  simp [clampFiltration, min_eq_left (Nat.succ_le_of_lt hk)]

/-- Any function equipped with an $M$-bounded global convex subgradient oracle is $M$-Lipschitz
and hence continuous. -/
theorem continuous_of_isConvexSubgradOracle_bounded {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℝ} {φ : E → ℝ} {φ' : E → E}
    (hφ : IsConvexSubgradOracle φ φ') (hφ' : HasBoundedSubgradOracle M φ') : Continuous φ := by
  refine LipschitzWith.continuous
    (LipschitzWith.of_dist_le_mul (K := ⟨M, hφ'.nonneg⟩) fun x y ↦ ?_)
  have hbdd : ∀ u v, φ u - φ v ≤ M * ‖u - v‖ := fun u v ↦ (hφ.sub_le_inner u v).trans
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hφ' u) (norm_nonneg _)))
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  refine ⟨?_, hbdd x y⟩
  have h2 := hbdd y x; rw [norm_sub_rev] at h2
  change -(M * ‖x - y‖) ≤ φ x - φ y; linarith

/-- Jointly measurable maps evaluated along an `m`-measurable random variable are `m`-strongly
measurable into a second-countable Borel normed group. -/
theorem stronglyMeasurable_comp_joint {Ω E F : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace E] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {Φ : Ω → E → F} {x : Ω → E}
    (hΦ : @Measurable (Ω × E) F (m.prod inferInstance) _ (fun p ↦ Φ p.1 p.2))
    (hx : Measurable[m] x) : StronglyMeasurable[m] (fun ω ↦ Φ ω (x ω)) :=
  (hΦ.comp (measurable_id.prodMk hx)).stronglyMeasurable

/-- Along `stochSafeEFIter`, if `Ci` are Borel measurable and the stochastic oracles are
adapted to `ℱ t ≤ 𝒢 t ≤ ℱ (t + 1)`, then $x^t, e_i^t$ are `ℱ t`-strongly measurable for
$t \le T$, and $\hat{g}^t$ is `𝒢 t`-measurable for $t < T$. -/
theorem stronglyMeasurable_stochSafeEFIter {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {n T : ℕ} {γ c : ℝ} {Ci : Fin n → E → E}
    {gStoch : ℕ → Fin n → Ω → E → ℝ} {fStochGrad gStochGrad : ℕ → Fin n → Ω → E → E}
    (x0 : E) {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    (hℱ𝒢 : ∀ t < T, ℱ t ≤ 𝒢 t) (h𝒢ℱ : ∀ t < T, 𝒢 t ≤ ℱ (t + 1))
    (hCi_meas : ∀ i : Fin n, Measurable (Ci i))
    (hgStoch_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) ℝ ((𝒢 t).prod inferInstance) _ (fun p ↦ gStoch t i p.1 p.2))
    (hfStoch_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) E ((ℱ (t + 1)).prod inferInstance) _ (fun p ↦ fStochGrad t i p.1 p.2))
    (hgStochGrad_meas : ∀ t < T, ∀ i : Fin n,
      @Measurable (Ω × E) E ((ℱ (t + 1)).prod inferInstance) _
        (fun p ↦ gStochGrad t i p.1 p.2)) :
    let iter := stochSafeEFIter n γ c Ci gStoch fStochGrad gStochGrad x0
    (∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ (iter t ω).x) ∧
      ∀ i : Fin n, StronglyMeasurable[ℱ t] (fun ω ↦ (iter t ω).e i)) ∧
    (∀ t < T, Measurable[𝒢 t] (stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x) t)) := by
  intro iter
  have hgHat_of : ∀ t (ht : t < T), Measurable[ℱ t] (fun ω ↦ (iter t ω).x) →
      Measurable[𝒢 t] (stochSafeEFGHat n gStoch (fun s ω ↦ (iter s ω).x) t) := fun t ht hx ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hgStoch_meas t ht i).comp
      (measurable_id.prodMk (hx.mono (hℱ𝒢 t ht) le_rfl))).const_mul _
  have hmain : ∀ t ≤ T, StronglyMeasurable[ℱ t] (fun ω ↦ (iter t ω).x) ∧
      ∀ i : Fin n, StronglyMeasurable[ℱ t] (fun ω ↦ (iter t ω).e i) := fun t ht ↦ by
    induction t with
    | zero => exact ⟨stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const⟩
    | succ t ih =>
        have htT : t < T := ht; obtain ⟨hx_t, he_t⟩ := ih htT.le
        have hgHat_ℱ := (hgHat_of t htT hx_t.measurable).mono (h𝒢ℱ t htT) le_rfl
        have hx_ℱ1 := hx_t.measurable.mono (ℱ.mono (Nat.le_succ t)) le_rfl
        let dir : Fin n → Ω → E := fun i ω ↦ safeEFDir n c (fun j y ↦ gStoch t j ω y)
          (fun j y ↦ fStochGrad t j ω y) (fun j y ↦ gStochGrad t j ω y) (iter t ω).x i
        have hh_meas : ∀ i : Fin n, StronglyMeasurable[ℱ (t + 1)] (dir i) := fun i ↦ by
          have hset : @MeasurableSet Ω (ℱ (t + 1))
              {ω | distAverage n (fun j y ↦ gStoch t j ω y) (iter t ω).x ≤ c} :=
            hgHat_ℱ measurableSet_Iic
          dsimp only [dir, safeEFDir_def]
          exact StronglyMeasurable.ite hset
            (stronglyMeasurable_comp_joint (hfStoch_meas t htT i) hx_ℱ1)
            (stronglyMeasurable_comp_joint (hgStochGrad_meas t htT i) hx_ℱ1)
        have hv_meas : ∀ i : Fin n, StronglyMeasurable[ℱ (t + 1)]
            (fun ω ↦ Ci i ((iter t ω).e i + dir i ω)) := fun i ↦
          ((hCi_meas i).comp (((he_t i).mono (ℱ.mono (Nat.le_succ t))).add
            (hh_meas i)).measurable).stronglyMeasurable
        have hx_eq : (fun ω ↦ (iter (t + 1) ω).x) = fun ω ↦ (iter t ω).x - γ • ((n : ℝ)⁻¹ •
            ∑ i : Fin n, Ci i ((iter t ω).e i + dir i ω)) := by
          ext ω; simp only [iter, dir, stochSafeEFIter_succ, safeEFStep_x, id_eq, safeEFStep_w,
            stochSafeEFIter_w_eq_x]; abel
        have he_eq : ∀ i, (fun ω ↦ (iter (t + 1) ω).e i) =
            fun ω ↦ (iter t ω).e i + dir i ω - Ci i ((iter t ω).e i + dir i ω) :=
          fun i ↦ rfl
        refine ⟨hx_eq ▸ (hx_t.mono (ℱ.mono (Nat.le_succ t))).sub
          (((Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ hv_meas i).const_smul
            (n : ℝ)⁻¹).const_smul γ), fun i ↦ ?_⟩
        rw [he_eq i]
        exact ((he_t i).mono (ℱ.mono (Nat.le_succ t))).add (hh_meas i) |>.sub (hv_meas i)
  exact ⟨hmain, fun t htT ↦ hgHat_of t htT (hmain t htT.le).1.measurable⟩

end FiltrationAndMeasurability

end Papers.arxiv_2505_06053
