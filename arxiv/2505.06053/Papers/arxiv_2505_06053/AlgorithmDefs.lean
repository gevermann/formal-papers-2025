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

public import Papers.arxiv_2505_06053.Defs

/-!
# First-Order Compressed Algorithms: CGD, EF21, and Safe-EF

Dynamics, virtual iterates, feasible/infeasible step partitions, and ergodic average guarantees for
Compressed Gradient Descent (`CGD`), `EF21`, and bidirectional `Safe-EF` (`arXiv:2505.06053v1`,
Sections 1, 4 and Appendix D):

1. **CGD**: `cgdStep`, `cgdIter`.
2. **EF21**: `ef21AvgEst`, `ef21Step`, `ef21Iter`.
3. **Bidirectional `Safe-EF`**: `safeEFInit`, `safeEFDir`, `safeEFDirAvg`, `safeEFServerError`,
   `safeEFFeasibleSteps`, `safeEFInfeasibleSteps`, `safeEFStep`, `safeEFIter`,
   `safeEFWorkerErrorAvg`, `safeEFVirtualIter`, `safeEFAvgIter`, and Jensen/feasibility lemmas.

All declarations live in `namespace Papers.arxiv_2505_06053` under standard Lean axioms.

## Source correspondence

From `main.tex` (`arXiv:2505.06053v1`):

- `\label{eq:CGD}`, `\label{eq:EF21}`: `cgdStep`, `cgdIter`, `ef21AvgEst`, `ef21Step`, `ef21Iter`.
- `\label{alg:ef14}`, `\label{eq:def_x_bar_t_bi}`: `safeEFInit`,
  `safeEFDir`, `safeEFStep`, `safeEFIter`, `safeEFVirtualIter`, `safeEFVirtualIter_step`,
  `safeEFFeasibleSteps`, `safeEFInfeasibleSteps`, `safeEFAvgIter`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2505_06053

/-! ### 1. Compressed Gradient Descent (CGD) -/

section CGD

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single step of vanilla Compressed Gradient Descent (`CGD`):
$x^{t+1} = x^t - \frac{\gamma}{n} \sum_{i=1}^n \mathcal{C}(f'_i(x^t))$. -/
noncomputable def cgdStep (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E) (x : E) : E :=
  x - (γ / (n : ℝ)) • ∑ i : Fin n, C (f' i x)

/-- Definitional unfolding of `cgdStep`. -/
theorem cgdStep_def (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E) (x : E) :
    cgdStep n γ C f' x = x - (γ / (n : ℝ)) • ∑ i : Fin n, C (f' i x) := rfl

/-- Iterate sequence $x^t$ of vanilla Compressed Gradient Descent starting from $x^0$. -/
noncomputable def cgdIter (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E) (x0 : E) : ℕ → E
  | 0 => x0
  | t + 1 => cgdStep n γ C f' (cgdIter n γ C f' x0 t)

@[simp, grind =] theorem cgdIter_zero (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E) (x0 : E) :
    cgdIter n γ C f' x0 0 = x0 := rfl

@[simp, grind =] theorem cgdIter_succ (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E) (x0 : E)
    (t : ℕ) :
    cgdIter n γ C f' x0 (t + 1) = cgdStep n γ C f' (cgdIter n γ C f' x0 t) := rfl

end CGD

/-! ### 2. Error Feedback 21 (EF21) -/

section EF21

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Aggregated server gradient estimator $v^t = \frac{1}{n} \sum_{i=1}^n v_i^t$ in `EF21`. -/
noncomputable def ef21AvgEst {n : ℕ} (s : EF21State n E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, s.v i

/-- Definitional unfolding of `ef21AvgEst`. -/
theorem ef21AvgEst_def {n : ℕ} (s : EF21State n E) :
    ef21AvgEst s = (n : ℝ)⁻¹ • ∑ i : Fin n, s.v i := rfl

/-- Single iteration of `EF21`:
$x^{t+1} = x^t - \gamma v^t$ where $v^t = \frac{1}{n} \sum_{i=1}^n v_i^t$, followed by
$v_i^{t+1} = v_i^t + \mathcal{C}(f'_i(x^{t+1}) - v_i^t)$. -/
noncomputable def ef21Step (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E)
    (s : EF21State n E) : EF21State n E :=
  let xNext := s.x - γ • ef21AvgEst s
  ⟨xNext, fun i ↦ s.v i + C (f' i xNext - s.v i)⟩

/-- Definitional unfolding of `ef21Step`. -/
theorem ef21Step_def (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E) (s : EF21State n E) :
    ef21Step n γ C f' s =
      ⟨s.x - γ • ef21AvgEst s,
        fun i ↦ s.v i + C (f' i (s.x - γ • ef21AvgEst s) - s.v i)⟩ := rfl

@[simp, grind =] theorem ef21Step_x (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E)
    (s : EF21State n E) :
    (ef21Step n γ C f' s).x = s.x - γ • ef21AvgEst s := rfl

@[simp, grind =] theorem ef21Step_v (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E)
    (s : EF21State n E) (i : Fin n) :
    (ef21Step n γ C f' s).v i = s.v i + C (f' i (ef21Step n γ C f' s).x - s.v i) := rfl

/-- State trajectory $(x^t, v^t)$ of `EF21` starting from initial state `s0`. -/
noncomputable def ef21Iter (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E)
    (s0 : EF21State n E) : ℕ → EF21State n E
  | 0 => s0
  | t + 1 => ef21Step n γ C f' (ef21Iter n γ C f' s0 t)

@[simp, grind =] theorem ef21Iter_zero (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E)
    (s0 : EF21State n E) :
    ef21Iter n γ C f' s0 0 = s0 := rfl

@[simp, grind =] theorem ef21Iter_succ (n : ℕ) (γ : ℝ) (C : E → E) (f' : Fin n → E → E)
    (s0 : EF21State n E) (t : ℕ) :
    ef21Iter n γ C f' s0 (t + 1) = ef21Step n γ C f' (ef21Iter n γ C f' s0 t) := rfl

end EF21

/-! ### 3. Bidirectional Safe-EF dynamics and virtual iterates -/

section SafeEF

/-- Canonical initialization $(x^0, w^0, e^0) = (x^0, x^0, 0)$ of `Safe-EF`. -/
def safeEFInit {E : Type*} [Zero E] (n : ℕ) (x0 : E) : SafeEFState n E := ⟨x0, x0, fun _ ↦ 0⟩

/-- Definitional unfolding of `safeEFInit`. -/
theorem safeEFInit_def {E : Type*} [Zero E] (n : ℕ) (x0 : E) :
    safeEFInit n x0 = ⟨x0, x0, fun _ ↦ 0⟩ := rfl

@[simp, grind =] theorem safeEFInit_x {E : Type*} [Zero E] (n : ℕ) (x0 : E) :
    (safeEFInit n x0).x = x0 := rfl

@[simp, grind =] theorem safeEFInit_w {E : Type*} [Zero E] (n : ℕ) (x0 : E) :
    (safeEFInit n x0).w = x0 := rfl

@[simp, grind =] theorem safeEFInit_e {E : Type*} [Zero E] (n : ℕ) (x0 : E) (i : Fin n) :
    (safeEFInit n x0).e i = 0 := rfl

/-- Switching subgradient direction $h_i^t$ of worker $i$ at model $x$ in `Safe-EF`:
returns the objective subgradient $f'_i(x)$ when the average constraint value satisfies
$g(x) \le c$, and the constraint subgradient $g'_i(x)$ when $g(x) > c$. -/
noncomputable def safeEFDir {E : Type*} (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ)
    (f' g' : Fin n → E → E) (x : E) (i : Fin n) : E :=
  if distAverage n g x ≤ c then f' i x else g' i x

/-- Definitional unfolding of `safeEFDir`. -/
theorem safeEFDir_def {E : Type*} (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ)
    (f' g' : Fin n → E → E) (x : E) (i : Fin n) :
    safeEFDir n c g f' g' x i = if distAverage n g x ≤ c then f' i x else g' i x := rfl

/-- When `distAverage n g x ≤ c`, `safeEFDir` selects the objective subgradient $f'_i(x)$. -/
theorem safeEFDir_of_le {E : Type*} {n : ℕ} {c : ℝ} {g : Fin n → E → ℝ}
    {f' g' : Fin n → E → E} {x : E} (h : distAverage n g x ≤ c) (i : Fin n) :
    safeEFDir n c g f' g' x i = f' i x := by
  simp only [safeEFDir_def, h, ↓reduceIte]

/-- When `c < distAverage n g x`, `safeEFDir` selects the constraint subgradient $g'_i(x)$. -/
theorem safeEFDir_of_gt {E : Type*} {n : ℕ} {c : ℝ} {g : Fin n → E → ℝ}
    {f' g' : Fin n → E → E} {x : E} (h : c < distAverage n g x) (i : Fin n) :
    safeEFDir n c g f' g' x i = g' i x := by
  simp only [safeEFDir_def, h.not_ge, ↓reduceIte]

/-- If both $f'_i$ and $g'_i$ are $M$-bounded subgradient oracles, then `safeEFDir` has norm at
most $M$. -/
theorem norm_safeEFDir_le {E : Type*} [SeminormedAddCommGroup E] {n : ℕ} {c M : ℝ}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {i : Fin n}
    (hf' : HasBoundedSubgradOracle M (f' i)) (hg' : HasBoundedSubgradOracle M (g' i)) (x : E) :
    ‖safeEFDir n c g f' g' x i‖ ≤ M := by
  rw [safeEFDir_def]; split_ifs
  · exact hf' x
  · exact hg' x

/-- Averaged switching subgradient direction $h^t = \frac{1}{n} \sum_{i=1}^n h_i^t$ across the $n$
workers. -/
noncomputable def safeEFDirAvg {E : Type*} [AddCommMonoid E] [Module ℝ E] (n : ℕ) (c : ℝ)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (x : E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, safeEFDir n c g f' g' x i

/-- Definitional unfolding of `safeEFDirAvg`. -/
theorem safeEFDirAvg_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (n : ℕ) (c : ℝ)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (x : E) :
    safeEFDirAvg n c g f' g' x = (n : ℝ)⁻¹ • ∑ i : Fin n, safeEFDir n c g f' g' x i := rfl

/-- When `distAverage n g x ≤ c`, `safeEFDirAvg` equals the averaged objective subgradient
$\frac{1}{n} \sum_{i=1}^n f'_i(x)$. -/
theorem safeEFDirAvg_of_le {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ} {c : ℝ}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {x : E} (h : distAverage n g x ≤ c) :
    safeEFDirAvg n c g f' g' x = (n : ℝ)⁻¹ • ∑ i : Fin n, f' i x := by
  simp [safeEFDirAvg_def, safeEFDir_of_le h]

/-- When `c < distAverage n g x`, `safeEFDirAvg` equals the averaged constraint subgradient
$\frac{1}{n} \sum_{i=1}^n g'_i(x)$. -/
theorem safeEFDirAvg_of_gt {E : Type*} [AddCommMonoid E] [Module ℝ E] {n : ℕ} {c : ℝ}
    {g : Fin n → E → ℝ} {f' g' : Fin n → E → E} {x : E} (h : c < distAverage n g x) :
    safeEFDirAvg n c g f' g' x = (n : ℝ)⁻¹ • ∑ i : Fin n, g' i x := by
  simp [safeEFDirAvg_def, safeEFDir_of_gt h]

/-- If $0 < n$ and all $f'_i, g'_i$ are $M$-bounded, then `safeEFDirAvg` has norm at most $M$. -/
theorem norm_safeEFDirAvg_le {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    [NormSMulClass ℝ E] {n : ℕ} (hn : 0 < n) {c M : ℝ} {g : Fin n → E → ℝ}
    {f' g' : Fin n → E → E} (hf' : ∀ i : Fin n, HasBoundedSubgradOracle M (f' i))
    (hg' : ∀ i : Fin n, HasBoundedSubgradOracle M (g' i)) (x : E) :
    ‖safeEFDirAvg n c g f' g' x‖ ≤ M :=
  HasBoundedSubgradOracle.avg_norm_le hn
    (f' := fun i y ↦ safeEFDir n c g f' g' y i)
    (fun i y ↦ norm_safeEFDir_le (hf' i) (hg' i) y) x

/-- Downlink (server-to-worker) compression error $\hat{e}^t = w^t - x^t$. -/
def safeEFServerError {n : ℕ} {E : Type*} [Sub E] (s : SafeEFState n E) : E := s.w - s.x

/-- Definitional unfolding of `safeEFServerError`. -/
theorem safeEFServerError_def {n : ℕ} {E : Type*} [Sub E] (s : SafeEFState n E) :
    safeEFServerError s = s.w - s.x := rfl

@[simp, grind =] theorem safeEFServerError_init {E : Type*} [AddGroup E] (n : ℕ) (x0 : E) :
    safeEFServerError (safeEFInit n x0) = 0 := by simp [safeEFServerError_def]

/-- Set of approximately feasible step indices
$\mathcal{B} = \{t \in \{0, \dots, T - 1\} \mid g(x^t) \le c\}$. -/
noncomputable def safeEFFeasibleSteps {E : Type*} (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ) (x : ℕ → E)
    (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter (fun t ↦ distAverage n g (x t) ≤ c)

/-- Definitional unfolding of `safeEFFeasibleSteps`. -/
theorem safeEFFeasibleSteps_def {E : Type*} (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ) (x : ℕ → E)
    (T : ℕ) :
    safeEFFeasibleSteps n c g x T =
      (Finset.range T).filter (fun t ↦ distAverage n g (x t) ≤ c) := rfl

@[simp, grind =] theorem mem_safeEFFeasibleSteps_iff {E : Type*} {n : ℕ} {c : ℝ}
    {g : Fin n → E → ℝ} {x : ℕ → E} {T t : ℕ} :
    t ∈ safeEFFeasibleSteps n c g x T ↔ t < T ∧ distAverage n g (x t) ≤ c := by
  simp only [safeEFFeasibleSteps_def, mem_filter, mem_range]

/-- Set of threshold-exceeding (infeasible) step indices
$\mathcal{N} = \{t \in \{0, \dots, T - 1\} \mid c < g(x^t)\}$. -/
noncomputable def safeEFInfeasibleSteps {E : Type*} (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ)
    (x : ℕ → E) (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter (fun t ↦ c < distAverage n g (x t))

/-- Definitional unfolding of `safeEFInfeasibleSteps`. -/
theorem safeEFInfeasibleSteps_def {E : Type*} (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ) (x : ℕ → E)
    (T : ℕ) :
    safeEFInfeasibleSteps n c g x T =
      (Finset.range T).filter (fun t ↦ c < distAverage n g (x t)) := rfl

@[simp, grind =] theorem mem_safeEFInfeasibleSteps_iff {E : Type*} {n : ℕ} {c : ℝ}
    {g : Fin n → E → ℝ} {x : ℕ → E} {T t : ℕ} :
    t ∈ safeEFInfeasibleSteps n c g x T ↔ t < T ∧ c < distAverage n g (x t) := by
  simp only [safeEFInfeasibleSteps_def, mem_filter, mem_range]

/-- The index sets $\mathcal{B}$ (`safeEFFeasibleSteps`) and $\mathcal{N}$
(`safeEFInfeasibleSteps`) are disjoint. -/
theorem disjoint_safeEFFeasibleSteps_safeEFInfeasibleSteps {E : Type*} (n : ℕ) (c : ℝ)
    (g : Fin n → E → ℝ) (x : ℕ → E) (T : ℕ) :
    Disjoint (safeEFFeasibleSteps n c g x T) (safeEFInfeasibleSteps n c g x T) := by
  rw [Finset.disjoint_left]
  intro t htB htN
  exact (mem_safeEFInfeasibleSteps_iff.mp htN).2.not_ge (mem_safeEFFeasibleSteps_iff.mp htB).2

/-- The index sets $\mathcal{B}$ and $\mathcal{N}$ partition `Finset.range T`. -/
theorem safeEFFeasibleSteps_union_safeEFInfeasibleSteps {E : Type*} (n : ℕ) (c : ℝ)
    (g : Fin n → E → ℝ) (x : ℕ → E) (T : ℕ) :
    safeEFFeasibleSteps n c g x T ∪ safeEFInfeasibleSteps n c g x T = Finset.range T := by
  ext t
  simp only [mem_union, mem_safeEFFeasibleSteps_iff, mem_safeEFInfeasibleSteps_iff, mem_range]
  refine ⟨fun h ↦ h.elim And.left And.left, fun ht ↦ ?_⟩
  rcases le_or_gt (distAverage n g (x t)) c with hle | hgt
  · exact Or.inl ⟨ht, hle⟩
  · exact Or.inr ⟨ht, hgt⟩

/-- Cardinality partition $|\mathcal{B}| + |\mathcal{N}| = T$. -/
theorem card_safeEFFeasibleSteps_add_card_safeEFInfeasibleSteps {E : Type*} (n : ℕ) (c : ℝ)
    (g : Fin n → E → ℝ) (x : ℕ → E) (T : ℕ) :
    #(safeEFFeasibleSteps n c g x T) + #(safeEFInfeasibleSteps n c g x T) = T := by
  rw [← card_union_of_disjoint (disjoint_safeEFFeasibleSteps_safeEFInfeasibleSteps n c g x T),
    safeEFFeasibleSteps_union_safeEFInfeasibleSteps, card_range]

/-- Any sum over $t \in \{0, \dots, T - 1\}$ splits into the sum over $\mathcal{B}$ plus the sum
over $\mathcal{N}$. -/
theorem sum_range_eq_sum_safeEFFeasibleSteps_add_sum_safeEFInfeasibleSteps {E M : Type*}
    [AddCommMonoid M] (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ) (x : ℕ → E) (T : ℕ) (φ : ℕ → M) :
    ∑ t ∈ Finset.range T, φ t =
      (∑ t ∈ safeEFFeasibleSteps n c g x T, φ t) +
        ∑ t ∈ safeEFInfeasibleSteps n c g x T, φ t := by
  rw [← sum_union (disjoint_safeEFFeasibleSteps_safeEFInfeasibleSteps n c g x T),
    safeEFFeasibleSteps_union_safeEFInfeasibleSteps]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single step of `Safe-EF` with bidirectional compression:
- $h_i^t = f'_i(x^t)$ if $g(x^t) \le c$ else $g'_i(x^t)$,
- $v_i^t = \mathcal{C}_i(e_i^t + h_i^t)$ and $e_i^{t+1} = e_i^t + h_i^t - v_i^t$,
- $v^t = \frac{1}{n} \sum_{i=1}^n v_i^t$ and $w^{t+1} = w^t - \gamma v^t$,
- $x^{t+1} = x^t + \mathcal{C}_0(w^{t+1} - x^t)$. -/
noncomputable def safeEFStep (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (s : SafeEFState n E) : SafeEFState n E :=
  let h : Fin n → E := safeEFDir n c g f' g' s.x
  let v : Fin n → E := fun i ↦ Ci i (s.e i + h i)
  let eNext : Fin n → E := fun i ↦ s.e i + h i - v i
  let vAvg : E := (n : ℝ)⁻¹ • ∑ i : Fin n, v i
  let wNext : E := s.w - γ • vAvg
  let xNext : E := s.x + C0 (wNext - s.x)
  ⟨xNext, wNext, eNext⟩

/-- Definitional unfolding of `safeEFStep`. -/
theorem safeEFStep_def (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (s : SafeEFState n E) :
    safeEFStep n γ c C0 Ci g f' g' s =
      let h : Fin n → E := safeEFDir n c g f' g' s.x
      let v : Fin n → E := fun i ↦ Ci i (s.e i + h i)
      let eNext : Fin n → E := fun i ↦ s.e i + h i - v i
      let vAvg : E := (n : ℝ)⁻¹ • ∑ i : Fin n, v i
      let wNext : E := s.w - γ • vAvg
      let xNext : E := s.x + C0 (wNext - s.x)
      ⟨xNext, wNext, eNext⟩ := rfl

@[simp, grind =] theorem safeEFStep_w (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (s : SafeEFState n E) :
    (safeEFStep n γ c C0 Ci g f' g' s).w =
      s.w - γ • ((n : ℝ)⁻¹ • ∑ i : Fin n, Ci i (s.e i + safeEFDir n c g f' g' s.x i)) := rfl

@[simp, grind =] theorem safeEFStep_x (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (s : SafeEFState n E) :
    (safeEFStep n γ c C0 Ci g f' g' s).x =
      s.x + C0 ((safeEFStep n γ c C0 Ci g f' g' s).w - s.x) := rfl

@[simp, grind =] theorem safeEFStep_e (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (s : SafeEFState n E) (i : Fin n) :
    (safeEFStep n γ c C0 Ci g f' g' s).e i =
      s.e i + safeEFDir n c g f' g' s.x i - Ci i (s.e i + safeEFDir n c g f' g' s.x i) := rfl

/-- State trajectory $(x^t, w^t, e^t)$ of `Safe-EF` starting from `safeEFInit n x0`. -/
noncomputable def safeEFIter (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (x0 : E) : ℕ → SafeEFState n E
  | 0 => safeEFInit n x0
  | t + 1 => safeEFStep n γ c C0 Ci g f' g' (safeEFIter n γ c C0 Ci g f' g' x0 t)

@[simp, grind =] theorem safeEFIter_zero (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (x0 : E) :
    safeEFIter n γ c C0 Ci g f' g' x0 0 = safeEFInit n x0 := rfl

@[simp, grind =] theorem safeEFIter_succ (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (x0 : E) (t : ℕ) :
    safeEFIter n γ c C0 Ci g f' g' x0 (t + 1) =
      safeEFStep n γ c C0 Ci g f' g' (safeEFIter n γ c C0 Ci g f' g' x0 t) := rfl

/-- Averaged worker compression error $e^t = \frac{1}{n} \sum_{i=1}^n e_i^t$. -/
noncomputable def safeEFWorkerErrorAvg {n : ℕ} (s : SafeEFState n E) : E :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, s.e i

/-- Definitional unfolding of `safeEFWorkerErrorAvg`. -/
theorem safeEFWorkerErrorAvg_def {n : ℕ} (s : SafeEFState n E) :
    safeEFWorkerErrorAvg s = (n : ℝ)⁻¹ • ∑ i : Fin n, s.e i := rfl

@[simp, grind =] theorem safeEFWorkerErrorAvg_init (n : ℕ) (x0 : E) :
    safeEFWorkerErrorAvg (safeEFInit n x0) = 0 := by simp [safeEFWorkerErrorAvg_def]

/-- One-step residual identity for the downlink compression error:
$\hat{e}^{t+1} = (w^{t+1} - x^t) - \mathcal{C}_0(w^{t+1} - x^t)$. -/
theorem safeEFServerError_step (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (s : SafeEFState n E) :
    safeEFServerError (safeEFStep n γ c C0 Ci g f' g' s) =
      ((safeEFStep n γ c C0 Ci g f' g' s).w - s.x) -
        C0 ((safeEFStep n γ c C0 Ci g f' g' s).w - s.x) := by
  rw [safeEFServerError_def, safeEFStep_x]; abel

/-- Virtual iterate $\hat{x}^t = w^t - \gamma e^t$ of `Safe-EF`. -/
noncomputable def safeEFVirtualIter {n : ℕ} (γ : ℝ) (s : SafeEFState n E) : E :=
  s.w - γ • safeEFWorkerErrorAvg s

/-- Definitional unfolding of `safeEFVirtualIter`. -/
theorem safeEFVirtualIter_def {n : ℕ} (γ : ℝ) (s : SafeEFState n E) :
    safeEFVirtualIter γ s = s.w - γ • safeEFWorkerErrorAvg s := rfl

@[simp, grind =] theorem safeEFVirtualIter_init (n : ℕ) (γ : ℝ) (x0 : E) :
    safeEFVirtualIter γ (safeEFInit n x0) = x0 := by simp [safeEFVirtualIter_def]

/-- Virtual iterate recursion $\hat{x}^{t+1} = \hat{x}^t - \gamma h^t$:
the compressed message $v^t$ cancels between $w^{t+1} = w^t - \gamma v^t$ and
$e^{t+1} = e^t + h^t - v^t$. -/
@[simp, grind =] theorem safeEFVirtualIter_step (n : ℕ) (γ c : ℝ) (C0 : E → E)
    (Ci : Fin n → E → E) (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (s : SafeEFState n E) :
    safeEFVirtualIter γ (safeEFStep n γ c C0 Ci g f' g' s) =
      safeEFVirtualIter γ s - γ • safeEFDirAvg n c g f' g' s.x := by
  simp only [safeEFVirtualIter_def, safeEFWorkerErrorAvg_def, safeEFStep_w, safeEFStep_e,
    safeEFDirAvg_def]
  rw [sum_sub_distrib, sum_add_distrib, smul_sub, smul_add, smul_sub, smul_add]
  abel

/-- Along the `Safe-EF` trajectory `safeEFIter`, the virtual iterate satisfies
$\hat{x}^{t+1} = \hat{x}^t - \gamma h^t$. -/
theorem safeEFVirtualIter_succ (n : ℕ) (γ c : ℝ) (C0 : E → E) (Ci : Fin n → E → E)
    (g : Fin n → E → ℝ) (f' g' : Fin n → E → E) (x0 : E) (t : ℕ) :
    safeEFVirtualIter γ (safeEFIter n γ c C0 Ci g f' g' x0 (t + 1)) =
      safeEFVirtualIter γ (safeEFIter n γ c C0 Ci g f' g' x0 t) -
        γ • safeEFDirAvg n c g f' g' (safeEFIter n γ c C0 Ci g f' g' x0 t).x := by
  rw [safeEFIter_succ, safeEFVirtualIter_step]

/-- Ergodic output $\overline{x}^T = \frac{1}{|\mathcal{B}|} \sum_{t \in \mathcal{B}} x^t$ of
`Safe-EF` over the approximately feasible step indices $\mathcal{B}$. -/
noncomputable def safeEFAvgIter (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ) (x : ℕ → E) (T : ℕ) : E :=
  (#(safeEFFeasibleSteps n c g x T) : ℝ)⁻¹ • ∑ t ∈ safeEFFeasibleSteps n c g x T, x t

/-- Definitional unfolding of `safeEFAvgIter`. -/
theorem safeEFAvgIter_def (n : ℕ) (c : ℝ) (g : Fin n → E → ℝ) (x : ℕ → E) (T : ℕ) :
    safeEFAvgIter n c g x T =
      (#(safeEFFeasibleSteps n c g x T) : ℝ)⁻¹ • ∑ t ∈ safeEFFeasibleSteps n c g x T, x t := rfl

/-- Jensen inequality for `safeEFAvgIter`: for any function $\varphi : E \to \mathbb{R}$ convex on
`Set.univ`, when $\mathcal{B}$ is nonempty,
$\varphi(\overline{x}^T) \le \frac{1}{|\mathcal{B}|} \sum_{t \in \mathcal{B}} \varphi(x^t)$. -/
theorem convexOn_apply_safeEFAvgIter_le {φ : E → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {n : ℕ} {c : ℝ} {g : Fin n → E → ℝ} {x : ℕ → E} {T : ℕ}
    (hB : (safeEFFeasibleSteps n c g x T).Nonempty) :
    φ (safeEFAvgIter n c g x T) ≤
      (#(safeEFFeasibleSteps n c g x T) : ℝ)⁻¹ *
        ∑ t ∈ safeEFFeasibleSteps n c g x T, φ (x t) := by
  set B := safeEFFeasibleSteps n c g x T
  have hcard_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hrew : safeEFAvgIter n c g x T = ∑ t ∈ B, (#B : ℝ)⁻¹ • x t := by
    rw [safeEFAvgIter_def, smul_sum]
  rw [hrew, mul_sum]
  refine (hφ.map_sum_le (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le) ?_
    (fun _ _ ↦ Set.mem_univ _)).trans_eq (sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul])
  rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']

/-- When each local constraint $g_i$ is convex on `Set.univ` and $\mathcal{B}$ is nonempty, the
ergodic output $\overline{x}^T$ satisfies the constraint threshold bound
$g(\overline{x}^T) \le c$. -/
theorem distAverage_g_safeEFAvgIter_le {n : ℕ} {c : ℝ} {g : Fin n → E → ℝ} {x : ℕ → E} {T : ℕ}
    (hg : ∀ i : Fin n, ConvexOn ℝ Set.univ (g i))
    (hB : (safeEFFeasibleSteps n c g x T).Nonempty) :
    distAverage n g (safeEFAvgIter n c g x T) ≤ c := by
  set B := safeEFFeasibleSteps n c g x T
  have hcard_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hjensen := convexOn_apply_safeEFAvgIter_le (convexOn_distAverage convex_univ hg) hB
  have hsum : ∑ t ∈ B, distAverage n g (x t) ≤ (#B : ℝ) * c := by
    calc ∑ t ∈ B, distAverage n g (x t)
      _ ≤ ∑ _t ∈ B, c := sum_le_sum fun t ht ↦ (mem_safeEFFeasibleSteps_iff.mp ht).2
      _ = (#B : ℝ) * c := by simp
  calc distAverage n g (safeEFAvgIter n c g x T)
    _ ≤ (#B : ℝ)⁻¹ * ∑ t ∈ B, distAverage n g (x t) := hjensen
    _ ≤ (#B : ℝ)⁻¹ * ((#B : ℝ) * c) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard_pos.le)
    _ = c := inv_mul_cancel_left₀ hcard_pos.ne' c

end SafeEF

end Papers.arxiv_2505_06053
