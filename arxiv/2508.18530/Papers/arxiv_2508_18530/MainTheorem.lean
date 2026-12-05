module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh R. Agrawal, Haejoon Lee, Dimitra
   Panagou, "Reformulations of Quadratic Programs for Lipschitz Continuity", arXiv:2508.18530v1,
   https://arxiv.org/abs/2508.18530. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18530.BallProjection
public import Papers.arxiv_2508_18530.Defs

/-!
# Closed-Form Second-Order Cone Reformulation and Parametric Lipschitz Regularity

Closed-form solution, unique optimality, polyhedral feasibility, quantitative global Lipschitz
calculus, and local Lipschitz regularity for the second-order cone inner-approximation reformulation
of parametric quadratic programs in Devansh R. Agrawal, Haejoon Lee, and Dimitra Panagou,
*Reformulations of Quadratic Programs for Lipschitz Continuity* (`arXiv:2508.18530v1`), formalized
under standard Lean axioms:

- **Closed-form SOCP solution and shift-of-variables optimality**:
  `Papers.arxiv_2508_18530.socpClosedForm` expresses
  $\pi_{\mathrm{socp}}(x) = \pi_{\mathrm{f}}(x) +
  \mathrm{Proj}_{r(x)}(\pi_{\mathrm{des}}(x) - \pi_{\mathrm{f}}(x))$,
  with explicit radial formula (`Papers.arxiv_2508_18530.socpClosedForm_eq_formula`),
  piecewise interior/exterior characterizations
  (`Papers.arxiv_2508_18530.socpClosedForm_of_norm_sub_le`,
  `Papers.arxiv_2508_18530.socpClosedForm_of_lt_norm_sub`,
  `Papers.arxiv_2508_18530.socpClosedForm_eq_ite`), unique minimizer characterization over
  `Papers.arxiv_2508_18530.socpFeasibleSet`
  (`Papers.arxiv_2508_18530.mem_qpMinimizerSet_socpFeasibleSet_iff`,
  `Papers.arxiv_2508_18530.qpMinimizerSet_socpFeasibleSet_eq_singleton`,
  `Papers.arxiv_2508_18530.existsUnique_mem_socpMinimizerSet`,
  `Papers.arxiv_2508_18530.qpMinimizer_socpFeasibleSet_eq`), and polyhedral inclusion under
  unit-norm rows (`Papers.arxiv_2508_18530.socpClosedForm_mem_paramPolyhedralSet`).
- **Quantitative Lipschitz calculus and global reformulation theorem**:
  `Papers.arxiv_2508_18530.lipschitzOnWith_socpSlack` bounds each affine slack
  $r_i(x) = b_i(x) - \langle a_i(x), \pi_{\mathrm{f}}(x) \rangle$ with constant
  $L_{b_i} + L_{\mathrm{f}} + L_{a_i} U_{\mathrm{f}}$;
  `Papers.arxiv_2508_18530.lipschitzOnWith_socpRadius` bounds the inscribed ball radius
  $r(x) = \min_i r_i(x)$ with constant $\max_i (L_{b_i} + L_{\mathrm{f}} + L_{a_i} U_{\mathrm{f}})$;
  `Papers.arxiv_2508_18530.lipschitzOnWith_socpClosedForm` establishes the exact quantitative
  Lipschitz constant $L_{\pi_{\mathrm{des}}} + 2 L_{\pi_{\mathrm{f}}} + L_r$ for
  $\pi_{\mathrm{socp}}$; and `Papers.arxiv_2508_18530.socpClosedForm_unique_feasible_lipschitz`
  and `Papers.arxiv_2508_18530.exists_socp_unique_minimizer_mem_and_lipschitz` establish unique
  optimality, polyhedral feasibility, Lipschitz continuity, and
  `Papers.arxiv_2508_18530.SolvesLipschitzReformulation`.
- **Local Lipschitz regularity without boundedness**:
  `Papers.arxiv_2508_18530.locallyLipschitzOn_socpRadius` and
  `Papers.arxiv_2508_18530.locallyLipschitzOn_socpClosedForm` prove that under local Lipschitz
  regularity of $(a_i, b_i, \pi_{\mathrm{des}}, \pi_{\mathrm{f}})$ and pointwise polyhedral
  feasibility $\pi_{\mathrm{f}}(x) \in K(x)$ (with no global norm bound $U_{\mathrm{f}}$ on
  $\pi_{\mathrm{f}}$), $\pi_{\mathrm{socp}}$ is the unique SOCP minimizer, lies in $K(x)$, and is
  locally Lipschitz on $\mathcal{X}$.

## Main declarations

- `Papers.arxiv_2508_18530.socpClosedForm`,
  `Papers.arxiv_2508_18530.socpClosedForm_def`,
  `Papers.arxiv_2508_18530.socpClosedForm_eq_formula`,
  `Papers.arxiv_2508_18530.socpClosedForm_of_norm_sub_le`,
  `Papers.arxiv_2508_18530.socpClosedForm_of_lt_norm_sub`,
  `Papers.arxiv_2508_18530.socpClosedForm_eq_ite`.
- `Papers.arxiv_2508_18530.socpClosedForm_mem_socpFeasibleSet`,
  `Papers.arxiv_2508_18530.mem_qpMinimizerSet_socpFeasibleSet_iff`,
  `Papers.arxiv_2508_18530.qpMinimizerSet_socpFeasibleSet_eq_singleton`,
  `Papers.arxiv_2508_18530.existsUnique_mem_socpMinimizerSet`,
  `Papers.arxiv_2508_18530.qpMinimizer_socpFeasibleSet_eq`,
  `Papers.arxiv_2508_18530.socpClosedForm_mem_paramPolyhedralSet`.
- `Papers.arxiv_2508_18530.lipschitzOnWith_socpSlack`,
  `Papers.arxiv_2508_18530.lipschitzOnWith_socpRadius`,
  `Papers.arxiv_2508_18530.lipschitzOnWith_socpClosedForm`,
  `Papers.arxiv_2508_18530.socpClosedForm_unique_feasible_lipschitz`,
  `Papers.arxiv_2508_18530.exists_socp_unique_minimizer_mem_and_lipschitz`,
  `Papers.arxiv_2508_18530.isLipschitzMapOn_qpMinimizer_socpFeasibleSet`.
- `Papers.arxiv_2508_18530.locallyLipschitzOn_socpRadius`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_socpClosedForm`,
  `Papers.arxiv_2508_18530.locallyLipschitzOn_qpMinimizer_socpFeasibleSet`.

## Source correspondence

All references below correspond to compiled text in `root.tex`
(`arXiv:2508.18530v1`):

- Equations `\label{eqn:socp_r}`, and
  `\label{eq:analytic_sol}` (Section III-A): `socpClosedForm`, `socpClosedForm_eq_formula`,
  `socpClosedForm_of_norm_sub_le`, `socpClosedForm_of_lt_norm_sub`, `socpClosedForm_eq_ite`,
  `socpClosedForm_mem_socpFeasibleSet`, `mem_qpMinimizerSet_socpFeasibleSet_iff`,
  `qpMinimizerSet_socpFeasibleSet_eq_singleton`, `existsUnique_mem_socpMinimizerSet`,
  `qpMinimizer_socpFeasibleSet_eq`, `socpClosedForm_mem_paramPolyhedralSet`.
- Theorem 1 `\label{theorem:main}` and quantitative Lipschitz proof (Section III-A):
  `lipschitzOnWith_socpSlack`, `lipschitzOnWith_socpRadius`, `lipschitzOnWith_socpClosedForm`,
  `socpClosedForm_unique_feasible_lipschitz`, `exists_socp_unique_minimizer_mem_and_lipschitz`,
  `isLipschitzMapOn_qpMinimizer_socpFeasibleSet`.
- Corollary 1 `\label{cor:locally_lip}` (Section III-A):
  `locallyLipschitzOn_socpRadius`, `locallyLipschitzOn_socpClosedForm`,
  `locallyLipschitzOn_qpMinimizer_socpFeasibleSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18530

open Set
open scoped NNReal Topology

/-! ### Closed-form SOCP minimizer and shift-of-variables optimality -/

section ClosedFormSOCP

/-- Closed-form solution $\pi_{\mathrm{socp}}(x) = \pi_{\mathrm{f}}(x) +
\mathrm{Proj}_{r(x)}(\pi_{\mathrm{des}}(x) - \pi_{\mathrm{f}}(x))$ of the inscribed-ball
second-order cone reformulation centered at $\pi_{\mathrm{f}}(x)$ with radius
`socpRadius a b π_f x`. -/
@[expose] noncomputable def socpClosedForm {n m p : ℕ} [NeZero p]
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  π_f x + ballProj (socpRadius a b π_f x) (π_des x - π_f x)

theorem socpClosedForm_def {n m p : ℕ} [NeZero p]
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    socpClosedForm a b π_des π_f x =
      π_f x + ballProj (socpRadius a b π_f x) (π_des x - π_f x) :=
  rfl

/-- Explicit closed-form expression
$\pi_{\mathrm{socp}}(x) = \pi_{\mathrm{f}}(x) +
\min(r(x), \|v_{\mathrm{des}}(x)\|)\, (\|v_{\mathrm{des}}(x)\|^{-1} v_{\mathrm{des}}(x))$
with $v_{\mathrm{des}}(x) = \pi_{\mathrm{des}}(x) - \pi_{\mathrm{f}}(x)$ (and $0^{-1} \cdot 0 = 0$
when $\pi_{\mathrm{des}}(x) = \pi_{\mathrm{f}}(x)$). -/
theorem socpClosedForm_eq_formula {n m p : ℕ} [NeZero p]
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    socpClosedForm a b π_des π_f x =
      π_f x + min (socpRadius a b π_f x) ‖π_des x - π_f x‖ •
        (‖π_des x - π_f x‖⁻¹ • (π_des x - π_f x)) := by
  rw [socpClosedForm_def, ballProj_def]

/-- When $\|\pi_{\mathrm{des}}(x) - \pi_{\mathrm{f}}(x)\| \le r(x)$, the closed-form SOCP solution
coincides with the unconstrained target $\pi_{\mathrm{des}}(x)$. -/
theorem socpClosedForm_of_norm_sub_le {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (h : ‖π_des x - π_f x‖ ≤ socpRadius a b π_f x) :
    socpClosedForm a b π_des π_f x = π_des x := by
  rw [socpClosedForm_def, ballProj_eq_self_of_norm_le h, add_sub_cancel]

/-- When $r(x) < \|\pi_{\mathrm{des}}(x) - \pi_{\mathrm{f}}(x)\|$, the closed-form SOCP solution
projects $\pi_{\mathrm{des}}(x)$ radially onto the sphere of radius $r(x)$ around
$\pi_{\mathrm{f}}(x)$. -/
theorem socpClosedForm_of_lt_norm_sub {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (h : socpRadius a b π_f x < ‖π_des x - π_f x‖) :
    socpClosedForm a b π_des π_f x =
      π_f x + (socpRadius a b π_f x / ‖π_des x - π_f x‖) • (π_des x - π_f x) := by
  rw [socpClosedForm_def, ballProj_eq_smul_of_lt_norm h]

/-- Piecewise inside/outside ball formula for `socpClosedForm`. -/
theorem socpClosedForm_eq_ite {n m p : ℕ} [NeZero p]
    (a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ)
    (π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    socpClosedForm a b π_des π_f x =
      if ‖π_des x - π_f x‖ ≤ socpRadius a b π_f x then π_des x
      else π_f x + (socpRadius a b π_f x / ‖π_des x - π_f x‖) • (π_des x - π_f x) := by
  split_ifs with h
  · exact socpClosedForm_of_norm_sub_le h
  · exact socpClosedForm_of_lt_norm_sub (lt_of_not_ge h)

/-- Whenever $\pi_{\mathrm{f}}(x) \in K(x)$, the closed-form solution `socpClosedForm` belongs to
the SOCP feasible set $\Phi(x)$. -/
theorem socpClosedForm_mem_socpFeasibleSet {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (h_feas : π_f x ∈ paramPolyhedralSet a b x) :
    socpClosedForm a b π_des π_f x ∈ socpFeasibleSet a b π_f x := by
  rw [socpFeasibleSet_eq_closedBall, socpClosedForm_def, Metric.mem_closedBall, dist_eq_norm,
    add_sub_cancel_left]
  exact norm_ballProj_le (socpRadius_nonneg_of_mem h_feas) (π_des x - π_f x)

/-- Shift-of-variables optimality characterization: when $\pi_{\mathrm{f}}(x) \in K(x)$, a vector
$u \in \mathbb{R}^m$ minimizes $\|w - \pi_{\mathrm{des}}(x)\|^2$ over $\Phi(x)$ if and only if
$u = \mathrm{socpClosedForm}\, a\, b\, \pi_{\mathrm{des}}\, \pi_{\mathrm{f}}\, x$. -/
theorem mem_qpMinimizerSet_socpFeasibleSet_iff {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (h_feas : π_f x ∈ paramPolyhedralSet a b x)
    {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ qpMinimizerSet (socpFeasibleSet a b π_f x) (π_des x) ↔
      u = socpClosedForm a b π_des π_f x := by
  rw [mem_qpMinimizerSet, socpFeasibleSet_eq_closedBall, socpClosedForm_def]
  exact isShiftedBallMinimizer_iff_eq (socpRadius_nonneg_of_mem h_feas) (π_f x) (π_des x) u

/-- When $\pi_{\mathrm{f}}(x) \in K(x)$, the set of SOCP minimizers at $x$ is the singleton
`{socpClosedForm a b π_des π_f x}`. -/
theorem qpMinimizerSet_socpFeasibleSet_eq_singleton {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (h_feas : π_f x ∈ paramPolyhedralSet a b x) :
    qpMinimizerSet (socpFeasibleSet a b π_f x) (π_des x) =
      {socpClosedForm a b π_des π_f x} := by
  ext u
  rw [mem_singleton_iff]
  exact mem_qpMinimizerSet_socpFeasibleSet_iff h_feas

/-- When $\pi_{\mathrm{f}}(x) \in K(x)$, there exists a unique minimizer of
$\|u - \pi_{\mathrm{des}}(x)\|^2$ over the SOCP feasible set $\Phi(x)$. -/
theorem existsUnique_mem_socpMinimizerSet {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (h_feas : π_f x ∈ paramPolyhedralSet a b x) :
    ∃! u, u ∈ qpMinimizerSet (socpFeasibleSet a b π_f x) (π_des x) :=
  ⟨socpClosedForm a b π_des π_f x,
    (mem_qpMinimizerSet_socpFeasibleSet_iff h_feas).mpr rfl,
    fun _ hu ↦ (mem_qpMinimizerSet_socpFeasibleSet_iff h_feas).mp hu⟩

/-- When $\pi_{\mathrm{f}}(x) \in K(x)$, the Hilbert projection operator `qpMinimizer` on
$\Phi(x)$ coincides with `socpClosedForm a b π_des π_f x`. -/
theorem qpMinimizer_socpFeasibleSet_eq {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (h_feas : π_f x ∈ paramPolyhedralSet a b x) :
    qpMinimizer (socpFeasibleSet a b π_f x) (π_des x) =
      socpClosedForm a b π_des π_f x :=
  (eq_qpMinimizer_of_mem_qpMinimizerSet
    (isClosed_socpFeasibleSet a b π_f x)
    (convex_socpFeasibleSet a b π_f x)
    ((mem_qpMinimizerSet_socpFeasibleSet_iff h_feas).mpr rfl)).symm

/-- When $\pi_{\mathrm{f}}(x) \in K(x)$ and every constraint normal $a_i(x)$ has unit Euclidean
norm, `socpClosedForm a b π_des π_f x` belongs to the original polyhedral feasible set $K(x)$. -/
theorem socpClosedForm_mem_paramPolyhedralSet {n m p : ℕ} [NeZero p]
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (h_feas : π_f x ∈ paramPolyhedralSet a b x)
    (h_norm_a : ∀ i : Fin p, ‖a i x‖ = 1) :
    socpClosedForm a b π_des π_f x ∈ paramPolyhedralSet a b x :=
  socpFeasibleSet_subset_paramPolyhedralSet h_norm_a (socpClosedForm_mem_socpFeasibleSet h_feas)

end ClosedFormSOCP

/-! ### Quantitative Lipschitz calculus and global SOCP reformulation -/

section GlobalLipschitz

/-- Pointwise minimum over a nonempty `Finset` of Lipschitz real-valued maps on $\mathcal{X}$ is
Lipschitz on $\mathcal{X}$ with constant equal to the `Finset.sup'` of their individual Lipschitz
constants. -/
private lemma lipschitzOnWith_finset_inf' {X ι : Type*} [PseudoMetricSpace X]
    {𝒳 : Set X} {s : Finset ι} (hs : s.Nonempty)
    {r : ι → X → ℝ} {L : ι → ℝ≥0}
    (hr : ∀ i ∈ s, LipschitzOnWith (L i) (r i) 𝒳) :
    LipschitzOnWith (s.sup' hs L) (fun x ↦ s.inf' hs (fun i ↦ r i x)) 𝒳 := by
  set L_max : ℝ≥0 := s.sup' hs L
  have h_one_side : ∀ x ∈ 𝒳, ∀ y ∈ 𝒳,
      s.inf' hs (fun i ↦ r i y) - s.inf' hs (fun i ↦ r i x) ≤ L_max * dist x y := by
    intro x hx y hy
    suffices h_le : s.inf' hs (fun i ↦ r i y) - L_max * dist x y ≤ s.inf' hs (fun i ↦ r i x) by
      linarith
    refine Finset.le_inf' hs _ fun i hi ↦ ?_
    have hiy : s.inf' hs (fun j ↦ r j y) ≤ r i y := Finset.inf'_le (fun j ↦ r j y) hi
    have hlip_i : |r i x - r i y| ≤ L i * dist x y := by
      simpa only [Real.dist_eq] using (hr i hi).dist_le_mul x hx y hy
    have hL_le : (L i : ℝ) * dist x y ≤ L_max * dist x y := by
      gcongr
      exact_mod_cast Finset.le_sup' L hi
    have hdiff : r i y - r i x ≤ L_max * dist x y :=
      (le_abs_self _).trans ((abs_sub_comm (r i x) (r i y) ▸ hlip_i).trans hL_le)
    linarith
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  refine ⟨?_, h_one_side x hx y hy⟩
  simpa only [dist_comm y x] using h_one_side y hy x hx

/-- Quantitative Lipschitz bound for the $i$-th affine slack
$r_i(x) = b_i(x) - \langle a_i(x), \pi_{\mathrm{f}}(x) \rangle$ on $\mathcal{X}$: under unit-norm
constraint normals $\|a_i(x)\| = 1$ and norm bound $\|\pi_{\mathrm{f}}(x)\| \le U_{\mathrm{f}}$,
$r_i$ is $(L_{b_i} + L_{\mathrm{f}} + L_{a_i} U_{\mathrm{f}})$-Lipschitz on $\mathcal{X}$. -/
theorem lipschitzOnWith_socpSlack {n m p : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L_a L_b : Fin p → ℝ≥0} {L_f U_f : ℝ≥0} (i : Fin p)
    (h_norm_a : ∀ x ∈ 𝒳, ‖a i x‖ = 1)
    (ha_lip : LipschitzOnWith (L_a i) (a i) 𝒳)
    (hb_lip : LipschitzOnWith (L_b i) (b i) 𝒳)
    (hf_lip : LipschitzOnWith L_f π_f 𝒳)
    (hf_bdd : ∀ x ∈ 𝒳, ‖π_f x‖ ≤ U_f) :
    LipschitzOnWith (L_b i + L_f + L_a i * U_f)
      (fun x ↦ b i x - inner ℝ (a i x) (π_f x)) 𝒳 := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hb_xy : |b i x - b i y| ≤ L_b i * dist x y := by
    simpa only [Real.dist_eq] using hb_lip.dist_le_mul x hx y hy
  have ha_xy : ‖a i x - a i y‖ ≤ L_a i * dist x y := by
    simpa only [dist_eq_norm] using ha_lip.dist_le_mul x hx y hy
  have hf_xy : ‖π_f x - π_f y‖ ≤ L_f * dist x y := by
    simpa only [dist_eq_norm] using hf_lip.dist_le_mul x hx y hy
  have hinner_split :
      inner ℝ (a i x) (π_f x) - inner ℝ (a i y) (π_f y) =
        inner ℝ (a i x) (π_f x - π_f y) + inner ℝ (a i x - a i y) (π_f y) := by
    rw [inner_sub_right, inner_sub_left]
    ring
  have hterm1 : |inner ℝ (a i x) (π_f x - π_f y)| ≤ L_f * dist x y := by
    calc
      |inner ℝ (a i x) (π_f x - π_f y)|
        ≤ ‖a i x‖ * ‖π_f x - π_f y‖ := abs_real_inner_le_norm _ _
      _ = ‖π_f x - π_f y‖ := by rw [h_norm_a x hx, one_mul]
      _ ≤ L_f * dist x y := hf_xy
  have hterm2 : |inner ℝ (a i x - a i y) (π_f y)| ≤ (L_a i * U_f : ℝ≥0) * dist x y := by
    calc
      |inner ℝ (a i x - a i y) (π_f y)|
        ≤ ‖a i x - a i y‖ * ‖π_f y‖ := abs_real_inner_le_norm _ _
      _ ≤ (L_a i * dist x y) * U_f :=
        mul_le_mul ha_xy (hf_bdd y hy) (norm_nonneg _) (by positivity)
      _ = (L_a i * U_f : ℝ≥0) * dist x y := by push_cast; ring
  have hrew :
      (b i x - inner ℝ (a i x) (π_f x)) - (b i y - inner ℝ (a i y) (π_f y)) =
        (b i x - b i y) -
          (inner ℝ (a i x) (π_f x - π_f y) + inner ℝ (a i x - a i y) (π_f y)) := by
    linarith [hinner_split]
  rw [Real.dist_eq, hrew]
  calc
    |(b i x - b i y) - (inner ℝ (a i x) (π_f x - π_f y) + inner ℝ (a i x - a i y) (π_f y))|
      ≤ |b i x - b i y| +
          |inner ℝ (a i x) (π_f x - π_f y) + inner ℝ (a i x - a i y) (π_f y)| := abs_sub _ _
    _ ≤ |b i x - b i y| +
          (|inner ℝ (a i x) (π_f x - π_f y)| + |inner ℝ (a i x - a i y) (π_f y)|) :=
      add_le_add_right (abs_add_le _ _) _
    _ ≤ L_b i * dist x y + (L_f * dist x y + (L_a i * U_f : ℝ≥0) * dist x y) :=
      add_le_add hb_xy (add_le_add hterm1 hterm2)
    _ = ↑(L_b i + L_f + L_a i * U_f) * dist x y := by push_cast; ring

/-- Quantitative Lipschitz bound for the inscribed SOCP ball radius
$r(x) = \min_{i \in \{1, \dots, p\}} (b_i(x) - \langle a_i(x), \pi_{\mathrm{f}}(x) \rangle)$ on
$\mathcal{X}$ with constant
$L_r = \max_{i \in \{1, \dots, p\}} (L_{b_i} + L_{\mathrm{f}} + L_{a_i} U_{\mathrm{f}})$. -/
theorem lipschitzOnWith_socpRadius {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L_a L_b : Fin p → ℝ≥0} {L_f U_f : ℝ≥0}
    (h_norm_a : ∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1)
    (ha_lip : ∀ i : Fin p, LipschitzOnWith (L_a i) (a i) 𝒳)
    (hb_lip : ∀ i : Fin p, LipschitzOnWith (L_b i) (b i) 𝒳)
    (hf_lip : LipschitzOnWith L_f π_f 𝒳)
    (hf_bdd : ∀ x ∈ 𝒳, ‖π_f x‖ ≤ U_f) :
    LipschitzOnWith
      (Finset.univ.sup' Finset.univ_nonempty (fun i : Fin p ↦ L_b i + L_f + L_a i * U_f))
      (socpRadius a b π_f) 𝒳 := by
  have h_eq : socpRadius a b π_f = fun x ↦
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin p ↦ b i x - inner ℝ (a i x) (π_f x)) := by
    funext x
    exact socpRadius_def a b π_f x
  rw [h_eq]
  exact lipschitzOnWith_finset_inf' Finset.univ_nonempty fun i _ ↦
    lipschitzOnWith_socpSlack i (fun x hx ↦ h_norm_a x hx i) (ha_lip i) (hb_lip i) hf_lip hf_bdd

/-- Quantitative Lipschitz bound for the closed-form SOCP solution `socpClosedForm` on
$\mathcal{X}$ with exact Lipschitz constant
$L_{\pi_{\mathrm{des}}} + 2 L_{\pi_{\mathrm{f}}} +
\max_{i \in \{1, \dots, p\}} (L_{b_i} + L_{\mathrm{f}} + L_{a_i} U_{\mathrm{f}})$. -/
theorem lipschitzOnWith_socpClosedForm {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {L_a L_b : Fin p → ℝ≥0} {L_des L_f U_f : ℝ≥0}
    (h_norm_a : ∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1)
    (ha_lip : ∀ i : Fin p, LipschitzOnWith (L_a i) (a i) 𝒳)
    (hb_lip : ∀ i : Fin p, LipschitzOnWith (L_b i) (b i) 𝒳)
    (hdes_lip : LipschitzOnWith L_des π_des 𝒳)
    (hf_feas : ∀ x ∈ 𝒳, π_f x ∈ paramPolyhedralSet a b x)
    (hf_lip : LipschitzOnWith L_f π_f 𝒳)
    (hf_bdd : ∀ x ∈ 𝒳, ‖π_f x‖ ≤ U_f) :
    LipschitzOnWith
      (L_des + 2 * L_f +
        Finset.univ.sup' Finset.univ_nonempty (fun i : Fin p ↦ L_b i + L_f + L_a i * U_f))
      (socpClosedForm a b π_des π_f) 𝒳 := by
  set L_r : ℝ≥0 :=
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin p ↦ L_b i + L_f + L_a i * U_f)
  have hr_lip : LipschitzOnWith L_r (socpRadius a b π_f) 𝒳 :=
    lipschitzOnWith_socpRadius h_norm_a ha_lip hb_lip hf_lip hf_bdd
  have hv_lip : LipschitzOnWith (L_des + L_f) (fun x ↦ π_des x - π_f x) 𝒳 :=
    hdes_lip.sub hf_lip
  have hproj_lip : LipschitzOnWith ((L_des + L_f) + L_r)
      (fun x ↦ ballProj (socpRadius a b π_f x) (π_des x - π_f x)) 𝒳 :=
    lipschitzOnWith_ballProj (fun x hx ↦ socpRadius_nonneg_of_mem (hf_feas x hx)) hv_lip hr_lip
  have hsum_lip : LipschitzOnWith (L_f + ((L_des + L_f) + L_r))
      (fun x ↦ π_f x + ballProj (socpRadius a b π_f x) (π_des x - π_f x)) 𝒳 :=
    hf_lip.add hproj_lip
  have h_const : L_f + ((L_des + L_f) + L_r) = L_des + 2 * L_f + L_r := by ring
  have h_fun :
      (fun x ↦ π_f x + ballProj (socpRadius a b π_f x) (π_des x - π_f x)) =
        socpClosedForm a b π_des π_f := by
    funext x
    exact (socpClosedForm_def a b π_des π_f x).symm
  rwa [h_const, h_fun] at hsum_lip

/-- Given global standing regularity `HoldsAssumptionAb 𝒳 a b π_des` and a concrete bounded
Lipschitz feasible map `π_f` satisfying `IsBoundedLipschitzFeasible 𝒳 a b π_f`, the closed-form map
`socpClosedForm a b π_des π_f` is at every $x \in \mathcal{X}$ the unique minimizer over
`socpFeasibleSet a b π_f x`, takes values in `paramPolyhedralSet a b x`, is Lipschitz on
$\mathcal{X}$, and witnesses `SolvesLipschitzReformulation` for `socpFeasibleSet a b π_f`. -/
theorem socpClosedForm_unique_feasible_lipschitz {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hMain : IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet a b π_f x) (π_des x) =
        {socpClosedForm a b π_des π_f x}) ∧
      (∀ x ∈ 𝒳, socpClosedForm a b π_des π_f x ∈ paramPolyhedralSet a b x) ∧
      IsLipschitzMapOn 𝒳 (socpClosedForm a b π_des π_f) ∧
      SolvesLipschitzReformulation 𝒳 a b π_des (socpFeasibleSet a b π_f) := by
  have h_sing : ∀ x ∈ 𝒳,
      qpMinimizerSet (socpFeasibleSet a b π_f x) (π_des x) =
        {socpClosedForm a b π_des π_f x} :=
    fun x hx ↦ qpMinimizerSet_socpFeasibleSet_eq_singleton (hMain.mem_paramPolyhedralSet hx)
  have h_feas : ∀ x ∈ 𝒳, socpClosedForm a b π_des π_f x ∈ paramPolyhedralSet a b x :=
    fun x hx ↦ socpClosedForm_mem_paramPolyhedralSet (hMain.mem_paramPolyhedralSet hx)
      (hAb.norm_eq_one hx)
  have h_lip : IsLipschitzMapOn 𝒳 (socpClosedForm a b π_des π_f) := by
    choose L_a ha_lip using fun i ↦
      isLipschitzMapOn_iff_exists_lipschitzOnWith.mp (hAb.lipschitz_a i)
    choose L_b hb_lip using fun i ↦
      isLipschitzMapOn_iff_exists_lipschitzOnWith.mp (hAb.lipschitz_b i)
    obtain ⟨L_des, hdes_lip⟩ :=
      isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hAb.lipschitz_des
    obtain ⟨L_f, hf_lip⟩ :=
      isLipschitzMapOn_iff_exists_lipschitzOnWith.mp hMain.lipschitz
    obtain ⟨U_f_real, hUf_pos, hf_bdd⟩ := hMain.exists_norm_bound
    let U_f : ℝ≥0 := ⟨U_f_real, hUf_pos.le⟩
    exact isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr
      ⟨_, lipschitzOnWith_socpClosedForm
        (fun x hx i ↦ hAb.norm_eq_one hx i)
        ha_lip hb_lip hdes_lip
        (fun x hx ↦ hMain.mem_paramPolyhedralSet hx)
        hf_lip (U_f := U_f) hf_bdd⟩
  refine ⟨h_sing, h_feas, h_lip,
    (solvesLipschitzReformulation_def 𝒳 a b π_des (socpFeasibleSet a b π_f)).mpr ?_⟩
  exact ⟨fun x hx ↦ socpFeasibleSet_subset_paramPolyhedralSet (hAb.norm_eq_one hx),
    socpClosedForm a b π_des π_f, h_sing, h_lip⟩

/-- Under `HoldsAssumptionAb 𝒳 a b π_des` and the existence of a bounded Lipschitz feasible
selection `∃ π_f, IsBoundedLipschitzFeasible 𝒳 a b π_f`, there exist `π_f` and `π_socp` such that
the SOCP feasible set centered at `π_f` admits `π_socp x` as its unique minimizer at every
$x \in \mathcal{X}$, `π_socp x ∈ paramPolyhedralSet a b x` for all $x \in \mathcal{X}$, and
`π_socp` is Lipschitz on $\mathcal{X}$. -/
theorem exists_socp_unique_minimizer_mem_and_lipschitz {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hMain : ∃ π_f, IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    ∃ π_f π_socp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      IsBoundedLipschitzFeasible 𝒳 a b π_f ∧
        (∀ x ∈ 𝒳, ∃! u, u ∈ qpMinimizerSet (socpFeasibleSet a b π_f x) (π_des x)) ∧
        (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet a b π_f x) (π_des x) = {π_socp x}) ∧
        (∀ x ∈ 𝒳, π_socp x ∈ paramPolyhedralSet a b x) ∧
        IsLipschitzMapOn 𝒳 π_socp := by
  rcases hMain with ⟨π_f, hπ_f⟩
  obtain ⟨h_sing, h_feas, h_lip, _⟩ := socpClosedForm_unique_feasible_lipschitz hAb hπ_f
  exact ⟨π_f, socpClosedForm a b π_des π_f, hπ_f,
    fun x hx ↦ existsUnique_mem_socpMinimizerSet (hπ_f.mem_paramPolyhedralSet hx),
    h_sing, h_feas, h_lip⟩

/-- Under `HoldsAssumptionAb` and `IsBoundedLipschitzFeasible`, the Hilbert-projection solution map
`x ↦ qpMinimizer (socpFeasibleSet a b π_f x) (π_des x)` is Lipschitz on $\mathcal{X}$. -/
theorem isLipschitzMapOn_qpMinimizer_socpFeasibleSet {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsAssumptionAb 𝒳 a b π_des)
    (hMain : IsBoundedLipschitzFeasible 𝒳 a b π_f) :
    IsLipschitzMapOn 𝒳 (fun x ↦ qpMinimizer (socpFeasibleSet a b π_f x) (π_des x)) := by
  obtain ⟨_, _, h_lip, _⟩ := socpClosedForm_unique_feasible_lipschitz hAb hMain
  rcases isLipschitzMapOn_iff_exists_lipschitzOnWith.mp h_lip with ⟨K, hK⟩
  refine isLipschitzMapOn_iff_exists_lipschitzOnWith.mpr ⟨K, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [qpMinimizer_socpFeasibleSet_eq (hMain.mem_paramPolyhedralSet hx),
    qpMinimizer_socpFeasibleSet_eq (hMain.mem_paramPolyhedralSet hy)]
  exact hK.dist_le_mul x hx y hy

end GlobalLipschitz

/-! ### Local Lipschitz regularity without global norm bounds -/

section LocalLipschitz

/-- Local Lipschitz continuity of the inscribed SOCP ball radius `socpRadius a b π_f` on
$\mathcal{X}$ when each constraint normal $a_i(x)$ has unit Euclidean norm on $\mathcal{X}$ and
$a_i$, $b_i$, and $\pi_{\mathrm{f}}$ are locally Lipschitz on $\mathcal{X}$ (requiring no global
norm bound on $\pi_{\mathrm{f}}$). -/
theorem locallyLipschitzOn_socpRadius {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (h_norm_a : ∀ x ∈ 𝒳, ∀ i : Fin p, ‖a i x‖ = 1)
    (ha_lip : ∀ i : Fin p, LocallyLipschitzOn 𝒳 (a i))
    (hb_lip : ∀ i : Fin p, LocallyLipschitzOn 𝒳 (b i))
    (hf_lip : LocallyLipschitzOn 𝒳 π_f) :
    LocallyLipschitzOn 𝒳 (socpRadius a b π_f) := by
  intro x₀ hx₀
  obtain ⟨L_f, t_f, htf_mem, hf_on⟩ := hf_lip hx₀
  choose L_a t_a hta_mem ha_on using fun i : Fin p ↦ ha_lip i hx₀
  choose L_b t_b htb_mem hb_on using fun i : Fin p ↦ hb_lip i hx₀
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    𝒳 ∩ Metric.ball x₀ 1 ∩ t_f ∩ (⋂ i : Fin p, t_a i) ∩ (⋂ i : Fin p, t_b i)
  have hB_mem : B ∈ nhdsWithin x₀ 𝒳 := by
    refine Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem ?_ ?_) ?_) ?_) ?_
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ zero_lt_one)
    · exact htf_mem
    · exact Filter.iInter_mem.mpr hta_mem
    · exact Filter.iInter_mem.mpr htb_mem
  have hx₀_tf : x₀ ∈ t_f := mem_of_mem_nhdsWithin hx₀ htf_mem
  have hB_sub_X : B ⊆ 𝒳 :=
    (((inter_subset_left.trans inter_subset_left).trans inter_subset_left).trans inter_subset_left)
  have hB_sub_ball : B ⊆ Metric.ball x₀ 1 :=
    (((inter_subset_left.trans inter_subset_left).trans inter_subset_left).trans inter_subset_right)
  have hB_sub_tf : B ⊆ t_f :=
    ((inter_subset_left.trans inter_subset_left).trans inter_subset_right)
  have hB_sub_ta : ∀ i : Fin p, B ⊆ t_a i := fun i ↦
    (inter_subset_left.trans inter_subset_right).trans (iInter_subset t_a i)
  have hB_sub_tb : ∀ i : Fin p, B ⊆ t_b i := fun i ↦
    inter_subset_right.trans (iInter_subset t_b i)
  let U_f : ℝ≥0 := ‖π_f x₀‖₊ + L_f
  have hf_bdd_B : ∀ x ∈ B, ‖π_f x‖ ≤ U_f := by
    intro x hx
    have hx_ball : dist x x₀ < 1 := Metric.mem_ball.mp (hB_sub_ball hx)
    have hdiff : ‖π_f x - π_f x₀‖ ≤ L_f * dist x x₀ := by
      simpa only [dist_eq_norm] using hf_on.dist_le_mul x (hB_sub_tf hx) x₀ hx₀_tf
    have hdiff_le : ‖π_f x - π_f x₀‖ ≤ L_f := by
      calc
        ‖π_f x - π_f x₀‖ ≤ L_f * dist x x₀ := hdiff
        _ ≤ L_f * 1 := mul_le_mul_of_nonneg_left hx_ball.le L_f.coe_nonneg
        _ = L_f := mul_one _
    calc
      ‖π_f x‖ = ‖π_f x₀ + (π_f x - π_f x₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖π_f x₀‖ + ‖π_f x - π_f x₀‖ := norm_add_le _ _
      _ ≤ ‖π_f x₀‖ + L_f := add_le_add_right hdiff_le _
      _ = U_f := by simp [U_f]
  refine ⟨_, B, hB_mem, lipschitzOnWith_socpRadius
    (fun x hx i ↦ h_norm_a x (hB_sub_X hx) i)
    (fun i ↦ (ha_on i).mono (hB_sub_ta i))
    (fun i ↦ (hb_on i).mono (hB_sub_tb i))
    (hf_on.mono hB_sub_tf)
    hf_bdd_B⟩

/-- Under local standing regularity `HoldsLocalAssumptionAb 𝒳 a b π_des` and a locally Lipschitz
selection $\pi_{\mathrm{f}}$ satisfying $\pi_{\mathrm{f}}(x) \in K(x)$ for all $x \in \mathcal{X}$
(without requiring $\pi_{\mathrm{f}}$ to be globally bounded), `socpClosedForm a b π_des π_f` is at
every $x \in \mathcal{X}$ the unique SOCP minimizer, lies in $K(x)$, and is locally Lipschitz on
$\mathcal{X}$. -/
theorem locallyLipschitzOn_socpClosedForm {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsLocalAssumptionAb 𝒳 a b π_des)
    (h_feas : ∀ x ∈ 𝒳, π_f x ∈ paramPolyhedralSet a b x)
    (h_lip : LocallyLipschitzOn 𝒳 π_f) :
    (∀ x ∈ 𝒳, qpMinimizerSet (socpFeasibleSet a b π_f x) (π_des x) =
        {socpClosedForm a b π_des π_f x}) ∧
      (∀ x ∈ 𝒳, socpClosedForm a b π_des π_f x ∈ paramPolyhedralSet a b x) ∧
      LocallyLipschitzOn 𝒳 (socpClosedForm a b π_des π_f) := by
  refine ⟨fun x hx ↦ qpMinimizerSet_socpFeasibleSet_eq_singleton (h_feas x hx),
    fun x hx ↦ socpClosedForm_mem_paramPolyhedralSet (h_feas x hx) (hAb.norm_eq_one hx), ?_⟩
  have hr_loc : LocallyLipschitzOn 𝒳 (socpRadius a b π_f) :=
    locallyLipschitzOn_socpRadius (fun x hx i ↦ hAb.norm_eq_one hx i)
      hAb.locallyLipschitz_a hAb.locallyLipschitz_b h_lip
  have hv_loc : LocallyLipschitzOn 𝒳 (fun x ↦ π_des x - π_f x) :=
    hAb.locallyLipschitz_des.sub h_lip
  have hproj_loc : LocallyLipschitzOn 𝒳
      (fun x ↦ ballProj (socpRadius a b π_f x) (π_des x - π_f x)) :=
    locallyLipschitzOn_ballProj (fun x hx ↦ socpRadius_nonneg_of_mem (h_feas x hx)) hv_loc hr_loc
  have hsum_loc : LocallyLipschitzOn 𝒳
      (fun x ↦ π_f x + ballProj (socpRadius a b π_f x) (π_des x - π_f x)) :=
    h_lip.add hproj_loc
  have h_fun :
      (fun x ↦ π_f x + ballProj (socpRadius a b π_f x) (π_des x - π_f x)) =
        socpClosedForm a b π_des π_f := by
    funext x
    exact (socpClosedForm_def a b π_des π_f x).symm
  rwa [h_fun] at hsum_loc

/-- Under `HoldsLocalAssumptionAb`, pointwise polyhedral feasibility, and local Lipschitz
continuity of $\pi_{\mathrm{f}}$, the Hilbert-projection solution map
`x ↦ qpMinimizer (socpFeasibleSet a b π_f x) (π_des x)` is locally Lipschitz on $\mathcal{X}$. -/
theorem locallyLipschitzOn_qpMinimizer_socpFeasibleSet {n m p : ℕ} [NeZero p]
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {a : Fin p → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {b : Fin p → EuclideanSpace ℝ (Fin n) → ℝ}
    {π_des π_f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hAb : HoldsLocalAssumptionAb 𝒳 a b π_des)
    (h_feas : ∀ x ∈ 𝒳, π_f x ∈ paramPolyhedralSet a b x)
    (h_lip : LocallyLipschitzOn 𝒳 π_f) :
    LocallyLipschitzOn 𝒳 (fun x ↦ qpMinimizer (socpFeasibleSet a b π_f x) (π_des x)) := by
  obtain ⟨_, _, h_loc⟩ := locallyLipschitzOn_socpClosedForm hAb h_feas h_lip
  intro x₀ hx₀
  obtain ⟨K, t, ht, hK⟩ := h_loc hx₀
  refine ⟨K, 𝒳 ∩ t, Filter.inter_mem self_mem_nhdsWithin ht, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [qpMinimizer_socpFeasibleSet_eq (h_feas x hx.1),
    qpMinimizer_socpFeasibleSet_eq (h_feas y hy.1)]
  exact hK.dist_le_mul x hx.2 y hy.2

end LocalLipschitz

end Papers.arxiv_2508_18530
