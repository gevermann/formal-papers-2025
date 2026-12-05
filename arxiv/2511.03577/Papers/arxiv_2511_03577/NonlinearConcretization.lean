module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Antoine Girard, Thiago
   Alves Lima, "Exploiting Over-Approximation Errors as Preview Information for Nonlinear
   Control", arXiv:2511.03577, https://arxiv.org/abs/2511.03577. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03577.Defs
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contraction-Based Concretization for Nonlinear Systems, Memory, and Disturbances

Banach fixed-point theorem, unique concretization and global Picard iteration convergence for
nonlinear dynamics under small-gain Lipschitz conditions, reduction of memoryful policies to
single-step concretization, and disturbance-invariance for additive nondeterministic dynamics.

## Main declarations

* `Papers.«arxiv-2511.03577».banach_fixedPoint`: Banach fixed-point theorem on nonempty complete
  subsets of metric spaces with global iterate convergence.
* `Papers.«arxiv-2511.03577».thm_concretization_nonlinear`: Unique concretization solution and
  Picard iteration convergence on nonempty complete $\mathcal{U}$ when $\mathcal{F}_x$ is a
  contraction.
* `Papers.«arxiv-2511.03577».contractingWith_concretizationMap_of_diff_lipschitz`: First
  small-gain Lipschitz condition `(13)` ensuring contractivity of $\mathcal{F}_x$.
* `Papers.«arxiv-2511.03577».contractingWith_concretizationMap_of_lt_inv_diff`: Division form
  $K_\pi < 1 / K_e$ of the first small-gain condition `(13)`.
* `Papers.«arxiv-2511.03577».contractingWith_concretizationMap_of_sum_lipschitz`: Second
  small-gain Lipschitz condition `(13)` ensuring contractivity of $\mathcal{F}_x$.
* `Papers.«arxiv-2511.03577».contractingWith_concretizationMap_of_lt_inv_sum`: Division form
  $K_\pi < 1 / (K_f + K_{\hat{f}})$ of the second small-gain condition `(13)`.
* `Papers.«arxiv-2511.03577».uninformed_small_gain`: Uninformed policies satisfy the small-gain
  condition with Lipschitz constant $0$.
* `Papers.«arxiv-2511.03577».freezeMemoryfulPolicy`: Freezing historical states and errors of a
  memoryful policy into a single-step policy.
* `Papers.«arxiv-2511.03577».memoryful_concretization_iff`: Reduction of memoryful policy
  concretization to single-step Problem 1.
* `Papers.«arxiv-2511.03577».memoryful_concretized_step`: One-step over-approximation inclusion
  for concretized memoryful policies.
* `Papers.«arxiv-2511.03577».nondeterministic_error_eq`: Disturbance-independence of the model
  error under additive disturbances.
* `Papers.«arxiv-2511.03577».nondeterministic_overapproximation`: Over-approximation inclusion
  for concretized informed policies under additive disturbances.

## Source correspondence

* Lemma 2 (`\label{thm:banach}`), Theorem 5 (`\label{thm:concretization:nonlinear}`),
  Equation `(13)` (`\label{eq:lipschitz}`), Remark 2 (`\label{rem:memory}`), and Remark 3,
  Section III.4 (`main.tex:266-315`).
* Finite-horizon memoryful policy rollout (`main.tex:426-439`), Section VI.
-/

public section

namespace Papers.arxiv_2511_03577

open Filter Function Set
open scoped NNReal Topology

section BanachConcretization

/-- **Lemma 2** (`\label{thm:banach}`, Banach fixed-point theorem): if $s$ is a nonempty complete
subset of a metric space $\alpha$ and $g : \alpha \to \alpha$ maps $s$ into $s$ as a contraction
with constant $K < 1$, then $g$ has a unique fixed point $x^* \in s$ and the sequence
$x^{(k+1)} = g(x^{(k)})$ converges to $x^*$ for every initial point $x^{(0)} \in s$. -/
theorem banach_fixedPoint {α : Type*} [MetricSpace α] {s : Set α}
    (hcomp : IsComplete s) (hne : s.Nonempty)
    {g : α → α} (hmap : MapsTo g s s) {K : ℝ≥0}
    (hcontr : ContractingWith K (hmap.restrict g s s)) :
    ∃ xstar ∈ s, IsFixedPt g xstar ∧ (∀ x ∈ s, IsFixedPt g x → x = xstar) ∧
      ∀ x₀ ∈ s, Tendsto (fun k ↦ g^[k] x₀) atTop (𝓝 xstar) := by
  obtain ⟨xbase, hxbase⟩ := hne
  obtain ⟨xstar, hxstar_mem, hfix_star, _, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmap hxbase (edist_ne_top _ _)
  have huniq : ∀ x ∈ s, IsFixedPt g x → x = xstar := by
    intro x hx hfix
    have h1 : IsFixedPt (hmap.restrict g s s) ⟨x, hx⟩ := Subtype.ext hfix
    have h2 : IsFixedPt (hmap.restrict g s s) ⟨xstar, hxstar_mem⟩ := Subtype.ext hfix_star
    exact congrArg Subtype.val (hcontr.fixedPoint_unique' h1 h2)
  refine ⟨xstar, hxstar_mem, hfix_star, huniq, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨y, hy_mem, hfix_y, htend, _⟩ :=
    hcontr.exists_fixedPoint' hcomp hmap hx₀ (edist_ne_top _ _)
  rwa [huniq y hy_mem hfix_y] at htend

variable {nx nu : ℕ}

/-- **Theorem 5** (`\label{thm:concretization:nonlinear}`): if $\mathcal{E}$ satisfies the error
over-approximation inclusion, $\pi$ is an informed policy, $\mathcal{U}$ is nonempty and complete,
and $\mathcal{F}_x$ is a contraction on $\mathcal{U}$ at state $x \in \mathcal{X}$, then Problem 1
has a unique solution $u^* \in \mathcal{U}$ and the Picard iteration
$u^{(k+1)} = \mathcal{F}_x(u^{(k)})$ converges to $u^*$ for every initial
$u^{(0)} \in \mathcal{U}$. -/
theorem thm_concretization_nonlinear {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    (hU_comp : IsComplete U) (hU_ne : U.Nonempty)
    {x : Fin nx → ℝ} (hx : x ∈ X) {K : ℝ≥0}
    (hcontr : ContractingWith K ((mapsTo_concretizationMap hE hπ hx).restrict _ U U)) :
    ∃ ustar, IsConcretizationSolution f fhat π U x ustar ∧
      (∀ u, IsConcretizationSolution f fhat π U x u → u = ustar) ∧
      ∀ u₀ ∈ U, Tendsto (fun k ↦ (concretizationMap f fhat π x)^[k] u₀) atTop (𝓝 ustar) := by
  obtain ⟨ustar, hustar_mem, hfix, huniq, htend⟩ :=
    banach_fixedPoint hU_comp hU_ne (mapsTo_concretizationMap hE hπ hx) hcontr
  refine ⟨ustar, isConcretizationSolution_iff_isFixedPt.mpr ⟨hustar_mem, hfix⟩, ?_, htend⟩
  intro u hu
  rcases isConcretizationSolution_iff_isFixedPt.mp hu with ⟨huU, hfix_u⟩
  exact huniq u huU hfix_u

/-- First small-gain contraction condition in `(13)` (`\label{eq:lipschitz}`): if $\pi(x, \cdot)$
is $K_\pi$-Lipschitz on $\mathcal{E}$, $(f - \hat{f})(x, \cdot)$ is $K_e$-Lipschitz on
$\mathcal{U}$, and $K_\pi K_e < 1$, then $\mathcal{F}_x$ is a contraction on $\mathcal{U}$ with
constant $K_\pi K_e$. -/
theorem contractingWith_concretizationMap_of_diff_lipschitz
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    {x : Fin nx → ℝ} (hx : x ∈ X) {Kπ Ke : ℝ≥0}
    (hLπ : LipschitzOnWith Kπ (π x) E)
    (hLe : LipschitzOnWith Ke (fun u ↦ f x u - fhat x u) U)
    (hsmall : Kπ * Ke < 1) :
    ContractingWith (Kπ * Ke) ((mapsTo_concretizationMap hE hπ hx).restrict _ U U) := by
  refine ⟨hsmall, ?_⟩
  have hcomp : LipschitzOnWith (Kπ * Ke) (concretizationMap f fhat π x) U := by
    rw [concretizationMap_def]
    exact hLπ.comp hLe (fun u hu ↦ isOverApproxErrorSet_iff.mp hE x hx u hu)
  exact fun u₁ u₂ ↦ hcomp u₁.2 u₂.2

/-- Explicit division form $K_\pi < 1 / K_e$ (`K_e > 0`) of the first small-gain condition in
`(13)` (`\label{eq:lipschitz}`, `main.tex:282`). -/
theorem contractingWith_concretizationMap_of_lt_inv_diff
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    {x : Fin nx → ℝ} (hx : x ∈ X) {Kπ Ke : ℝ≥0}
    (hLπ : LipschitzOnWith Kπ (π x) E)
    (hLe : LipschitzOnWith Ke (fun u ↦ f x u - fhat x u) U)
    (hKe : 0 < Ke) (hsmall : Kπ < 1 / Ke) :
    ContractingWith (Kπ * Ke) ((mapsTo_concretizationMap hE hπ hx).restrict _ U U) :=
  contractingWith_concretizationMap_of_diff_lipschitz hE hπ hx hLπ hLe
    ((lt_div_iff₀ hKe).mp hsmall)

/-- Second small-gain contraction condition in `(13)` (`\label{eq:lipschitz}`): if
$\pi(x, \cdot)$ is $K_\pi$-Lipschitz on $\mathcal{E}$, $f(x, \cdot)$ and $\hat{f}(x, \cdot)$ are
$K_f$- and $K_{\hat{f}}$-Lipschitz on $\mathcal{U}$, and $K_\pi (K_f + K_{\hat{f}}) < 1$, then
$\mathcal{F}_x$ is a contraction on $\mathcal{U}$. -/
theorem contractingWith_concretizationMap_of_sum_lipschitz
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    {x : Fin nx → ℝ} (hx : x ∈ X) {Kπ Kf Kfhat : ℝ≥0}
    (hLπ : LipschitzOnWith Kπ (π x) E)
    (hLf : LipschitzOnWith Kf (f x) U)
    (hLfhat : LipschitzOnWith Kfhat (fhat x) U)
    (hsmall : Kπ * (Kf + Kfhat) < 1) :
    ContractingWith (Kπ * (Kf + Kfhat))
      ((mapsTo_concretizationMap hE hπ hx).restrict _ U U) :=
  contractingWith_concretizationMap_of_diff_lipschitz hE hπ hx hLπ (hLf.sub hLfhat) hsmall

/-- Explicit division form $K_\pi < 1 / (K_f + K_{\hat{f}})$ (`K_f + K_{\hat{f}} > 0`) of the
second small-gain condition in `(13)` (`\label{eq:lipschitz}`, `main.tex:282`). -/
theorem contractingWith_concretizationMap_of_lt_inv_sum
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ : IsInformedPolicy π X E U)
    {x : Fin nx → ℝ} (hx : x ∈ X) {Kπ Kf Kfhat : ℝ≥0}
    (hLπ : LipschitzOnWith Kπ (π x) E)
    (hLf : LipschitzOnWith Kf (f x) U)
    (hLfhat : LipschitzOnWith Kfhat (fhat x) U)
    (hKsum : 0 < Kf + Kfhat) (hsmall : Kπ < 1 / (Kf + Kfhat)) :
    ContractingWith (Kπ * (Kf + Kfhat))
      ((mapsTo_concretizationMap hE hπ hx).restrict _ U U) :=
  contractingWith_concretizationMap_of_sum_lipschitz hE hπ hx hLπ hLf hLfhat
    ((lt_div_iff₀ hKsum).mp hsmall)

/-- Any uninformed policy $(x, \bar{e}) \mapsto \pi_0(x)$ is $0$-Lipschitz in the error argument,
so it satisfies the small-gain contraction condition with contraction constant $0$. -/
theorem uninformed_small_gain {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π₀ : (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E) (hπ₀ : ∀ x ∈ X, π₀ x ∈ U)
    {x : Fin nx → ℝ} (hx : x ∈ X) {Ke : ℝ≥0}
    (hLe : LipschitzOnWith Ke (fun u ↦ f x u - fhat x u) U) :
    ContractingWith 0
      ((mapsTo_concretizationMap hE
        (isInformedPolicy_iff.mpr fun y hy _ _ ↦ hπ₀ y hy) hx).restrict _ U U) := by
  have hπ : IsInformedPolicy (fun y _ ↦ π₀ y) X E U :=
    isInformedPolicy_iff.mpr fun y hy _ _ ↦ hπ₀ y hy
  have hL0 : LipschitzOnWith 0 (fun _ : Fin nx → ℝ ↦ π₀ x) E := by
    intro e₁ _ e₂ _
    simp
  have h := contractingWith_concretizationMap_of_diff_lipschitz hE hπ hx hL0 hLe (by simp)
  rwa [zero_mul] at h

end BanachConcretization

section MemoryAndDisturbances

variable {nx nu : ℕ}

/-- Single-step policy obtained at time $t$ by freezing the observed state history
$x_{0:t}$ and prior approximation errors $\bar{e}_{0:t-1}$ of a memoryful policy $\pi_t$. -/
@[expose] def freezeMemoryfulPolicy {t : ℕ}
    (πt : (Fin (t + 1) → (Fin nx → ℝ)) → (Fin (t + 1) → (Fin nx → ℝ)) → (Fin nu → ℝ))
    (xHist : Fin (t + 1) → (Fin nx → ℝ))
    (eHist : Fin t → (Fin nx → ℝ))
    (_ : Fin nx → ℝ) (ebar : Fin nx → ℝ) : Fin nu → ℝ :=
  πt xHist (Fin.snoc eHist ebar)

theorem freezeMemoryfulPolicy_def {t : ℕ}
    (πt : (Fin (t + 1) → (Fin nx → ℝ)) → (Fin (t + 1) → (Fin nx → ℝ)) → (Fin nu → ℝ))
    (xHist : Fin (t + 1) → (Fin nx → ℝ))
    (eHist : Fin t → (Fin nx → ℝ)) :
    freezeMemoryfulPolicy πt xHist eHist = fun _ ebar ↦ πt xHist (Fin.snoc eHist ebar) :=
  rfl

@[simp]
theorem freezeMemoryfulPolicy_apply {t : ℕ}
    (πt : (Fin (t + 1) → (Fin nx → ℝ)) → (Fin (t + 1) → (Fin nx → ℝ)) → (Fin nu → ℝ))
    (xHist : Fin (t + 1) → (Fin nx → ℝ))
    (eHist : Fin t → (Fin nx → ℝ))
    (x ebar : Fin nx → ℝ) :
    freezeMemoryfulPolicy πt xHist eHist x ebar = πt xHist (Fin.snoc eHist ebar) :=
  rfl

/-- **Remark 2** (`\label{rem:memory}`): given state history $x_{0:t}$ and past errors
$\bar{e}_{0:t-1}$, solving the memoryful concretization equation
$u_t = \pi_t(x_{0:t}; \bar{e}_{0:t-1}, f(x_t, u_t) - \hat{f}(x_t, u_t))$ reduces directly to
Problem 1 for the frozen single-step policy. -/
theorem memoryful_concretization_iff {t : ℕ}
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {πt : (Fin (t + 1) → (Fin nx → ℝ)) → (Fin (t + 1) → (Fin nx → ℝ)) → (Fin nu → ℝ)}
    {U : Set (Fin nu → ℝ)}
    {xHist : Fin (t + 1) → (Fin nx → ℝ)} {eHist : Fin t → (Fin nx → ℝ)}
    {ut : Fin nu → ℝ} :
    (ut ∈ U ∧ ut = πt xHist (Fin.snoc eHist
        (f (xHist (Fin.last t)) ut - fhat (xHist (Fin.last t)) ut))) ↔
      IsConcretizationSolution f fhat (freezeMemoryfulPolicy πt xHist eHist) U
        (xHist (Fin.last t)) ut := by
  simp

/-- **Remark 2 & Section VI over-approximation soundness (`main.tex:286-296`, `426-439`)**:
if $u_t \in \mathcal{U}$ solves the memoryful concretization equation
$u_t = \pi_t(x_{0:t}; \bar{e}_{0:t-1}, f(x_t, u_t) - \hat{f}(x_t, u_t))$ at state
$x_t \in \mathcal{X}$ and $\mathcal{E}$ over-approximates $f - \hat{f}$ on
$\mathcal{X} \times \mathcal{U}$, then the true next state $f(x_t, u_t)$ belongs to the
over-approximated image
$\{ F(x_t, \pi_t(x_{0:t}; \bar{e}_{0:t-1}, \bar{e}_t),
  \bar{e}_t) \mid \bar{e}_t \in \mathcal{E} \}$. -/
theorem memoryful_concretized_step {t : ℕ}
    {f fhat : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {πt : (Fin (t + 1) → (Fin nx → ℝ)) → (Fin (t + 1) → (Fin nx → ℝ)) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet f fhat X U E)
    {xHist : Fin (t + 1) → (Fin nx → ℝ)} (hx : xHist (Fin.last t) ∈ X)
    {eHist : Fin t → (Fin nx → ℝ)} {ut : Fin nu → ℝ}
    (hut : ut ∈ U ∧ ut = πt xHist (Fin.snoc eHist
      (f (xHist (Fin.last t)) ut - fhat (xHist (Fin.last t)) ut))) :
    f (xHist (Fin.last t)) ut ∈
      { y | ∃ ebar ∈ E,
        overApproxDynamics fhat (xHist (Fin.last t))
          (πt xHist (Fin.snoc eHist ebar)) ebar = y } := by
  rcases hut with ⟨hutU, hut_eq⟩
  refine ⟨errorFn f fhat (xHist (Fin.last t)) ut,
    isOverApproxErrorSet_iff.mp hE _ hx _ hutU, ?_⟩
  rw [overApproxDynamics_apply, errorFn_apply, ← hut_eq]
  abel

/-- **Remark 3** (disturbance-invariance of the approximation error, `main.tex:300-310`): for
systems $f(x, u, w) = f_{\mathrm{xu}}(x, u) + w$ and
$\hat{f}(x, u, w) = \hat{f}_{\mathrm{xu}}(x, u) + w$ with shared additive disturbance
$w \in \mathcal{W} \subseteq \mathbb{R}^{n_x}$, the approximation error
$f(x, u, w) - \hat{f}(x, u, w) = f_{\mathrm{xu}}(x, u) - \hat{f}_{\mathrm{xu}}(x, u)$ is
independent of $w$. -/
theorem nondeterministic_error_eq
    (fxu fhaxu : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ))
    (x : Fin nx → ℝ) (u : Fin nu → ℝ) (w : Fin nx → ℝ) :
    (fxu x u + w) - (fhaxu x u + w) = errorFn fxu fhaxu x u :=
  add_sub_add_right_eq_sub _ _ _

/-- **Remark 3** (over-approximation inclusion with additive disturbances, `main.tex:311-314`):
if $u \in \mathcal{U}$ concretizes $\pi$ for $(f_{\mathrm{xu}}, \hat{f}_{\mathrm{xu}})$
and $\mathcal{E}$ over-approximates $f_{\mathrm{xu}} - \hat{f}_{\mathrm{xu}}$, then for every
$w \in \mathcal{W}$, $f_{\mathrm{xu}}(x, u) + w$ lies in the over-approximation image
$\{ \hat{f}_{\mathrm{xu}}(x, \pi(x, \bar{e})) + w' + \bar{e} \mid
\bar{e} \in \mathcal{E}, w' \in \mathcal{W} \}$. -/
theorem nondeterministic_overapproximation
    {fxu fhaxu : (Fin nx → ℝ) → (Fin nu → ℝ) → (Fin nx → ℝ)}
    {π : (Fin nx → ℝ) → (Fin nx → ℝ) → (Fin nu → ℝ)}
    {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)} {E : Set (Fin nx → ℝ)}
    {W : Set (Fin nx → ℝ)}
    (hE : IsOverApproxErrorSet fxu fhaxu X U E)
    {x : Fin nx → ℝ} (hx : x ∈ X)
    {u : Fin nu → ℝ} (hu : IsConcretizationSolution fxu fhaxu π U x u)
    {w : Fin nx → ℝ} (hw : w ∈ W) :
    fxu x u + w ∈
      { y | ∃ ebar ∈ E, ∃ w' ∈ W, overApproxDynamics fhaxu x (π x ebar) ebar + w' = y } := by
  rcases isConcretizationSolution_iff.mp hu with ⟨huU, hu_eq⟩
  refine ⟨errorFn fxu fhaxu x u, isOverApproxErrorSet_iff.mp hE x hx u huU, w, hw, ?_⟩
  rw [overApproxDynamics_apply, errorFn_apply, ← hu_eq]
  abel

end MemoryAndDisturbances

end Papers.arxiv_2511_03577
