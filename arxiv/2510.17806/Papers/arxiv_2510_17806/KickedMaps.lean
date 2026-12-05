module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "General Fractional
   Dynamics", arXiv:2510.17806 (v1), https://arxiv.org/abs/2510.17806, DOI:
   https://doi.org/10.3390/math9131464. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17806.KickedEquations

/-!
# Nonlocal Discrete Maps from Kicked General Fractional Equations

Formalizes the pre-kick limit reductions, discrete nonlocal mappings, end-to-end equation-to-map
theorems, forward distributional GFI convergence, Sonin kernel boundary unboundedness, and
counterexamples from Section 3 ("To General Fractional Dynamics") of Vasily E. Tarasov, *General
Fractional Dynamics*, arXiv:2510.17806v1, under standard Lean axioms:
1. **Kicked Caputo nonlocal discrete maps (`kickedCaputoSolution_at_preKick`,
   `kickedCaputo_limit_eq`, `kickedCaputo_nonlocalMap`, `kickedCaputo_nonlocalMap_of_eq`)**:
   left-sided pre-kick limits $X_k = \lim_{\epsilon \to 0^+} X_\epsilon(k T - \epsilon)$ and the
   end-to-end derivation of the history-dependent Caputo nonlocal map directly from the
   distributional kicked Caputo general fractional differential equation on
   $\mathcal{D}'((0, (n + 1) T - \epsilon), \mathbb{R})$.
2. **Kicked Riemann–Liouville nonlocal discrete maps and counterexample (`kickedRL_limit_eq`,
   `kickedRL_nonlocalMap`, `kickedRL_nonlocalMap_of_eq`, `not_kickedRL_paper_eq`)**: end-to-end
   derivation of the sharp repaired Riemann–Liouville nonlocal mapping with $\mathcal{G}(n T, X_n)$
   from the distributional kicked Riemann–Liouville equation, plus a counterexample on
   $(h_{1/2}, h_{1/2})$ refuting the printed $\mathcal{G}(T(n + 1), X_n)$ term for non-autonomous
   kicks.
3. **Kicked general fractional integral nonlocal maps, kernel blowup at $0^+$, and counterexample
   (`kickedGFI_eq_solution_at_preKick_of_leftCont`, `kickedGFI_eq_solution_at_preKick`,
   `kickedGFI_limit_eq`, `kickedGFI_nonlocalMap`, `kickedGFI_nonlocalMap_of_eq`,
   `not_bddAbove_abs_Ioo_of_isSoninPair`, `not_kickedGFI_paper_eq`)**: left-hand limit extension of
   `kickedGFI_eq_solution` to the pre-kick endpoint $m T - \epsilon$, end-to-end derivation of the
   sharp repaired GFI nonlocal map with upper summation limit $n - 1$, unboundedness of every Sonin
   kernel near $0^+$, and a counterexample on $(h_{1/2}, h_{1/2})$ to the printed $\sum_{k=1}^n$
   upper summation limit.
4. **Unconditional pre-kick convergence and nonlocal maps (`kickedLimitSeq`,
   `tendsto_causalKickedTrajectory_kickTime`, `kickedLimitSeq_nonlocalMap`,
   `causalKickedTrajectory_nonlocalMap`, `causalKickedGFI_nonlocalMap`)**: proves unconditionally
   by strong induction that the global causal trajectory converges as $\epsilon \to 0^+$ at every
   kick instant $m T - \epsilon$ to `kickedLimitSeq` and satisfies the exact nonlocal discrete
   mapping, together with the forward distributional GFI equation and inter-kick derivative identity
   for `causalKickedPrimitive`.

## Main declarations

- `Papers.«arxiv-2510.17806».lineDerivOp_ofFun_eq_kickedImpulseDist_of_le`.
- `Papers.«arxiv-2510.17806».kickedCaputo_limit_eq`,
  `Papers.«arxiv-2510.17806».kickedCaputo_nonlocalMap`,
  `Papers.«arxiv-2510.17806».kickedCaputo_nonlocalMap_of_eq`.
- `Papers.«arxiv-2510.17806».kickedRL_limit_eq`, `Papers.«arxiv-2510.17806».kickedRL_nonlocalMap`,
  `Papers.«arxiv-2510.17806».kickedRL_nonlocalMap_of_eq`,
  `Papers.«arxiv-2510.17806».not_kickedRL_paper_eq`.
- `Papers.«arxiv-2510.17806».kickedGFI_eq_solution_at_preKick_of_leftCont`,
  `Papers.«arxiv-2510.17806».kickedGFI_eq_solution_at_preKick`,
  `Papers.«arxiv-2510.17806».kickedGFI_limit_eq`, `Papers.«arxiv-2510.17806».kickedGFI_nonlocalMap`,
  `Papers.«arxiv-2510.17806».kickedGFI_nonlocalMap_of_eq`,
  `Papers.«arxiv-2510.17806».not_bddAbove_abs_Ioo_of_isSoninPair`,
  `Papers.«arxiv-2510.17806».not_kickedGFI_paper_eq`.
- `Papers.«arxiv-2510.17806».kickedLimitSeq`,
  `Papers.«arxiv-2510.17806».tendsto_causalKickedTrajectory_kickTime`,
  `Papers.«arxiv-2510.17806».kickedLimitSeq_nonlocalMap`,
  `Papers.«arxiv-2510.17806».causalKickedTrajectory_nonlocalMap`,
  `Papers.«arxiv-2510.17806».causalKickedGFI_nonlocalMap`.

## Source correspondence

* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 3,
  lines 362–804):
  - Theorem 2 (`\label{Theorem-2}`, `\eqref{EQ-Th2-1}`–`\eqref{EQ-Th2-3}`, lines 504–562):
    `kickedCaputo_limit_eq`, `kickedCaputo_nonlocalMap`, `kickedCaputo_nonlocalMap_of_eq`,
    `kickedLimitSeq_nonlocalMap`, `causalKickedTrajectory_nonlocalMap`.
  - Theorem 3, Part 2 (`\label{Theorem-3}`, `\eqref{EQ-Th3-Xk}`–`\eqref{EQ-Th3-3}`, lines
    582–659): `kickedRL_limit_eq`, `kickedRL_nonlocalMap`, `kickedRL_nonlocalMap_of_eq`,
    `not_kickedRL_paper_eq`.
  - Theorem 4 (`\label{Theorem-5}`, `\eqref{EQ-Th5-1}`–`\eqref{EQ-Th5-2}`, lines 669–739) and
    Theorem 5 (`\label{Theorem-6}`, `\eqref{EQ-Th6-1}`–`\eqref{EQ-Th6-3}`, lines 742–803):
    `kickedGFI_eq_solution_at_preKick_of_leftCont`, `kickedGFI_eq_solution_at_preKick`,
    `kickedGFI_limit_eq`, `kickedGFI_nonlocalMap`, `kickedGFI_nonlocalMap_of_eq`,
    `causalKickedGFI_nonlocalMap`, `not_bddAbove_abs_Ioo_of_isSoninPair`,
    `not_kickedGFI_paper_eq`.

## Formalization notes

1. **Section 3, Theorem 3 (`\label{Theorem-3}`), Equation `\eqref{EQ-Th3-3}` (line 590 of
   `arXiv:2510.17806v1`)**:
   The isolated $k = n$ summand is printed as $\lambda\,T\,M(T)\,\mathcal{G}(T(n + 1), X_n)$
   instead of $\lambda\,T\,M(T)\,\mathcal{G}(T n, X_n)$. On $(h_{1/2}, h_{1/2})$ with $T = 1$,
   $\lambda = 1$, $\mathcal{G}(t, x) = t$, and $n = 1$, the printed formula disagrees with $X_2$
   (`not_kickedRL_paper_eq`), whereas the repaired mapping holds (`kickedRL_nonlocalMap`).
2. **Section 3, Theorem 5 (`\label{Theorem-6}`), Equation `\eqref{EQ-Th6-3}` (line 762 of
   `arXiv:2510.17806v1`)**:
   The upper summation limit is printed as $\sum_{k=1}^n$ instead of $\sum_{k=1}^{n-1}$ (whereas
   `\eqref{Proof-Th6-6}` on line 798 has $\sum_{k=1}^{n-1}$). Including $k = n$ evaluates
   $K^{(1)}(0)$ outside $(0, \infty)$ (`not_bddAbove_abs_Ioo_of_isSoninPair`) and double-counts
   $\lambda\,T\,K^{(1)}(T)\,\mathcal{G}(T n, X_n)$ (`not_kickedGFI_paper_eq`).
-/

@[expose] public section

open Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Nat Topology

namespace Papers.arxiv_2510_17806

private lemma tendsto_sum_finset {α β : Type*} {l : Filter α} (s : Finset β)
    {f : β → α → ℝ} {g : β → ℝ} (h : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun a ↦ ∑ k ∈ s, f k a) l (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons k s hk ih =>
    simp_rw [Finset.sum_cons]
    exact (h k (Finset.mem_cons_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_cons.mpr (Or.inr hj)))

private lemma tendsto_kickTime_nhdsGT (T : ℝ) (k : ℕ) :
    Tendsto (fun eps : ℝ ↦ kickTime T eps k) (𝓝[>] 0) (𝓝 ((k : ℝ) * T)) := by
  have hsub : Tendsto (fun eps : ℝ ↦ (k : ℝ) * T - eps) (𝓝 (0 : ℝ)) (𝓝 ((k : ℝ) * T - 0)) :=
    tendsto_const_nhds.sub tendsto_id
  simpa only [kickTime_def, sub_zero] using hsub.mono_left nhdsWithin_le_nhds

/-- Restricting a distributional kicked equation on $\mathcal{D}'((0, s_2), \mathbb{R})$ to the
smaller open interval $(0, s_1)$ ($s_1 \le s_2$) when $F$ is locally integrable on $(0, s_2)$. -/
theorem lineDerivOp_ofFun_eq_kickedImpulseDist_of_le {F : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
    {s₁ s₂ T lam eps : ℝ} (hT : 0 < T) (heps0 : 0 < eps) (hs : s₁ ≤ s₂)
    (hF : LocallyIntegrableOn F (Ioo 0 s₂) volume)
    (heq : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s₂) F volume ⊤) =
      kickedImpulseDist s₂ T lam G X eps) :
    ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s₁) F volume ⊤) =
      kickedImpulseDist s₁ T lam G X eps := by
  have hsub : openIoo 0 s₁ ≤ openIoo 0 s₂ := Ioo_subset_Ioo_right hs
  let ι : 𝓓(openIoo 0 s₁, ℝ) →L[ℝ] 𝓓(openIoo 0 s₂, ℝ) := TestFunction.monoCLM ℝ
  have hι_coe : ∀ ψ : 𝓓(openIoo 0 s₁, ℝ), (ι ψ : ℝ → ℝ) = ψ := fun ψ ↦ by
    ext x; simp [ι, TestFunction.monoCLM_apply, hsub]
  have hι_deriv : ∀ ψ : 𝓓(openIoo 0 s₁, ℝ),
      ∂_{(1 : ℝ)} (ι ψ) = ι (∂_{(1 : ℝ)} ψ) := fun ψ ↦ by
    ext x
    rw [hι_coe (∂_{(1 : ℝ)} ψ), TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivCLM_apply_of_le le_top,
      TestFunction.lineDerivCLM_apply_of_le le_top, hι_coe ψ]
  have hF₁ : LocallyIntegrableOn F (openIoo 0 s₁) volume := hF.mono_set hsub
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s₂ ≤ ((m + 1 : ℕ) : ℝ) * T - eps := by
    refine ⟨Nat.ceil ((s₂ + eps) / T), ?_⟩
    have hmul : s₂ + eps ≤ (Nat.ceil ((s₂ + eps) / T) : ℝ) * T :=
      (div_le_iff₀ hT).mp (Nat.le_ceil _)
    rw [Nat.cast_add, Nat.cast_one]; linarith
  ext ψ
  have heqψ := congrArg (fun D : 𝓓'(openIoo 0 s₂, ℝ) ↦ D (ι ψ)) heq
  rw [Distribution.lineDerivOp_apply_apply, Distribution.ofFun_apply hF, hι_deriv,
    ← map_neg ι, kickedImpulseDist_apply hT heps0 hm] at heqψ
  rw [Distribution.lineDerivOp_apply_apply, Distribution.ofFun_apply hF₁,
    kickedImpulseDist_apply hT heps0 (hs.trans hm)]
  have hL : (∫ x, (- ∂_{(1 : ℝ)} ψ) x • F x) = ∫ x, (ι (- ∂_{(1 : ℝ)} ψ)) x • F x := by
    simp_rw [hι_coe (- ∂_{(1 : ℝ)} ψ)]
  have hR : (∑ k ∈ Finset.Icc 1 m,
      ψ (kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k))) =
      ∑ k ∈ Finset.Icc 1 m,
        (ι ψ) (kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hι_coe ψ]
  rw [hL, hR]
  exact heqψ

/-! ### Kicked Caputo Pre-Kick Limits and Nonlocal Discrete Map -/

/-- At the pre-kick time $t = m T - \epsilon$ ($m \ge 1$), the $\epsilon$ inside the kernel argument
of `kickedCaputoSolution` cancels identically:
$$X(m T - \epsilon) = X_0 + \lambda\,T \sum_{k=1}^{m-1} M((m - k) T)\,
  \mathcal{G}(k T - \epsilon, X(k T - \epsilon)).$$ -/
theorem kickedCaputoSolution_at_preKick (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (M X : ℝ → ℝ)
    (eps : ℝ) (m : ℕ) :
    kickedCaputoSolution X0 T lam G M X eps (m - 1) (kickTime T eps m) =
      X0 + lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
        M (((m - k : ℕ) : ℝ) * T) * G (kickTime T eps k) (X (kickTime T eps k)) := by
  rw [kickedCaputoSolution_def]
  refine congrArg (X0 + lam * T * ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [sub_kickTime_at_preKick ((Finset.mem_Icc.mp hk).2.trans (Nat.sub_le m 1))]

/-- Taking the left-sided pre-kick limit $X_k = \lim_{\epsilon \to 0^+} X_\epsilon(k T - \epsilon)$
in `kickedCaputoSolution` at $t = m T - \epsilon$ yields the discrete cumulative sum representation
$X_m = X_0 + \lambda\,T \sum_{k=1}^{m-1} M((m - k) T)\,\mathcal{G}(k T, X_k)$. -/
theorem kickedCaputo_limit_eq {X0 T lam : ℝ} {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps m) =
        kickedCaputoSolution X0 T lam G M (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_m : Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m)))
    (hlim_k : ∀ k ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 (m - 1),
      ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq m =
      X0 + lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
        M (((m - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k) := by
  have hrhs : Tendsto
      (fun eps ↦ kickedCaputoSolution X0 T lam G M (X_eps eps) eps (m - 1) (kickTime T eps m))
      (𝓝[>] 0)
      (𝓝 (X0 + lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
        M (((m - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k))) := by
    simp_rw [kickedCaputoSolution_at_preKick]
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_sum_finset _ fun k hk ↦ ?_))
    exact tendsto_const_nhds.mul
      ((hG k hk).tendsto.comp ((tendsto_kickTime_nhdsGT T k).prodMk_nhds (hlim_k k hk)))
  exact tendsto_nhds_unique hlim_m (hrhs.congr' (heq.mono fun _ h ↦ h.symm))

/-- Algebraic step-difference identity subtracting the $m = n$ cumulative sum from the $m = n + 1$
cumulative sum for $n \ge 1$. -/
theorem sum_Icc_succ_sub_sum_Icc {T lam : ℝ} (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (X_seq : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (lam * T * ∑ k ∈ Finset.Icc 1 n, W (((n + 1 - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k)) -
      (lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
        W (((n - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k)) =
      lam * T * W T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (W (((n + 1 - k : ℕ) : ℝ) * T) - W (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) := by
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotMem : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotMem, show n + 1 - n = 1 by omega, Nat.cast_one, one_mul]
  have hsub_sum :
      (∑ k ∈ Finset.Icc 1 (n - 1),
        (W (((n + 1 - k : ℕ) : ℝ) * T) - W (((n - k : ℕ) : ℝ) * T)) *
          G ((k : ℝ) * T) (X_seq k)) =
      (∑ k ∈ Finset.Icc 1 (n - 1),
        W (((n + 1 - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k)) -
      (∑ k ∈ Finset.Icc 1 (n - 1),
        W (((n - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ sub_mul _ _ _
  rw [hsub_sum]; ring

/-- **Nonlocal discrete mapping for the kicked Caputo general fractional differential equation**:
from the pre-kick limits $X_k = \lim_{\epsilon \to 0^+} X_\epsilon(k T - \epsilon)$ of
`kickedCaputoSolution` at $(n + 1) T - \epsilon$ and $n T - \epsilon$ ($n \ge 1$), $X_k$ satisfies
$$X_{n+1} = X_n + \lambda\,T\,M(T)\,\mathcal{G}(n T, X_n) +
  \lambda\,T \sum_{k=1}^{n-1} \bigl(M((n + 1 - k) T) - M((n - k) T)\bigr)\,
  \mathcal{G}(k T, X_k).$$ -/
theorem kickedCaputo_nonlocalMap {X0 T lam : ℝ} {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps (n + 1)) =
        kickedCaputoSolution X0 T lam G M (X_eps eps) eps n (kickTime T eps (n + 1)))
    (heq_n : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps n) =
        kickedCaputoSolution X0 T lam G M (X_eps eps) eps (n - 1) (kickTime T eps n))
    (hlim : ∀ k ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 n,
      ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq (n + 1) =
      X_seq n + lam * T * M T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (M (((n + 1 - k : ℕ) : ℝ) * T) - M (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) := by
  have h1 := kickedCaputo_limit_eq (m := n + 1) heq_succ
    (hlim (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
    (fun k hk ↦ hlim k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)) hG
  have h2 := kickedCaputo_limit_eq (m := n) heq_n
    (hlim n (Finset.mem_Icc.mpr ⟨hn, Nat.le_succ n⟩))
    (fun k hk ↦ hlim k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans ((Nat.sub_le n 1).trans (Nat.le_succ n))⟩))
    (fun k hk ↦ hG k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
      (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le n 1)⟩))
  have hdiff := sum_Icc_succ_sub_sum_Icc (T := T) (lam := lam) G M X_seq hn
  rw [Nat.add_sub_cancel] at h1
  linarith

/-- **End-to-end kicked Caputo equation-to-nonlocal-map theorem**: derives the discrete nonlocal
mapping directly from $(M, K) \in \mathcal{S}_{-1}$, local integrability of $X_\epsilon$ on
$(0, (n + 1) T - \epsilon)$, vanishing boundary behavior $(K * (X_\epsilon - X_0))(t) \to 0$ as
$t \to 0^+$, piecewise continuity of $X_\epsilon$ on $(\max(0, t_n), t_{n+1}]$ and
$(\max(0, t_{n-1}), t_n]$, and the distributional kicked Caputo equation on
$\mathcal{D}'((0, (n + 1) T - \epsilon), \mathbb{R})$ as $\epsilon \to 0^+$. -/
theorem kickedCaputo_nonlocalMap_of_eq {M K : ℝ → ℝ} {X0 T lam : ℝ} {G : ℝ → ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ}
    (hMK : IsSoninPair M K) (hT : 0 < T) (hn : 1 ≤ n)
    (hX_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      IntegrableOn (X_eps eps) (Ioo 0 (kickTime T eps (n + 1))))
    (hX_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      Tendsto (laplaceConv K (fun τ ↦ X_eps eps τ - X0)) (𝓝[>] 0) (𝓝 0))
    (hX_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (X_eps eps) (Ioc (max 0 (kickTime T eps n)) (kickTime T eps (n + 1))))
    (hX_cont_n : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (X_eps eps) (Ioc (max 0 (kickTime T eps (n - 1))) (kickTime T eps n)))
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 (kickTime T eps (n + 1)))
          (laplaceConv K (fun τ ↦ X_eps eps τ - X0)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (n + 1)) T lam G (X_eps eps) eps)
    (hlim : ∀ k ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 n, ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq (n + 1) =
      X_seq n + lam * T * M T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (M (((n + 1 - k : ℕ) : ℝ) * T) - M (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) := by
  have hIoo : Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  refine kickedCaputo_nonlocalMap (X0 := X0) hn ?_ ?_ hlim hG
  · filter_upwards [hIoo, hX_int, hX_zero, hX_cont_succ, heq] with
      eps ⟨heps0, hepsT⟩ hXi hXz hXc hde
    have hsn : kickTime T eps n < kickTime T eps (n + 1) := by
      rw [kickTime_def, kickTime_def, Nat.cast_add, Nat.cast_one]; linarith
    have hs0 : 0 < kickTime T eps (n + 1) :=
      (mul_nonneg (Nat.cast_nonneg n) hT.le).trans_lt
        (pred_mul_lt_kickTime (Nat.le_add_left 1 n) hepsT)
    exact kickedCaputo_eq_solution hMK hT heps0 hepsT hs0 hsn le_rfl hXi hXz hXc hde
  · filter_upwards [hIoo, hX_int, hX_zero, hX_cont_n, heq] with
      eps ⟨heps0, hepsT⟩ hXi hXz hXc hde
    have hle : kickTime T eps n ≤ kickTime T eps (n + 1) := by
      rw [kickTime_def, kickTime_def, Nat.cast_add, Nat.cast_one]; linarith
    have hs0_succ : 0 < kickTime T eps (n + 1) :=
      (mul_nonneg (Nat.cast_nonneg n) hT.le).trans_lt
        (pred_mul_lt_kickTime (Nat.le_add_left 1 n) hepsT)
    have hs0 : 0 < kickTime T eps n :=
      (mul_nonneg (Nat.cast_nonneg (n - 1)) hT.le).trans_lt (pred_mul_lt_kickTime hn hepsT)
    have hsn : kickTime T eps (n - 1) < kickTime T eps n := by
      rw [kickTime_def, kickTime_def, Nat.cast_sub hn, Nat.cast_one]; linarith
    have hsn1 : kickTime T eps n ≤ kickTime T eps (n - 1 + 1) := by rw [Nat.sub_add_cancel hn]
    have hsub_int : IntegrableOn (fun τ ↦ X_eps eps τ - X0) (Ioo 0 (kickTime T eps (n + 1))) :=
      hXi.sub (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
    have hloc : LocallyIntegrableOn (laplaceConv K (fun τ ↦ X_eps eps τ - X0))
        (Ioo 0 (kickTime T eps (n + 1))) volume :=
      (IntegrableOn.laplaceConv_Ioo (hMK.memCnegOne_right.integrableOn_Ioo hs0_succ.le)
        hsub_int).locallyIntegrableOn
    exact kickedCaputo_eq_solution hMK hT heps0 hepsT hs0 hsn hsn1
      (hXi.mono_set (Ioo_subset_Ioo_right hle)) hXz hXc
      (lineDerivOp_ofFun_eq_kickedImpulseDist_of_le hT heps0 hle hloc hde)

/-! ### Kicked Riemann–Liouville Nonlocal Map and Counterexample -/

/-- Taking the left-sided pre-kick limit $X_k = \lim_{\epsilon \to 0^+} X_\epsilon(k T - \epsilon)$
in `kickedRLSolution` at $t = m T - \epsilon$ yields
$X_m = \lambda\,T \sum_{k=1}^{m-1} M((m - k) T)\,\mathcal{G}(k T, X_k)$. -/
theorem kickedRL_limit_eq {T lam : ℝ} {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps m) =
        kickedRLSolution T lam G M (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_m : Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m)))
    (hlim_k : ∀ k ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 (m - 1),
      ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq m =
      lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
        M (((m - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k) := by
  have heq0 : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps m) =
        kickedCaputoSolution 0 T lam G M (X_eps eps) eps (m - 1) (kickTime T eps m) :=
    heq.mono fun _ h ↦ h.trans (kickedRLSolution_eq_kickedCaputoSolution_zero _ _ _ _ _ _ _ _)
  simpa only [zero_add] using kickedCaputo_limit_eq heq0 hlim_m hlim_k hG

/-- **Repaired nonlocal discrete mapping for the kicked Riemann–Liouville general fractional
differential equation**: from the pre-kick limits of `kickedRLSolution` ($n \ge 1$), $X_k$ satisfies
$$X_{n+1} = X_n + \lambda\,T\,M(T)\,\mathcal{G}(n T, X_n) +
  \lambda\,T \sum_{k=1}^{n-1} \bigl(M((n + 1 - k) T) - M((n - k) T)\bigr)\,
  \mathcal{G}(k T, X_k),$$
repairing the printed $\mathcal{G}(T(n + 1), X_n)$ time argument to $\mathcal{G}(n T, X_n)$. -/
theorem kickedRL_nonlocalMap {T lam : ℝ} {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps (n + 1)) =
        kickedRLSolution T lam G M (X_eps eps) eps n (kickTime T eps (n + 1)))
    (heq_n : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps n) =
        kickedRLSolution T lam G M (X_eps eps) eps (n - 1) (kickTime T eps n))
    (hlim : ∀ k ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 n,
      ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq (n + 1) =
      X_seq n + lam * T * M T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (M (((n + 1 - k : ℕ) : ℝ) * T) - M (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) :=
  kickedCaputo_nonlocalMap (X0 := 0) hn
    (heq_succ.mono fun _ h ↦
      h.trans (kickedRLSolution_eq_kickedCaputoSolution_zero _ _ _ _ _ _ _ _))
    (heq_n.mono fun _ h ↦ h.trans (kickedRLSolution_eq_kickedCaputoSolution_zero _ _ _ _ _ _ _ _))
    hlim hG

/-- **End-to-end kicked Riemann–Liouville equation-to-nonlocal-map theorem**: derives the repaired
Riemann–Liouville nonlocal mapping directly from $(M, K) \in \mathcal{S}_{-1}$, local
integrability of $X_\epsilon$ on $(0, (n + 1) T - \epsilon)$, $(K * X_\epsilon)(t) \to 0$ as
$t \to 0^+$, piecewise continuity on $(\max(0, t_n), t_{n+1}]$ and $(\max(0, t_{n-1}), t_n]$, and
the distributional kicked Riemann–Liouville equation on
$\mathcal{D}'((0, (n + 1) T - \epsilon), \mathbb{R})$ as $\epsilon \to 0^+$. -/
theorem kickedRL_nonlocalMap_of_eq {M K : ℝ → ℝ} {T lam : ℝ} {G : ℝ → ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ}
    (hMK : IsSoninPair M K) (hT : 0 < T) (hn : 1 ≤ n)
    (hX_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      IntegrableOn (X_eps eps) (Ioo 0 (kickTime T eps (n + 1))))
    (hX_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Tendsto (laplaceConv K (X_eps eps)) (𝓝[>] 0) (𝓝 0))
    (hX_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (X_eps eps) (Ioc (max 0 (kickTime T eps n)) (kickTime T eps (n + 1))))
    (hX_cont_n : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (X_eps eps) (Ioc (max 0 (kickTime T eps (n - 1))) (kickTime T eps n)))
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 (kickTime T eps (n + 1)))
          (laplaceConv K (X_eps eps)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (n + 1)) T lam G (X_eps eps) eps)
    (hlim : ∀ k ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 n, ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq (n + 1) =
      X_seq n + lam * T * M T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (M (((n + 1 - k : ℕ) : ℝ) * T) - M (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) :=
  kickedCaputo_nonlocalMap_of_eq (X0 := 0) hMK hT hn hX_int
    (hX_zero.mono fun _ h ↦ by simpa only [sub_zero] using h) hX_cont_succ hX_cont_n
    (heq.mono fun _ h ↦ by simpa only [sub_zero] using h) hlim hG

/-- **Counterexample to the printed $\mathcal{G}(T(n + 1), X_n)$ term in the kicked
Riemann–Liouville nonlocal mapping**: on $(M, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ with
$T = 1$, $\lambda = 1$, $\mathcal{G}(t, x) = t$, and $n = 1$, the true sequence has $X_1 = 0$ and
$X_2 = M(1)$, whereas the formula with $\mathcal{G}(T(n + 1), X_n)$ evaluates to $2\,M(1) \ne X_2$.
-/
theorem not_kickedRL_paper_eq :
    ∃ (M K : ℝ → ℝ) (T lam : ℝ) (G : ℝ → ℝ → ℝ) (X_seq : ℕ → ℝ) (n : ℕ),
      IsSoninPair M K ∧ 0 < T ∧ 0 < lam ∧ 1 ≤ n ∧
      (∀ m ∈ Finset.Icc 1 (n + 1),
        X_seq m = lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
          M (((m - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k)) ∧
      X_seq (n + 1) ≠
        X_seq n + lam * T * M T * G (((n + 1 : ℕ) : ℝ) * T) (X_seq n) +
          lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
            (M (((n + 1 - k : ℕ) : ℝ) * T) - M (((n - k : ℕ) : ℝ) * T)) *
              G ((k : ℝ) * T) (X_seq k) := by
  let M : ℝ → ℝ := powerKernel (1 / 2)
  let G : ℝ → ℝ → ℝ := fun t _ ↦ t
  let X_seq : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.Icc 1 (m - 1), M ((m - k : ℕ) : ℝ) * (k : ℝ)
  refine ⟨M, M, 1, 1, G, X_seq, 1, ?_, zero_lt_one, zero_lt_one, le_rfl, ?_, ?_⟩
  · have hpair := isSoninPair_powerKernel (α := 1 / 2) (by norm_num) (by norm_num)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpair
  · intro m _; dsimp [X_seq, G]; simp only [mul_one, one_mul]
  · have hM1 : M 1 ≠ 0 := by
      dsimp [M]; rw [powerKernel_def, Real.one_rpow]
      exact div_ne_zero one_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hX1 : X_seq 1 = 0 := by simp [X_seq]
    have hX2 : X_seq 2 = M 1 := by simp [X_seq]
    have hsum0 :
        (∑ k ∈ Finset.Icc 1 (1 - 1),
          (M (((1 + 1 - k : ℕ) : ℝ) * 1) - M (((1 - k : ℕ) : ℝ) * 1)) *
            G ((k : ℝ) * 1) (X_seq k)) = 0 := by
      rw [Nat.sub_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]
    rw [hX1, hX2, hsum0]; dsimp [G]; intro h; apply hM1; linarith

/-! ### Kicked General Fractional Integral Nonlocal Map and Counterexample -/

/-- Left-hand limit evaluation of the kicked GFI solution at the pre-kick endpoint
$s = m T - \epsilon$ ($m \ge 1$): if `Y` is a primitive of `X` on $(\max(0, t_{m-1}), t_m)$ in
$L^1(0, t_m)$ satisfying $\lim_{t \to 0^+} (M * Y)(t) = 0$ and the distributional kicked GFI
equation on $\mathcal{D}'((0, t_m), \mathbb{R})$, $K$ is differentiable on $(0, \infty)$ with
continuous derivative `deriv K`, and `X` is left-continuous at $t_m = m T - \epsilon$, then
$X(m T - \epsilon) = \mathrm{kickedGFISolution}\ T\ \lambda\ \mathcal{G}\ K\ X\ \epsilon\ (m - 1)\
(m T - \epsilon)$. -/
theorem kickedGFI_eq_solution_at_preKick_of_leftCont {M K Y X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {T lam eps : ℝ} {m : ℕ}
    (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T) (hm : 1 ≤ m)
    (hK_diff : ∀ u > 0, DifferentiableAt ℝ K u) (hK1_cont : ContinuousOn (deriv K) (Ioi 0))
    (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps m)))
    (hY_zero : Tendsto (laplaceConv M Y) (𝓝[>] 0) (𝓝 0))
    (hY_deriv : ∀ t ∈ Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m),
      HasDerivAt Y (X t) t)
    (hX_left : ContinuousWithinAt X (Iio (kickTime T eps m)) (kickTime T eps m))
    (heq : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 (kickTime T eps m))
        (laplaceConv M Y) volume ⊤) = kickedImpulseDist (kickTime T eps m) T lam G X eps) :
    X (kickTime T eps m) = kickedGFISolution T lam G K X eps (m - 1) (kickTime T eps m) := by
  have hm_pos : 0 < kickTime T eps m :=
    (mul_nonneg (Nat.cast_nonneg (m - 1)) hT.le).trans_lt (pred_mul_lt_kickTime hm hepsT)
  have hlt : kickTime T eps (m - 1) < kickTime T eps m := by
    rw [kickTime_def, kickTime_def, Nat.cast_sub hm, Nat.cast_one]; linarith
  have ha_lt : max 0 (kickTime T eps (m - 1)) < kickTime T eps m := max_lt hm_pos hlt
  have hev : X =ᶠ[𝓝[<] (kickTime T eps m)] kickedGFISolution T lam G K X eps (m - 1) := by
    filter_upwards [Ioo_mem_nhdsLT ha_lt] with s hs
    have hs0 : 0 < s := (le_max_left 0 _).trans_lt hs.1
    have hsn : kickTime T eps (m - 1) < s := (le_max_right 0 _).trans_lt hs.1
    have hsn1 : s < kickTime T eps (m - 1 + 1) := by
      rw [Nat.sub_add_cancel hm]; exact hs.2
    exact kickedGFI_eq_solution hMK hT heps0 hepsT hs0 hsn hsn1 hK_diff
      (by rwa [Nat.sub_add_cancel hm]) hY_zero (by rwa [Nat.sub_add_cancel hm])
      (by rwa [Nat.sub_add_cancel hm])
  have hrhs_cont : ContinuousAt (kickedGFISolution T lam G K X eps (m - 1))
      (kickTime T eps m) := by
    rw [show kickedGFISolution T lam G K X eps (m - 1) =
        fun t ↦ lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
          deriv K (t - kickTime T eps k) * G (kickTime T eps k) (X (kickTime T eps k))
        from funext (kickedGFISolution_def T lam G K X eps (m - 1))]
    refine continuousAt_const.mul (tendsto_sum_finset _ fun k hk ↦ ?_)
    have hkm : k < m := by have h := (Finset.mem_Icc.mp hk).2; omega
    have hpos : 0 < kickTime T eps m - kickTime T eps k := by
      rw [sub_kickTime_at_preKick hkm.le]
      exact mul_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm)) hT
    exact (((hK1_cont.continuousAt (isOpen_Ioi.mem_nhds hpos)).tendsto.comp
      (tendsto_id.sub tendsto_const_nhds)).mul tendsto_const_nhds)
  exact tendsto_nhds_unique hX_left
    ((hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h ↦ h.symm))

/-- Pre-kick evaluation of the kicked GFI solution at $s = m T - \epsilon$ ($m \ge 1$) when `X` is
continuous on $(\max(0, (m - 1) T - \epsilon), m T - \epsilon]$. -/
theorem kickedGFI_eq_solution_at_preKick {M K Y X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {T lam eps : ℝ} {m : ℕ}
    (hMK : IsSoninPair M K) (hT : 0 < T) (heps0 : 0 < eps) (hepsT : eps < T) (hm : 1 ≤ m)
    (hK_diff : ∀ u > 0, DifferentiableAt ℝ K u) (hK1_cont : ContinuousOn (deriv K) (Ioi 0))
    (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps m)))
    (hY_zero : Tendsto (laplaceConv M Y) (𝓝[>] 0) (𝓝 0))
    (hY_deriv : ∀ t ∈ Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m),
      HasDerivAt Y (X t) t)
    (hX_cont : ContinuousOn X (Ioc (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (heq : ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 (kickTime T eps m))
        (laplaceConv M Y) volume ⊤) = kickedImpulseDist (kickTime T eps m) T lam G X eps) :
    X (kickTime T eps m) = kickedGFISolution T lam G K X eps (m - 1) (kickTime T eps m) := by
  have hm_pos : 0 < kickTime T eps m :=
    (mul_nonneg (Nat.cast_nonneg (m - 1)) hT.le).trans_lt (pred_mul_lt_kickTime hm hepsT)
  have hlt : kickTime T eps (m - 1) < kickTime T eps m := by
    rw [kickTime_def, kickTime_def, Nat.cast_sub hm, Nat.cast_one]; linarith
  have ha_lt : max 0 (kickTime T eps (m - 1)) < kickTime T eps m := max_lt hm_pos hlt
  have hX_left : ContinuousWithinAt X (Iio (kickTime T eps m)) (kickTime T eps m) :=
    (hX_cont (kickTime T eps m) ⟨ha_lt, le_rfl⟩).mono_left
      (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT ha_lt) Ioo_subset_Ioc_self)))
  exact kickedGFI_eq_solution_at_preKick_of_leftCont hMK hT heps0 hepsT hm hK_diff hK1_cont
    hY_int hY_zero hY_deriv hX_left heq

/-- Taking the left-sided pre-kick limit $X_k = \lim_{\epsilon \to 0^+} X_\epsilon(k T - \epsilon)$
in `kickedGFISolution` at $t = m T - \epsilon$ yields
$X_m = \lambda\,T \sum_{k=1}^{m-1} K^{(1)}((m - k) T)\,\mathcal{G}(k T, X_k)$. -/
theorem kickedGFI_limit_eq {T lam : ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps m) =
        kickedGFISolution T lam G K (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_m : Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m)))
    (hlim_k : ∀ k ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 (m - 1),
      ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq m =
      lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
        deriv K (((m - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k) :=
  kickedRL_limit_eq (M := deriv K)
    (heq.mono fun _ h ↦ h.trans (by rw [kickedGFISolution_def, kickedRLSolution_def]))
    hlim_m hlim_k hG

/-- **Repaired nonlocal discrete mapping for the kicked general fractional integral equation**:
from the pre-kick limits of `kickedGFISolution` ($n \ge 1$), $X_k$ satisfies
$$X_{n+1} = X_n + \lambda\,T\,K^{(1)}(T)\,\mathcal{G}(n T, X_n) +
  \lambda\,T \sum_{k=1}^{n-1} \bigl(K^{(1)}((n + 1 - k) T) - K^{(1)}((n - k) T)\bigr)\,
  \mathcal{G}(k T, X_k),$$
repairing the upper summation limit from $n$ to $n - 1$. -/
theorem kickedGFI_nonlocalMap {T lam : ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps (n + 1)) =
        kickedGFISolution T lam G K (X_eps eps) eps n (kickTime T eps (n + 1)))
    (heq_n : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      X_eps eps (kickTime T eps n) =
        kickedGFISolution T lam G K (X_eps eps) eps (n - 1) (kickTime T eps n))
    (hlim : ∀ k ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 n,
      ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq (n + 1) =
      X_seq n + lam * T * deriv K T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (deriv K (((n + 1 - k : ℕ) : ℝ) * T) - deriv K (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) :=
  kickedRL_nonlocalMap (M := deriv K) hn
    (heq_succ.mono fun _ h ↦ h.trans (by rw [kickedGFISolution_def, kickedRLSolution_def]))
    (heq_n.mono fun _ h ↦ h.trans (by rw [kickedGFISolution_def, kickedRLSolution_def])) hlim hG

/-- **End-to-end kicked GFI equation-to-nonlocal-map theorem**: derives the repaired GFI nonlocal
mapping directly from $(M, K) \in \mathcal{S}_{-1}$, differentiability of $K$ on $(0, \infty)$
with continuous derivative $K^{(1)}$, local integrability of the primitive $Y_\epsilon$ on
$(0, (n + 1) T - \epsilon)$ with $\lim_{t \to 0^+} (M * Y_\epsilon)(t) = 0$ and $Y_\epsilon' =
X_\epsilon$ on the inter-kick open intervals, left-continuity of $X_\epsilon$ at the pre-kick
endpoints $(n + 1) T - \epsilon$ and $n T - \epsilon$, and the distributional kicked GFI equation
on $\mathcal{D}'((0, (n + 1) T - \epsilon), \mathbb{R})$ as $\epsilon \to 0^+$. -/
theorem kickedGFI_nonlocalMap_of_eq {M K : ℝ → ℝ} {T lam : ℝ} {G : ℝ → ℝ → ℝ}
    {Y_eps X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {n : ℕ}
    (hMK : IsSoninPair M K) (hT : 0 < T) (hn : 1 ≤ n)
    (hK_diff : ∀ u > 0, DifferentiableAt ℝ K u) (hK1_cont : ContinuousOn (deriv K) (Ioi 0))
    (hY_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      IntegrableOn (Y_eps eps) (Ioo 0 (kickTime T eps (n + 1))))
    (hY_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Tendsto (laplaceConv M (Y_eps eps)) (𝓝[>] 0) (𝓝 0))
    (hY_deriv_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Ioo (max 0 (kickTime T eps n)) (kickTime T eps (n + 1)),
        HasDerivAt (Y_eps eps) (X_eps eps t) t)
    (hY_deriv_n : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∀ t ∈ Ioo (max 0 (kickTime T eps (n - 1))) (kickTime T eps n),
        HasDerivAt (Y_eps eps) (X_eps eps t) t)
    (hX_left_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (X_eps eps) (Iio (kickTime T eps (n + 1))) (kickTime T eps (n + 1)))
    (hX_left_n : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (X_eps eps) (Iio (kickTime T eps n)) (kickTime T eps n))
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 (kickTime T eps (n + 1)))
          (laplaceConv M (Y_eps eps)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (n + 1)) T lam G (X_eps eps) eps)
    (hlim : ∀ k ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k)))
    (hG : ∀ k ∈ Finset.Icc 1 n, ContinuousAt (uncurry G) ((k : ℝ) * T, X_seq k)) :
    X_seq (n + 1) =
      X_seq n + lam * T * deriv K T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (deriv K (((n + 1 - k : ℕ) : ℝ) * T) - deriv K (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) := by
  have hIoo : Ioo (0 : ℝ) T ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hT
  refine kickedGFI_nonlocalMap hn ?_ ?_ hlim hG
  · filter_upwards [hIoo, hY_int, hY_zero, hY_deriv_succ, hX_left_succ, heq] with
      eps ⟨heps0, hepsT⟩ hYi hYz hYd hXl hde
    exact kickedGFI_eq_solution_at_preKick_of_leftCont hMK hT heps0 hepsT
      (Nat.le_add_left 1 n) hK_diff hK1_cont hYi hYz
      (by simpa only [Nat.add_sub_cancel] using hYd) hXl hde
  · filter_upwards [hIoo, hY_int, hY_zero, hY_deriv_n, hX_left_n, heq] with
      eps ⟨heps0, hepsT⟩ hYi hYz hYd hXl hde
    have hle : kickTime T eps n ≤ kickTime T eps (n + 1) := by
      rw [kickTime_def, kickTime_def, Nat.cast_add, Nat.cast_one]; linarith
    have hs0_succ : 0 < kickTime T eps (n + 1) :=
      (mul_nonneg (Nat.cast_nonneg n) hT.le).trans_lt
        (pred_mul_lt_kickTime (Nat.le_add_left 1 n) hepsT)
    have hMY_loc : LocallyIntegrableOn (laplaceConv M (Y_eps eps))
        (Ioo 0 (kickTime T eps (n + 1))) volume :=
      (IntegrableOn.laplaceConv_Ioo (hMK.memCnegOne_left.integrableOn_Ioo hs0_succ.le)
        hYi).locallyIntegrableOn
    exact kickedGFI_eq_solution_at_preKick_of_leftCont hMK hT heps0 hepsT hn hK_diff hK1_cont
      (hYi.mono_set (Ioo_subset_Ioo_right hle)) hYz hYd hXl
      (lineDerivOp_ofFun_eq_kickedImpulseDist_of_le hT heps0 hle hMY_loc hde)

/-- **Essential singularity of every Sonin kernel at $0^+$**: for any Sonin pair
$(M, K) \in \mathcal{S}_{-1}$ and any $\delta > 0$, $K$ is unbounded on $(0, \delta)$. -/
theorem not_bddAbove_abs_Ioo_of_isSoninPair {M K : ℝ → ℝ} (hMK : IsSoninPair M K)
    {δ : ℝ} (hδ : 0 < δ) :
    ¬ BddAbove ((fun t ↦ |K t|) '' Ioo 0 δ) := by
  rintro ⟨B, hB⟩
  rcases hMK.1 with ⟨p, hp_gt, _, Y, hY, hMY⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hY.mono (Icc_subset_Ici_self : Icc 0 δ ⊆ Ici 0))
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hδ.le⟩)
  have hp1 : 0 < p + 1 := by linarith
  have hbound : ∀ t ∈ Ioo 0 δ, 1 ≤ B * C * (t ^ (p + 1) / (p + 1)) := by
    intro t ht
    have hconv : laplaceConv M K t = 1 := hMK.2.2 t ht.1
    have hint_rpow : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ p) (Ioo 0 t) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1.le).mp (by
        simpa [sub_self] using
          ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t) (r := p)
            hp_gt).comp_sub_left t).symm)
    have hMK_int : IntegrableOn (fun τ ↦ M (t - τ) * K τ) (Ioo 0 t) :=
      hMK.memCnegOne_left.integrableOn_laplaceConv hMK.memCnegOne_right ht.1
    have heval : (∫ τ in Ioo 0 t, (t - τ) ^ p) = t ^ (p + 1) / (p + 1) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ p) t
        (a := (0 : ℝ)) (b := t)
      simp only [sub_self, sub_zero] at hcomp
      rw [hcomp, integral_rpow (Or.inl hp_gt), Real.zero_rpow hp1.ne', sub_zero]
    have hle : |laplaceConv M K t| ≤ ∫ τ in Ioo 0 t, (B * C) * (t - τ) ^ p := by
      rw [laplaceConv_def, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hMK_int.norm (hint_rpow.const_mul (B * C)) measurableSet_Ioo
        fun τ hτ ↦ ?_
      have hsub : t - τ ∈ Ioo 0 δ := ⟨sub_pos.mpr hτ.2, by linarith [ht.2, hτ.1]⟩
      have hτ_δ : τ ∈ Ioo 0 δ := ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hMY (t - τ) hsub.1, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hsub.1 p)]
      calc (t - τ) ^ p * |Y (t - τ)| * |K τ|
          ≤ (t - τ) ^ p * C * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using hC (t - τ) (Ioo_subset_Icc_self hsub))
              (Real.rpow_nonneg hsub.1.le p))
              (hB ⟨τ, hτ_δ, rfl⟩) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg hsub.1.le p) hC_nn)
        _ = B * C * (t - τ) ^ p := by ring
    rw [hconv, abs_one, integral_const_mul, heval] at hle; exact hle
  have htend : Tendsto (fun t : ℝ ↦ B * C * (t ^ (p + 1) / (p + 1))) (𝓝[>] 0) (𝓝 0) := by
    have hr : Tendsto (fun t : ℝ ↦ t ^ (p + 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using
        (Real.continuousAt_rpow_const 0 (p + 1) (Or.inr hp1.le)).tendsto.mono_left
          nhdsWithin_le_nhds
    simpa using (hr.div_const (p + 1)).const_mul (B * C)
  have hev_lt : ∀ᶠ t in 𝓝[>] (0 : ℝ), B * C * (t ^ (p + 1) / (p + 1)) < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  have hev_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ :=
    eventually_nhdsWithin_iff.mpr ((eventually_lt_nhds hδ).mono fun _ ht h0 ↦ ⟨h0, ht⟩)
  obtain ⟨t, ht_lt, ht_mem⟩ := (hev_lt.and hev_mem).exists
  exact not_le_of_gt ht_lt (hbound t ht_mem)

/-- Derivative of the power-law kernel $h_\alpha$ at $t > 0$:
$h_\alpha'(t) = (\alpha - 1)\,t^{\alpha - 2} / \Gamma(\alpha)$. -/
theorem hasDerivAt_powerKernel (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (powerKernel α) ((α - 1) * t ^ (α - 2) / Real.Gamma α) t := by
  rw [show powerKernel α = fun u : ℝ ↦ u ^ (α - 1) / Real.Gamma α from funext (powerKernel_def α)]
  have hrpow : HasDerivAt (fun u : ℝ ↦ u ^ (α - 1)) ((α - 1) * t ^ (α - 2)) t := by
    simpa [show α - 1 - 1 = α - 2 by ring] using
      Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht.ne')
  exact hrpow.div_const (Real.Gamma α)

/-- Pointwise evaluation of `deriv (powerKernel α) t` for $t > 0$. -/
theorem deriv_powerKernel (α : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (powerKernel α) t = (α - 1) * t ^ (α - 2) / Real.Gamma α :=
  (hasDerivAt_powerKernel α ht).deriv

/-- **Counterexample to the upper summation limit $\sum_{k=1}^n$ in the kicked general fractional
integral nonlocal map**: for any real value `d0 : ℝ` assigned to $K^{(1)}(0)$, on
$(M, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ with $T \in \{1, 2\}$, $\lambda = 1$,
$\mathcal{G}(t, x) = 1$, and $n = 1$, $X_1 = 0$ and $X_2 = T\,K^{(1)}(T) \ne 2\,T\,K^{(1)}(T) -
T\,d_0$. -/
theorem not_kickedGFI_paper_eq :
    ∀ d0 : ℝ, ∃ (M K : ℝ → ℝ) (T lam : ℝ) (G : ℝ → ℝ → ℝ) (X_seq : ℕ → ℝ) (n : ℕ),
      IsSoninPair M K ∧ 0 < T ∧ 0 < lam ∧ 1 ≤ n ∧
      (∀ u > 0, DifferentiableAt ℝ K u) ∧
      (∀ m ∈ Finset.Icc 1 (n + 1),
        X_seq m = lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
          deriv K (((m - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (X_seq k)) ∧
      X_seq (n + 1) ≠
        X_seq n + lam * T * deriv K T * G ((n : ℝ) * T) (X_seq n) +
          lam * T * ∑ k ∈ Finset.Icc 1 n,
            (deriv K (((n + 1 - k : ℕ) : ℝ) * T) -
              (if k = n then d0 else deriv K (((n - k : ℕ) : ℝ) * T))) *
              G ((k : ℝ) * T) (X_seq k) := by
  intro d0
  let K : ℝ → ℝ := powerKernel (1 / 2)
  let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let T : ℝ := if d0 = deriv K 1 then 2 else 1
  let X_seq : ℕ → ℝ := fun m ↦ T * ∑ k ∈ Finset.Icc 1 (m - 1), deriv K (((m - k : ℕ) : ℝ) * T)
  have hT_pos : 0 < T := by dsimp [T]; split_ifs <;> norm_num
  have hK1_ne_d0 : deriv K T ≠ d0 := by
    have h12 : deriv K 1 ≠ deriv K 2 := by
      dsimp [K]
      rw [deriv_powerKernel (1 / 2) zero_lt_one, deriv_powerKernel (1 / 2) two_pos, Real.one_rpow]
      intro hEq
      have hG_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
      have h1 : (1 : ℝ) = (2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have h' := (div_left_inj₀ hG_ne).mp hEq
        rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by ring,
          show (1 / 2 - 2 : ℝ) = -(3 / 2 : ℝ) by ring] at h'
        linarith
      have hlt : (2 : ℝ) ^ (-(3 / 2 : ℝ)) < 1 := by
        rw [Real.rpow_neg zero_le_two]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
      linarith
    dsimp [T]; split_ifs with hd
    · rw [hd]; exact h12.symm
    · exact Ne.symm hd
  refine ⟨K, K, T, 1, G, X_seq, 1, ?_, hT_pos, zero_lt_one, le_rfl, ?_, ?_, ?_⟩
  · have hpair := isSoninPair_powerKernel (α := 1 / 2) (by norm_num) (by norm_num)
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpair
  · exact fun _ hu ↦ (hasDerivAt_powerKernel (1 / 2) hu).differentiableAt
  · intro m _; dsimp [X_seq, G]; simp only [mul_one, one_mul]
  · have hX1 : X_seq 1 = 0 := by simp [X_seq]
    have hX2 : X_seq 2 = T * deriv K T := by simp [X_seq]
    rw [hX1, hX2]
    simp only [Finset.Icc_self, Finset.sum_singleton, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.cast_one, one_mul, mul_one, zero_add, G]
    intro h; apply hK1_ne_d0
    rcases mul_eq_zero.mp (show T * (deriv K T - d0) = 0 by linarith) with hT0 | hd0
    · exact False.elim (hT_pos.ne' hT0)
    · exact sub_eq_zero.mp hd0

/-! ### Unconditional Pre-Kick Limit Convergence and Nonlocal Map for `causalKickedTrajectory` -/

/-- Limit sequence $X_m = \lim_{\epsilon \to 0^+} X(m T - \epsilon)$ defined recursively by
$$X_m = X_0 + \lambda\,T \sum_{k=1}^{m-1} W((m - k) T)\,\mathcal{G}(k T, X_k).$$ -/
noncomputable def kickedLimitSeq (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) : ℕ → ℝ
  | m =>
    X0 + lam * T * ∑ k ∈ (Finset.Icc 1 (m - 1)).attach,
      W (((m - k.1 : ℕ) : ℝ) * T) * G ((k.1 : ℝ) * T) (kickedLimitSeq X0 T lam G W k.1)
decreasing_by have hk := Finset.mem_Icc.mp k.2; omega

/-- Unfolding recurrence for `kickedLimitSeq`. -/
theorem kickedLimitSeq_apply (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (m : ℕ) :
    kickedLimitSeq X0 T lam G W m =
      X0 + lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
        W (((m - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (kickedLimitSeq X0 T lam G W k) := by
  conv_lhs => rw [kickedLimitSeq]
  rw [Finset.sum_attach (Finset.Icc 1 (m - 1)) fun k ↦
    W (((m - k : ℕ) : ℝ) * T) * G ((k : ℝ) * T) (kickedLimitSeq X0 T lam G W k)]

/-- At $m = 0$, `kickedLimitSeq` equals $X_0$. -/
@[simp, grind =] theorem kickedLimitSeq_zero (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) :
    kickedLimitSeq X0 T lam G W 0 = X0 := by rw [kickedLimitSeq_apply]; simp

/-- Before the first kick ($m = 1$), `kickedLimitSeq` equals $X_0$. -/
@[simp, grind =] theorem kickedLimitSeq_one (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) :
    kickedLimitSeq X0 T lam G W 1 = X0 := by rw [kickedLimitSeq_apply]; simp

/-- When $\mathcal{G}$ is jointly continuous, the finite-$\epsilon$ pre-kick sequence
`kickedPreKickSeq` converges as $\epsilon \to 0^+$ to `kickedLimitSeq` at every index $m$. -/
theorem tendsto_kickedPreKickSeq {X0 T lam : ℝ} {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ}
    (hG : Continuous (uncurry G)) (m : ℕ) :
    Tendsto (fun eps ↦ kickedPreKickSeq X0 T lam G W eps m) (𝓝[>] 0)
      (𝓝 (kickedLimitSeq X0 T lam G W m)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hfn : (fun eps ↦ kickedPreKickSeq X0 T lam G W eps m) =
        fun eps ↦ X0 + lam * T * ∑ k ∈ Finset.Icc 1 (m - 1),
          W (((m - k : ℕ) : ℝ) * T) *
            G (kickTime T eps k) (kickedPreKickSeq X0 T lam G W eps k) :=
      funext fun eps ↦ kickedPreKickSeq_apply X0 T lam G W eps m
    rw [hfn, kickedLimitSeq_apply]
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_sum_finset _ fun k hk ↦ ?_))
    have hkm : k < m := by have h := Finset.mem_Icc.mp hk; omega
    exact tendsto_const_nhds.mul
      (hG.continuousAt.tendsto.comp ((tendsto_kickTime_nhdsGT T k).prodMk_nhds (ih k hkm)))

/-- **Unconditional pre-kick limit convergence of `causalKickedTrajectory`**: for $T > 0$,
$m \ge 1$, and jointly continuous $\mathcal{G}$, the global causal trajectory at $t = m T -
\epsilon$ converges as $\epsilon \to 0^+$ to `kickedLimitSeq X0 T lam G W m`. -/
theorem tendsto_causalKickedTrajectory_kickTime {X0 T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {m : ℕ}
    (hT : 0 < T) (hm : 1 ≤ m) (hG : Continuous (uncurry G)) :
    Tendsto (fun eps ↦ causalKickedTrajectory X0 T lam G W eps (kickTime T eps m))
      (𝓝[>] 0) (𝓝 (kickedLimitSeq X0 T lam G W m)) := by
  simp_rw [causalKickedTrajectory_kickTime hT hm]
  exact tendsto_kickedPreKickSeq hG m

/-- **Exact nonlocal discrete mapping for `kickedLimitSeq`** ($n \ge 1$). -/
theorem kickedLimitSeq_nonlocalMap (X0 T lam : ℝ) (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    kickedLimitSeq X0 T lam G W (n + 1) =
      kickedLimitSeq X0 T lam G W n +
        lam * T * W T * G ((n : ℝ) * T) (kickedLimitSeq X0 T lam G W n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (W (((n + 1 - k : ℕ) : ℝ) * T) - W (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (kickedLimitSeq X0 T lam G W k) := by
  have h1 := kickedLimitSeq_apply X0 T lam G W (n + 1)
  rw [Nat.add_sub_cancel] at h1
  have h2 := kickedLimitSeq_apply X0 T lam G W n
  have hdiff := sum_Icc_succ_sub_sum_Icc (T := T) (lam := lam) G W
    (kickedLimitSeq X0 T lam G W) hn
  linarith

/-- **Unconditional convergence and nonlocal discrete mapping for `causalKickedTrajectory`**: for
$T > 0$, $n \ge 1$, and jointly continuous $\mathcal{G}$, the global causal trajectory converges as
$\epsilon \to 0^+$ at every pre-kick time $k T - \epsilon$ ($1 \le k \le n + 1$) to
$X_k = \mathrm{kickedLimitSeq}\ X_0\ T\ \lambda\ \mathcal{G}\ M\ k$, and $X_k$ satisfies the exact
nonlocal discrete map with zero external solution or limit hypotheses. -/
theorem causalKickedTrajectory_nonlocalMap {X0 T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {n : ℕ}
    (hT : 0 < T) (hn : 1 ≤ n) (hG : Continuous (uncurry G)) :
    let X_seq := kickedLimitSeq X0 T lam G M
    (∀ k ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun eps ↦ causalKickedTrajectory X0 T lam G M eps (kickTime T eps k))
        (𝓝[>] 0) (𝓝 (X_seq k))) ∧
    X_seq (n + 1) =
      X_seq n + lam * T * M T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (M (((n + 1 - k : ℕ) : ℝ) * T) - M (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) :=
  ⟨fun _ hk ↦ tendsto_causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hk).1 hG,
    kickedLimitSeq_nonlocalMap X0 T lam G M hn⟩

/-- **Forward distributional solution and nonlocal discrete mapping for the kicked general
fractional integral equation (Theorems 4 and 5)**: given $(M, K) \in \mathcal{S}_{-1}$ with $K$
differentiable on $(0, \infty)$, period $T > 0$, step $n \ge 1$, and jointly continuous
$\mathcal{G}$, the global causal trajectory $X_\epsilon = \mathrm{causalKickedTrajectory}\ 0\ T\
\lambda\ \mathcal{G}\ K^{(1)}\ \epsilon$, causal primitive $Y_\epsilon =
\mathrm{causalKickedPrimitive}\ T\ \lambda\ \mathcal{G}\ K\ X_\epsilon\ \epsilon$, and limit
sequence $X_{\mathrm{seq}} = \mathrm{kickedLimitSeq}\ 0\ T\ \lambda\ \mathcal{G}\ K^{(1)}$
jointly satisfy:
1. the distributional kicked GFI equation $\partial_t (M * Y_\epsilon) =
   \mathrm{kickedImpulseDist}\ s\ T\ \lambda\ \mathcal{G}\ X_\epsilon\ \epsilon$ in
   $\mathcal{D}'((0, s), \mathbb{R})$ for all $0 < \epsilon < T$ and $s \le (m + 1) T - \epsilon$;
2. $Y_\epsilon'(t) = X_\epsilon(t)$ and $X_\epsilon(t) = \mathrm{kickedGFISolution}\ T\ \lambda\
   \mathcal{G}\ K\ X_\epsilon\ \epsilon\ m\ t$ on every inter-kick open interval
   $(m T - \epsilon, (m + 1) T - \epsilon)$;
3. pre-kick convergence $\lim_{\epsilon \to 0^+} X_\epsilon(k T - \epsilon) = X_{\mathrm{seq}}(k)$
   for all $1 \le k \le n + 1$; and
4. the exact repaired GFI nonlocal discrete mapping for $X_{\mathrm{seq}}(n + 1)$. -/
theorem causalKickedGFI_nonlocalMap {M K : ℝ → ℝ} {T lam : ℝ} {G : ℝ → ℝ → ℝ} {n : ℕ}
    (hMK : IsSoninPair M K) (hK_diff : ∀ u > 0, DifferentiableAt ℝ K u)
    (hT : 0 < T) (hn : 1 ≤ n) (hG : Continuous (uncurry G)) :
    let X_eps := fun eps ↦ causalKickedTrajectory 0 T lam G (deriv K) eps
    let Y_eps := fun eps ↦ causalKickedPrimitive T lam G K (X_eps eps) eps
    let X_seq := kickedLimitSeq 0 T lam G (deriv K)
    (∀ (eps : ℝ) (m : ℕ) (s : ℝ), 0 < eps → eps < T → s ≤ ((m + 1 : ℕ) : ℝ) * T - eps →
      ∂_{(1 : ℝ)} (Distribution.ofFun (openIoo 0 s) (laplaceConv M (Y_eps eps)) volume ⊤) =
        kickedImpulseDist s T lam G (X_eps eps) eps) ∧
    (∀ (eps : ℝ) (m : ℕ) (t : ℝ), t ∈ Ioo (kickTime T eps m) (kickTime T eps (m + 1)) →
      HasDerivAt (Y_eps eps) (X_eps eps t) t ∧
        X_eps eps t = kickedGFISolution T lam G K (X_eps eps) eps m t) ∧
    (∀ k ∈ Finset.Icc 1 (n + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps k)) (𝓝[>] 0) (𝓝 (X_seq k))) ∧
    X_seq (n + 1) =
      X_seq n + lam * T * deriv K T * G ((n : ℝ) * T) (X_seq n) +
        lam * T * ∑ k ∈ Finset.Icc 1 (n - 1),
          (deriv K (((n + 1 - k : ℕ) : ℝ) * T) - deriv K (((n - k : ℕ) : ℝ) * T)) *
            G ((k : ℝ) * T) (X_seq k) := by
  intro X_eps Y_eps X_seq
  refine ⟨fun eps m s heps0 hepsT hsm1 ↦ ?_, fun eps m t ht ↦ ?_, ?_, ?_⟩
  · exact lineDerivOp_ofFun_laplaceConv_causalKickedPrimitive hMK hT heps0 hepsT
      (by simpa only [kickTime_def] using hsm1)
  · refine ⟨hasDerivAt_causalKickedPrimitive hT hK_diff ht.1 ht.2, ?_⟩
    exact causalKickedTrajectory_zero_eq_kickedGFISolution hT
      (by simpa only [kickTime_def] using ht.1)
      (by simpa only [kickTime_def] using ht.2.le)
  · exact fun _ hk ↦ tendsto_causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hk).1 hG
  · exact kickedLimitSeq_nonlocalMap 0 T lam G (deriv K) hn

end Papers.arxiv_2510_17806
