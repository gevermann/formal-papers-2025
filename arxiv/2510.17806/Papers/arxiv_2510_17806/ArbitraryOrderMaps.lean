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

public import Papers.arxiv_2510_17806.ArbitraryOrderEquations
public import Papers.arxiv_2510_17806.KickedMaps

import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Nonlocal Discrete Mappings of Arbitrary Order and Statement Repairs

Formalizes the kernel step-difference operators $\Omega_{(K)}(T, z)$ and
$\Omega^{(k)}_{(K)}(T, z)$, pre-kick limit reductions, nonlocal discrete mappings, end-to-end
derivations from genuine $r$-th order Schwartz-distributional equations, unconditional forward
causal trajectory convergence and maps, and statement-discrepancy counterexamples from Section 5.2
("General Momenta of Arbitrary Orders", lines 1289–1811) of Vasily E. Tarasov, *General
Fractional Dynamics*, arXiv:2510.17806v1, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.17806».iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_le`,
  `Papers.«arxiv-2510.17806».omegaKernel`, `Papers.«arxiv-2510.17806».omegaKernelIterDeriv`,
  `Papers.«arxiv-2510.17806».omegaKernelIterDeriv_eq_sub`,
  `Papers.«arxiv-2510.17806».omegaKernelIterDeriv_nat_sub`.
- `Papers.«arxiv-2510.17806».kickedGFIOrd_eq_solution_at_preKick`,
  `Papers.«arxiv-2510.17806».kickedGFIOrd_limit_eq`,
  `Papers.«arxiv-2510.17806».kickedGFIOrd_nonlocalMap`,
  `Papers.«arxiv-2510.17806».kickedGFIOrd_nonlocalMap_of_eq`,
  `Papers.«arxiv-2510.17806».kickedGFIOrd_genMomV_nonlocalMap_of_X_eq`.
- `Papers.«arxiv-2510.17806».kickedRLOrd_limit_eq`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_momP_limit_eq`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_nonlocalMap`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_momP_nonlocalMap`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_nonlocalMap_of_eq`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_momP_nonlocalMap_of_eq`,
  `Papers.«arxiv-2510.17806».kickedRLOrd_genMomP_nonlocalMap_of_X_eq`.
- `Papers.«arxiv-2510.17806».kickedCaputoOrd_limit_eq`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_momPStar_limit_eq`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_nonlocalMap`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_momPStar_nonlocalMap`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_nonlocalMap_of_eq`,
  `Papers.«arxiv-2510.17806».kickedCaputoOrd_genMomPStar_nonlocalMap_of_X_eq`.
- `Papers.«arxiv-2510.17806».not_kickedCaputoOrd_paper_eq_timeArg`,
  `Papers.«arxiv-2510.17806».not_kickedCaputoOrd_paper_eq_sumLimit`,
  `Papers.«arxiv-2510.17806».not_kickedCaputoOrd_paper_eq_kernelIdx`,
  `Papers.«arxiv-2510.17806».not_isLuchkoPair_one_laplaceConv_one`.
- `Papers.«arxiv-2510.17806».kickedPolyLimitSeq`,
  `Papers.«arxiv-2510.17806».causalPolyKickedTrajectory_nonlocalMap`,
  `Papers.«arxiv-2510.17806».causalKickedGFIOrd_nonlocalMap`,
  `Papers.«arxiv-2510.17806».causalKickedGFIOrd_momV_nonlocalMap`,
  `Papers.«arxiv-2510.17806».causalKickedRLOrd_momP_nonlocalMap`.

## Source correspondence

* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 5.2,
  "General Momenta of Arbitrary Orders", lines 1289–1811): `\eqref{Omega-10}` (lines 1330–1335),
  Theorem 10 Part 2 (`\label{Theorem-10}`, lines 1310–1425), Theorem 11 Part 2
  (`\label{Theorem-11}`, lines 1459–1644), and Theorem 12 Part 2 (`\label{Theorem-12}`, lines
  1681–1811).

## Formalization notes

1. **Section 5.2, Theorem 12, Equation `\eqref{EQ-Th12-3a}` (lines 1697–1700 of
   `arXiv:2510.17806v1`)**: At $k = 0$, the printed mapping differs from `\eqref{Proof-Th12-10}`
   (lines 1801–1808) in three ways: (a) $\mathcal{G}(T(m + 1), X_m)$ instead of
   $\mathcal{G}(T m, X_m)$ (`not_kickedCaputoOrd_paper_eq_timeArg`); (b) upper summation limit
   $n - 1$ instead of $m - 1$ (`not_kickedCaputoOrd_paper_eq_sumLimit`); and (c) kernel subscript
   $M_{n - k}$ instead of $M_n = M$ (`not_kickedCaputoOrd_paper_eq_kernelIdx`), all refuted on
   $(M, K) = (h_{3/2}, h_{1/2}) \in \mathcal{L}_{2, 0}$. `kickedCaputoOrd_nonlocalMap` proves the
   repair.
2. **Section 5.2, Theorem 12, Equation `\eqref{Mn-k}` (lines 1681–1684 of `arXiv:2510.17806v1`)**:
   Prints $M_{n-k} = h_{n-k-1} * \mu$ with base case $M_0 := \mu$, which leaves $h_0$ undefined at
   $k = n - 1$. By `eq_of_isLuchkoPair_one`, the unique order-$1$ kernel in $C_{-1}(0, \infty)$ is
   $M_1 = \mu$ (`luchkoKernel_one`), whereas $M_1 = h_1 * \mu$ fails $\mathcal{L}_{1, 0}$ on
   $(\mu, K) = (h_{1/2}, h_{1/2})$ (`not_isLuchkoPair_one_laplaceConv_one`).
-/

public section

open Filter Function LineDeriv MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions Nat Real Topology

namespace Papers.arxiv_2510_17806

private lemma tendsto_sum_finset_ord {α β : Type*} {l : Filter α} (s : Finset β)
    {f : β → α → ℝ} {g : β → ℝ} (h : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun a ↦ ∑ k ∈ s, f k a) l (𝓝 (∑ k ∈ s, g k)) := by
  classical induction s using Finset.cons_induction with
  | empty => simpa using tendsto_const_nhds
  | cons k s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (h k (Finset.mem_cons_self k s)).add
      (ih fun j hj ↦ h j (Finset.mem_cons.mpr (Or.inr hj)))
private lemma tendsto_kickTime_nhdsGT_ord (T : ℝ) (j : ℕ) :
    Tendsto (fun eps : ℝ ↦ kickTime T eps j) (𝓝[>] 0) (𝓝 ((j : ℝ) * T)) := by
  have hsub : Tendsto (fun eps : ℝ ↦ (j : ℝ) * T - eps) (𝓝 (0 : ℝ)) (𝓝 ((j : ℝ) * T - 0)) :=
    tendsto_const_nhds.sub tendsto_id
  simpa only [kickTime_def, sub_zero] using hsub.mono_left nhdsWithin_le_nhds
private lemma mem_Icc_trans {a b c j : ℕ} (hbc : b ≤ c) (hj : j ∈ Finset.Icc a b) :
    j ∈ Finset.Icc a c :=
  Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hbc⟩
private lemma kickTime_pos_of_le {T eps : ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (hepsT : eps < T) : 0 < kickTime T eps m :=
  (mul_nonneg (Nat.cast_nonneg (m - 1)) hT.le).trans_lt (pred_mul_lt_kickTime hm hepsT)
private lemma kickTime_lt_succ (T eps : ℝ) (m : ℕ) (hT : 0 < T) :
    kickTime T eps m < kickTime T eps (m + 1) := by
  rw [kickTime_def, kickTime_def, Nat.cast_add, Nat.cast_one]; linarith
private lemma kickTime_le_succ (T eps : ℝ) (m : ℕ) (hT : 0 < T) :
    kickTime T eps m ≤ kickTime T eps (m + 1) := (kickTime_lt_succ T eps m hT).le
private lemma pred_kickTime_lt_self {T eps : ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T) :
    kickTime T eps (m - 1) < kickTime T eps m := by
  simpa only [Nat.sub_add_cancel hm] using kickTime_lt_succ T eps (m - 1) hT
private lemma max_zero_pred_kickTime_lt {T eps : ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (hepsT : eps < T) : max 0 (kickTime T eps (m - 1)) < kickTime T eps m :=
  max_lt (kickTime_pos_of_le hm hT hepsT) (pred_kickTime_lt_self hm hT)
private lemma iteratedLineDerivOp_apply {Ω : Opens ℝ} (r : ℕ) (D : 𝓓'(Ω, ℝ)) (ψ : 𝓓(Ω, ℝ)) :
    ((fun u : 𝓓'(Ω, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r] D) ψ =
      D ((fun (v : 𝓓(Ω, ℝ)) ↦ - ∂_{(1 : ℝ)} v)^[r] ψ) := by
  induction r generalizing ψ with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Distribution.lineDerivOp_apply_apply, ih,
      ← Function.iterate_succ_apply (fun (v : 𝓓(Ω, ℝ)) ↦ - ∂_{(1 : ℝ)} v) r ψ]
/-- Restricting an $r$-th order distributional kicked equation on
$\mathcal{D}'((0, s_2), \mathbb{R})$ to $(0, s_1)$ ($s_1 \le s_2$) for $F \in
L^1_{\mathrm{loc}}(0, s_2)$. -/
theorem iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_le {r : ℕ} {F : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {s₁ s₂ T lam eps : ℝ} (hT : 0 < T) (heps0 : 0 < eps)
    (hs : s₁ ≤ s₂) (hF : LocallyIntegrableOn F (Ioo 0 s₂) volume)
    (heq : (fun u : 𝓓'(openIoo 0 s₂, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s₂) F volume ⊤) =
      kickedImpulseDist s₂ T lam G X eps) :
    (fun u : 𝓓'(openIoo 0 s₁, ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 s₁) F volume ⊤) =
      kickedImpulseDist s₁ T lam G X eps := by
  have hsub : openIoo 0 s₁ ≤ openIoo 0 s₂ := Ioo_subset_Ioo_right hs
  let ι : 𝓓(openIoo 0 s₁, ℝ) →L[ℝ] 𝓓(openIoo 0 s₂, ℝ) := TestFunction.monoCLM ℝ
  have hι_coe : ∀ ψ : 𝓓(openIoo 0 s₁, ℝ), (ι ψ : ℝ → ℝ) = ψ := fun ψ ↦ by
    ext x; simp [ι, TestFunction.monoCLM_apply, hsub]
  have hι_deriv : ∀ ψ : 𝓓(openIoo 0 s₁, ℝ), ∂_{(1 : ℝ)} (ι ψ) = ι (∂_{(1 : ℝ)} ψ) := fun ψ ↦ by
    ext x; rw [hι_coe (∂_{(1 : ℝ)} ψ), TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
      TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivCLM_apply_of_le le_top,
      TestFunction.lineDerivCLM_apply_of_le le_top, hι_coe ψ]
  have hι_iter (k : ℕ) (ψ : 𝓓(openIoo 0 s₁, ℝ)) :
      (fun (v : 𝓓(openIoo 0 s₂, ℝ)) ↦ - ∂_{(1 : ℝ)} v)^[k] (ι ψ) =
        ι ((fun (v : 𝓓(openIoo 0 s₁, ℝ)) ↦ - ∂_{(1 : ℝ)} v)^[k] ψ) := by
    induction k generalizing ψ with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply, hι_deriv, ← map_neg, ih]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s₂ ≤ ((m + 1 : ℕ) : ℝ) * T - eps := ⟨Nat.ceil ((s₂ + eps) / T), by
    have := (div_le_iff₀ hT).mp (Nat.le_ceil ((s₂ + eps) / T))
    rw [Nat.cast_add, Nat.cast_one]; linarith⟩
  ext ψ; have heqψ := congrArg (fun D : 𝓓'(openIoo 0 s₂, ℝ) ↦ D (ι ψ)) heq
  rw [iteratedLineDerivOp_apply, hι_iter, Distribution.ofFun_apply hF,
    kickedImpulseDist_apply hT heps0 hm] at heqψ
  simp_rw [hι_coe] at heqψ
  rw [iteratedLineDerivOp_apply, Distribution.ofFun_apply (hF.mono_set hsub),
    kickedImpulseDist_apply hT heps0 (hs.trans hm)]
  exact heqψ
private lemma restrict_kickedImpulseDist_preKick {r : ℕ} {F X : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {T lam eps : ℝ} {m : ℕ} (hT : 0 < T) (heps0 : 0 < eps)
    (hF : LocallyIntegrableOn F (Ioo 0 (kickTime T eps (m + 1))) volume)
    (heq : (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1))) F volume ⊤) =
      kickedImpulseDist (kickTime T eps (m + 1)) T lam G X eps) :
    (fun u : 𝓓'(openIoo 0 (kickTime T eps m), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 (kickTime T eps m)) F volume ⊤) =
      kickedImpulseDist (kickTime T eps m) T lam G X eps :=
  iteratedLineDerivOp_ofFun_eq_kickedImpulseDist_of_le hT heps0 (kickTime_le_succ T eps m hT) hF heq
private lemma restrict_kickedImpulseDist_laplaceConv_preKick {r : ℕ} {A Z X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {T lam eps : ℝ} {m : ℕ} (hA : MemCnegOne A) (hT : 0 < T) (heps0 : 0 < eps)
    (hepsT : eps < T) (hZ : IntegrableOn Z (Ioo 0 (kickTime T eps (m + 1))))
    (heq : (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1))) (laplaceConv A Z) volume ⊤) =
      kickedImpulseDist (kickTime T eps (m + 1)) T lam G X eps) :
    (fun u : 𝓓'(openIoo 0 (kickTime T eps m), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 (kickTime T eps m)) (laplaceConv A Z) volume ⊤) =
      kickedImpulseDist (kickTime T eps m) T lam G X eps :=
  restrict_kickedImpulseDist_preKick hT heps0 ((IntegrableOn.laplaceConv_Ioo
    (hA.integrableOn_Ioo (kickTime_pos_of_le (by omega) hT hepsT).le) hZ).locallyIntegrableOn) heq
private lemma continuousOn_iteratedDeriv_Ioi_of_contDiffAt {r : ℕ} {K : ℝ → ℝ}
    (hK : ∀ u > 0, ContDiffAt ℝ r K u) : ContinuousOn (iteratedDeriv r K) (Ioi 0) :=
  (((isOpen_Ioi.contDiffOn_iff).mpr fun _ hu ↦ hK _ hu).continuousOn_iteratedDerivWithin
    (by simp) isOpen_Ioi.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm
private lemma continuousWithinAt_Iio_of_Ioc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioc a b)) : ContinuousWithinAt f (Iio b) b :=
  (hf b ⟨hab, le_rfl⟩).mono_left (le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Ioc_self)))
private lemma kickedGFISolutionOrd_eq_poly (r : ℕ) (T lam : ℝ) (G : ℝ → ℝ → ℝ)
    (K X : ℝ → ℝ) (eps : ℝ) (m : ℕ) :
    kickedGFISolutionOrd r T lam G K X eps m =
      kickedPolyKernelSolution 0 (fun _ ↦ 0) T lam G (iteratedDeriv r K) X eps m :=
  funext fun _ ↦ by rw [kickedGFISolutionOrd_def, kickedPolyKernelSolution_def]; simp
private lemma continuousAt_kickedPolyKernelSolution_at_preKick {r : ℕ} {init : ℕ → ℝ}
    {T lam eps : ℝ} {G : ℝ → ℝ → ℝ} {W X : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (hepsT : eps < T) (hW : ContinuousOn W (Ioi 0)) :
    ContinuousAt (kickedPolyKernelSolution r init T lam G W X eps (m - 1)) (kickTime T eps m) := by
  rw [show kickedPolyKernelSolution r init T lam G W X eps (m - 1) =
      fun t ↦ initPoly r init t + lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        W (t - kickTime T eps j) * G (kickTime T eps j) (X (kickTime T eps j))
      from funext (kickedPolyKernelSolution_def r init T lam G W X eps (m - 1))]
  refine ContinuousAt.add ((contDiffOn_initPoly_Ioi r init).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds (kickTime_pos_of_le hm hT hepsT)))
    (continuousAt_const.mul (tendsto_sum_finset_ord _ fun j hj ↦ ?_))
  have hjm : j < m := by have h := (Finset.mem_Icc.mp hj).2; omega
  have hpos : 0 < kickTime T eps m - kickTime T eps j := by
    rw [sub_kickTime_at_preKick hjm.le]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hT
  exact ((hW.continuousAt (isOpen_Ioi.mem_nhds hpos)).tendsto.comp
    (tendsto_id.sub tendsto_const_nhds)).mul tendsto_const_nhds
private lemma tendsto_nhdsLT_kickedPolyKernelSolution {r : ℕ} {init : ℕ → ℝ} {T lam eps : ℝ}
    {G : ℝ → ℝ → ℝ} {W f X : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T) (hepsT : eps < T)
    (hW : ContinuousOn W (Ioi 0))
    (hIoo : ∀ s, 0 < s → kickTime T eps (m - 1) < s → s < kickTime T eps m →
      f s = kickedPolyKernelSolution r init T lam G W X eps (m - 1) s) :
    Tendsto f (𝓝[<] (kickTime T eps m))
      (𝓝 (kickedPolyKernelSolution r init T lam G W X eps (m - 1) (kickTime T eps m))) := by
  refine ((continuousAt_kickedPolyKernelSolution_at_preKick hm hT hepsT hW).tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (max_zero_pred_kickTime_lt hm hT hepsT)] with s hs
  exact (hIoo s ((le_max_left 0 _).trans_lt hs.1) ((le_max_right 0 _).trans_lt hs.1) hs.2).symm
private lemma eq_kickedPolyKernelSolution_at_preKick_of_Ioo {r : ℕ} {init : ℕ → ℝ} {T lam eps : ℝ}
    {G : ℝ → ℝ → ℝ} {W f X : ℝ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T) (hepsT : eps < T)
    (hW : ContinuousOn W (Ioi 0))
    (hf_left : ContinuousWithinAt f (Iio (kickTime T eps m)) (kickTime T eps m))
    (hIoo : ∀ s, 0 < s → kickTime T eps (m - 1) < s → s < kickTime T eps m →
      f s = kickedPolyKernelSolution r init T lam G W X eps (m - 1) s) :
    f (kickTime T eps m) =
      kickedPolyKernelSolution r init T lam G W X eps (m - 1) (kickTime T eps m) :=
  tendsto_nhds_unique hf_left (tendsto_nhdsLT_kickedPolyKernelSolution hm hT hepsT hW hIoo)

/-! ### Kernel Difference Operator $\Omega_{(K)}(T, z)$ and Scaled Iterated Derivatives -/

/-- Discrete kernel step-difference operator $\Omega_{(K)}(T, z) := K(T(z + 1)) - K(T z)$. -/
def omegaKernel (K : ℝ → ℝ) (T z : ℝ) : ℝ :=
  K (T * (z + 1)) - K (T * z)
/-- Definitional unfolding of `omegaKernel`. -/
lemma omegaKernel_def (K : ℝ → ℝ) (T z : ℝ) :
    omegaKernel K T z = K (T * (z + 1)) - K (T * z) := by rfl
/-- Evaluation of `omegaKernel` at $z = m$: $\Omega_{(K)}(T, m) = K((m + 1) T) - K(m T)$. -/
theorem omegaKernel_nat (K : ℝ → ℝ) (T : ℝ) (m : ℕ) :
    omegaKernel K T (m : ℝ) = K (((m + 1 : ℕ) : ℝ) * T) - K ((m : ℝ) * T) := by
  rw [omegaKernel_def, Nat.cast_add, Nat.cast_one, mul_comm T, mul_comm T (m : ℝ)]
/-- Evaluation of `omegaKernel` at $z = m - j$ for $j \le m$. -/
theorem omegaKernel_nat_sub (K : ℝ → ℝ) (T : ℝ) {m j : ℕ} (hjm : j ≤ m) :
    omegaKernel K T ((m - j : ℕ) : ℝ) =
      K (((m + 1 - j : ℕ) : ℝ) * T) - K (((m - j : ℕ) : ℝ) * T) := by
  have hsub : m + 1 - j = (m - j) + 1 := by omega
  rw [hsub, ← omegaKernel_nat]
/-- Scaled $k$-th derivative $\Omega^{(k)}_{(K)}(T, z) := T^{-k}\,\partial_z^k \Omega_{(K)}(T, z)$.
-/
noncomputable def omegaKernelIterDeriv (k : ℕ) (K : ℝ → ℝ) (T z : ℝ) : ℝ :=
  (1 / T ^ k) * iteratedDeriv k (fun u ↦ omegaKernel K T u) z
/-- Definitional unfolding of `omegaKernelIterDeriv`. -/
lemma omegaKernelIterDeriv_def (k : ℕ) (K : ℝ → ℝ) (T z : ℝ) :
    omegaKernelIterDeriv k K T z =
      (1 / T ^ k) * iteratedDeriv k (fun u ↦ omegaKernel K T u) z := by rfl
/-- At order $k = 0$, $\Omega^{(0)}_{(K)}(T, z) = \Omega_{(K)}(T, z)$. -/
@[simp, grind =] theorem omegaKernelIterDeriv_zero (K : ℝ → ℝ) (T z : ℝ) :
    omegaKernelIterDeriv 0 K T z = omegaKernel K T z := by
  simp [omegaKernelIterDeriv_def]
/-- Unconditional scaling of `iteratedDeriv` under $x \mapsto f(c x)$. -/
theorem iteratedDeriv_comp_const_mul_all (k : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    iteratedDeriv k (fun x ↦ f (c * x)) = fun x ↦ c ^ k * iteratedDeriv k f (c * x) := by
  induction k with
  | zero => ext x; simp
  | succ k ih =>
    ext x; rw [iteratedDeriv_succ, ih, deriv_const_mul_field,
      show deriv (fun y ↦ iteratedDeriv k f (c * y)) x = c * deriv (iteratedDeriv k f) (c * x)
        from by simpa only [smul_eq_mul] using deriv_comp_mul_left c (iteratedDeriv k f) x,
      ← iteratedDeriv_succ, pow_succ]; ring
/-- Unconditional scaling of `iteratedDeriv` under $x \mapsto f(c(x + a))$. -/
theorem iteratedDeriv_comp_const_mul_add (k : ℕ) (f : ℝ → ℝ) (c a : ℝ) :
    iteratedDeriv k (fun x ↦ f (c * (x + a))) =
      fun x ↦ c ^ k * iteratedDeriv k f (c * (x + a)) := by
  have hshift := iteratedDeriv_comp_add_const k (fun y ↦ f (c * y)) a
  rwa [iteratedDeriv_comp_const_mul_all] at hshift
/-- **Chain-rule evaluation of $\Omega^{(k)}_{(K)}(T, z)$**: for $T \ne 0$ and $K$ $C^k$ at
$T(z + 1)$ and $T z$, $\Omega^{(k)}_{(K)}(T, z) = K^{(k)}(T(z + 1)) - K^{(k)}(T z)$. -/
theorem omegaKernelIterDeriv_eq_sub {k : ℕ} {K : ℝ → ℝ} {T z : ℝ}
    (hT : T ≠ 0) (hK1 : ContDiffAt ℝ k K (T * (z + 1))) (hK0 : ContDiffAt ℝ k K (T * z)) :
    omegaKernelIterDeriv k K T z =
      iteratedDeriv k K (T * (z + 1)) - iteratedDeriv k K (T * z) := by
  have hsub : iteratedDeriv k (fun u ↦ omegaKernel K T u) z =
      iteratedDeriv k (fun u ↦ K (T * (u + 1))) z - iteratedDeriv k (fun u ↦ K (T * u)) z := by
    rw [show (fun u ↦ omegaKernel K T u) = fun u ↦ K (T * (u + 1)) - K (T * u)
      from funext (omegaKernel_def K T)]
    exact iteratedDeriv_fun_sub
      (hK1.comp z (contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffAt)
      (hK0.comp z (contDiff_const.mul contDiff_id).contDiffAt)
  rw [omegaKernelIterDeriv_def, hsub, congrFun (iteratedDeriv_comp_const_mul_add k K T 1) z,
    congrFun (iteratedDeriv_comp_const_mul_all k K T) z]
  field_simp [pow_ne_zero k hT]
/-- For $T \ne 0$ and $K$ $C^k$ at $T(z + 1)$ and $T z$, $\Omega^{(k)}_{(K)}(T, z) =
\Omega_{(K^{(k)})}(T, z)$. -/
theorem omegaKernelIterDeriv_eq_omegaKernel_iteratedDeriv {k : ℕ} {K : ℝ → ℝ} {T z : ℝ}
    (hT : T ≠ 0) (hK1 : ContDiffAt ℝ k K (T * (z + 1))) (hK0 : ContDiffAt ℝ k K (T * z)) :
    omegaKernelIterDeriv k K T z = omegaKernel (iteratedDeriv k K) T z := by
  rw [omegaKernelIterDeriv_eq_sub hT hK1 hK0, omegaKernel_def]
/-- For $T > 0$, $j < m$, and $K \in C^k(0, \infty)$, $\Omega^{(k)}_{(K)}(T, m - j) =
K^{(k)}((m + 1 - j) T) - K^{(k)}((m - j) T)$. -/
theorem omegaKernelIterDeriv_nat_sub {k : ℕ} {K : ℝ → ℝ} {T : ℝ} {m j : ℕ}
    (hT : 0 < T) (hjm : j < m) (hK : ∀ u > 0, ContDiffAt ℝ k K u) :
    omegaKernelIterDeriv k K T ((m - j : ℕ) : ℝ) =
      iteratedDeriv k K (((m + 1 - j : ℕ) : ℝ) * T) -
        iteratedDeriv k K (((m - j : ℕ) : ℝ) * T) := by
  have hsub_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjm
  rw [omegaKernelIterDeriv_eq_omegaKernel_iteratedDeriv hT.ne'
      (hK _ (mul_pos hT (by linarith))) (hK _ (mul_pos hT hsub_pos)),
    omegaKernel_nat_sub (iteratedDeriv k K) T hjm.le]

/-! ### Arbitrary-Order Kicked GFI Pre-Kick Limits and Nonlocal Maps -/

/-- Left-hand limit evaluation of `kickedGFISolutionOrd r` at $s = m T - \epsilon$ ($m \ge 1$) from
$\partial_t^r (M * Y) = \mathrm{kickedImpulseDist}$ on $\mathcal{D}'((0, t_m), \mathbb{R})$ and
left-continuity of $V$. -/
theorem kickedGFIOrd_eq_solution_at_preKick_of_leftCont {r : ℕ} {M K Y V X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair r M K) (hT : 0 < T)
    (heps0 : 0 < eps) (hepsT : eps < T) (hm : 1 ≤ m) (hK : ∀ u > 0, ContDiffAt ℝ r K u)
    (hKr_cont : ContinuousOn (iteratedDeriv r K) (Ioi 0))
    (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps m)))
    (hY_zero : Tendsto (fun t ↦ laplaceConv M Y t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (hY_cont : ContinuousOn Y (Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (hY_deriv : ∀ t ∈ Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m),
      iteratedDeriv r Y t = V t)
    (hV_left : ContinuousWithinAt V (Iio (kickTime T eps m)) (kickTime T eps m))
    (heq : (fun u : 𝓓'(openIoo 0 (kickTime T eps m), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 (kickTime T eps m)) (laplaceConv M Y) volume ⊤) =
      kickedImpulseDist (kickTime T eps m) T lam G X eps) :
    V (kickTime T eps m) = kickedGFISolutionOrd r T lam G K X eps (m - 1) (kickTime T eps m) := by
  rw [kickedGFISolutionOrd_eq_poly]
  refine eq_kickedPolyKernelSolution_at_preKick_of_Ioo hm hT hepsT hKr_cont hV_left
    fun s hs0 hsm hsm1 ↦ ?_
  rw [← kickedGFISolutionOrd_eq_poly]
  exact kickedGFIOrd_eq_solution hMK hT heps0 hepsT hs0 hsm (by rwa [Nat.sub_add_cancel hm]) hK
    (by rwa [Nat.sub_add_cancel hm]) hY_zero (by rwa [Nat.sub_add_cancel hm])
    (hY_deriv s ⟨max_lt hs0 hsm, hsm1⟩) (by rwa [Nat.sub_add_cancel hm])
/-- Pre-kick evaluation of `kickedGFIOrd_eq_solution` at $s = m T - \epsilon$ ($m \ge 1$) when $V$
is continuous on $(\max(0, (m - 1) T - \epsilon), m T - \epsilon]$. -/
theorem kickedGFIOrd_eq_solution_at_preKick {r : ℕ} {M K Y V X : ℝ → ℝ}
    {G : ℝ → ℝ → ℝ} {T lam eps : ℝ} {m : ℕ} (hMK : IsLuchkoPair r M K) (hT : 0 < T)
    (heps0 : 0 < eps) (hepsT : eps < T) (hm : 1 ≤ m) (hK : ∀ u > 0, ContDiffAt ℝ r K u)
    (hKr_cont : ContinuousOn (iteratedDeriv r K) (Ioi 0))
    (hY_int : IntegrableOn Y (Ioo 0 (kickTime T eps m)))
    (hY_zero : Tendsto (fun t ↦ laplaceConv M Y t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (hY_cont : ContinuousOn Y (Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (hY_deriv : ∀ t ∈ Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m),
      iteratedDeriv r Y t = V t)
    (hV_cont : ContinuousOn V (Ioc (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (heq : (fun u : 𝓓'(openIoo 0 (kickTime T eps m), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
        (Distribution.ofFun (openIoo 0 (kickTime T eps m)) (laplaceConv M Y) volume ⊤) =
      kickedImpulseDist (kickTime T eps m) T lam G X eps) :
    V (kickTime T eps m) = kickedGFISolutionOrd r T lam G K X eps (m - 1) (kickTime T eps m) :=
  kickedGFIOrd_eq_solution_at_preKick_of_leftCont hMK hT heps0 hepsT hm hK hKr_cont hY_int hY_zero
    hY_cont hY_deriv
    (continuousWithinAt_Iio_of_Ioc (max_zero_pred_kickTime_lt hm hT hepsT) hV_cont) heq
/-- Discrete convolution representation of `kickedGFISolutionOrd r` under left-sided pre-kick
limits as $\epsilon \to 0^+$. -/
theorem kickedGFIOrd_limit_eq {r : ℕ} {T lam : ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {V_eps X_eps : ℝ → ℝ → ℝ} {V_seq X_seq : ℕ → ℝ} {m : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ), V_eps eps (kickTime T eps m) =
      kickedGFISolutionOrd r T lam G K (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Vm : Tendsto (fun eps ↦ V_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (V_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    V_seq m = lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
      iteratedDeriv r K (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j) := by
  have hpre (eps : ℝ) :
      kickedGFISolutionOrd r T lam G K (X_eps eps) eps (m - 1) (kickTime T eps m) =
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1), iteratedDeriv r K (((m - j : ℕ) : ℝ) * T) *
          G (kickTime T eps j) (X_eps eps (kickTime T eps j)) := by
    rw [kickedGFISolutionOrd_def]; exact congrArg (lam * T * ·) (Finset.sum_congr rfl fun j hj ↦
      by rw [sub_kickTime_at_preKick ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le m 1))])
  refine tendsto_nhds_unique hlim_Vm ((tendsto_const_nhds.mul (tendsto_sum_finset_ord _
    fun j hj ↦ tendsto_const_nhds.mul ((hG j hj).tendsto.comp
      ((tendsto_kickTime_nhdsGT_ord T j).prodMk_nhds (hlim_Xj j hj))))).congr'
    (heq.mono fun eps h ↦ (h.trans (hpre eps)).symm))
private lemma gfi_sum_succ_eq {r : ℕ} {T lam : ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {X_seq : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T) (hK : ∀ u > 0, ContDiffAt ℝ r K u) :
    (lam * T * ∑ j ∈ Finset.Icc 1 m,
        iteratedDeriv r K (((m + 1 - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j)) -
      (lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        iteratedDeriv r K (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j)) =
      lam * T * iteratedDeriv r K T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernelIterDeriv r K T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  rw [sum_Icc_succ_sub_sum_Icc (T := T) (lam := lam) G (iteratedDeriv r K) X_seq hm]; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [omegaKernelIterDeriv_nat_sub hT (by have := (Finset.mem_Icc.mp hj).2; omega) hK]
/-- **Nonlocal discrete mapping for the arbitrary-order kicked GFI equation** ($r = n - k$,
$m \ge 1$, $T > 0$, $K \in C^r(0, \infty)$). -/
theorem kickedGFIOrd_nonlocalMap {r : ℕ} {T lam : ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {V_eps X_eps : ℝ → ℝ → ℝ} {V_seq X_seq : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (hK : ∀ u > 0, ContDiffAt ℝ r K u)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), V_eps eps (kickTime T eps (m + 1)) =
      kickedGFISolutionOrd r T lam G K (X_eps eps) eps m (kickTime T eps (m + 1)))
    (heq_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), V_eps eps (kickTime T eps m) =
      kickedGFISolutionOrd r T lam G K (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_V : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ V_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (V_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    V_seq (m + 1) =
      V_seq m + lam * T * iteratedDeriv r K T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernelIterDeriv r K T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  have h1 := kickedGFIOrd_limit_eq (m := m + 1) heq_succ
    (hlim_V (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hlim_X hG
  rw [Nat.add_sub_cancel] at h1
  have h2 := kickedGFIOrd_limit_eq (m := m) heq_m
    (hlim_V m (Finset.mem_Icc.mpr ⟨hm, Nat.le_succ m⟩))
    (fun j hj ↦ hlim_X j (mem_Icc_trans (Nat.sub_le m 1) hj))
    (fun j hj ↦ hG j (mem_Icc_trans (Nat.sub_le m 1) hj))
  linarith [gfi_sum_succ_eq (lam := lam) (G := G) (X_seq := X_seq) hm hT hK]
/-- Specialization of `kickedGFIOrd_nonlocalMap` to $k = 0$ ($V_0 = X$, order $n$). -/
theorem kickedGFIOrd_nonlocalMap_X {n : ℕ} {T lam : ℝ} {G : ℝ → ℝ → ℝ} {K : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (hK : ∀ u > 0, ContDiffAt ℝ n K u)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), X_eps eps (kickTime T eps (m + 1)) =
      kickedGFISolutionOrd n T lam G K (X_eps eps) eps m (kickTime T eps (m + 1)))
    (heq_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), X_eps eps (kickTime T eps m) =
      kickedGFISolutionOrd n T lam G K (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_X : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    X_seq (m + 1) =
      X_seq m + lam * T * iteratedDeriv n K T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernelIterDeriv n K T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) :=
  kickedGFIOrd_nonlocalMap hm hT hK heq_succ heq_m hlim_X
    (fun j hj ↦ hlim_X j (mem_Icc_trans (Nat.le_succ m) hj)) hG
/-- **End-to-end equation-to-nonlocal-map theorem for the arbitrary-order kicked GFI equation**
from $(M, K) \in \mathcal{L}_{r, 0}$ and $\partial_t^r (M * Y_\epsilon) =
\mathrm{kickedImpulseDist}$ on $\mathcal{D}'((0, (m + 1) T - \epsilon), \mathbb{R})$ as
$\epsilon \to 0^+$. -/
theorem kickedGFIOrd_nonlocalMap_of_eq {r : ℕ} {M K : ℝ → ℝ} {T lam : ℝ} {G : ℝ → ℝ → ℝ}
    {Y_eps V_eps X_eps : ℝ → ℝ → ℝ} {V_seq X_seq : ℕ → ℝ} {m : ℕ}
    (hMK : IsLuchkoPair r M K) (hT : 0 < T) (hm : 1 ≤ m) (hK : ∀ u > 0, ContDiffAt ℝ r K u)
    (hY_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ), IntegrableOn (Y_eps eps) (Ioo 0 (kickTime T eps (m + 1))))
    (hY_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ laplaceConv M (Y_eps eps) t / t ^ (r - 1)) (𝓝[>] 0) (𝓝 0))
    (hY_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (Y_eps eps) (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hY_cont_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (Y_eps eps) (Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (hY_deriv_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo (max 0 (kickTime T eps m))
      (kickTime T eps (m + 1)), iteratedDeriv r (Y_eps eps) t = V_eps eps t)
    (hY_deriv_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo (max 0 (kickTime T eps (m - 1)))
      (kickTime T eps m), iteratedDeriv r (Y_eps eps) t = V_eps eps t)
    (hV_left_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (V_eps eps) (Iio (kickTime T eps (m + 1))) (kickTime T eps (m + 1)))
    (hV_left_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (V_eps eps) (Iio (kickTime T eps m)) (kickTime T eps m))
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[r]
          (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
            (laplaceConv M (Y_eps eps)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (m + 1)) T lam G (X_eps eps) eps)
    (hlim_V : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ V_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (V_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    V_seq (m + 1) =
      V_seq m + lam * T * iteratedDeriv r K T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernelIterDeriv r K T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  have hIoo := Ioo_mem_nhdsGT hT; have hKr := continuousOn_iteratedDeriv_Ioi_of_contDiffAt hK
  refine kickedGFIOrd_nonlocalMap hm hT hK ?_ ?_ hlim_V hlim_X hG
  · filter_upwards [hIoo, hY_int, hY_zero, hY_cont_succ, hY_deriv_succ, hV_left_succ, heq] with
      eps ⟨he0, heT⟩ hYi hYz hYc hYd hVl hde
    exact kickedGFIOrd_eq_solution_at_preKick_of_leftCont hMK hT he0 heT (by omega) hK hKr
      hYi hYz (by simpa only [Nat.add_sub_cancel] using hYc)
      (by simpa only [Nat.add_sub_cancel] using hYd) hVl hde
  · filter_upwards [hIoo, hY_int, hY_zero, hY_cont_m, hY_deriv_m, hV_left_m, heq] with
      eps ⟨he0, heT⟩ hYi hYz hYc hYd hVl hde
    exact kickedGFIOrd_eq_solution_at_preKick_of_leftCont hMK hT he0 heT hm hK hKr
      (hYi.mono_set (Ioo_subset_Ioo_right (kickTime_le_succ T eps m hT))) hYz hYc hYd hVl
      (restrict_kickedImpulseDist_laplaceConv_preKick hMK.memCnegOne_left hT he0 heT hYi hde)
/-- **End-to-end equation-to-nonlocal-map theorem for the generalized integral momentum $V_{k, m}$
directly from the $n$-th order distributional $X$-equation** ($k < n$,
$(\mu, K) \in \mathcal{S}_{-1}$). -/
theorem kickedGFIOrd_genMomV_nonlocalMap_of_X_eq {n k : ℕ} {μ K : ℝ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {Y_eps V_eps X_eps : ℝ → ℝ → ℝ} {V_seq X_seq : ℕ → ℝ} {m : ℕ}
    (hk : k < n) (hμK : IsSoninPair μ K) (hT : 0 < T) (hm : 1 ≤ m)
    (hK : ∀ u > 0, ContDiffAt ℝ (n - k) K u)
    (hY_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ), IntegrableOn (Y_eps eps) (Ioo 0 (kickTime T eps (m + 1))))
    (hY_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ laplaceConv (luchkoKernel n μ) (Y_eps eps) t / t ^ (n - 1)) (𝓝[>] 0) (𝓝 0))
    (hY_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (Y_eps eps) (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hY_cont_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (Y_eps eps) (Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (hV_deriv_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo (max 0 (kickTime T eps m))
      (kickTime T eps (m + 1)), iteratedDeriv (n - k) (Y_eps eps) t = V_eps eps t)
    (hV_deriv_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ∀ t ∈ Ioo (max 0 (kickTime T eps (m - 1)))
      (kickTime T eps m), iteratedDeriv (n - k) (Y_eps eps) t = V_eps eps t)
    (hV_left_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (V_eps eps) (Iio (kickTime T eps (m + 1))) (kickTime T eps (m + 1)))
    (hV_left_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (V_eps eps) (Iio (kickTime T eps m)) (kickTime T eps m))
    (heqX : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
            (laplaceConv (luchkoKernel n μ) (Y_eps eps)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (m + 1)) T lam G (X_eps eps) eps)
    (hlim_V : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ V_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (V_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    V_seq (m + 1) =
      V_seq m + lam * T * iteratedDeriv (n - k) K T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernelIterDeriv (n - k) K T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  have hIoo := Ioo_mem_nhdsGT hT; have hKr := continuousOn_iteratedDeriv_Ioi_of_contDiffAt hK
  refine kickedGFIOrd_nonlocalMap hm hT hK ?_ ?_ hlim_V hlim_X hG
  · filter_upwards [hIoo, hY_int, hY_zero, hY_cont_succ, hV_deriv_succ, hV_left_succ, heqX] with
      eps ⟨he0, heT⟩ hYi hYz hYc hVd hVl hde
    rw [kickedGFISolutionOrd_eq_poly]
    refine eq_kickedPolyKernelSolution_at_preKick_of_Ioo (by omega) hT heT hKr hVl
      fun s hs0 hsm hsm1 ↦ ?_
    have hsm' : kickTime T eps m < s := by simpa only [Nat.add_sub_cancel] using hsm
    rw [← kickedGFISolutionOrd_eq_poly]
    exact kickedGFIOrd_genMomV_eq_solution_of_X_eq hk hμK hT he0 heT hs0 hsm' hsm1 hK hYi hYz
      hYc (hVd s ⟨max_lt hs0 hsm', hsm1⟩) hde
  · filter_upwards [hIoo, hY_int, hY_zero, hY_cont_m, hV_deriv_m, hV_left_m, heqX] with
      eps ⟨he0, heT⟩ hYi hYz hYc hVd hVl hde
    have hde_m := restrict_kickedImpulseDist_laplaceConv_preKick
      (hμK.memCnegOne_left.luchkoKernel (n := n)) hT he0 heT hYi hde
    rw [kickedGFISolutionOrd_eq_poly]
    refine eq_kickedPolyKernelSolution_at_preKick_of_Ioo hm hT heT hKr hVl
      fun s hs0 hsm hsm1 ↦ ?_
    rw [← kickedGFISolutionOrd_eq_poly]
    exact kickedGFIOrd_genMomV_eq_solution_of_X_eq hk hμK hT he0 heT hs0 hsm
      (by rwa [Nat.sub_add_cancel hm]) hK
      (by rw [Nat.sub_add_cancel hm]
          exact hYi.mono_set (Ioo_subset_Ioo_right (kickTime_le_succ T eps m hT)))
      hYz (by rwa [Nat.sub_add_cancel hm]) (hVd s ⟨max_lt hs0 hsm, hsm1⟩)
      (by rwa [Nat.sub_add_cancel hm])

/-! ### Polynomial-Plus-Kernel-Sum Pre-Kick Limits and Nonlocal Maps -/

/-- At $t = m T - \epsilon$, the $\epsilon$ inside the kernel argument of
`kickedPolyKernelSolution` cancels identically. -/
theorem kickedPolyKernelSolution_at_preKick (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W X : ℝ → ℝ) (eps : ℝ) (m : ℕ) :
    kickedPolyKernelSolution r init T lam G W X eps (m - 1) (kickTime T eps m) =
      (∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) (kickTime T eps m)) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          W (((m - j : ℕ) : ℝ) * T) * G (kickTime T eps j) (X (kickTime T eps j)) := by
  rw [kickedPolyKernelSolution_def]
  exact congrArg (_ + lam * T * ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [sub_kickTime_at_preKick ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le m 1))])
private lemma tendsto_kickedPolyKernelSolution_preKick {r : ℕ} {init : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hT : 0 < T)
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    Tendsto (fun eps ↦ kickedPolyKernelSolution r init T lam G W (X_eps eps) eps (m - 1)
        (kickTime T eps m)) (𝓝[>] 0)
      (𝓝 ((∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          W (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j))) := by
  have hmT_pos : 0 < (m : ℝ) * T := mul_pos (by exact_mod_cast (by omega : 0 < m)) hT
  simp_rw [kickedPolyKernelSolution_at_preKick]
  refine Tendsto.add (tendsto_sum_finset_ord _ fun j _ ↦ tendsto_const_nhds.mul
      (((contDiffOn_powerKernel_Ioi ((j + 1 : ℕ) : ℝ)).continuousOn.continuousAt
        (Ioi_mem_nhds hmT_pos)).tendsto.comp (tendsto_kickTime_nhdsGT_ord T m)))
    (tendsto_const_nhds.mul (tendsto_sum_finset_ord _ fun j hj ↦ tendsto_const_nhds.mul
      ((hG j hj).tendsto.comp ((tendsto_kickTime_nhdsGT_ord T j).prodMk_nhds (hlim_Xj j hj)))))
private lemma tendsto_kickedPolyKernelSolution_zero_init_preKick {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {j : ℕ}
    (hj : 1 ≤ j) (hT : 0 < T) (hG : Continuous (uncurry G))
    (hlim : ∀ i ∈ Finset.Icc 1 (j - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps i)) (𝓝[>] 0) (𝓝 (X_seq i))) :
    Tendsto (fun eps ↦ kickedRLSolution T lam G W (X_eps eps) eps (j - 1) (kickTime T eps j))
      (𝓝[>] 0) (𝓝 (lam * T * ∑ i ∈ Finset.Icc 1 (j - 1),
        W (((j - i : ℕ) : ℝ) * T) * G ((i : ℝ) * T) (X_seq i))) := by
  have htend := tendsto_kickedPolyKernelSolution_preKick (r := 0) (init := fun _ ↦ 0)
    (lam := lam) (G := G) (W := W) (X_eps := X_eps) (X_seq := X_seq) hj hT hlim
    fun _ _ ↦ hG.continuousAt
  simpa only [kickedPolyKernelSolution_zero_init, Finset.range_zero, Finset.sum_empty, zero_add]
    using htend
private lemma polyKernelSum_succ_eq {r : ℕ} {init : ℕ → ℝ} {T lam : ℝ} {G : ℝ → ℝ → ℝ}
    {W : ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) * T)) +
      lam * T * ∑ j ∈ Finset.Icc 1 m,
        W (((m + 1 - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j) =
    ((∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) +
      lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        W (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j)) +
      (∑ j ∈ Finset.range r, init j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
      lam * T * W T * G ((m : ℝ) * T) (X_seq m) +
      lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        omegaKernel W T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  have hpoly :
      (∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) (((m + 1 : ℕ) : ℝ) * T)) -
        (∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) =
      ∑ j ∈ Finset.range r, init j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [omegaKernel_nat, mul_sub]
  have hdiff := sum_Icc_succ_sub_sum_Icc (T := T) (lam := lam) G W X_seq hm
  have hsum : (∑ j ∈ Finset.Icc 1 (m - 1),
      (W (((m + 1 - j : ℕ) : ℝ) * T) - W (((m - j : ℕ) : ℝ) * T)) * G ((j : ℝ) * T) (X_seq j)) =
      ∑ j ∈ Finset.Icc 1 (m - 1), omegaKernel W T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [omegaKernel_nat_sub W T ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le m 1))]
  rw [hsum] at hdiff; linarith
/-- Pre-kick discrete convolution representation for `kickedPolyKernelSolution` as
$\epsilon \to 0^+$ ($m \ge 1$, $T > 0$). -/
theorem kickedPolyKernel_limit_eq {r : ℕ} {init : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {Y_eps X_eps : ℝ → ℝ → ℝ} {Y_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Y_eps eps (kickTime T eps m) =
      kickedPolyKernelSolution r init T lam G W (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Ym : Tendsto (fun eps ↦ Y_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (Y_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    Y_seq m =
      (∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          W (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j) :=
  tendsto_nhds_unique hlim_Ym
    ((tendsto_kickedPolyKernelSolution_preKick hm hT hlim_Xj hG).congr'
      (heq.mono fun _ h ↦ h.symm))
/-- **Nonlocal discrete mapping for `kickedPolyKernelSolution`** ($m \ge 1$, $T > 0$). -/
theorem kickedPolyKernel_nonlocalMap {r : ℕ} {init : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {Y_eps X_eps : ℝ → ℝ → ℝ} {Y_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Y_eps eps (kickTime T eps (m + 1)) =
      kickedPolyKernelSolution r init T lam G W (X_eps eps) eps m (kickTime T eps (m + 1)))
    (heq_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), Y_eps eps (kickTime T eps m) =
      kickedPolyKernelSolution r init T lam G W (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Y : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ Y_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (Y_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    Y_seq (m + 1) =
      Y_seq m +
        (∑ j ∈ Finset.range r, init j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
        lam * T * W T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel W T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  have h1 := kickedPolyKernel_limit_eq (m := m + 1) (by omega) hT heq_succ
    (hlim_Y (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hlim_X hG
  have h2 := kickedPolyKernel_limit_eq (m := m) hm hT heq_m
    (hlim_Y m (Finset.mem_Icc.mpr ⟨hm, Nat.le_succ m⟩))
    (fun j hj ↦ hlim_X j (mem_Icc_trans (Nat.sub_le m 1) hj))
    (fun j hj ↦ hG j (mem_Icc_trans (Nat.sub_le m 1) hj))
  rw [Nat.add_sub_cancel] at h1; rw [h1, polyKernelSum_succ_eq hm, ← h2]

/-! ### Arbitrary-Order Kicked Riemann–Liouville GFD Nonlocal Maps -/

/-- Pre-kick discrete convolution representation for $X_m$ under the $n$-th order kicked
Riemann–Liouville GFD equation. -/
theorem kickedRLOrd_limit_eq {T lam : ℝ} {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ}
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ), X_eps eps (kickTime T eps m) =
      kickedRLSolution T lam G M (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_m : Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m)))
    (hlim_j : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    X_seq m = lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
      M (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j) :=
  kickedRL_limit_eq heq hlim_m hlim_j hG
/-- Pre-kick discrete convolution representation for the generalized Riemann–Liouville momentum
$P_{k, m}$ ($1 \le k < n$, $m \ge 1$, $T > 0$). -/
theorem kickedRLOrd_momP_limit_eq {n k : ℕ} {initP : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {P_eps X_eps : ℝ → ℝ → ℝ} {P_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      P_eps eps (kickTime T eps m) = kickedPolyKernelSolution (n - k) initP T lam G
        (powerKernel ((n - k : ℕ) : ℝ)) (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Pm : Tendsto (fun eps ↦ P_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (P_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    P_seq m =
      (∑ j ∈ Finset.range (n - k), initP j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          powerKernel ((n - k : ℕ) : ℝ) (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j) :=
  kickedPolyKernel_limit_eq hm hT heq hlim_Pm hlim_Xj hG
/-- **Nonlocal discrete mapping for $X_{m+1}$ under the $n$-th order kicked Riemann–Liouville GFD
equation** ($m \ge 1$). -/
theorem kickedRLOrd_nonlocalMap {T lam : ℝ} {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), X_eps eps (kickTime T eps (m + 1)) =
      kickedRLSolution T lam G M (X_eps eps) eps m (kickTime T eps (m + 1)))
    (heq_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), X_eps eps (kickTime T eps m) =
      kickedRLSolution T lam G M (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    X_seq (m + 1) =
      X_seq m + lam * T * M T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  rw [kickedRL_nonlocalMap hm heq_succ heq_m hlim hG]; congr 2
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [omegaKernel_nat_sub M T ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le m 1))]
/-- **Nonlocal discrete mapping for the generalized Riemann–Liouville momentum $P_{k, m+1}$**
($1 \le k < n$, $m \ge 1$, $T > 0$). -/
theorem kickedRLOrd_momP_nonlocalMap {n k : ℕ} {initP : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {P_eps X_eps : ℝ → ℝ → ℝ} {P_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      P_eps eps (kickTime T eps (m + 1)) = kickedPolyKernelSolution (n - k) initP T lam G
        (powerKernel ((n - k : ℕ) : ℝ)) (X_eps eps) eps m (kickTime T eps (m + 1)))
    (heq_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      P_eps eps (kickTime T eps m) = kickedPolyKernelSolution (n - k) initP T lam G
        (powerKernel ((n - k : ℕ) : ℝ)) (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_P : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ P_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (P_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    P_seq (m + 1) =
      P_seq m +
        (∑ j ∈ Finset.range (n - k),
          initP j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
        lam * T * powerKernel ((n - k : ℕ) : ℝ) T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel (powerKernel ((n - k : ℕ) : ℝ)) T ((m - j : ℕ) : ℝ) *
            G ((j : ℝ) * T) (X_seq j) :=
  kickedPolyKernel_nonlocalMap hm hT heq_succ heq_m hlim_P hlim_X hG
/-- **End-to-end equation-to-nonlocal-map theorem for $X_{m+1}$ under the $n$-th order kicked
Riemann–Liouville GFD equation** from $(M, K) \in \mathcal{L}_{n, 0}$ and
$\partial_t^n (K * X_\epsilon) = \mathrm{kickedImpulseDist}$ as $\epsilon \to 0^+$. -/
theorem kickedRLOrd_nonlocalMap_of_eq {n : ℕ} {M K : ℝ → ℝ} {T lam : ℝ} {G : ℝ → ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ} (hMK : IsLuchkoPair n M K) (hT : 0 < T)
    (hm : 1 ≤ m)
    (hX_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ), IntegrableOn (X_eps eps) (Ioo 0 (kickTime T eps (m + 1))))
    (hX_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ laplaceConv K (X_eps eps) t / t ^ (n - 1)) (𝓝[>] 0) (𝓝 0))
    (hX_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (X_eps eps) (Ioc (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hX_cont_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (X_eps eps) (Ioc (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
            (laplaceConv K (X_eps eps)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (m + 1)) T lam G (X_eps eps) eps)
    (hlim : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    X_seq (m + 1) =
      X_seq m + lam * T * M T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  have hIoo := Ioo_mem_nhdsGT hT
  refine kickedRLOrd_nonlocalMap hm ?_ ?_ hlim hG
  · filter_upwards [hIoo, hX_int, hX_zero, hX_cont_succ, heq] with
      eps ⟨he0, heT⟩ hXi hXz hXc hde
    exact kickedRLOrd_eq_solution hMK hT he0 heT (kickTime_pos_of_le (by omega) hT heT)
      (kickTime_lt_succ T eps m hT) le_rfl hXi hXz hXc hde
  · filter_upwards [hIoo, hX_int, hX_zero, hX_cont_m, heq] with
      eps ⟨he0, heT⟩ hXi hXz hXc hde
    exact kickedRLOrd_eq_solution hMK hT he0 heT (kickTime_pos_of_le hm hT heT)
      (pred_kickTime_lt_self hm hT) (by rw [Nat.sub_add_cancel hm])
      (hXi.mono_set (Ioo_subset_Ioo_right (kickTime_le_succ T eps m hT))) hXz hXc
      (restrict_kickedImpulseDist_laplaceConv_preKick hMK.memCnegOne_right hT he0 heT hXi hde)
/-- **End-to-end equation-to-nonlocal-map theorem for $P_{k, m+1}$** ($k < n$) from
$\partial_t^{n - k} P_{k, \epsilon} = \mathrm{kickedImpulseDist}$ on
$\mathcal{D}'((0, (m + 1) T - \epsilon), \mathbb{R})$ as $\epsilon \to 0^+$. -/
theorem kickedRLOrd_momP_nonlocalMap_of_eq {n k : ℕ} {initP : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {P_eps X_eps : ℝ → ℝ → ℝ} {P_seq X_seq : ℕ → ℝ} {m : ℕ}
    (hk : k < n) (hT : 0 < T) (hm : 1 ≤ m)
    (hP_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ), IntegrableOn (P_eps eps) (Ioo 0 (kickTime T eps (m + 1))))
    (hP_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ (P_eps eps t - initPoly (n - k) initP t) / t ^ (n - k - 1)) (𝓝[>] 0) (𝓝 0))
    (hP_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (P_eps eps) (Ioc (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hP_cont_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (P_eps eps) (Ioc (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n - k]
          (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1))) (P_eps eps) volume ⊤) =
        kickedImpulseDist (kickTime T eps (m + 1)) T lam G (X_eps eps) eps)
    (hlim_P : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ P_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (P_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    P_seq (m + 1) =
      P_seq m +
        (∑ j ∈ Finset.range (n - k),
          initP j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
        lam * T * powerKernel ((n - k : ℕ) : ℝ) T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel (powerKernel ((n - k : ℕ) : ℝ)) T ((m - j : ℕ) : ℝ) *
            G ((j : ℝ) * T) (X_seq j) := by
  have hIoo := Ioo_mem_nhdsGT hT
  refine kickedRLOrd_momP_nonlocalMap hm hT ?_ ?_ hlim_P hlim_X hG
  · filter_upwards [hIoo, hP_int, hP_zero, hP_cont_succ, heq] with
      eps ⟨he0, heT⟩ hPi hPz hPc hde
    exact kickedRLOrd_momP_eq_solution hk hT he0 heT (kickTime_pos_of_le (by omega) hT heT)
      (kickTime_lt_succ T eps m hT) le_rfl hPi hPz hPc hde
  · filter_upwards [hIoo, hP_int, hP_zero, hP_cont_m, heq] with
      eps ⟨he0, heT⟩ hPi hPz hPc hde
    exact kickedRLOrd_momP_eq_solution hk hT he0 heT (kickTime_pos_of_le hm hT heT)
      (pred_kickTime_lt_self hm hT) (by rw [Nat.sub_add_cancel hm])
      (hPi.mono_set (Ioo_subset_Ioo_right (kickTime_le_succ T eps m hT))) hPz hPc
      (restrict_kickedImpulseDist_preKick hT he0 hPi.locallyIntegrableOn hde)
/-- **End-to-end equation-to-nonlocal-map theorem for $P_{k, m+1}$ directly from the $n$-th order
Riemann–Liouville $X$-equation** ($1 \le k < n$, $K \in C_{-1}(0, \infty)$). -/
theorem kickedRLOrd_genMomP_nonlocalMap_of_X_eq {n k : ℕ} {K : ℝ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {X_eps : ℝ → ℝ → ℝ} {P_seq X_seq : ℕ → ℝ} {m : ℕ}
    (hk1 : 1 ≤ k) (hk : k < n) (hK : MemCnegOne K) (hT : 0 < T) (hm : 1 ≤ m)
    (hX_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ), IntegrableOn (X_eps eps) (Ioo 0 (kickTime T eps (m + 1))))
    (hX_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ laplaceConv K (X_eps eps) t / t ^ (n - 1)) (𝓝[>] 0) (𝓝 0))
    (hKX_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ContinuousOn (laplaceConv K (X_eps eps))
      (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hKX_cont_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ContinuousOn (laplaceConv K (X_eps eps))
      (Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (hP_left_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (genMomP k K (X_eps eps)) (Iio (kickTime T eps (m + 1)))
        (kickTime T eps (m + 1)))
    (hP_left_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (genMomP k K (X_eps eps)) (Iio (kickTime T eps m)) (kickTime T eps m))
    (heqX : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
            (laplaceConv K (X_eps eps)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (m + 1)) T lam G (X_eps eps) eps)
    (hlim_P : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ genMomP k K (X_eps eps) (kickTime T eps j)) (𝓝[>] 0) (𝓝 (P_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    P_seq (m + 1) =
      P_seq m + lam * T * powerKernel ((n - k : ℕ) : ℝ) T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel (powerKernel ((n - k : ℕ) : ℝ)) T ((m - j : ℕ) : ℝ) *
            G ((j : ℝ) * T) (X_seq j) := by
  have hIoo := Ioo_mem_nhdsGT hT
  have hW := (contDiffOn_powerKernel_Ioi ((n - k : ℕ) : ℝ)).continuousOn
  have hmap := kickedRLOrd_momP_nonlocalMap (n := n) (k := k) (initP := fun _ ↦ 0) (lam := lam)
    hm hT ?_ ?_ hlim_P hlim_X hG
  · simpa only [zero_mul, Finset.sum_const_zero, add_zero] using hmap
  · filter_upwards [hIoo, hX_int, hX_zero, hKX_cont_succ, hP_left_succ, heqX] with
      eps ⟨he0, heT⟩ hXi hXz hKXc hPl hde
    refine eq_kickedPolyKernelSolution_at_preKick_of_Ioo (by omega) hT heT hW hPl
      fun s hs0 hsm hsm1 ↦ ?_
    rw [kickedPolyKernelSolution_zero_init]
    exact kickedRLOrd_genMomP_eq_solution_of_X_eq hk1 hk hK hT he0 heT hs0
      (by simpa only [Nat.add_sub_cancel] using hsm) hsm1 hXi hXz hKXc hde
  · filter_upwards [hIoo, hX_int, hX_zero, hKX_cont_m, hP_left_m, heqX] with
      eps ⟨he0, heT⟩ hXi hXz hKXc hPl hde
    have hde_m := restrict_kickedImpulseDist_laplaceConv_preKick hK hT he0 heT hXi hde
    refine eq_kickedPolyKernelSolution_at_preKick_of_Ioo hm hT heT hW hPl
      fun s hs0 hsm hsm1 ↦ ?_
    rw [kickedPolyKernelSolution_zero_init]
    exact kickedRLOrd_genMomP_eq_solution_of_X_eq hk1 hk hK hT he0 heT hs0 hsm
      (by rwa [Nat.sub_add_cancel hm])
      (by rw [Nat.sub_add_cancel hm]
          exact hXi.mono_set (Ioo_subset_Ioo_right (kickTime_le_succ T eps m hT)))
      hXz (by rwa [Nat.sub_add_cancel hm]) (by rwa [Nat.sub_add_cancel hm])

/-! ### Arbitrary-Order Kicked Caputo GFD Nonlocal Maps and Statement Counterexamples -/

/-- Pre-kick discrete convolution representation for $X_m$ under the $n$-th order kicked Caputo
GFD equation ($m \ge 1$, $T > 0$). -/
theorem kickedCaputoOrd_limit_eq {n : ℕ} {initX : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ), X_eps eps (kickTime T eps m) =
      kickedPolyKernelSolution n initX T lam G M (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Xm : Tendsto (fun eps ↦ X_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (X_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    X_seq m =
      (∑ j ∈ Finset.range n, initX j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          M (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j) :=
  kickedPolyKernel_limit_eq hm hT heq hlim_Xm hlim_Xj hG
/-- Pre-kick discrete convolution representation for the generalized differential momentum
$P^*_{k, m}$ ($k < n$, $m \ge 1$, $T > 0$). -/
theorem kickedCaputoOrd_momPStar_limit_eq {n k : ℕ} {initPStar : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {PStar_eps X_eps : ℝ → ℝ → ℝ} {PStar_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      PStar_eps eps (kickTime T eps m) = kickedPolyKernelSolution (n - k) initPStar T lam G
        (luchkoKernel (n - k) μ) (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_Pm : Tendsto (fun eps ↦ PStar_eps eps (kickTime T eps m)) (𝓝[>] 0) (𝓝 (PStar_seq m)))
    (hlim_Xj : ∀ j ∈ Finset.Icc 1 (m - 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 (m - 1), ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    PStar_seq m =
      (∑ j ∈ Finset.range (n - k), initPStar j * powerKernel ((j + 1 : ℕ) : ℝ) ((m : ℝ) * T)) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          luchkoKernel (n - k) μ (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j) :=
  kickedPolyKernel_limit_eq hm hT heq hlim_Pm hlim_Xj hG
/-- **Repaired nonlocal discrete mapping for $X_{m+1}$ under the $n$-th order Caputo GFD
equation** ($m \ge 1$, $T > 0$). -/
theorem kickedCaputoOrd_nonlocalMap {n : ℕ} {initX : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ} {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), X_eps eps (kickTime T eps (m + 1)) =
      kickedPolyKernelSolution n initX T lam G M (X_eps eps) eps m (kickTime T eps (m + 1)))
    (heq_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), X_eps eps (kickTime T eps m) =
      kickedPolyKernelSolution n initX T lam G M (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_X : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    X_seq (m + 1) =
      X_seq m +
        (∑ j ∈ Finset.range n, initX j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
        lam * T * M T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) :=
  kickedPolyKernel_nonlocalMap hm hT heq_succ heq_m hlim_X
    (fun j hj ↦ hlim_X j (mem_Icc_trans (Nat.le_succ m) hj)) hG
/-- **Nonlocal discrete mapping for the generalized differential momentum $P^*_{k, m+1}$**
($k < n$, $m \ge 1$, $T > 0$). -/
theorem kickedCaputoOrd_momPStar_nonlocalMap {n k : ℕ} {initPStar : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {μ : ℝ → ℝ} {PStar_eps X_eps : ℝ → ℝ → ℝ} {PStar_seq X_seq : ℕ → ℝ}
    {m : ℕ} (hm : 1 ≤ m) (hT : 0 < T)
    (heq_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      PStar_eps eps (kickTime T eps (m + 1)) = kickedPolyKernelSolution (n - k) initPStar T lam G
        (luchkoKernel (n - k) μ) (X_eps eps) eps m (kickTime T eps (m + 1)))
    (heq_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      PStar_eps eps (kickTime T eps m) = kickedPolyKernelSolution (n - k) initPStar T lam G
        (luchkoKernel (n - k) μ) (X_eps eps) eps (m - 1) (kickTime T eps m))
    (hlim_P : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ PStar_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (PStar_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    PStar_seq (m + 1) =
      PStar_seq m +
        (∑ j ∈ Finset.range (n - k),
          initPStar j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
        lam * T * luchkoKernel (n - k) μ T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel (luchkoKernel (n - k) μ) T ((m - j : ℕ) : ℝ) *
            G ((j : ℝ) * T) (X_seq j) :=
  kickedPolyKernel_nonlocalMap hm hT heq_succ heq_m hlim_P hlim_X hG
/-- **End-to-end equation-to-nonlocal-map theorem for $X_{m+1}$ under the $n$-th order kicked
Caputo GFD equation** from $(M, K) \in \mathcal{L}_{n, 0}$ and $\partial_t^n (K * (X_\epsilon -
\mathrm{initPoly}\ n\ \mathrm{initX})) = \mathrm{kickedImpulseDist}$ as $\epsilon \to 0^+$. -/
theorem kickedCaputoOrd_nonlocalMap_of_eq {n : ℕ} {M K : ℝ → ℝ} {initX : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {X_eps : ℝ → ℝ → ℝ} {X_seq : ℕ → ℝ} {m : ℕ}
    (hMK : IsLuchkoPair n M K) (hT : 0 < T) (hm : 1 ≤ m)
    (hX_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ), IntegrableOn (X_eps eps) (Ioo 0 (kickTime T eps (m + 1))))
    (hX_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ laplaceConv K (fun τ ↦ X_eps eps τ - initPoly n initX τ) t / t ^ (n - 1))
        (𝓝[>] 0) (𝓝 0))
    (hX_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (X_eps eps) (Ioc (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hX_cont_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousOn (X_eps eps) (Ioc (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (heq : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
            (laplaceConv K (fun τ ↦ X_eps eps τ - initPoly n initX τ)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (m + 1)) T lam G (X_eps eps) eps)
    (hlim_X : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    X_seq (m + 1) =
      X_seq m +
        (∑ j ∈ Finset.range n, initX j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
        lam * T * M T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  have hIoo := Ioo_mem_nhdsGT hT
  refine kickedCaputoOrd_nonlocalMap hm hT ?_ ?_ hlim_X hG
  · filter_upwards [hIoo, hX_int, hX_zero, hX_cont_succ, heq] with
      eps ⟨he0, heT⟩ hXi hXz hXc hde
    exact kickedCaputoOrd_eq_solution hMK hT he0 heT (kickTime_pos_of_le (by omega) hT heT)
      (kickTime_lt_succ T eps m hT) le_rfl hXi hXz hXc hde
  · filter_upwards [hIoo, hX_int, hX_zero, hX_cont_m, heq] with
      eps ⟨he0, heT⟩ hXi hXz hXc hde
    exact kickedCaputoOrd_eq_solution hMK hT he0 heT (kickTime_pos_of_le hm hT heT)
      (pred_kickTime_lt_self hm hT) (by rw [Nat.sub_add_cancel hm])
      (hXi.mono_set (Ioo_subset_Ioo_right (kickTime_le_succ T eps m hT))) hXz hXc
      (restrict_kickedImpulseDist_laplaceConv_preKick hMK.memCnegOne_right hT he0 heT
        (hXi.sub (integrableOn_initPoly_Ioo n initX _)) hde)
/-- **End-to-end equation-to-nonlocal-map theorem for $P^*_{k, m+1}$ directly from the $n$-th order
Caputo $X$-equation** ($k < n$, $(\mu, K) \in \mathcal{S}_{-1}$). -/
theorem kickedCaputoOrd_genMomPStar_nonlocalMap_of_X_eq {n k : ℕ} {μ K : ℝ → ℝ}
    {initX : ℕ → ℝ} {T lam : ℝ} {G : ℝ → ℝ → ℝ}
    {X_eps : ℝ → ℝ → ℝ} {PStar_seq X_seq : ℕ → ℝ} {m : ℕ}
    (hk : k < n) (hμK : IsSoninPair μ K) (hT : 0 < T) (hm : 1 ≤ m)
    (hX_int : ∀ᶠ eps in 𝓝[>] (0 : ℝ), IntegrableOn (X_eps eps) (Ioo 0 (kickTime T eps (m + 1))))
    (hX_zero : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      Tendsto (fun t ↦ laplaceConv K (fun τ ↦ X_eps eps τ - initPoly n initX τ) t / t ^ (n - 1))
        (𝓝[>] 0) (𝓝 0))
    (hX_cont_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ContinuousOn (X_eps eps)
      (Ioo (max 0 (kickTime T eps m)) (kickTime T eps (m + 1))))
    (hX_cont_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ContinuousOn (X_eps eps)
      (Ioo (max 0 (kickTime T eps (m - 1))) (kickTime T eps m)))
    (hP_left_succ : ∀ᶠ eps in 𝓝[>] (0 : ℝ), ContinuousWithinAt (genMomPStar k (X_eps eps))
      (Iio (kickTime T eps (m + 1))) (kickTime T eps (m + 1)))
    (hP_left_m : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      ContinuousWithinAt (genMomPStar k (X_eps eps)) (Iio (kickTime T eps m)) (kickTime T eps m))
    (heqX : ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      (fun u : 𝓓'(openIoo 0 (kickTime T eps (m + 1)), ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 (kickTime T eps (m + 1)))
            (laplaceConv K (fun τ ↦ X_eps eps τ - initPoly n initX τ)) volume ⊤) =
        kickedImpulseDist (kickTime T eps (m + 1)) T lam G (X_eps eps) eps)
    (hlim_P : ∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ genMomPStar k (X_eps eps) (kickTime T eps j)) (𝓝[>] 0) (𝓝 (PStar_seq j)))
    (hlim_X : ∀ j ∈ Finset.Icc 1 m,
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j)))
    (hG : ∀ j ∈ Finset.Icc 1 m, ContinuousAt (uncurry G) ((j : ℝ) * T, X_seq j)) :
    PStar_seq (m + 1) =
      PStar_seq m +
        (∑ j ∈ Finset.range (n - k),
          initX (j + k) * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
        lam * T * luchkoKernel (n - k) μ T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel (luchkoKernel (n - k) μ) T ((m - j : ℕ) : ℝ) *
            G ((j : ℝ) * T) (X_seq j) := by
  have hIoo := Ioo_mem_nhdsGT hT
  have hW := (hμK.memCnegOne_left.luchkoKernel (n := n - k)).continuousOn_Ioi
  refine kickedCaputoOrd_momPStar_nonlocalMap (initPStar := fun j ↦ initX (j + k))
    hm hT ?_ ?_ hlim_P hlim_X hG
  · filter_upwards [hIoo, hX_int, hX_zero, hX_cont_succ, hP_left_succ, heqX] with
      eps ⟨he0, heT⟩ hXi hXz hXc hPl hde
    refine eq_kickedPolyKernelSolution_at_preKick_of_Ioo (by omega) hT heT hW hPl
      fun s hs0 hsm hsm1 ↦ ?_
    exact kickedCaputoOrd_genMomPStar_eq_solution_of_X_eq hk hμK hT he0 heT hs0
      (by simpa only [Nat.add_sub_cancel] using hsm) hsm1 hXi hXz hXc hde
  · filter_upwards [hIoo, hX_int, hX_zero, hX_cont_m, hP_left_m, heqX] with
      eps ⟨he0, heT⟩ hXi hXz hXc hPl hde
    have hde_m := restrict_kickedImpulseDist_laplaceConv_preKick hμK.memCnegOne_right hT he0 heT
      (hXi.sub (integrableOn_initPoly_Ioo n initX _)) hde
    refine eq_kickedPolyKernelSolution_at_preKick_of_Ioo hm hT heT hW hPl
      fun s hs0 hsm hsm1 ↦ ?_
    exact kickedCaputoOrd_genMomPStar_eq_solution_of_X_eq hk hμK hT he0 heT hs0 hsm
      (by rwa [Nat.sub_add_cancel hm])
      (by rw [Nat.sub_add_cancel hm]
          exact hXi.mono_set (Ioo_subset_Ioo_right (kickTime_le_succ T eps m hT)))
      hXz (by rwa [Nat.sub_add_cancel hm]) (by rwa [Nat.sub_add_cancel hm])
private lemma luchko_32_12 : IsLuchkoPair 2 (powerKernel (3 / 2)) (powerKernel (1 / 2)) := by
  simpa only [show ((2 : ℕ) : ℝ) - 1 + 1 / 2 = 3 / 2 by norm_num,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    isLuchkoPair_powerKernel (n := 2) (α := 1 / 2) (by omega) (by norm_num) (by norm_num)
private lemma sonin_12_12 : IsSoninPair (powerKernel (1 / 2)) (powerKernel (1 / 2)) := by
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
    isSoninPair_powerKernel (α := 1 / 2) (by norm_num) (by norm_num)
private lemma powerKernel_32_lt : powerKernel (3 / 2) 1 < powerKernel (3 / 2) 2 := by
  rw [powerKernel_def, powerKernel_def, show (3 / 2 - 1 : ℝ) = 1 / 2 by ring, Real.one_rpow]
  exact div_lt_div_of_pos_right (Real.one_lt_rpow one_lt_two (by norm_num))
    (Real.Gamma_pos_of_pos (by norm_num))
/-- **Counterexample to the printed $\mathcal{G}(T(m + 1), X_m)$ argument** on $(M, K) =
(h_{3/2}, h_{1/2}) \in \mathcal{L}_{2, 0}$ with $n = 2$, $m = 1$, $T = 1$, $\lambda = 1$,
$\mathcal{G}(t, x) = t$. -/
theorem not_kickedCaputoOrd_paper_eq_timeArg :
    ∃ (n : ℕ) (M K : ℝ → ℝ) (initX : ℕ → ℝ) (T lam : ℝ) (G : ℝ → ℝ → ℝ)
      (X_seq : ℕ → ℝ) (m : ℕ),
      2 ≤ n ∧ IsLuchkoPair n M K ∧ 0 < T ∧ 0 < lam ∧ 1 ≤ m ∧
      (∀ r ∈ Finset.Icc 1 (m + 1), X_seq r =
        (∑ j ∈ Finset.range n, initX j * powerKernel ((j + 1 : ℕ) : ℝ) ((r : ℝ) * T)) +
          lam * T * ∑ j ∈ Finset.Icc 1 (r - 1),
            M (((r - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j)) ∧
      X_seq (m + 1) ≠
        X_seq m +
          (∑ j ∈ Finset.range n, initX j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
          lam * T * M T * G (((m + 1 : ℕ) : ℝ) * T) (X_seq m) +
          lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
            omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  let M : ℝ → ℝ := powerKernel (3 / 2); let G : ℝ → ℝ → ℝ := fun t _ ↦ t
  let X_seq : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.Icc 1 (r - 1), M ((r - j : ℕ) : ℝ) * G (j : ℝ) 0
  refine ⟨2, M, powerKernel (1 / 2), fun _ ↦ 0, 1, 1, G, X_seq, 1, le_rfl, luchko_32_12,
    zero_lt_one, zero_lt_one, le_rfl, fun _ _ ↦ by simp [X_seq, G], fun h ↦ ?_⟩
  have hM1 : M 1 ≠ 0 := by
    dsimp [M]; rw [powerKernel_def, Real.one_rpow]
    exact div_ne_zero one_ne_zero (Real.Gamma_pos_of_pos (by norm_num)).ne'
  simp [X_seq, G] at h; exact hM1 (by linarith)
/-- **Counterexample to the printed upper summation limit $\sum_{j=1}^{n-1}$** on $(M, K) =
(h_{3/2}, h_{1/2}) \in \mathcal{L}_{2, 0}$ with $n = 2$, $m = 3$, $T = 1$, $\lambda = 1$,
$\mathcal{G}(t, x) = 1$. -/
theorem not_kickedCaputoOrd_paper_eq_sumLimit :
    ∃ (n : ℕ) (M K : ℝ → ℝ) (initX : ℕ → ℝ) (T lam : ℝ) (G : ℝ → ℝ → ℝ)
      (X_seq : ℕ → ℝ) (m : ℕ),
      2 ≤ n ∧ IsLuchkoPair n M K ∧ 0 < T ∧ 0 < lam ∧ 1 ≤ m ∧
      (∀ t₁ t₂ x, G t₁ x = G t₂ x) ∧
      (∀ r ∈ Finset.Icc 1 (m + 1), X_seq r =
        (∑ j ∈ Finset.range n, initX j * powerKernel ((j + 1 : ℕ) : ℝ) ((r : ℝ) * T)) +
          lam * T * ∑ j ∈ Finset.Icc 1 (r - 1),
            M (((r - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j)) ∧
      X_seq (m + 1) ≠
        X_seq m +
          (∑ j ∈ Finset.range n, initX j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
          lam * T * M T * G ((m : ℝ) * T) (X_seq m) +
          lam * T * ∑ j ∈ Finset.Icc 1 (n - 1),
            omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  let M : ℝ → ℝ := powerKernel (3 / 2); let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let X_seq : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.Icc 1 (r - 1), M ((r - j : ℕ) : ℝ)
  refine ⟨2, M, powerKernel (1 / 2), fun _ ↦ 0, 1, 1, G, X_seq, 3, le_rfl, luchko_32_12,
    zero_lt_one, zero_lt_one, by omega, fun _ _ _ ↦ rfl, fun _ _ ↦ by simp [X_seq, G],
    fun h ↦ ?_⟩
  have hX3 : X_seq 3 = M 2 + M 1 := by
    dsimp [X_seq]; rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]; norm_num
  have hX4 : X_seq 4 = M 3 + M 2 + M 1 := by
    dsimp [X_seq]; rw [show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]; norm_num; ring
  rw [hX3, hX4] at h
  simp only [zero_mul, Finset.sum_const_zero, add_zero, one_mul, mul_one, G,
    show (2 - 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.sum_singleton,
    show (3 - 1 : ℕ) = 2 by rfl, omegaKernel_def, Nat.cast_ofNat] at h
  norm_num at h; linarith [powerKernel_32_lt]
/-- **Counterexample to the printed kernel subscript $M_{n - k}$ in Eq. `\eqref{EQ-Th12-3a}`** on
$(\mu, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$ ($n = 2$, $k = 1$, $m = 2$, $T = 1$,
$\lambda = 1$, $\mathcal{G} = 1$). -/
theorem not_kickedCaputoOrd_paper_eq_kernelIdx :
    ∃ (n k : ℕ) (μ K : ℝ → ℝ) (initX : ℕ → ℝ) (T lam : ℝ) (G : ℝ → ℝ → ℝ)
      (X_seq : ℕ → ℝ) (m : ℕ),
      2 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 1 ∧ IsSoninPair μ K ∧ IsLuchkoPair n (luchkoKernel n μ) K ∧
      0 < T ∧ 0 < lam ∧ 1 ≤ m ∧
      (∀ r ∈ Finset.Icc 1 (m + 1), X_seq r =
        (∑ j ∈ Finset.range n, initX j * powerKernel ((j + 1 : ℕ) : ℝ) ((r : ℝ) * T)) +
          lam * T * ∑ j ∈ Finset.Icc 1 (r - 1),
            luchkoKernel n μ (((r - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (X_seq j)) ∧
      X_seq (m + 1) ≠
        X_seq m +
          (∑ j ∈ Finset.range n, initX j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
          lam * T * luchkoKernel n μ T * G ((m : ℝ) * T) (X_seq m) +
          lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
            omegaKernel (luchkoKernel (n - k) μ) T ((m - j : ℕ) : ℝ) *
              G ((j : ℝ) * T) (X_seq j) := by
  let μ : ℝ → ℝ := powerKernel (1 / 2); let M : ℝ → ℝ := powerKernel (3 / 2)
  let G : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let X_seq : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.Icc 1 (r - 1), M ((r - j : ℕ) : ℝ)
  have hl2 : ∀ t > 0, luchkoKernel 2 μ t = M t := fun t ht ↦ by
    rw [luchkoKernel_of_two_le le_rfl μ t]
    simpa only [μ, M, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
      laplaceConv_powerKernel_powerKernel (α := 1) (β := 1 / 2) zero_lt_one (by norm_num) ht
  refine ⟨2, 1, μ, μ, fun _ ↦ 0, 1, 1, G, X_seq, 2, le_rfl, le_rfl, by omega, sonin_12_12,
    isLuchkoPair_luchkoKernel (by omega) sonin_12_12, zero_lt_one, zero_lt_one, by omega,
    fun r _ ↦ by
      simp only [zero_mul, Finset.sum_const_zero, zero_add, one_mul, mul_one, G]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hl2 _ (by have := Finset.mem_Icc.mp hj; exact_mod_cast (by omega : 0 < r - j))],
    fun h ↦ ?_⟩
  have hX3 : X_seq 3 = M 2 + M 1 := by
    dsimp [X_seq]; rw [show Finset.Icc (1 : ℕ) 2 = {1, 2} by decide]; norm_num
  have hμ_lt : μ 2 < μ 1 := by
    dsimp [μ]; rw [powerKernel_def, powerKernel_def, show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by ring,
      Real.one_rpow, Real.rpow_neg zero_le_two]
    exact div_lt_div_of_pos_right (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two
      (by norm_num))) (Real.Gamma_pos_of_pos (by norm_num))
  rw [show X_seq 2 = M 1 by simp [X_seq], hX3, hl2 1 zero_lt_one] at h
  simp only [zero_mul, Finset.sum_const_zero, add_zero, one_mul, mul_one, G,
    show (2 - 1 : ℕ) = 1 by rfl, Finset.Icc_self, Finset.sum_singleton, luchkoKernel_one,
    Nat.cast_one, omegaKernel_def, one_add_one_eq_two] at h
  linarith [powerKernel_32_lt]
/-- **Counterexample to shifting the base case of $M_{n - k}$ from $M_1 = \mu$ to $M_0 = \mu$**:
on $(\mu, K) = (h_{1/2}, h_{1/2}) \in \mathcal{S}_{-1}$, $(h_1 * \mu, K) \notin \mathcal{L}_{1, 0}$.
-/
theorem not_isLuchkoPair_one_laplaceConv_one :
    let μ := powerKernel (1 / 2)
    let K := powerKernel (1 / 2)
    IsSoninPair μ K ∧ ¬ IsLuchkoPair 1 (laplaceConv (powerKernel 1) μ) K := by
  intro μ K; refine ⟨sonin_12_12, fun hluchko ↦ ?_⟩
  have heq := eq_of_isLuchkoPair_one sonin_12_12 hluchko (t := 1) zero_lt_one
  rw [show laplaceConv (powerKernel 1) μ 1 = powerKernel (3 / 2) 1 from by
      simpa only [μ, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] using
        laplaceConv_powerKernel_powerKernel (α := 1) (β := 1 / 2) zero_lt_one (by norm_num)
          zero_lt_one,
    powerKernel_def, powerKernel_def, show (3 / 2 - 1 : ℝ) = 1 / 2 by ring,
    show (1 / 2 - 1 : ℝ) = -(1 / 2) by ring, Real.one_rpow, Real.one_rpow,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num)] at heq
  have hG := (Real.Gamma_pos_of_pos (s := 1 / 2) (by norm_num)).ne'
  field_simp [hG] at heq; norm_num at heq

/-! ### Unconditional Forward Convergence and Nonlocal Maps (Theorems 10, 11b, and 12) -/

/-- Recursive limit sequence $X_m = \lim_{\epsilon \to 0^+} X_\epsilon(m T - \epsilon)$ for
arbitrary-order Caputo kicked trajectories with initial Taylor polynomial `initPoly r init`. -/
noncomputable def kickedPolyLimitSeq (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) : ℕ → ℝ
  | m => initPoly r init ((m : ℝ) * T) + lam * T * ∑ j ∈ (Finset.Icc 1 (m - 1)).attach,
      W (((m - j.1 : ℕ) : ℝ) * T) *
        G ((j.1 : ℝ) * T) (kickedPolyLimitSeq r init T lam G W j.1)
decreasing_by have hj := Finset.mem_Icc.mp j.2; omega
/-- Unfolding recurrence for `kickedPolyLimitSeq`. -/
theorem kickedPolyLimitSeq_apply (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (m : ℕ) :
    kickedPolyLimitSeq r init T lam G W m =
      initPoly r init ((m : ℝ) * T) + lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        W (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (kickedPolyLimitSeq r init T lam G W j) := by
  conv_lhs => rw [kickedPolyLimitSeq]
  rw [Finset.sum_attach (Finset.Icc 1 (m - 1)) fun j ↦
    W (((m - j : ℕ) : ℝ) * T) * G ((j : ℝ) * T) (kickedPolyLimitSeq r init T lam G W j)]
/-- When $T > 0$ and $\mathcal{G}$ is jointly continuous, `kickedPolyPreKickSeq` converges as
$\epsilon \to 0^+$ to `kickedPolyLimitSeq` at every index $m \ge 1$. -/
theorem tendsto_kickedPolyPreKickSeq {r : ℕ} {init : ℕ → ℝ} {T lam : ℝ} {G : ℝ → ℝ → ℝ}
    {W : ℝ → ℝ} (hT : 0 < T) (hG : Continuous (uncurry G)) {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun eps ↦ kickedPolyPreKickSeq r init T lam G W eps m) (𝓝[>] 0)
      (𝓝 (kickedPolyLimitSeq r init T lam G W m)) := by
  revert hm; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm; conv => arg 1; ext eps; rw [kickedPolyPreKickSeq_apply]
    rw [kickedPolyLimitSeq_apply]
    refine Tendsto.add (((contDiffOn_initPoly_Ioi r init).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (mul_pos (by exact_mod_cast (by omega : 0 < m)) hT))).tendsto.comp
        (tendsto_kickTime_nhdsGT_ord T m))
      (tendsto_const_nhds.mul (tendsto_sum_finset_ord (Finset.Icc 1 (m - 1)) fun j hj ↦
        tendsto_const_nhds.mul (hG.continuousAt.tendsto.comp
          ((tendsto_kickTime_nhdsGT_ord T j).prodMk_nhds
            (ih j (by have := Finset.mem_Icc.mp hj; omega) (Finset.mem_Icc.mp hj).1)))))
/-- **Unconditional pre-kick limit convergence of `causalPolyKickedTrajectory`** at $t = m T -
\epsilon$ ($m \ge 1$, $T > 0$) for jointly continuous $\mathcal{G}$. -/
theorem tendsto_causalPolyKickedTrajectory_kickTime {r : ℕ} {init : ℕ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {W : ℝ → ℝ} {m : ℕ} (hT : 0 < T) (hm : 1 ≤ m)
    (hG : Continuous (uncurry G)) :
    Tendsto (fun eps ↦ causalPolyKickedTrajectory r init T lam G W eps (kickTime T eps m))
      (𝓝[>] 0) (𝓝 (kickedPolyLimitSeq r init T lam G W m)) := by
  simp_rw [causalPolyKickedTrajectory_kickTime hT hm]; exact tendsto_kickedPolyPreKickSeq hT hG hm
/-- **Exact nonlocal discrete mapping for `kickedPolyLimitSeq`** ($m \ge 1$). -/
theorem kickedPolyLimitSeq_nonlocalMap (r : ℕ) (init : ℕ → ℝ) (T lam : ℝ)
    (G : ℝ → ℝ → ℝ) (W : ℝ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    kickedPolyLimitSeq r init T lam G W (m + 1) =
      kickedPolyLimitSeq r init T lam G W m +
        (∑ j ∈ Finset.range r, init j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
        lam * T * W T * G ((m : ℝ) * T) (kickedPolyLimitSeq r init T lam G W m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel W T ((m - j : ℕ) : ℝ) *
            G ((j : ℝ) * T) (kickedPolyLimitSeq r init T lam G W j) := by
  rw [kickedPolyLimitSeq_apply, Nat.add_sub_cancel, initPoly_def, polyKernelSum_succ_eq hm,
    ← initPoly_def, ← kickedPolyLimitSeq_apply]
/-- **Unconditional forward solvability, pre-kick convergence, and nonlocal mappings for Theorem 12
($X$ and $P^*_k$)** ($k < n$, $(\mu, K) \in \mathcal{S}_{-1}$, $T > 0$, $m \ge 1$). -/
theorem causalPolyKickedTrajectory_nonlocalMap {n k : ℕ} {initX : ℕ → ℝ} {μ K : ℝ → ℝ}
    {T lam : ℝ} {G : ℝ → ℝ → ℝ} {m : ℕ} (hk : k < n) (hμK : IsSoninPair μ K)
    (hT : 0 < T) (hm : 1 ≤ m) (hG : Continuous (uncurry G)) :
    let M := luchkoKernel n μ
    let X_eps := fun eps ↦ causalPolyKickedTrajectory n initX T lam G M eps
    let X_seq := kickedPolyLimitSeq n initX T lam G M
    let PStar_pre : ℝ → ℕ → ℝ := fun eps j ↦ kickedPolyKernelSolution (n - k)
      (fun i ↦ initX (i + k)) T lam G (luchkoKernel (n - k) μ) (X_eps eps) eps (j - 1)
      (kickTime T eps j)
    let PStar_seq : ℕ → ℝ := fun j ↦
      (∑ i ∈ Finset.range (n - k), initX (i + k) * powerKernel ((i + 1 : ℕ) : ℝ) ((j : ℝ) * T)) +
      lam * T * ∑ i ∈ Finset.Icc 1 (j - 1),
        luchkoKernel (n - k) μ (((j - i : ℕ) : ℝ) * T) * G ((i : ℝ) * T) (X_seq i)
    (∀ (eps : ℝ) (r : ℕ) (s : ℝ), 0 < eps → eps < T → s ≤ kickTime T eps (r + 1) →
      (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 s)
            (laplaceConv K (fun τ ↦ X_eps eps τ - initPoly n initX τ)) volume ⊤) =
        kickedImpulseDist s T lam G (X_eps eps) eps) ∧
    (∀ (eps : ℝ) (r : ℕ) (t : ℝ), 0 < t → t ∈ Ioo (kickTime T eps r) (kickTime T eps (r + 1)) →
      X_eps eps t = kickedPolyKernelSolution n initX T lam G M (X_eps eps) eps r t ∧
        genMomPStar k (X_eps eps) t = kickedPolyKernelSolution (n - k) (fun i ↦ initX (i + k))
          T lam G (luchkoKernel (n - k) μ) (X_eps eps) eps r t) ∧
    (∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j))) ∧
    (∀ (eps : ℝ) (j : ℕ), 0 < eps → eps < T → 1 ≤ j →
      Tendsto (genMomPStar k (X_eps eps)) (𝓝[<] (kickTime T eps j)) (𝓝 (PStar_pre eps j))) ∧
    (∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ PStar_pre eps j) (𝓝[>] 0) (𝓝 (PStar_seq j))) ∧
    X_seq (m + 1) = X_seq m +
      (∑ j ∈ Finset.range n, initX j * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
      lam * T * M T * G ((m : ℝ) * T) (X_seq m) + lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) ∧
    PStar_seq (m + 1) = PStar_seq m + (∑ j ∈ Finset.range (n - k),
        initX (j + k) * omegaKernel (powerKernel ((j + 1 : ℕ) : ℝ)) T (m : ℝ)) +
      lam * T * luchkoKernel (n - k) μ T * G ((m : ℝ) * T) (X_seq m) +
      lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        omegaKernel (luchkoKernel (n - k) μ) T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  intro M X_eps X_seq PStar_pre PStar_seq
  have hMK := isLuchkoPair_luchkoKernel (by omega : 1 ≤ n) hμK
  refine ⟨fun eps r s he0 heT hsm1 ↦
      iteratedLineDerivOp_ofFun_laplaceConv_causalPolyKickedTrajectory_sub hMK hT he0 heT hsm1,
    fun eps r t ht0 ht ↦ ⟨causalPolyKickedTrajectory_eq_kickedPolyKernelSolution hT ht.1 ht.2.le,
      genMomPStar_causalPolyKickedTrajectory_eq hk hμK.memCnegOne_left hT ht0 ht.1 ht.2⟩,
    fun j hj ↦ tendsto_causalPolyKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hj).1 hG,
    fun eps j _ heT hj ↦ tendsto_nhdsLT_kickedPolyKernelSolution hj hT heT
      (hμK.memCnegOne_left.luchkoKernel (n := n - k)).continuousOn_Ioi fun s hs0 hsm hsm1 ↦
      genMomPStar_causalPolyKickedTrajectory_eq hk hμK.memCnegOne_left hT hs0 hsm
        (by rwa [Nat.sub_add_cancel hj]),
    fun j hj ↦ tendsto_kickedPolyKernelSolution_preKick (Finset.mem_Icc.mp hj).1 hT
      (fun i hi ↦ tendsto_causalPolyKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hi).1 hG)
      fun _ _ ↦ hG.continuousAt,
    kickedPolyLimitSeq_nonlocalMap n initX T lam G M hm, ?_⟩
  dsimp only [PStar_seq]; rw [Nat.add_sub_cancel]; exact polyKernelSum_succ_eq hm
/-- **Unconditional forward solvability, pre-kick convergence, and $\Omega^{(n)}_{(K)}$ nonlocal
discrete mapping for Theorem 10 ($X$)** ($(M, K) \in \mathcal{L}_{n, 0}$, $K \in C^n(0, \infty)$).
-/
theorem causalKickedGFIOrd_nonlocalMap {n : ℕ} {M K : ℝ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {m : ℕ} (hMK : IsLuchkoPair n M K)
    (hK : ∀ u > 0, ContDiffAt ℝ n K u) (hT : 0 < T) (hm : 1 ≤ m)
    (hG : Continuous (uncurry G)) :
    let X_eps := fun eps ↦ causalKickedTrajectory 0 T lam G (iteratedDeriv n K) eps
    let Y_eps := fun eps ↦ causalKickedPrimitive T lam G K (X_eps eps) eps
    let X_seq := kickedLimitSeq 0 T lam G (iteratedDeriv n K)
    (∀ (eps : ℝ) (r : ℕ) (s : ℝ), 0 < eps → eps < T → s ≤ kickTime T eps (r + 1) →
      (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 s) (laplaceConv M (Y_eps eps)) volume ⊤) =
        kickedImpulseDist s T lam G (X_eps eps) eps) ∧
    (∀ (eps : ℝ) (r : ℕ) (t : ℝ), t ∈ Ioo (kickTime T eps r) (kickTime T eps (r + 1)) →
      iteratedDeriv n (Y_eps eps) t = X_eps eps t ∧
        X_eps eps t = kickedGFISolutionOrd n T lam G K (X_eps eps) eps r t) ∧
    (∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j))) ∧
    X_seq (m + 1) =
      X_seq m + lam * T * iteratedDeriv n K T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernelIterDeriv n K T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  intro X_eps Y_eps X_seq
  refine ⟨fun eps r s he0 heT hsm1 ↦
      iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive_gfi hMK hT he0 heT hsm1,
    fun eps r t ht ↦ by
      have hY := iteratedDeriv_causalKickedPrimitive_gfi_eq (G := G) (lam := lam) hT hK ht.1 ht.2
      exact ⟨hY, hY.symm.trans (iteratedDeriv_causalKickedPrimitive_eq hT hK ht.1 ht.2)⟩,
    fun j hj ↦ tendsto_causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hj).1 hG, ?_⟩
  rw [show X_seq (m + 1) = _ from kickedLimitSeq_nonlocalMap 0 T lam G (iteratedDeriv n K) hm]
  congr 2; exact Finset.sum_congr rfl fun j hj ↦ by
    rw [omegaKernelIterDeriv_nat_sub hT (by have := (Finset.mem_Icc.mp hj).2; omega) hK]
/-- **Unconditional forward solvability, pre-kick convergence, and $\Omega^{(n - k)}_{(K)}$
nonlocal discrete mapping for Theorem 10 ($V_k$, $k < n$)**. -/
theorem causalKickedGFIOrd_momV_nonlocalMap {n k : ℕ} {μ K : ℝ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {m : ℕ} (hk : k < n) (hμK : IsSoninPair μ K)
    (hK : ∀ u > 0, ContDiffAt ℝ n K u) (hT : 0 < T) (hm : 1 ≤ m)
    (hG : Continuous (uncurry G)) :
    let M := luchkoKernel n μ
    let X_eps := fun eps ↦ causalKickedTrajectory 0 T lam G (iteratedDeriv n K) eps
    let Y_eps := fun eps ↦ causalKickedPrimitive T lam G K (X_eps eps) eps
    let V_eps := fun eps ↦ iteratedDeriv (n - k) (Y_eps eps)
    let X_seq := kickedLimitSeq 0 T lam G (iteratedDeriv n K)
    let V_pre : ℝ → ℕ → ℝ := fun eps j ↦
      kickedGFISolutionOrd (n - k) T lam G K (X_eps eps) eps (j - 1) (kickTime T eps j)
    let V_seq : ℕ → ℝ := fun j ↦ lam * T * ∑ i ∈ Finset.Icc 1 (j - 1),
      iteratedDeriv (n - k) K (((j - i : ℕ) : ℝ) * T) * G ((i : ℝ) * T) (X_seq i)
    (∀ (eps : ℝ) (r : ℕ) (s : ℝ), 0 < eps → eps < T → s ≤ kickTime T eps (r + 1) →
      (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 s) (laplaceConv M (Y_eps eps)) volume ⊤) =
        kickedImpulseDist s T lam G (X_eps eps) eps) ∧
    (∀ (eps : ℝ) (r : ℕ) (t : ℝ), t ∈ Ioo (kickTime T eps r) (kickTime T eps (r + 1)) →
      V_eps eps t = kickedGFISolutionOrd (n - k) T lam G K (X_eps eps) eps r t) ∧
    (∀ (eps : ℝ) (j : ℕ), 0 < eps → eps < T → 1 ≤ j →
      Tendsto (V_eps eps) (𝓝[<] (kickTime T eps j)) (𝓝 (V_pre eps j))) ∧
    (∀ j ∈ Finset.Icc 1 (m + 1), Tendsto (fun eps ↦ V_pre eps j) (𝓝[>] 0) (𝓝 (V_seq j))) ∧
    (∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j))) ∧
    V_seq (m + 1) = V_seq m + lam * T * iteratedDeriv (n - k) K T * G ((m : ℝ) * T) (X_seq m) +
      lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        omegaKernelIterDeriv (n - k) K T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) := by
  intro M X_eps Y_eps V_eps X_seq V_pre V_seq
  have hMK := isLuchkoPair_luchkoKernel (by omega : 1 ≤ n) hμK
  have hKnk : ∀ u > 0, ContDiffAt ℝ ((n - k : ℕ)) K u :=
    fun u hu ↦ (hK u hu).of_le (by exact_mod_cast Nat.sub_le n k)
  refine ⟨fun eps r s he0 heT hsm1 ↦
      iteratedLineDerivOp_ofFun_laplaceConv_causalKickedPrimitive_gfi hMK hT he0 heT hsm1,
    fun eps r t ht ↦ iteratedDeriv_causalKickedPrimitive_eq hT hKnk ht.1 ht.2,
    fun eps j _ heT hj ↦ ?_, fun j hj ↦ ?_,
    fun j hj ↦ tendsto_causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hj).1 hG,
    by dsimp only [V_seq]; rw [Nat.add_sub_cancel]
       linarith [gfi_sum_succ_eq (lam := lam) (G := G) (X_seq := X_seq) hm hT hKnk]⟩
  · dsimp only [V_pre]; rw [kickedGFISolutionOrd_eq_poly]
    refine tendsto_nhdsLT_kickedPolyKernelSolution hj hT heT
      (continuousOn_iteratedDeriv_Ioi_of_contDiffAt hKnk) fun s _ hsm hsm1 ↦ ?_
    rw [← kickedGFISolutionOrd_eq_poly]
    exact iteratedDeriv_causalKickedPrimitive_eq hT hKnk hsm (by rwa [Nat.sub_add_cancel hj])
  · dsimp only [V_pre, V_seq]
    simp_rw [kickedGFISolutionOrd_eq_poly, kickedPolyKernelSolution_zero_init]
    exact tendsto_kickedPolyKernelSolution_zero_init_preKick (Finset.mem_Icc.mp hj).1 hT hG
      fun i hi ↦ tendsto_causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hi).1 hG
/-- **Unconditional forward solvability, pre-kick convergence, and $\Omega_{(h_{n-k})}$ nonlocal
discrete mapping for Theorem 11b ($P_k$, $1 \le k < n$)**. -/
theorem causalKickedRLOrd_momP_nonlocalMap {n k : ℕ} {M K : ℝ → ℝ} {T lam : ℝ}
    {G : ℝ → ℝ → ℝ} {m : ℕ} (hMK : IsLuchkoPair n M K) (hk1 : 1 ≤ k) (hk : k < n)
    (hT : 0 < T) (hm : 1 ≤ m) (hG : Continuous (uncurry G)) :
    let X_eps := fun eps ↦ causalKickedTrajectory 0 T lam G M eps
    let P_eps := fun eps ↦ genMomP k K (X_eps eps)
    let X_seq := kickedLimitSeq 0 T lam G M
    let P_pre : ℝ → ℕ → ℝ := fun eps j ↦ kickedRLSolution T lam G
      (powerKernel ((n - k : ℕ) : ℝ)) (X_eps eps) eps (j - 1) (kickTime T eps j)
    let P_seq : ℕ → ℝ := fun j ↦ lam * T * ∑ i ∈ Finset.Icc 1 (j - 1),
      powerKernel ((n - k : ℕ) : ℝ) (((j - i : ℕ) : ℝ) * T) * G ((i : ℝ) * T) (X_seq i)
    (∀ (eps : ℝ) (r : ℕ) (s : ℝ), 0 < eps → eps < T → s ≤ kickTime T eps (r + 1) →
      (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n]
          (Distribution.ofFun (openIoo 0 s) (laplaceConv K (X_eps eps)) volume ⊤) =
        kickedImpulseDist s T lam G (X_eps eps) eps ∧
      (fun u : 𝓓'(openIoo 0 s, ℝ) ↦ ∂_{(1 : ℝ)} u)^[n - k]
          (Distribution.ofFun (openIoo 0 s) (P_eps eps) volume ⊤) =
        kickedImpulseDist s T lam G (X_eps eps) eps) ∧
    (∀ (eps : ℝ) (r : ℕ) (t : ℝ),
      0 < eps → eps < T → t ∈ Ioo (kickTime T eps r) (kickTime T eps (r + 1)) →
      X_eps eps t = kickedRLSolution T lam G M (X_eps eps) eps r t ∧ P_eps eps t =
        kickedRLSolution T lam G (powerKernel ((n - k : ℕ) : ℝ)) (X_eps eps) eps r t) ∧
    (∀ j ∈ Finset.Icc 1 (m + 1),
      Tendsto (fun eps ↦ X_eps eps (kickTime T eps j)) (𝓝[>] 0) (𝓝 (X_seq j))) ∧
    (∀ (eps : ℝ) (j : ℕ), 0 < eps → eps < T → 1 ≤ j →
      Tendsto (P_eps eps) (𝓝[<] (kickTime T eps j)) (𝓝 (P_pre eps j))) ∧
    (∀ j ∈ Finset.Icc 1 (m + 1), Tendsto (fun eps ↦ P_pre eps j) (𝓝[>] 0) (𝓝 (P_seq j))) ∧
    X_seq (m + 1) = X_seq m + lam * T * M T * G ((m : ℝ) * T) (X_seq m) +
      lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
        omegaKernel M T ((m - j : ℕ) : ℝ) * G ((j : ℝ) * T) (X_seq j) ∧
    P_seq (m + 1) =
      P_seq m + lam * T * powerKernel ((n - k : ℕ) : ℝ) T * G ((m : ℝ) * T) (X_seq m) +
        lam * T * ∑ j ∈ Finset.Icc 1 (m - 1),
          omegaKernel (powerKernel ((n - k : ℕ) : ℝ)) T ((m - j : ℕ) : ℝ) *
            G ((j : ℝ) * T) (X_seq j) := by
  intro X_eps P_eps X_seq P_pre P_seq
  refine ⟨fun eps r s he0 heT hsm1 ↦
      ⟨iteratedLineDerivOp_ofFun_laplaceConv_causalKickedTrajectory hMK hT he0 heT
          (by simpa only [kickTime_def] using hsm1),
        iteratedLineDerivOp_ofFun_genMomP_causalKickedTrajectory hMK hk1 hk hT he0 heT hsm1⟩,
    fun eps r t _ heT ht ↦ ⟨causalKickedTrajectory_zero_eq_kickedRLSolution hT
        (by simpa only [kickTime_def] using ht.1) (by simpa only [kickTime_def] using ht.2.le),
      genMomP_causalKickedTrajectory_eq hMK hk1 hk hT heT ht.1 ht.2⟩,
    fun j hj ↦ tendsto_causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hj).1 hG,
    fun eps j _ heT hj ↦ ?_,
    fun j hj ↦ tendsto_kickedPolyKernelSolution_zero_init_preKick (Finset.mem_Icc.mp hj).1 hT hG
      fun i hi ↦ tendsto_causalKickedTrajectory_kickTime hT (Finset.mem_Icc.mp hi).1 hG,
    ?_, ?_⟩
  · dsimp only [P_pre]; rw [← kickedPolyKernelSolution_zero_init (n - k)]
    refine tendsto_nhdsLT_kickedPolyKernelSolution hj hT heT
      (contDiffOn_powerKernel_Ioi ((n - k : ℕ) : ℝ)).continuousOn fun s _ hsm hsm1 ↦ ?_
    rw [kickedPolyKernelSolution_zero_init]
    exact genMomP_causalKickedTrajectory_eq hMK hk1 hk hT heT hsm (by rwa [Nat.sub_add_cancel hj])
  · rw [show X_seq (m + 1) = _ from kickedLimitSeq_nonlocalMap 0 T lam G M hm]; congr 2
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [omegaKernel_nat_sub M T ((Finset.mem_Icc.mp hj).2.trans (Nat.sub_le m 1))]
  · dsimp only [P_seq]; rw [Nat.add_sub_cancel]
    simpa only [zero_mul, Finset.sum_const_zero, zero_add, add_zero] using polyKernelSum_succ_eq
      (r := n - k) (init := fun _ ↦ 0) (T := T) (lam := lam) (G := G)
      (W := powerKernel ((n - k : ℕ) : ℝ)) (X_seq := X_seq) hm

end Papers.arxiv_2510_17806
