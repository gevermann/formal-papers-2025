module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fangzhao Zhang, Stephen Boyd, "Solving Large Multicommodity Network Flow Problems on GPUs",
arXiv:2501.17996 (dated 2025-04-03), https://arxiv.org/abs/2501.17996. Original paper copyright
(c) 2025 Fangzhao Zhang and Stephen Boyd, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 at
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.PrimalDual.OverrelaxedPdhg
public import Papers.arxiv_2501_17996.OptimalityResidual
public import Papers.arxiv_2501_17996.UtilityProx

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Primal-Dual Saddle Formulation, Over-Relaxed PDHG, and PDMCF Algorithm (arXiv:2501.17996)

Formalization of Section 2 and Appendix A of Fangzhao Zhang and Stephen Boyd, *Solving Large
Multicommodity Network Flow Problems on GPUs* (`arXiv:2501.17996`, dated 2025-04-03):

- **Section 2.1 (`\eqref{e-prob-FT}`, `\eqref{e-L}`, `L441–483`)**: Full Lagrangian
  `ℒ(T, F; Y) = (-U)(T) + ℐ(F) - Tr(Yᵀ(T + F Aᵀ))`, saddle-point equivalence with MCF
  optimality, and analytical minimization over `T` yielding the reduced Lagrangian
  `ℒ̂(F; Y) = -(-U)*(Y) + ℐ(F) - Tr(Yᵀ F Aᵀ)`.
- **Section 2.2 (`\eqref{e-pdhg-step}`, `L484–542`)**: Fixed-parameter over-relaxed PDHG updates,
  equivalence with `Optimization.overrelaxedPdhgIter`, convergence of `(F^{k-1/2}, Y^k)` to a
  saddle point and optimal flow `F★`, and convergence of the optimality residual
  `r(F^{k-1/2} + α Y^k A) → 0`.
- **Section 2.4 & Appendix A (`\eqref{e-primal_weight}`, `\eqref{e-eta}`, `L640–697`,
  `L1094–1113`)**: Adaptive step sizes `α^k = η / ω^k`, `β^k = η ω^k`, primal weight update
  `ω^{k+1} = (Δ_Y^{k+1} / Δ_F^{k+1})^θ (ω^k)^{1-θ}`, Laplacian spectral bound
  `λ_max(A Aᵀ) ≤ 2 d_max`, default `η = 1 / √(2 d_max)`, and convergence when adaptation freezes
  after a finite horizon.
- **Section 2.5 (`\label{pdhg-alg}`, `L698–795`)**: The `PDMCF` algorithm with cold start
  `F^{-1/2} = 0`, `Y^0 = I - 1 1ᵀ`, diagonal invariance `Y^k_{ii} = 0`, stopping criterion
  `r^k < n m ε`, and the Held–Wolfe–Crowder sorted-threshold simplex projection bridge.

## Main declarations

- **Saddle-point formulation**: `Papers.arxiv_2501_17996.mcfFeasibleIndicator`,
  `Papers.arxiv_2501_17996.mcfFullLagrangian`,
  `Papers.arxiv_2501_17996.IsMcfFullLagrangianSaddle`,
  `Papers.arxiv_2501_17996.isMcfPairOptimal_of_isMcfFullLagrangianSaddle`,
  `Papers.arxiv_2501_17996.exists_isMcfFullLagrangianSaddle_of_isMcfOptimal`,
  `Papers.arxiv_2501_17996.mcfReducedLagrangian`,
  `Papers.arxiv_2501_17996.mcfReducedLagrangian_eq_iInf_fullLagrangian`,
  `Papers.arxiv_2501_17996.IsMcfReducedLagrangianSaddle`,
  `Papers.arxiv_2501_17996.isMcfOptimal_of_isMcfReducedLagrangianSaddle`,
  `Papers.arxiv_2501_17996.exists_isMcfReducedLagrangianSaddle`.
- **Fixed-parameter over-relaxed PDHG & residual convergence**:
  `Papers.arxiv_2501_17996.proximalMap_mcfFeasibleIndicator_eq_mcfFlowProj`,
  `Papers.arxiv_2501_17996.pdmcfFixedHalfStep`, `Papers.arxiv_2501_17996.pdmcfFixedStep`,
  `Papers.arxiv_2501_17996.pdmcfFixedIter`,
  `Papers.arxiv_2501_17996.pdmcfFixedIter_eq_overrelaxedPdhgIter`,
  `Papers.arxiv_2501_17996.tendsto_pdmcfFixedIter`,
  `Papers.arxiv_2501_17996.tendsto_mcfOptResidual_pdmcfFixedIter`.
- **Adaptive step sizes, Laplacian bound, PDMCF algorithm & HWC bridge**:
  `Papers.arxiv_2501_17996.pdmcfStepSizes`,
  `Papers.arxiv_2501_17996.pdmcfPrimalWeightUpdate`,
  `Papers.arxiv_2501_17996.laplacian_quadForm_le_two_mul_maxDegree`,
  `Papers.arxiv_2501_17996.maxLapEigenvalue_le_two_mul_maxDegree`,
  `Papers.arxiv_2501_17996.pdmcfDefaultEta`,
  `Papers.arxiv_2501_17996.pdmcfDefaultEta_le_inv_opNorm`,
  `Papers.arxiv_2501_17996.PdmcfParams`, `Papers.arxiv_2501_17996.PdmcfState`,
  `Papers.arxiv_2501_17996.pdmcfAdaptiveStep`, `Papers.arxiv_2501_17996.pdmcfAdaptiveIter`,
  `Papers.arxiv_2501_17996.pdmcfAdaptiveIter_diag_zero`,
  `Papers.arxiv_2501_17996.tendsto_pdmcfAdaptiveIter_of_freeze`,
  `Papers.arxiv_2501_17996.pdmcfStoppingTest`,
  `Papers.arxiv_2501_17996.flowCol_mcfFlowProj_apply_eq_sorted`,
  `Papers.arxiv_2501_17996.bidirectedTwo_pdmcf_convergence_witness`.

## Source correspondence

Anchored to `flow_paper.tex` (`arXiv:2501.17996`, dated
2025-04-03):

- Section 2.1 (`\eqref{e-prob-FT}`, `\eqref{e-L}`, `L441–483`): `mcfFeasibleIndicator`,
  `mcfFullLagrangian`, `IsMcfFullLagrangianSaddle`,
  `isMcfPairOptimal_of_isMcfFullLagrangianSaddle`,
  `exists_isMcfFullLagrangianSaddle_of_isMcfOptimal`, `mcfReducedLagrangian`,
  `mcfReducedLagrangian_eq_iInf_fullLagrangian`, `isMcfOptimal_of_isMcfReducedLagrangianSaddle`.
- Section 2.2 (`\eqref{e-pdhg-step}`, `L484–542`): `pdmcfFixedHalfStep`, `pdmcfFixedStep`,
  `pdmcfFixedIter`, `tendsto_pdmcfFixedIter`, `tendsto_mcfOptResidual_pdmcfFixedIter`.
- Section 2.4 & Appendix A (`\eqref{e-primal_weight}`, `\eqref{e-eta}`, `L640–697`,
  `L1094–1113`): `pdmcfStepSizes`, `pdmcfPrimalWeightUpdate`,
  `laplacian_quadForm_le_two_mul_maxDegree`, `maxLapEigenvalue_le_two_mul_maxDegree`,
  `pdmcfDefaultEta`, `tendsto_pdmcfAdaptiveIter_of_freeze`.
- Section 2.5 (`\label{pdhg-alg}`, `L698–795`): `PdmcfParams`, `PdmcfState`, `pdmcfAdaptiveStep`,
  `pdmcfAdaptiveIter`, `pdmcfAdaptiveIter_diag_zero`, `pdmcfStoppingTest`,
  `flowCol_mcfFlowProj_apply_eq_sorted`.

## Formalization Notes

None (inherits the Section 1.1 Inada boundary condition documented in `McfExistence.lean` when
invoking existence of optimal flows).
-/

@[expose] public section

noncomputable section

open Filter Set Topology PaperLib
open scoped ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_17996

/-! ### Private utility-domain and subdifferential helpers -/

private lemma finset_sum_ereal_ne_bot {α : Type*} (s : Finset α) (f : α → EReal)
    (hf : ∀ a ∈ s, f a ≠ ⊥) : ∑ a ∈ s, f a ≠ ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_bot_iff.2 ⟨hf a (Finset.mem_cons_self _ _),
      ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb)⟩

private lemma uExtNeg_zero_eq_top_of_tendsto_atBot {g : ℝ → ℝ}
    (hinada : Tendsto g (𝓝[>] 0) atBot) : uExtNeg g 0 = ⊤ := by
  by_contra htop
  have hbot : uExtNeg g 0 ≠ ⊥ := uExtNeg_ne_bot g 0
  set M := (uExtNeg g 0).toReal
  have hev : ∀ᶠ t in 𝓝[>] 0, g t ≤ -M - 1 := tendsto_atBot.1 hinada (-M - 1)
  obtain ⟨t, htr, ht0⟩ := (hev.and eventually_mem_nhdsWithin).exists
  have hle : ((-g t : ℝ) : EReal) ≤ (M : EReal) := by
    rw [EReal.coe_toReal htop hbot, uExtNeg_zero]
    exact le_iSup (fun s : Ioi (0 : ℝ) ↦ ((-g s.1 : ℝ) : EReal)) ⟨t, ht0⟩
  rw [EReal.coe_le_coe_iff] at hle
  linarith

private lemma mcfExtNegUtility_of_mem_mcfTrafficDomain {V : Type*} [Fintype V] [DecidableEq V]
    (u : V → V → ℝ → ℝ) {T : EuclideanSpace ℝ (V × V)} (hT : T ∈ mcfTrafficDomain V) :
    mcfExtNegUtility u T = ((-mcfUtility u T : ℝ) : EReal) := by
  rw [mcfExtNegUtility_def, mcfUtility_def]
  have hterm : ∀ i j : V,
      (if i = j then (0 : EReal) else uExtNeg (u i j) (T (i, j))) =
        ((if i = j then (0 : ℝ) else -u i j (T (i, j)) : ℝ) : EReal) := fun i j ↦ by
    split_ifs with hij
    · simp
    · exact uExtNeg_of_pos (hT i j hij)
  simp_rw [hterm]
  have hcoe : ∀ (s : Finset V) (f : V → ℝ),
      (∑ x ∈ s, (f x : EReal)) = ((∑ x ∈ s, f x : ℝ) : EReal) := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_insert ha, ih, EReal.coe_add]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ ↦ hcoe Finset.univ _, hcoe Finset.univ _]
  refine congrArg (fun r : ℝ ↦ (r : EReal)) ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private lemma mem_mcfTrafficDomain_of_mcfExtNegUtility_ne_top {V : Type*} [Fintype V]
    [DecidableEq V] {u : V → V → ℝ → ℝ}
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot)
    {T : EuclideanSpace ℝ (V × V)} (hne : mcfExtNegUtility u T ≠ ⊤) :
    T ∈ mcfTrafficDomain V := by
  intro i j hij
  by_contra hle
  push Not at hle
  apply hne
  rw [mcfExtNegUtility_def]
  have hval : uExtNeg (u i j) (T (i, j)) = ⊤ := by
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact uExtNeg_of_neg hlt
    · rw [heq]; exact uExtNeg_zero_eq_top_of_tendsto_atBot (hu_inada i j hij)
  have hinner_top :
      (∑ j' : V, if i = j' then (0 : EReal) else uExtNeg (u i j') (T (i, j'))) = ⊤ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ite_eq_right hij, hval]
    exact EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ _ fun k _ ↦ by
      split_ifs
      · exact EReal.zero_ne_bot
      · exact uExtNeg_ne_bot _ _)
  rw [Fintype.sum_prod_type, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hinner_top]
  exact EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ _ fun k _ ↦
    finset_sum_ereal_ne_bot _ _ fun l _ ↦ by
      split_ifs
      · exact EReal.zero_ne_bot
      · exact uExtNeg_ne_bot _ _)

private lemma mcfTrafficNegGrad_mem_subdifferential_mcfExtNegUtility {V : Type*} [Fintype V]
    [DecidableEq V] {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {T : EuclideanSpace ℝ (V × V)} (hT : T ∈ mcfTrafficDomain V) :
    mcfTrafficNegGrad u T ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u) T := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨mcfExtNegUtility_ne_bot u T, ?_, fun T' ↦ ?_⟩
  · rw [mcfExtNegUtility_of_mem_mcfTrafficDomain u hT]; exact EReal.coe_ne_top _
  · rcases eq_or_ne (mcfExtNegUtility u T') ⊤ with htop | hne
    · rw [htop]; exact le_top
    · have hcoord : ∀ p : V × V,
          (if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T p)) +
            ((T' p - T p) * mcfTrafficNegGrad u T p : ℝ) ≤
          (if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T' p)) := fun p ↦ by
        by_cases hp : p.1 = p.2
        · have hp_eq : p = (p.1, p.1) := Prod.ext rfl hp.symm
          rw [ite_eq_left hp, ite_eq_left hp, hp_eq, mcfTrafficNegGrad_apply_self, mul_zero]; simp
        · rw [ite_eq_right hp, ite_eq_right hp]
          have hsub := mem_subdifferential_uExtNeg_of_hasDerivAt (hT p.1 p.2 hp)
            (hu_conc p.1 p.2 hp)
            ((hu_diff p.1 p.2 hp).differentiableAt (isOpen_Ioi.mem_nhds (hT p.1 p.2 hp))).hasDerivAt
          have hle := ((TauCeti.mem_subdifferential_iff (innerₗ ℝ)).1 hsub).2.2 (T' p)
          have hp_eq : p = (p.1, p.2) := rfl
          rw [hp_eq, mcfTrafficNegGrad_apply_ne u T hp]
          simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hle
          convert hle using 2
          exact congrArg (fun r : ℝ ↦ (r : EReal)) (by ring)
      have hT_dom : mcfExtNegUtility u T ≠ ⊤ := by
        rw [mcfExtNegUtility_of_mem_mcfTrafficDomain u hT]; exact EReal.coe_ne_top _
      have hterm_top₁ : ∀ p : V × V,
          (if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T p)) ≠ ⊤ := fun p ↦ by
        split_ifs with hp
        · exact EReal.coe_ne_top 0
        · rw [uExtNeg_of_pos (hT p.1 p.2 hp)]; exact EReal.coe_ne_top _
      have hterm_top₂ : ∀ p : V × V,
          (if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T' p)) ≠ ⊤ := fun p htop ↦ by
        apply hne
        rw [mcfExtNegUtility_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p), htop]
        exact EReal.top_add_of_ne_bot (finset_sum_ereal_ne_bot _ _ fun q _ ↦ by
          split_ifs
          · exact EReal.zero_ne_bot
          · exact uExtNeg_ne_bot _ _)
      have hterm_bot₁ : ∀ p : V × V,
          (if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T p)) ≠ ⊥ := fun p ↦ by
        split_ifs
        · exact EReal.zero_ne_bot
        · exact uExtNeg_ne_bot _ _
      have hterm_bot₂ : ∀ p : V × V,
          (if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T' p)) ≠ ⊥ := fun p ↦ by
        split_ifs
        · exact EReal.zero_ne_bot
        · exact uExtNeg_ne_bot _ _
      rw [← EReal.coe_toReal hT_dom (mcfExtNegUtility_ne_bot u T),
        ← EReal.coe_toReal hne (mcfExtNegUtility_ne_bot u T'), ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hsum_le := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ by
        have hp := hcoord p
        rw [← EReal.coe_toReal (hterm_top₁ p) (hterm_bot₁ p),
          ← EReal.coe_toReal (hterm_top₂ p) (hterm_bot₂ p), ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hp
        exact hp
      rw [Finset.sum_add_distrib] at hsum_le
      have hcoe : ∀ (s : Finset (V × V)) (f : V × V → EReal),
          (∀ x ∈ s, f x ≠ ⊤) → (∀ x ∈ s, f x ≠ ⊥) →
          ((∑ x ∈ s, (f x).toReal : ℝ) : EReal) = ∑ x ∈ s, f x := fun s f ht hb ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add,
            EReal.coe_toReal (ht a (Finset.mem_cons_self _ _)) (hb a (Finset.mem_cons_self _ _)),
            ih (fun x hx ↦ ht x (Finset.mem_cons_of_mem hx))
              (fun x hx ↦ hb x (Finset.mem_cons_of_mem hx))]
      have hs₁ : (∑ p : V × V,
          (if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T p)).toReal) =
          (mcfExtNegUtility u T).toReal := by
        rw [← EReal.coe_eq_coe_iff, EReal.coe_toReal hT_dom (mcfExtNegUtility_ne_bot u T),
          mcfExtNegUtility_def]
        have h1 := hcoe (Finset.univ : Finset (V × V))
          (fun p : V × V ↦ if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T p))
          (fun p _ ↦ hterm_top₁ p) (fun p _ ↦ hterm_bot₁ p)
        exact h1
      have hs₂ : (∑ p : V × V,
          (if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T' p)).toReal) =
          (mcfExtNegUtility u T').toReal := by
        rw [← EReal.coe_eq_coe_iff, EReal.coe_toReal hne (mcfExtNegUtility_ne_bot u T'),
          mcfExtNegUtility_def]
        have h2 := hcoe (Finset.univ : Finset (V × V))
          (fun p : V × V ↦ if p.1 = p.2 then (0 : EReal) else uExtNeg (u p.1 p.2) (T' p))
          (fun p _ ↦ hterm_top₂ p) (fun p _ ↦ hterm_bot₂ p)
        exact h2
      have hinner_eq : innerₗ (EuclideanSpace ℝ (V × V)) (T' - T) (mcfTrafficNegGrad u T) =
          ∑ p : V × V, (T' p - T p) * mcfTrafficNegGrad u T p := by
        simp only [innerₗ_apply_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
          conj_trivial]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hs₁, hs₂, ← hinner_eq] at hsum_le
      exact hsum_le

private lemma eq_mcfTrafficNegGrad_of_mem_subdifferential_mcfExtNegUtility {V : Type*} [Fintype V]
    [DecidableEq V] {u : V → V → ℝ → ℝ}
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {T : EuclideanSpace ℝ (V × V)} (hT : T ∈ mcfTrafficDomain V)
    {Y : EuclideanSpace ℝ (V × V)}
    (hY : Y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u) T) :
    Y = mcfTrafficNegGrad u T := by
  ext ⟨i, j⟩
  have hsub := (TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ (V × V)))).1 hY
  have hT_dom : mcfExtNegUtility u T ≠ ⊤ := by
    rw [mcfExtNegUtility_of_mem_mcfTrafficDomain u hT]; exact EReal.coe_ne_top _
  by_cases hij : i = j
  · subst hij
    rw [mcfTrafficNegGrad_apply_self]
    by_contra hne0
    let T' : EuclideanSpace ℝ (V × V) := WithLp.toLp 2 fun p ↦
      if p = (i, i) then T (i, i) + Y (i, i) else T p
    have hT'_dom : T' ∈ mcfTrafficDomain V := fun a b hab ↦ by
      have hp : (a, b) ≠ (i, i) := fun h ↦ hab ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
      simpa [T', hp] using hT a b hab
    have hU_eq : mcfExtNegUtility u T' = mcfExtNegUtility u T := by
      rw [mcfExtNegUtility_of_mem_mcfTrafficDomain u hT'_dom,
        mcfExtNegUtility_of_mem_mcfTrafficDomain u hT]
      change ((-∑ a : V, ∑ b : V, if a = b then (0 : ℝ) else u a b (T' (a, b)) : ℝ) : EReal) =
        ((-∑ a : V, ∑ b : V, if a = b then (0 : ℝ) else u a b (T (a, b)) : ℝ) : EReal)
      congr 2; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hab
      · rfl
      · have hp : (a, b) ≠ (i, i) := fun h ↦ hab ((Prod.mk.inj h).1.trans (Prod.mk.inj h).2.symm)
        simp [T', hp]
    have hle := hsub.2.2 T'
    rw [hU_eq, ← EReal.coe_toReal hT_dom (mcfExtNegUtility_ne_bot u T), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    have hinn : innerₗ (EuclideanSpace ℝ (V × V)) (T' - T) Y = Y (i, i) ^ 2 := by
      simp only [innerₗ_apply_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
        conj_trivial]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, i))]
      have hrest : ∑ p ∈ Finset.univ.erase (i, i), Y p * (T' p - T p) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by simp [T', Finset.ne_of_mem_erase hp]
      rw [hrest, add_zero]; simp [T', sq]
    rw [hinn] at hle
    nlinarith [sq_pos_of_ne_zero hne0]
  · rw [mcfTrafficNegGrad_apply_ne u T hij]
    have h1d : ∀ s : ℝ, 0 < s →
        -u i j (T (i, j)) + (s - T (i, j)) * Y (i, j) ≤ -u i j s := fun s hs ↦ by
      let T' : EuclideanSpace ℝ (V × V) := WithLp.toLp 2 fun p ↦ if p = (i, j) then s else T p
      have hT'_dom : T' ∈ mcfTrafficDomain V := fun a b hab ↦ by
        by_cases hp : (a, b) = (i, j)
        · simpa [T', hp] using hs
        · simpa [T', hp] using hT a b hab
      have hle := hsub.2.2 T'
      rw [mcfExtNegUtility_of_mem_mcfTrafficDomain u hT,
        mcfExtNegUtility_of_mem_mcfTrafficDomain u hT'_dom, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hle
      have hinn : innerₗ (EuclideanSpace ℝ (V × V)) (T' - T) Y = (s - T (i, j)) * Y (i, j) := by
        simp only [innerₗ_apply_apply, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
          conj_trivial]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (i, j))]
        have hrest : ∑ p ∈ Finset.univ.erase (i, j), Y p * (T' p - T p) = 0 :=
          Finset.sum_eq_zero fun p hp ↦ by simp [T', Finset.ne_of_mem_erase hp]
        rw [hrest, add_zero]; simp [T', mul_comm]
      have hU_diff : mcfUtility u T' - mcfUtility u T = u i j s - u i j (T (i, j)) := by
        simp only [mcfUtility_eq_sum_offDiag]
        have hij_mem : (i, j) ∈ (Finset.univ : Finset V).offDiag :=
          Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩
        rw [← Finset.add_sum_erase _ _ hij_mem, ← Finset.add_sum_erase _ _ hij_mem]
        have hrest : ∑ p ∈ (Finset.univ : Finset V).offDiag.erase (i, j), u p.1 p.2 (T' p) =
            ∑ p ∈ (Finset.univ : Finset V).offDiag.erase (i, j), u p.1 p.2 (T p) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [T', Finset.ne_of_mem_erase hp]
        rw [hrest]; simp [T']
      rw [hinn] at hle
      linarith
    have hs₀ : 0 < T (i, j) := hT i j hij
    have hderiv : HasDerivAt (u i j) (deriv (u i j) (T (i, j))) (T (i, j)) :=
      ((hu_diff i j hij).differentiableAt (isOpen_Ioi.mem_nhds hs₀)).hasDerivAt
    have hle_d : Y (i, j) ≤ -deriv (u i j) (T (i, j)) := by
      have hlim : Tendsto (fun t : ℝ ↦ -(u i j (T (i, j) + t) - u i j (T (i, j))) / t)
          (𝓝[>] 0) (𝓝 (-deriv (u i j) (T (i, j)))) := by
        have h1 := hderiv.tendsto_slope_zero.neg.mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
        refine h1.congr fun t ↦ ?_
        simp only [smul_eq_mul, div_eq_inv_mul]
        ring
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpos : 0 < T (i, j) + t := by linarith [show (0 : ℝ) < t from ht]
      have h0 := h1d (T (i, j) + t) hpos
      rw [add_sub_cancel_left, mul_comm] at h0
      rw [le_div_iff₀ ht]
      calc Y (i, j) * t
          = (-u i j (T (i, j)) + Y (i, j) * t) + u i j (T (i, j)) := by ring
        _ ≤ -u i j (T (i, j) + t) + u i j (T (i, j)) := add_le_add_left h0 _
        _ = -(u i j (T (i, j) + t) - u i j (T (i, j))) := by ring
    have hge : -deriv (u i j) (T (i, j)) ≤ Y (i, j) := by
      have hlim : Tendsto (fun t : ℝ ↦ (u i j (T (i, j) - t) - u i j (T (i, j))) / t)
          (𝓝[>] 0) (𝓝 (-deriv (u i j) (T (i, j)))) := by
        have hderiv' : HasDerivAt (u i j) (deriv (u i j) (T (i, j))) (T (i, j) - id 0) := by
          simpa using hderiv
        have hcomp : HasDerivAt (fun t : ℝ ↦ u i j (T (i, j) - t))
            (-deriv (u i j) (T (i, j))) 0 := by
          simpa [Function.comp_def] using
            hderiv'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_sub (T (i, j)))
        have h1 := hcomp.tendsto_slope_zero.mono_left
          (nhdsWithin_mono (0 : ℝ) (s := Ioi (0 : ℝ)) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)
        refine h1.congr fun t ↦ ?_
        simp only [smul_eq_mul, zero_add, sub_zero, div_eq_inv_mul]
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hs₀] with t ⟨ht0, hts⟩
      have h0 := h1d (T (i, j) - t) (by linarith)
      rw [sub_sub_cancel_left, neg_mul, mul_comm, ← sub_eq_add_neg] at h0
      rw [div_le_iff₀ ht0]
      calc u i j (T (i, j) - t) - u i j (T (i, j))
          = (-u i j (T (i, j)) - Y (i, j) * t) +
              (u i j (T (i, j) - t) + Y (i, j) * t) := by ring
        _ ≤ -u i j (T (i, j) - t) + (u i j (T (i, j) - t) + Y (i, j) * t) :=
            add_le_add_left h0 _
        _ = Y (i, j) * t := by ring
    exact le_antisymm hle_d hge

/-! ### 1. Primal-Dual Saddle-Point Formulation (`\eqref{e-prob-FT}`, `\eqref{e-L}`) -/

section SaddleFormulation

/-- Extended-real indicator function `ℐ` of the feasible flow set `ℱ` (`L443–445`). -/
def mcfFeasibleIndicator (V E : Type*) [Fintype V] (c : E → ℝ) :
    EuclideanSpace ℝ (V × E) → EReal :=
  TauCeti.erealIndicator (mcfFeasibleFlows V E c)

theorem mcfFeasibleIndicator_def (V E : Type*) [Fintype V] (c : E → ℝ) :
    mcfFeasibleIndicator V E c = TauCeti.erealIndicator (mcfFeasibleFlows V E c) := rfl

private lemma isProper_mcfFeasibleIndicator {V E : Type*} [Fintype V] {c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) : TauCeti.IsProper (mcfFeasibleIndicator V E c) :=
  TauCeti.isProper_erealIndicator_iff.2 (mcfFeasibleFlows_nonempty_iff.2 hc)

private lemma convex_epigraph_mcfFeasibleIndicator (V E : Type*) [Fintype V] (c : E → ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (V × E) × ℝ | mcfFeasibleIndicator V E c p.1 ≤ p.2} :=
  TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_mcfFeasibleFlows c)

private lemma lowerSemicontinuous_mcfFeasibleIndicator (V E : Type*) [Fintype V] (c : E → ℝ) :
    LowerSemicontinuous (mcfFeasibleIndicator V E c) :=
  TauCeti.lowerSemicontinuous_erealIndicator_iff.2 (isClosed_mcfFeasibleFlows c)

/-- Full primal-dual Lagrangian `ℒ(T, F; Y) = (-U)(T) + ℐ(F) - Tr(Yᵀ (T + F Aᵀ))` (`L458–460`),
written via `T + F Aᵀ = T - K(F)`. -/
def mcfFullLagrangian {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) (F : EuclideanSpace ℝ (V × E))
    (Y : EuclideanSpace ℝ (V × V)) : EReal :=
  mcfExtNegUtility u T + mcfFeasibleIndicator V E c F -
    ((inner ℝ Y (T - mcfFlowOp src tgt F) : ℝ) : EReal)

theorem mcfFullLagrangian_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (T : EuclideanSpace ℝ (V × V)) (F : EuclideanSpace ℝ (V × E))
    (Y : EuclideanSpace ℝ (V × V)) :
    mcfFullLagrangian src tgt c u T F Y =
      mcfExtNegUtility u T + mcfFeasibleIndicator V E c F -
        ((inner ℝ Y (T - mcfFlowOp src tgt F) : ℝ) : EReal) := rfl

/-- Saddle-point predicate for the full Lagrangian `ℒ(T, F; Y)` (`L464–467`). -/
def IsMcfFullLagrangianSaddle {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (TStar : EuclideanSpace ℝ (V × V)) (FStar : EuclideanSpace ℝ (V × E))
    (YStar : EuclideanSpace ℝ (V × V)) : Prop :=
  (∀ Y : EuclideanSpace ℝ (V × V),
      mcfFullLagrangian src tgt c u TStar FStar Y ≤
        mcfFullLagrangian src tgt c u TStar FStar YStar) ∧
    (∀ (T : EuclideanSpace ℝ (V × V)) (F : EuclideanSpace ℝ (V × E)),
      mcfFullLagrangian src tgt c u TStar FStar YStar ≤
        mcfFullLagrangian src tgt c u T F YStar)

/-- Any saddle point `(T★, F★; Y★)` of `ℒ` solves the split primal problem `\eqref{e-prob-FT}`
and the compact MCF problem `\eqref{e-compact-prob}` (`L464–466`). -/
theorem isMcfPairOptimal_of_isMcfFullLagrangianSaddle {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} {u : V → V → ℝ → ℝ}
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot)
    (hfeas_int : ∃ F₀ ∈ mcfFeasibleFlows V E c, mcfFlowOp src tgt F₀ ∈ mcfTrafficDomain V)
    {TStar : EuclideanSpace ℝ (V × V)} {FStar : EuclideanSpace ℝ (V × E)}
    {YStar : EuclideanSpace ℝ (V × V)}
    (hsad : IsMcfFullLagrangianSaddle src tgt c u TStar FStar YStar) :
    IsMcfPairOptimal src tgt c u TStar FStar ∧ IsMcfOptimal src tgt c u FStar := by
  obtain ⟨F₀, hF₀_feas, hF₀_dom⟩ := hfeas_int
  have hstar_fin : mcfExtNegUtility u TStar + mcfFeasibleIndicator V E c FStar ≠ ⊤ := by
    intro htop
    have hlow := hsad.2 (mcfFlowOp src tgt F₀) F₀
    simp only [mcfFullLagrangian_def, sub_self, inner_zero_right, EReal.coe_zero, sub_zero,
      mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_mem hF₀_feas, add_zero,
      mcfExtNegUtility_of_mem_mcfTrafficDomain u hF₀_dom] at hlow
    have htop' : mcfExtNegUtility u TStar +
        TauCeti.erealIndicator (mcfFeasibleFlows V E c) FStar = ⊤ := htop
    have hlhs_top : mcfExtNegUtility u TStar +
        TauCeti.erealIndicator (mcfFeasibleFlows V E c) FStar -
          ((inner ℝ YStar (TStar - mcfFlowOp src tgt FStar) : ℝ) : EReal) = ⊤ := by
      rw [htop', sub_eq_add_neg]
      exact EReal.top_add_of_ne_bot (by simp [EReal.neg_eq_bot_iff])
    rw [hlhs_top, top_le_iff] at hlow
    exact EReal.coe_ne_top _ hlow
  have hU_top : mcfExtNegUtility u TStar ≠ ⊤ := fun h ↦ by
    apply hstar_fin; rw [h]
    exact EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _)
  have hI_top : mcfFeasibleIndicator V E c FStar ≠ ⊤ := fun h ↦ by
    apply hstar_fin; rw [h]
    exact EReal.add_top_of_ne_bot (mcfExtNegUtility_ne_bot u TStar)
  have hFStar_feas : FStar ∈ mcfFeasibleFlows V E c := by
    by_contra hnf
    exact hI_top (TauCeti.erealIndicator_of_notMem hnf)
  have hTStar_dom : TStar ∈ mcfTrafficDomain V :=
    mem_mcfTrafficDomain_of_mcfExtNegUtility_ne_top hu_inada hU_top
  have hTStar_eq : TStar = mcfFlowOp src tgt FStar := by
    by_contra hneq
    set D := TStar - mcfFlowOp src tgt FStar
    have hD : D ≠ 0 := sub_ne_zero.2 hneq
    have hD_pos : 0 < ‖D‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hD)
    let t : ℝ := (|inner ℝ YStar D| + 1) / ‖D‖ ^ 2
    have hmax := hsad.1 (YStar - t • D)
    simp only [mcfFullLagrangian_def, mcfFeasibleIndicator_def,
      TauCeti.erealIndicator_of_mem hFStar_feas, add_zero,
      mcfExtNegUtility_of_mem_mcfTrafficDomain u hTStar_dom, ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hmax
    have hsub_inner : inner ℝ (YStar - t • D) D = inner ℝ YStar D - (|inner ℝ YStar D| + 1) := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      dsimp [t]; field_simp [hD_pos.ne']
    rw [hsub_inner] at hmax
    have habs : 0 ≤ |inner ℝ YStar D| := abs_nonneg _
    dsimp only [D] at hmax habs
    linarith
  have hpair : IsMcfPairOptimal src tgt c u TStar FStar := by
    refine ⟨hTStar_dom, hFStar_feas, hTStar_eq, fun T' hT' F' hF' hTF' ↦ ?_⟩
    have hlow := hsad.2 T' F'
    rw [mcfFullLagrangian_def, mcfFullLagrangian_def, mcfFeasibleIndicator_def,
      TauCeti.erealIndicator_of_mem hFStar_feas, TauCeti.erealIndicator_of_mem hF',
      add_zero, add_zero, hTStar_eq, sub_self, hTF', sub_self, inner_zero_right,
      EReal.coe_zero, sub_zero, sub_zero,
      mcfExtNegUtility_of_mem_mcfTrafficDomain u (hTStar_eq ▸ hTStar_dom),
      mcfExtNegUtility_of_mem_mcfTrafficDomain u (hTF' ▸ hT'), EReal.coe_le_coe_iff] at hlow
    rw [hTStar_eq, hTF']
    exact hlow
  exact ⟨hpair, (isMcfPairOptimal_iff_isMcfOptimal.1 hpair).2⟩

/-- Converse saddle-point theorem (`L466–467`): any optimal flow `F★` lifts to a saddle point
`(T★, F★; Y★)` of `ℒ` with `T★ = K(F★)` and `Y★ = ∇_T (-U)(T★)`. -/
theorem exists_isMcfFullLagrangianSaddle_of_isMcfOptimal {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    {FStar : EuclideanSpace ℝ (V × E)} (hopt : IsMcfOptimal src tgt c u FStar) :
    ∃ (TStar YStar : EuclideanSpace ℝ (V × V)),
      TStar = mcfFlowOp src tgt FStar ∧
      YStar = mcfTrafficNegGrad u TStar ∧
      IsMcfFullLagrangianSaddle src tgt c u TStar FStar YStar := by
  let TStar : EuclideanSpace ℝ (V × V) := mcfFlowOp src tgt FStar
  let YStar : EuclideanSpace ℝ (V × V) := mcfTrafficNegGrad u TStar
  refine ⟨TStar, YStar, rfl, rfl, fun Y ↦ ?_, fun T F ↦ ?_⟩
  · simp [mcfFullLagrangian_def, TStar]
  · by_cases hF : F ∈ mcfFeasibleFlows V E c
    · rcases eq_or_ne (mcfExtNegUtility u T) ⊤ with htop | hT_top
      · rw [mcfFullLagrangian_def src tgt c u T F YStar, htop, mcfFeasibleIndicator_def,
          EReal.top_add_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _), sub_eq_add_neg,
          EReal.top_add_of_ne_bot (by simp [EReal.neg_eq_bot_iff])]
        exact le_top
      · have hsub_u := ((TauCeti.mem_subdifferential_iff (innerₗ (EuclideanSpace ℝ (V × V)))).1
          (mcfTrafficNegGrad_mem_subdifferential_mcfExtNegUtility hu_conc hu_diff hopt.2.1)).2.2 T
        have hgrad_vi :=
          ((isMcfOptimal_iff_inner_grad_nonneg_feasible hu_conc hu_diff).1 hopt).2.2 F hF
        rw [mcfFlowGrad_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, map_sub] at hgrad_vi
        rw [mcfFullLagrangian_def, mcfFullLagrangian_def, mcfFeasibleIndicator_def,
          TauCeti.erealIndicator_of_mem hopt.1, TauCeti.erealIndicator_of_mem hF, add_zero,
          add_zero, sub_self, inner_zero_right, EReal.coe_zero, sub_zero,
          mcfExtNegUtility_of_mem_mcfTrafficDomain u hopt.2.1,
          ← EReal.coe_toReal hT_top (mcfExtNegUtility_ne_bot u T)]
        rw [mcfExtNegUtility_of_mem_mcfTrafficDomain u hopt.2.1,
          ← EReal.coe_toReal hT_top (mcfExtNegUtility_ne_bot u T),
          innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub_u
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hinner_split : inner ℝ YStar (T - mcfFlowOp src tgt F) =
            inner ℝ (T - TStar) YStar - inner ℝ (mcfFlowOp src tgt F - TStar) YStar := by
          rw [real_inner_comm, ← inner_sub_left]
          congr 1; abel
        change 0 ≤ inner ℝ (mcfFlowOp src tgt F - TStar) YStar at hgrad_vi
        linarith
    · rw [mcfFullLagrangian_def src tgt c u T F YStar, mcfFeasibleIndicator_def,
        TauCeti.erealIndicator_of_notMem hF,
        EReal.add_top_of_ne_bot (mcfExtNegUtility_ne_bot u T), sub_eq_add_neg,
        EReal.top_add_of_ne_bot (by simp [EReal.neg_eq_bot_iff])]
      exact le_top

/-- Reduced Lagrangian `ℒ̂(F; Y) = -(-U)*(Y) + ℐ(F) - Tr(Yᵀ F Aᵀ)` (`\eqref{e-L}`, `L471–474`),
expressed as `Optimization.opSaddleLagrangian (mcfFlowOp src tgt) ℐ (-U) F Y`. -/
def mcfReducedLagrangian {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (F : EuclideanSpace ℝ (V × E)) (Y : EuclideanSpace ℝ (V × V)) : EReal :=
  Optimization.opSaddleLagrangian (mcfFlowOp src tgt)
    (mcfFeasibleIndicator V E c) (mcfExtNegUtility u) F Y

theorem mcfReducedLagrangian_def {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (F : EuclideanSpace ℝ (V × E)) (Y : EuclideanSpace ℝ (V × V)) :
    mcfReducedLagrangian src tgt c u F Y =
      mcfFeasibleIndicator V E c F +
        ((inner ℝ (mcfFlowOp src tgt F) Y : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u) Y := rfl

/-- Analytical minimization identity `ℒ̂(F; Y) = inf_T ℒ(T, F; Y)` (`\eqref{e-L}`, `L472–474`). -/
theorem mcfReducedLagrangian_eq_iInf_fullLagrangian {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (F : EuclideanSpace ℝ (V × E)) (Y : EuclideanSpace ℝ (V × V))
    (hY : F ∈ mcfFeasibleFlows V E c ∨
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u) Y ≠ ⊤) :
    mcfReducedLagrangian src tgt c u F Y =
      ⨅ T : EuclideanSpace ℝ (V × V), mcfFullLagrangian src tgt c u T F Y := by
  by_cases hF : F ∈ mcfFeasibleFlows V E c
  · have hterm : ∀ T : EuclideanSpace ℝ (V × V),
        mcfFullLagrangian src tgt c u T F Y =
          ((inner ℝ (mcfFlowOp src tgt F) Y : ℝ) : EReal) -
            (((innerₗ (EuclideanSpace ℝ (V × V)) T Y : ℝ) : EReal) - mcfExtNegUtility u T) := by
      intro T
      simp only [mcfFullLagrangian_def, mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_mem hF,
        add_zero, innerₗ_apply_apply]
      rcases eq_or_ne (mcfExtNegUtility u T) ⊤ with htop | hne
      · rw [htop, sub_eq_add_neg, EReal.top_add_of_ne_bot (by simp [EReal.neg_eq_bot_iff]),
          EReal.sub_top, EReal.sub_bot (EReal.coe_ne_bot _)]
      · rw [← EReal.coe_toReal hne (mcfExtNegUtility_ne_bot u T), ← EReal.coe_sub,
          ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
          real_inner_comm, inner_sub_left]
        ring
    simp_rw [hterm]
    rw [mcfReducedLagrangian_def, mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_mem hF,
      zero_add, TauCeti.fenchelConjugate_apply]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun T ↦ ?_
      rcases eq_or_ne (mcfExtNegUtility u T) ⊤ with htop | hne
      · rw [htop, EReal.sub_top, EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
      · have hle := le_iSup (fun T' : EuclideanSpace ℝ (V × V) ↦
          ((innerₗ (EuclideanSpace ℝ (V × V)) T' Y : ℝ) : EReal) - mcfExtNegUtility u T') T
        rcases eq_or_ne (⨆ T' : EuclideanSpace ℝ (V × V),
            ((innerₗ (EuclideanSpace ℝ (V × V)) T' Y : ℝ) : EReal) - mcfExtNegUtility u T') ⊤
          with hsup_top | hsup_ne
        · rw [hsup_top, EReal.sub_top]; exact bot_le
        · have hsup_bot : (⨆ T' : EuclideanSpace ℝ (V × V),
              ((innerₗ (EuclideanSpace ℝ (V × V)) T' Y : ℝ) : EReal) - mcfExtNegUtility u T') ≠ ⊥
              := by
            simpa only [← TauCeti.fenchelConjugate_apply] using
              (isProper_mcfExtNegUtility u).fenchelConjugate_ne_bot _ Y
          rw [← EReal.coe_toReal hne (mcfExtNegUtility_ne_bot u T), ← EReal.coe_sub,
            ← EReal.coe_toReal hsup_ne hsup_bot, EReal.coe_le_coe_iff] at hle
          rw [← EReal.coe_toReal hne (mcfExtNegUtility_ne_bot u T), ← EReal.coe_sub,
            ← EReal.coe_toReal hsup_ne hsup_bot, ← EReal.coe_sub, ← EReal.coe_sub,
            EReal.coe_le_coe_iff]
          linarith
    · refine le_of_forall_gt fun b hb ↦ ?_
      induction b with
      | bot => exact False.elim (not_lt_of_ge bot_le hb)
      | top =>
        let T₁ : EuclideanSpace ℝ (V × V) := WithLp.toLp 2 fun _ : V × V ↦ (1 : ℝ)
        have hT₁_dom : T₁ ∈ mcfTrafficDomain V := fun _ _ _ ↦ zero_lt_one
        have h1 := iInf_le (fun T : EuclideanSpace ℝ (V × V) ↦
          ((inner ℝ (mcfFlowOp src tgt F) Y : ℝ) : EReal) -
            (((innerₗ (EuclideanSpace ℝ (V × V)) T Y : ℝ) : EReal) - mcfExtNegUtility u T)) T₁
        rw [mcfExtNegUtility_of_mem_mcfTrafficDomain u hT₁_dom, ← EReal.coe_sub,
          ← EReal.coe_sub] at h1
        exact lt_of_le_of_lt h1 (EReal.coe_lt_top _)
      | coe r =>
        have hsup_gt : ((inner ℝ (mcfFlowOp src tgt F) Y - r : ℝ) : EReal) <
            ⨆ T' : EuclideanSpace ℝ (V × V),
              ((innerₗ (EuclideanSpace ℝ (V × V)) T' Y : ℝ) : EReal) - mcfExtNegUtility u T' := by
          rcases eq_or_ne (⨆ T' : EuclideanSpace ℝ (V × V),
              ((innerₗ (EuclideanSpace ℝ (V × V)) T' Y : ℝ) : EReal) - mcfExtNegUtility u T') ⊤
            with hsup_top | hsup_ne
          · rw [hsup_top]; exact EReal.coe_lt_top _
          · have hsup_bot : (⨆ T' : EuclideanSpace ℝ (V × V),
                ((innerₗ (EuclideanSpace ℝ (V × V)) T' Y : ℝ) : EReal) - mcfExtNegUtility u T') ≠ ⊥
                := by
              simpa only [← TauCeti.fenchelConjugate_apply] using
                (isProper_mcfExtNegUtility u).fenchelConjugate_ne_bot _ Y
            rw [← EReal.coe_toReal hsup_ne hsup_bot, ← EReal.coe_sub,
              EReal.coe_lt_coe_iff] at hb
            rw [← EReal.coe_toReal hsup_ne hsup_bot, EReal.coe_lt_coe_iff]; linarith
        obtain ⟨T, hT⟩ := lt_iSup_iff.1 hsup_gt
        have hT_ne : mcfExtNegUtility u T ≠ ⊤ := fun htop ↦ by
          rw [htop, EReal.sub_top] at hT; exact not_lt_of_ge bot_le hT
        rw [← EReal.coe_toReal hT_ne (mcfExtNegUtility_ne_bot u T), ← EReal.coe_sub,
          EReal.coe_lt_coe_iff] at hT
        refine lt_of_le_of_lt (iInf_le _ T) ?_
        rw [← EReal.coe_toReal hT_ne (mcfExtNegUtility_ne_bot u T), ← EReal.coe_sub,
          ← EReal.coe_sub, EReal.coe_lt_coe_iff]
        linarith
  · have hfc_top :
        TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u) Y ≠ ⊤ :=
      hY.resolve_left hF
    have hinf_top : (⨅ T : EuclideanSpace ℝ (V × V), mcfFullLagrangian src tgt c u T F Y) = ⊤ := by
      refine eq_top_iff.2 (le_iInf fun T ↦ ?_)
      rw [mcfFullLagrangian_def, mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_notMem hF,
        EReal.add_top_of_ne_bot (mcfExtNegUtility_ne_bot u T), sub_eq_add_neg,
        EReal.top_add_of_ne_bot (by simp [EReal.neg_eq_bot_iff])]
    rw [hinf_top, mcfReducedLagrangian_def, mcfFeasibleIndicator_def,
      TauCeti.erealIndicator_of_notMem hF,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), sub_eq_add_neg,
      EReal.top_add_of_ne_bot (by rw [ne_eq, EReal.neg_eq_bot_iff]; exact hfc_top)]

/-- Saddle-point predicate for the reduced Lagrangian `ℒ̂(F; Y)` (`L478–480`). -/
def IsMcfReducedLagrangianSaddle {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ)
    (FStar : EuclideanSpace ℝ (V × E)) (YStar : EuclideanSpace ℝ (V × V)) : Prop :=
  Optimization.IsOperatorSaddleLagrangian (mcfFlowOp src tgt)
    (mcfFeasibleIndicator V E c) (mcfExtNegUtility u) FStar YStar

/-- Any saddle point `(F★; Y★)` of the reduced Lagrangian `ℒ̂` yields an optimal flow `F★`
(`L478–480`). -/
theorem isMcfOptimal_of_isMcfReducedLagrangianSaddle {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] {src tgt : E → V} {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_mono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Ioi 0))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot)
    (hfeas_int : ∃ F₀ ∈ mcfFeasibleFlows V E c, mcfFlowOp src tgt F₀ ∈ mcfTrafficDomain V)
    {FStar : EuclideanSpace ℝ (V × E)} {YStar : EuclideanSpace ℝ (V × V)}
    (hsad : IsMcfReducedLagrangianSaddle src tgt c u FStar YStar) :
    IsMcfOptimal src tgt c u FStar := by
  have hU_conv := convex_epigraph_mcfExtNegUtility hu_conc
  have hU_lsc := lowerSemicontinuous_mcfExtNegUtility hu_mono
    (fun i j hij ↦ (hu_diff i j hij).continuousOn)
  have hpd : Optimization.IsOperatorPrimalDualSaddle (mcfFlowOp src tgt)
      (mcfFeasibleIndicator V E c) (mcfExtNegUtility u) FStar YStar :=
    (Optimization.isOperatorPrimalDualSaddle_iff_isOperatorSaddleLagrangian (mcfFlowOp src tgt)
      (isProper_mcfFeasibleIndicator hc) (isProper_mcfExtNegUtility u) hU_conv hU_lsc).2 hsad
  have hmin := hpd.isMinOn_primal (isProper_mcfFeasibleIndicator hc)
    (isProper_mcfExtNegUtility u) hU_conv hU_lsc
  obtain ⟨F₀, hF₀_feas, hF₀_dom⟩ := hfeas_int
  have hle₀ := isMinOn_univ_iff.1 hmin F₀
  simp only [mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_mem hF₀_feas, zero_add,
    mcfExtNegUtility_of_mem_mcfTrafficDomain u hF₀_dom] at hle₀
  have hstar_ne : TauCeti.erealIndicator (mcfFeasibleFlows V E c) FStar +
      mcfExtNegUtility u (mcfFlowOp src tgt FStar) ≠ ⊤ := fun htop ↦ by
    rw [htop, top_le_iff] at hle₀; exact EReal.coe_ne_top _ hle₀
  have hFStar_feas : FStar ∈ mcfFeasibleFlows V E c := by
    by_contra hnf
    apply hstar_ne
    rw [TauCeti.erealIndicator_of_notMem hnf,
      EReal.top_add_of_ne_bot (mcfExtNegUtility_ne_bot u _)]
  have hU_ne : mcfExtNegUtility u (mcfFlowOp src tgt FStar) ≠ ⊤ := fun htop ↦ by
    apply hstar_ne
    rw [htop, EReal.add_top_of_ne_bot (TauCeti.erealIndicator_ne_bot _ _)]
  refine ⟨hFStar_feas, mem_mcfTrafficDomain_of_mcfExtNegUtility_ne_top hu_inada hU_ne,
    fun Z hZ_feas hZ_dom ↦ ?_⟩
  have hleZ := isMinOn_univ_iff.1 hmin Z
  simp only [mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_mem hFStar_feas,
    TauCeti.erealIndicator_of_mem hZ_feas, zero_add,
    mcfExtNegUtility_of_mem_mcfTrafficDomain u
      (mem_mcfTrafficDomain_of_mcfExtNegUtility_ne_top hu_inada hU_ne),
    mcfExtNegUtility_of_mem_mcfTrafficDomain u hZ_dom, EReal.coe_le_coe_iff] at hleZ
  linarith

/-- Existence of a saddle point `(F★; Y★)` of the reduced Lagrangian `ℒ̂` (`L537–538`). -/
theorem exists_isMcfReducedLagrangianSaddle {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Nontrivial V] {src tgt : E → V}
    (hconn : ∀ u v : V, Nonempty (@Quiver.Path V (DirectedGraph.DirectedEdgeQuiver src tgt) u v))
    {c : E → ℝ} (hc : ∀ e, 0 < c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (u i j))
    (hu_mono : ∀ i j, i ≠ j → StrictMonoOn (u i j) (Ioi 0))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot) :
    ∃ (FStar : EuclideanSpace ℝ (V × E)) (YStar : EuclideanSpace ℝ (V × V)),
      IsMcfOptimal src tgt c u FStar ∧
      IsMcfReducedLagrangianSaddle src tgt c u FStar YStar := by
  obtain ⟨FStar, hopt⟩ := exists_isMcfOptimal hconn hc hu_conc hu_mono hu_inada
  obtain ⟨TStar, YStar, _, _, hsad_full⟩ :=
    exists_isMcfFullLagrangianSaddle_of_isMcfOptimal
      (fun i j hij ↦ (hu_conc i j hij).concaveOn) hu_diff hopt
  have hYStar_fc_top :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u) YStar ≠ ⊤ :=
    fun htop ↦ by
      have heq :=
        mcfReducedLagrangian_eq_iInf_fullLagrangian src tgt c u FStar YStar (Or.inl hopt.1)
      rw [mcfReducedLagrangian_def, mcfFeasibleIndicator_def,
        TauCeti.erealIndicator_of_mem hopt.1, zero_add, htop, EReal.sub_top] at heq
      have hge := (le_iInf fun T ↦ (hsad_full.1 0).trans (hsad_full.2 T FStar)).trans_eq heq.symm
      rw [mcfFullLagrangian_def, mcfFeasibleIndicator_def,
        TauCeti.erealIndicator_of_mem hopt.1, add_zero, inner_zero_left, EReal.coe_zero,
        sub_zero] at hge
      exact mcfExtNegUtility_ne_bot u TStar (le_bot_iff.1 hge)
  refine ⟨FStar, YStar, hopt, fun Y ↦ ?_, fun F ↦ ?_⟩
  · change mcfReducedLagrangian src tgt c u FStar Y ≤ mcfReducedLagrangian src tgt c u FStar YStar
    rw [mcfReducedLagrangian_eq_iInf_fullLagrangian src tgt c u FStar Y (Or.inl hopt.1),
      mcfReducedLagrangian_eq_iInf_fullLagrangian src tgt c u FStar YStar (Or.inl hopt.1)]
    exact le_iInf fun T ↦
      (iInf_le (fun T' ↦ mcfFullLagrangian src tgt c u T' FStar Y) TStar).trans
        ((hsad_full.1 Y).trans (hsad_full.2 T FStar))
  · change mcfReducedLagrangian src tgt c u FStar YStar ≤ mcfReducedLagrangian src tgt c u F YStar
    rw [mcfReducedLagrangian_eq_iInf_fullLagrangian src tgt c u FStar YStar (Or.inl hopt.1),
      mcfReducedLagrangian_eq_iInf_fullLagrangian src tgt c u F YStar (Or.inr hYStar_fc_top)]
    exact (iInf_le _ TStar).trans (le_iInf fun T ↦ hsad_full.2 T F)

end SaddleFormulation

/-! ### 2. Fixed-Parameter Over-Relaxed PDHG and Residual Convergence (`\eqref{e-pdhg-step}`) -/

section FixedPdhg

/-- Proximal operator of the feasible flow indicator `ℐ` coincides with Euclidean projection `Π`
(`L551–553`). -/
theorem proximalMap_mcfFeasibleIndicator_eq_mcfFlowProj {V E : Type*} [Fintype V]
    [Fintype E] {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) {α : ℝ≥0} (hα : 0 < α)
    (Q : EuclideanSpace ℝ (V × E)) :
    TauCeti.proximalMap (mcfFeasibleIndicator V E c) α Q = mcfFlowProj c Q := by
  refine ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (isProper_mcfFeasibleIndicator hc)
    (convex_epigraph_mcfFeasibleIndicator V E c) (lowerSemicontinuous_mcfFeasibleIndicator V E c)
    hα).2 ((TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_mcfFeasibleIndicator hc)
      (convex_epigraph_mcfFeasibleIndicator V E c) hα).2 ?_)).symm
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨TauCeti.erealIndicator_ne_bot _ _, by
    rw [mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_mem (mcfFlowProj_mem hc Q)]
    exact EReal.coe_ne_top 0, fun Z ↦ ?_⟩
  by_cases hZ : Z ∈ mcfFeasibleFlows V E c
  · simp only [mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_mem (mcfFlowProj_mem hc Q),
      TauCeti.erealIndicator_of_mem hZ, zero_add, innerₗ_apply_apply]
    rw [inner_smul_right, ← EReal.coe_zero, EReal.coe_le_coe_iff, real_inner_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (NNReal.coe_nonneg α))
      (inner_sub_mcfFlowProj_nonpos hc Q hZ)
  · rw [mcfFeasibleIndicator_def, TauCeti.erealIndicator_of_notMem hZ]; exact le_top

/-- Unrelaxed PDHG half-step `(F̂^{k+1/2}, Ŷ^{k+1})` (`\eqref{e-pdhg-step}`, `L503–505`). -/
def pdmcfFixedHalfStep {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (α β : ℝ≥0)
    (state : EuclideanSpace ℝ (V × E) × EuclideanSpace ℝ (V × V)) :
    EuclideanSpace ℝ (V × E) × EuclideanSpace ℝ (V × V) :=
  let FHat := mcfFlowProj c (state.1 + (α : ℝ) •
    (flowToMat V E).symm (trafficToMat V state.2 * mcfIncMatrix src tgt))
  let FNext := (2 : ℝ) • FHat - state.1
  let YHat := TauCeti.proximalMap
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u)) β
    (state.2 + (β : ℝ) • mcfFlowOp src tgt FNext)
  (FHat, YHat)

/-- Single over-relaxed PDHG update `(F^{k+1/2}, Y^{k+1})` (`\eqref{e-pdhg-step}`, `L503–508`). -/
def pdmcfFixedStep {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (α β : ℝ≥0) (ρ : ℝ)
    (state : EuclideanSpace ℝ (V × E) × EuclideanSpace ℝ (V × V)) :
    EuclideanSpace ℝ (V × E) × EuclideanSpace ℝ (V × V) :=
  let half := pdmcfFixedHalfStep src tgt c u α β state
  (ρ • half.1 + (1 - ρ) • state.1, ρ • half.2 + (1 - ρ) • state.2)

/-- Fixed-parameter over-relaxed PDHG iterate sequence `k ↦ (F^{k-1/2}, Y^k)`. -/
def pdmcfFixedIter {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (α β : ℝ≥0) (ρ : ℝ)
    (F₀ : EuclideanSpace ℝ (V × E)) (Y₀ : EuclideanSpace ℝ (V × V)) :
    ℕ → EuclideanSpace ℝ (V × E) × EuclideanSpace ℝ (V × V)
  | 0 => (F₀, Y₀)
  | k + 1 => pdmcfFixedStep src tgt c u α β ρ (pdmcfFixedIter src tgt c u α β ρ F₀ Y₀ k)

theorem pdmcfFixedHalfStep_eq_overrelaxedPdhgHalfStep {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (u : V → V → ℝ → ℝ)
    {α β : ℝ≥0} (hα : 0 < α) (state : EuclideanSpace ℝ (V × E) × EuclideanSpace ℝ (V × V)) :
    pdmcfFixedHalfStep src tgt c u α β state =
      Optimization.overrelaxedPdhgHalfStep (mcfFlowOp src tgt)
        (mcfFeasibleIndicator V E c) (mcfExtNegUtility u) α β state := by
  have hadj : -ContinuousLinearMap.adjoint (mcfFlowOp src tgt) state.2 =
      (flowToMat V E).symm (trafficToMat V state.2 * mcfIncMatrix src tgt) := by
    rw [mcfFlowOp_adjoint, ← map_neg, neg_neg]
  have hfst : mcfFlowProj c (state.1 + (α : ℝ) •
      (flowToMat V E).symm (trafficToMat V state.2 * mcfIncMatrix src tgt)) =
      TauCeti.proximalMap (mcfFeasibleIndicator V E c) α
        (state.1 - (α : ℝ) • ContinuousLinearMap.adjoint (mcfFlowOp src tgt) state.2) := by
    rw [← hadj, smul_neg, ← sub_eq_add_neg,
      proximalMap_mcfFeasibleIndicator_eq_mcfFlowProj hc hα]
  simp only [pdmcfFixedHalfStep, Optimization.overrelaxedPdhgHalfStep_def, hfst]

theorem pdmcfFixedStep_eq_overrelaxedPdhgStep {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (u : V → V → ℝ → ℝ)
    {α β : ℝ≥0} (hα : 0 < α) (ρ : ℝ)
    (state : EuclideanSpace ℝ (V × E) × EuclideanSpace ℝ (V × V)) :
    pdmcfFixedStep src tgt c u α β ρ state =
      Optimization.overrelaxedPdhgStep (mcfFlowOp src tgt)
        (mcfFeasibleIndicator V E c) (mcfExtNegUtility u) α β ρ state := by
  simp only [pdmcfFixedStep, Optimization.overrelaxedPdhgStep_def,
    pdmcfFixedHalfStep_eq_overrelaxedPdhgHalfStep src tgt hc u hα]
  ext <;> simp only [add_comm]

theorem pdmcfFixedIter_eq_overrelaxedPdhgIter {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (u : V → V → ℝ → ℝ)
    {α β : ℝ≥0} (hα : 0 < α) (ρ : ℝ)
    (F₀ : EuclideanSpace ℝ (V × E)) (Y₀ : EuclideanSpace ℝ (V × V)) (k : ℕ) :
    pdmcfFixedIter src tgt c u α β ρ F₀ Y₀ k =
      Optimization.overrelaxedPdhgIter (mcfFlowOp src tgt)
        (mcfFeasibleIndicator V E c) (mcfExtNegUtility u) α β ρ F₀ Y₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pdmcfFixedIter, ih, Optimization.overrelaxedPdhgIter_succ,
      pdmcfFixedStep_eq_overrelaxedPdhgStep src tgt hc u hα]

/-- Convergence of fixed-parameter over-relaxed PDHG (`L533–539`): for `α, β > 0` with
`α β ‖K‖^2 ≤ 1` and `ρ ∈ (0, 2)`, both `(F^{k-1/2}, Y^k)` and `(F̂^{k+1/2}, Ŷ^{k+1})` converge
to a saddle point `(F★, Y★)` of `ℒ̂` where `F★` solves MCF. -/
theorem tendsto_pdmcfFixedIter {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [Nontrivial V]
    {src tgt : E → V}
    (hconn : ∀ u v : V, Nonempty (@Quiver.Path V (DirectedGraph.DirectedEdgeQuiver src tgt) u v))
    {c : E → ℝ} (hc : ∀ e, 0 < c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (u i j))
    (hu_mono : ∀ i j, i ≠ j → StrictMonoOn (u i j) (Ioi 0))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot)
    {α β : ℝ≥0} (hα : 0 < α) (hβ : 0 < β)
    (hstep : (α : ℝ) * (β : ℝ) * ‖mcfFlowOp src tgt‖ ^ 2 ≤ 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 2)
    (F₀ : EuclideanSpace ℝ (V × E)) (Y₀ : EuclideanSpace ℝ (V × V)) :
    ∃ (FStar : EuclideanSpace ℝ (V × E)) (YStar : EuclideanSpace ℝ (V × V)),
      IsMcfReducedLagrangianSaddle src tgt c u FStar YStar ∧
      IsMcfOptimal src tgt c u FStar ∧
      Tendsto (pdmcfFixedIter src tgt c u α β ρ F₀ Y₀) atTop (𝓝 (FStar, YStar)) ∧
      Tendsto (fun k ↦ pdmcfFixedHalfStep src tgt c u α β
        (pdmcfFixedIter src tgt c u α β ρ F₀ Y₀ k)) atTop (𝓝 (FStar, YStar)) := by
  have hc_nn : ∀ e, 0 ≤ c e := fun e ↦ (hc e).le
  have hU_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j) :=
    fun i j hij ↦ (hu_conc i j hij).concaveOn
  have hU_mono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Ioi 0) :=
    fun i j hij ↦ (hu_mono i j hij).monotoneOn
  have hU_conv := convex_epigraph_mcfExtNegUtility hU_conc
  have hU_lsc := lowerSemicontinuous_mcfExtNegUtility hU_mono
    (fun i j hij ↦ (hu_diff i j hij).continuousOn)
  obtain ⟨F₀_sad, Y₀_sad, _, hsad₀⟩ :=
    exists_isMcfReducedLagrangianSaddle hconn hc hu_conc hu_mono hu_diff hu_inada
  have hex_pd : ∃ x y, Optimization.IsOperatorPrimalDualSaddle (mcfFlowOp src tgt)
      (mcfFeasibleIndicator V E c) (mcfExtNegUtility u) x y :=
    ⟨F₀_sad, Y₀_sad, (Optimization.isOperatorPrimalDualSaddle_iff_isOperatorSaddleLagrangian
      (mcfFlowOp src tgt) (isProper_mcfFeasibleIndicator hc_nn)
      (isProper_mcfExtNegUtility u) hU_conv hU_lsc).2 hsad₀⟩
  obtain ⟨FStar, YStar, hpd, hz, hzHat⟩ := Optimization.tendsto_overrelaxedPdhgIter
    (mcfFlowOp src tgt) (isProper_mcfFeasibleIndicator hc_nn)
    (convex_epigraph_mcfFeasibleIndicator V E c) (lowerSemicontinuous_mcfFeasibleIndicator V E c)
    (isProper_mcfExtNegUtility u) hU_conv hU_lsc hα hβ hstep hρ0 hρ2 hex_pd F₀ Y₀
  have hsad : IsMcfReducedLagrangianSaddle src tgt c u FStar YStar :=
    (Optimization.isOperatorPrimalDualSaddle_iff_isOperatorSaddleLagrangian (mcfFlowOp src tgt)
      (isProper_mcfFeasibleIndicator hc_nn) (isProper_mcfExtNegUtility u) hU_conv hU_lsc).1 hpd
  have hopt := isMcfOptimal_of_isMcfReducedLagrangianSaddle hc_nn hU_conc hU_mono hu_diff hu_inada
    (exists_strictly_interior_feasible_flow hconn hc) hsad
  refine ⟨FStar, YStar, hsad, hopt, ?_, ?_⟩
  · simpa only [funext (pdmcfFixedIter_eq_overrelaxedPdhgIter src tgt hc_nn u hα ρ F₀ Y₀)] using hz
  · simpa only [funext (pdmcfFixedIter_eq_overrelaxedPdhgIter src tgt hc_nn u hα ρ F₀ Y₀),
      funext (pdmcfFixedHalfStep_eq_overrelaxedPdhgHalfStep src tgt hc_nn u hα)] using hzHat

/-- Convergence of the optimality residual `r(F^{k-1/2} + α Y^k A) → 0` along fixed-parameter
over-relaxed PDHG (`L540–541`). -/
theorem tendsto_mcfOptResidual_pdmcfFixedIter {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Nontrivial V] {src tgt : E → V}
    (hconn : ∀ u v : V, Nonempty (@Quiver.Path V (DirectedGraph.DirectedEdgeQuiver src tgt) u v))
    {c : E → ℝ} (hc : ∀ e, 0 < c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (u i j))
    (hu_mono : ∀ i j, i ≠ j → StrictMonoOn (u i j) (Ioi 0))
    (hu_c1 : ∀ i j, i ≠ j → ContDiffOn ℝ 1 (u i j) (Ioi 0))
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot)
    {α β : ℝ≥0} (hα : 0 < α) (hβ : 0 < β)
    (hstep : (α : ℝ) * (β : ℝ) * ‖mcfFlowOp src tgt‖ ^ 2 ≤ 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ2 : ρ < 2)
    (F₀ : EuclideanSpace ℝ (V × E)) (Y₀ : EuclideanSpace ℝ (V × V)) :
    let z := pdmcfFixedIter src tgt c u α β ρ F₀ Y₀
    let Q := fun k ↦ (z k).1 + (α : ℝ) •
      (flowToMat V E).symm (trafficToMat V (z k).2 * mcfIncMatrix src tgt)
    Tendsto (fun k ↦ mcfOptResidual src tgt c u (Q k)) atTop (𝓝 0) := by
  intro z Q
  have hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0) :=
    fun i j hij ↦ (hu_c1 i j hij).differentiableOn one_ne_zero
  obtain ⟨FStar, YStar, hsad, hopt, hz, hzHat⟩ :=
    tendsto_pdmcfFixedIter hconn hc hu_conc hu_mono hu_diff hu_inada hα hβ hstep hρ0 hρ2 F₀ Y₀
  have hc_nn : ∀ e, 0 ≤ c e := fun e ↦ (hc e).le
  have hU_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j) :=
    fun i j hij ↦ (hu_conc i j hij).concaveOn
  have hU_mono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Ioi 0) :=
    fun i j hij ↦ (hu_mono i j hij).monotoneOn
  have hU_conv := convex_epigraph_mcfExtNegUtility hU_conc
  have hU_lsc := lowerSemicontinuous_mcfExtNegUtility hU_mono
    (fun i j hij ↦ (hu_diff i j hij).continuousOn)
  have hpd := (Optimization.isOperatorPrimalDualSaddle_iff_isOperatorSaddleLagrangian
    (mcfFlowOp src tgt) (isProper_mcfFeasibleIndicator hc_nn)
    (isProper_mcfExtNegUtility u) hU_conv hU_lsc).2 hsad
  have hsub_u := ((Optimization.isOperatorPrimalDualSaddle_iff_mem_subdifferential
    (mcfFlowOp src tgt) (isProper_mcfExtNegUtility u) hU_conv hU_lsc).1 hpd).2
  have hYStar : YStar = mcfTrafficNegGrad u (mcfFlowOp src tgt FStar) :=
    eq_mcfTrafficNegGrad_of_mem_subdifferential_mcfExtNegUtility hu_diff hopt.2.1 hsub_u
  have hGStar : mcfFlowGrad src tgt u FStar =
      ContinuousLinearMap.adjoint (mcfFlowOp src tgt) YStar := by
    rw [mcfFlowGrad_eq_adjoint, hYStar]
  have hFHat_lim : Tendsto (fun k ↦ mcfFlowProj c (Q k)) atTop (𝓝 FStar) :=
    continuous_fst.continuousAt.tendsto.comp hzHat
  have hF_lim : Tendsto (fun k ↦ (z k).1) atTop (𝓝 FStar) :=
    continuous_fst.continuousAt.tendsto.comp hz
  have hY_lim : Tendsto (fun k ↦ (z k).2) atTop (𝓝 YStar) :=
    continuous_snd.continuousAt.tendsto.comp hz
  have hdom_ev : ∀ᶠ k in atTop, mcfFlowOp src tgt (mcfFlowProj c (Q k)) ∈ mcfTrafficDomain V :=
    ((mcfFlowOp src tgt).continuous.continuousAt.tendsto.comp hFHat_lim).eventually
      ((isOpen_mcfTrafficDomain V).mem_nhds hopt.2.1)
  have hG_cont : ContinuousOn (mcfFlowGrad src tgt u)
      {F : EuclideanSpace ℝ (V × E) | mcfFlowOp src tgt F ∈ mcfTrafficDomain V} := by
    intro F hF
    have hcont_tng : ContinuousAt (mcfTrafficNegGrad u) (mcfFlowOp src tgt F) := by
      change ContinuousAt (fun T : EuclideanSpace ℝ (V × V) ↦
        WithLp.toLp 2 fun p : V × V ↦
          if p.1 = p.2 then 0 else -deriv (u p.1 p.2) (T p)) (mcfFlowOp src tgt F)
      refine (PiLp.continuous_toLp 2 (fun _ : V × V ↦ ℝ)).continuousAt.comp
        (continuousAt_pi.2 fun p ↦ ?_)
      by_cases hp : p.1 = p.2
      · exact (continuousAt_const : ContinuousAt (fun _ : EuclideanSpace ℝ (V × V) ↦ (0 : ℝ))
          (mcfFlowOp src tgt F)).congr
          (Filter.EventuallyEq.of_eq (funext fun _ ↦ (ite_eq_left hp).symm))
      · have hcont_d : ContinuousAt (fun x : ℝ ↦ -deriv (u p.1 p.2) x)
            (mcfFlowOp src tgt F p) :=
          (((hu_c1 p.1 p.2 hp).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).continuousAt
            (isOpen_Ioi.mem_nhds (hF p.1 p.2 hp))).neg
        let evalP : EuclideanSpace ℝ (V × V) →ₗ[ℝ] ℝ :=
          { toFun := fun T ↦ T p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hcomp : ContinuousAt ((fun x : ℝ ↦ -deriv (u p.1 p.2) x) ∘ evalP)
            (mcfFlowOp src tgt F) :=
          ContinuousAt.comp (g := fun x : ℝ ↦ -deriv (u p.1 p.2) x) (f := evalP) hcont_d
            evalP.continuous_of_finiteDimensional.continuousAt
        exact hcomp.congr
          (Filter.EventuallyEq.of_eq (funext fun _ ↦ (ite_eq_right hp).symm))
    have hcont_adj : ContinuousAt (ContinuousLinearMap.adjoint (mcfFlowOp src tgt))
        (mcfTrafficNegGrad u (mcfFlowOp src tgt F)) :=
      (ContinuousLinearMap.adjoint (mcfFlowOp src tgt)).continuous.continuousAt
    exact ((hcont_adj.comp hcont_tng).comp
      (mcfFlowOp src tgt).continuous.continuousAt).continuousWithinAt.congr
      (fun H _ ↦ mcfFlowGrad_eq_adjoint src tgt u H) (mcfFlowGrad_eq_adjoint src tgt u F)
  have hG_lim : Tendsto (fun k ↦ mcfFlowGrad src tgt u (mcfFlowProj c (Q k))) atTop
      (𝓝 (mcfFlowGrad src tgt u FStar)) :=
    (hG_cont.continuousAt ((isOpen_mcfTrafficDomain V).preimage
      (mcfFlowOp src tgt).continuous |>.mem_nhds hopt.2.1)).tendsto.comp hFHat_lim
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  have hray_eq : ∀ k : ℕ, (α : ℝ)⁻¹ • (mcfFlowProj c (Q k) - Q k) =
      (α : ℝ)⁻¹ • (mcfFlowProj c (Q k) - (z k).1) -
        (-ContinuousLinearMap.adjoint (mcfFlowOp src tgt) (z k).2) := fun k ↦ by
    have hadj : -ContinuousLinearMap.adjoint (mcfFlowOp src tgt) (z k).2 =
        (flowToMat V E).symm (trafficToMat V (z k).2 * mcfIncMatrix src tgt) := by
      rw [mcfFlowOp_adjoint, ← map_neg, neg_neg]
    dsimp only [Q]
    rw [← hadj, show mcfFlowProj c ((z k).1 + (α : ℝ) •
        (-ContinuousLinearMap.adjoint (mcfFlowOp src tgt) (z k).2)) -
      ((z k).1 + (α : ℝ) • (-ContinuousLinearMap.adjoint (mcfFlowOp src tgt) (z k).2)) =
      (mcfFlowProj c ((z k).1 + (α : ℝ) •
        (-ContinuousLinearMap.adjoint (mcfFlowOp src tgt) (z k).2)) - (z k).1) -
      (α : ℝ) • (-ContinuousLinearMap.adjoint (mcfFlowOp src tgt) (z k).2) by abel,
      smul_sub, inv_smul_smul₀ hα_pos.ne']
  have hray_lim : Tendsto (fun k ↦ (α : ℝ)⁻¹ • (mcfFlowProj c (Q k) - Q k)) atTop
      (𝓝 (mcfFlowGrad src tgt u FStar)) := by
    simp_rw [hray_eq]
    have h1 : Tendsto (fun k ↦ (α : ℝ)⁻¹ • (mcfFlowProj c (Q k) - (z k).1)) atTop (𝓝 0) := by
      simpa using (hFHat_lim.sub hF_lim).const_smul (α : ℝ)⁻¹
    have h2 : Tendsto (fun k ↦ -ContinuousLinearMap.adjoint (mcfFlowOp src tgt) (z k).2) atTop
        (𝓝 (-mcfFlowGrad src tgt u FStar)) := by
      rw [hGStar]
      exact (ContinuousLinearMap.adjoint (mcfFlowOp src tgt)).continuous.neg.continuousAt.tendsto
        |>.comp hY_lim
    simpa using h1.sub h2
  have hdiff_lim : Tendsto (fun k ↦ ‖mcfFlowGrad src tgt u (mcfFlowProj c (Q k)) -
      (α : ℝ)⁻¹ • (mcfFlowProj c (Q k) - Q k)‖ ^ 2) atTop (𝓝 0) := by
    have h0 := (hG_lim.sub hray_lim).norm.pow 2
    simpa using h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (EReal.continuous_coe_iff.2 continuous_id |>.continuousAt.tendsto.comp hdiff_lim)
    (Eventually.of_forall fun k ↦ mcfOptResidual_nonneg src tgt c u (Q k)) ?_
  filter_upwards [hdom_ev] with k hk
  exact mcfOptResidual_le_norm_sq src tgt c u hk (inv_nonneg.2 hα_pos.le)

end FixedPdhg

/-! ### 3. Adaptive Step Sizes, Laplacian Spectral Bound, PDMCF Algorithm & HWC Bridge -/

section AdaptiveAndAlgorithm

/-- Step-size pair `(α, β) = (η / ω, η ω)` parametrized by `η` and primal weight `ω` (`L649`). -/
def pdmcfStepSizes (η ω : ℝ≥0) : ℝ≥0 × ℝ≥0 := (η / ω, η * ω)

theorem pdmcfStepSizes_prod (η : ℝ≥0) {ω : ℝ≥0} (hω : 0 < ω) :
    ((pdmcfStepSizes η ω).1 : ℝ) * ((pdmcfStepSizes η ω).2 : ℝ) = (η : ℝ) ^ 2 := by
  simp only [pdmcfStepSizes, NNReal.coe_div, NNReal.coe_mul]
  have hω' : (ω : ℝ) ≠ 0 := (NNReal.coe_pos.2 hω).ne'
  field_simp [hω']

theorem pdmcfStepSizes_le_inv_opNorm_sq {K : Type*} [NormedAddCommGroup K] (op : K)
    {η ω : ℝ≥0} (hω : 0 < ω) (hη : (η : ℝ) * ‖op‖ ≤ 1) :
    ((pdmcfStepSizes η ω).1 : ℝ) * ((pdmcfStepSizes η ω).2 : ℝ) * ‖op‖ ^ 2 ≤ 1 := by
  rw [pdmcfStepSizes_prod η hω, ← mul_pow]
  nlinarith [mul_nonneg (NNReal.coe_nonneg η) (norm_nonneg op)]

/-- Primal weight update `ω^{k+1} = (Δ_Y^{k+1} / Δ_F^{k+1})^θ (ω^k)^{1-θ}`
(`\eqref{e-primal_weight}`, `L658–660`). -/
def pdmcfPrimalWeightUpdate (θ ΔF ΔY ω : ℝ) : ℝ :=
  (ΔY / ΔF) ^ θ * ω ^ (1 - θ)

theorem pdmcfPrimalWeightUpdate_pos (θ : ℝ) {ΔF ΔY ω : ℝ}
    (hF : 0 < ΔF) (hY : 0 < ΔY) (hω : 0 < ω) :
    0 < pdmcfPrimalWeightUpdate θ ΔF ΔY ω :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hY hF) θ) (Real.rpow_pos_of_pos hω (1 - θ))

/-- Appendix A quadratic form bound `xᵀ (A Aᵀ) x ≤ 2 d_max (xᵀ x)` (`\label{s-laplacian-approx}`,
`L1101–1110`). -/
theorem laplacian_quadForm_le_two_mul_maxDegree {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) (x : V → ℝ) :
    x ⬝ᵥ ((mcfIncMatrix src tgt * (mcfIncMatrix src tgt)ᵀ) *ᵥ x) ≤
      2 * (DirectedGraph.directedMaxDegree src tgt : ℝ) * (x ⬝ᵥ x) := by
  rw [mcfIncMatrix_def]
  exact (DirectedGraph.dotProduct_directedLapMatrix_mulVec_le_maxEigenvalue src tgt x).trans
    (mul_le_mul_of_nonneg_right
      (DirectedGraph.directedMaxLapEigenvalue_le_two_mul_directedMaxDegree src tgt)
      (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)))

/-- Appendix A maximum Laplacian eigenvalue bound `λ_max(A Aᵀ) ≤ 2 d_max` (`\eqref{e-eta}`,
`L689`, `L1113`). -/
theorem maxLapEigenvalue_le_two_mul_maxDegree {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] (src tgt : E → V) :
    DirectedGraph.directedMaxLapEigenvalue src tgt ≤
      2 * (DirectedGraph.directedMaxDegree src tgt : ℝ) :=
  DirectedGraph.directedMaxLapEigenvalue_le_two_mul_directedMaxDegree src tgt

/-- Default base step size `η = 1 / √(2 d_max)` (`\eqref{e-eta}`, `L695`). -/
def pdmcfDefaultEta {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) : ℝ≥0 :=
  ⟨1 / Real.sqrt (2 * (DirectedGraph.directedMaxDegree src tgt : ℝ)), by positivity⟩

theorem pdmcfDefaultEta_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src tgt : E → V} (hd : 0 < DirectedGraph.directedMaxDegree src tgt) :
    0 < pdmcfDefaultEta src tgt := by
  change (0 : ℝ) < 1 / Real.sqrt (2 * (DirectedGraph.directedMaxDegree src tgt : ℝ))
  have hd' : (0 : ℝ) < DirectedGraph.directedMaxDegree src tgt := Nat.cast_pos.2 hd
  positivity

theorem pdmcfDefaultEta_le_inv_opNorm {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src tgt : E → V} (hd : 0 < DirectedGraph.directedMaxDegree src tgt) :
    (pdmcfDefaultEta src tgt : ℝ) * ‖mcfFlowOp src tgt‖ ≤ 1 := by
  classical
  have hd' : (0 : ℝ) < 2 * (DirectedGraph.directedMaxDegree src tgt : ℝ) := by
    have : (0 : ℝ) < DirectedGraph.directedMaxDegree src tgt := Nat.cast_pos.2 hd; positivity
  calc (pdmcfDefaultEta src tgt : ℝ) * ‖mcfFlowOp src tgt‖
      ≤ (1 / Real.sqrt (2 * (DirectedGraph.directedMaxDegree src tgt : ℝ))) *
          Real.sqrt (2 * (DirectedGraph.directedMaxDegree src tgt : ℝ)) :=
        mul_le_mul_of_nonneg_left (opNorm_mcfFlowOp_le_sqrt_two_mul_maxDegree src tgt)
          (by positivity)
    _ = 1 := one_div_mul_cancel (Real.sqrt_pos.2 hd').ne'

/-- Algorithmic hyperparameters for `PDMCF` (`\label{pdhg-alg}`, `L640–775`). -/
structure PdmcfParams where
  /-- Base step size `η ≤ 1 / ‖A‖_2`. -/
  eta : ℝ≥0
  /-- Over-relaxation parameter `ρ ∈ (0, 2)` (default `1.9`). -/
  rho : ℝ
  /-- Primal-weight smoothing exponent `θ ∈ [0, 1]` (default `0.5`). -/
  theta : ℝ
  /-- Adaptation period `k^{adapt} ≥ 1` (default `100`). -/
  kAdapt : ℕ
  /-- Residual threshold `τ > 0` gating primal weight updates (default `10⁻⁵`). -/
  tau : ℝ
  /-- Optional iteration horizon after which `ω^k` is frozen (`L675–678`). -/
  freezeAfter : Option ℕ

/-- State `(F^{k-1/2}, Y^k, ω^k)` of `PDMCF` at iteration `k` (`\label{pdhg-alg}`, `L704–756`). -/
structure PdmcfState (V E : Type*) where
  /-- Current over-relaxed primal iterate `F^{k-1/2}`. -/
  F : EuclideanSpace ℝ (V × E)
  /-- Current over-relaxed dual iterate `Y^k`. -/
  Y : EuclideanSpace ℝ (V × V)
  /-- Current primal weight `ω^k > 0`. -/
  omega : ℝ≥0

/-- Entrywise dual proximal step `Ŷ^{k+1}` in `PDMCF` (`L728–732`), matching
`prox_{β^k (-U)^*}(Y^k - β^k F^{k+1} Aᵀ)` (`L572–580`). -/
theorem pdmcfDualHalfStep_eq_proximalMap {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {src tgt : E → V} {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j))
    (hu_mono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Ioi 0))
    {β : ℝ≥0} (hβ : 0 < β) (Y : EuclideanSpace ℝ (V × V)) (FNext : EuclideanSpace ℝ (V × E))
    (i j : V) :
    (if i = j then (0 : ℝ) else
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (u i j))) β
        (Y (i, j) + (β : ℝ) * mcfFlowOp src tgt FNext (i, j))) =
    TauCeti.proximalMap
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u)) β
      (Y + (β : ℝ) • mcfFlowOp src tgt FNext) (i, j) := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, proximalMap_fenchelConjugate_mcfExtNegUtility_self hu_conc hu_mono hβ]
  · rw [ite_eq_right hij, proximalMap_fenchelConjugate_mcfExtNegUtility_ne hu_conc hu_mono hβ _ hij]
    rfl

/-- Single iteration `k → k + 1` of Algorithm `PDMCF` (`\label{pdhg-alg}`, `L709–756`). -/
def pdmcfAdaptiveStep {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (params : PdmcfParams)
    (k : ℕ) (st : PdmcfState V E) : PdmcfState V E :=
  let steps := pdmcfStepSizes params.eta st.omega
  let α := steps.1
  let β := steps.2
  let FHat := mcfFlowProj c (st.F + (α : ℝ) •
    (flowToMat V E).symm (trafficToMat V st.Y * mcfIncMatrix src tgt))
  let FExtrap := (2 : ℝ) • FHat - st.F
  let argY := st.Y + (β : ℝ) • mcfFlowOp src tgt FExtrap
  let YHat : EuclideanSpace ℝ (V × V) := WithLp.toLp 2 fun p ↦
    if p.1 = p.2 then 0 else
      TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (u p.1 p.2))) β (argY p)
  let FNext := params.rho • FHat + (1 - params.rho) • st.F
  let YNext := params.rho • YHat + (1 - params.rho) • st.Y
  let ΔF := ‖FNext - st.F‖
  let ΔY := ‖YNext - st.Y‖
  let active := (params.freezeAfter.all fun K₀ ↦ k < K₀) ∧
    0 < params.kAdapt ∧ k % params.kAdapt = 0 ∧ params.tau < ΔF ∧ params.tau < ΔY
  let ωNext : ℝ≥0 :=
    if active then
      ⟨max 0 (pdmcfPrimalWeightUpdate params.theta ΔF ΔY (st.omega : ℝ)), le_max_left _ _⟩
    else st.omega
  ⟨FNext, YNext, ωNext⟩

/-- Iterate sequence of Algorithm `PDMCF` initialized at `(F^{-1/2}, Y^0, ω^0 = 1)`
(`L702`, `L759–760`). -/
def pdmcfAdaptiveIter {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (params : PdmcfParams)
    (F₀ : EuclideanSpace ℝ (V × E) := 0)
    (Y₀ : EuclideanSpace ℝ (V × V) := mcfDualInit V) : ℕ → PdmcfState V E
  | 0 => ⟨F₀, Y₀, 1⟩
  | k + 1 => pdmcfAdaptiveStep src tgt c u params k (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k)

/-- Positivity of primal weights `ω^k > 0` across all iterations of `PDMCF` (`L652`). -/
theorem pdmcfAdaptiveIter_omega_pos {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) {params : PdmcfParams}
    (htau : 0 ≤ params.tau) (F₀ : EuclideanSpace ℝ (V × E)) (Y₀ : EuclideanSpace ℝ (V × V))
    (k : ℕ) : 0 < (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).omega := by
  induction k with
  | zero => exact zero_lt_one
  | succ k ih =>
    dsimp only [pdmcfAdaptiveIter, pdmcfAdaptiveStep]
    by_cases hact : (params.freezeAfter.all fun K₀ ↦ k < K₀) ∧
      0 < params.kAdapt ∧ k % params.kAdapt = 0 ∧
      params.tau < ‖params.rho • mcfFlowProj c ((pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).F +
        ((pdmcfStepSizes params.eta (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).omega).1 : ℝ) •
          (flowToMat V E).symm
            (trafficToMat V (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).Y *
              mcfIncMatrix src tgt)) +
        (1 - params.rho) • (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).F -
        (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).F‖ ∧
      params.tau < ‖params.rho • (WithLp.toLp 2 fun p : V × V ↦
        if p.1 = p.2 then 0 else
          TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (u p.1 p.2)))
            (pdmcfStepSizes params.eta (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).omega).2
            (((pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).Y +
              ((pdmcfStepSizes params.eta
                (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).omega).2 : ℝ) •
                mcfFlowOp src tgt ((2 : ℝ) • mcfFlowProj c
                  ((pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).F +
                    ((pdmcfStepSizes params.eta
                      (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).omega).1 : ℝ) •
                      (flowToMat V E).symm
                        (trafficToMat V (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).Y *
                          mcfIncMatrix src tgt)) -
                  (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).F)) p)) +
        (1 - params.rho) • (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).Y -
        (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ k).Y‖
    · simp only [hact, ← NNReal.coe_lt_coe, NNReal.coe_zero]
      exact lt_max_of_lt_right (pdmcfPrimalWeightUpdate_pos params.theta
        (lt_of_le_of_lt htau hact.2.2.2.1) (lt_of_le_of_lt htau hact.2.2.2.2)
        (NNReal.coe_pos.2 ih))
    · simp only [hact]
      exact ih

/-- Diagonal invariance `Y^k_{ii} = 0` for all `k ≥ 1` (and for `k = 0` under standard `Y^0 =
mcfDualInit V`) (`L574–576`, `L731`, `L760`). -/
theorem pdmcfAdaptiveIter_diag_zero {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (params : PdmcfParams)
    (F₀ : EuclideanSpace ℝ (V × E)) (k : ℕ) (i : V) :
    (pdmcfAdaptiveIter src tgt c u params F₀ (mcfDualInit V) k).Y (i, i) = 0 := by
  induction k with
  | zero => exact mcfDualInit_apply_self i
  | succ k ih =>
    simp [pdmcfAdaptiveIter, pdmcfAdaptiveStep, ih]

/-- Convergence of adaptive `PDMCF` when primal-weight adaptation stops after `K₀` iterations
(`L675–678`): the tail sequence coincides with fixed-parameter over-relaxed PDHG and converges
to a saddle point `(F★, Y★)` with `IsMcfOptimal src tgt c u F★`. -/
theorem tendsto_pdmcfAdaptiveIter_of_freeze {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Nontrivial V] {src tgt : E → V}
    (hconn : ∀ u v : V, Nonempty (@Quiver.Path V (DirectedGraph.DirectedEdgeQuiver src tgt) u v))
    {c : E → ℝ} (hc : ∀ e, 0 < c e) {u : V → V → ℝ → ℝ}
    (hu_conc : ∀ i j, i ≠ j → StrictConcaveOn ℝ (Ioi 0) (u i j))
    (hu_mono : ∀ i j, i ≠ j → StrictMonoOn (u i j) (Ioi 0))
    (hu_diff : ∀ i j, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0))
    (hu_inada : ∀ i j, i ≠ j → Tendsto (u i j) (𝓝[>] 0) atBot)
    {params : PdmcfParams} (hη_pos : 0 < params.eta)
    (hη_bound : (params.eta : ℝ) * ‖mcfFlowOp src tgt‖ ≤ 1)
    (hρ0 : 0 < params.rho) (hρ2 : params.rho < 2) (htau : 0 ≤ params.tau)
    {K₀ : ℕ} (hfreeze : params.freezeAfter = some K₀)
    (F₀ : EuclideanSpace ℝ (V × E)) (Y₀ : EuclideanSpace ℝ (V × V)) :
    let st₀ := pdmcfAdaptiveIter src tgt c u params F₀ Y₀ K₀
    let steps₀ := pdmcfStepSizes params.eta st₀.omega
    ∃ (FStar : EuclideanSpace ℝ (V × E)) (YStar : EuclideanSpace ℝ (V × V)),
      IsMcfReducedLagrangianSaddle src tgt c u FStar YStar ∧
      IsMcfOptimal src tgt c u FStar ∧
      (∀ m : ℕ, ((pdmcfAdaptiveIter src tgt c u params F₀ Y₀ (K₀ + m)).F,
          (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ (K₀ + m)).Y) =
        pdmcfFixedIter src tgt c u steps₀.1 steps₀.2 params.rho st₀.F st₀.Y m) ∧
      Tendsto (fun m ↦ ((pdmcfAdaptiveIter src tgt c u params F₀ Y₀ (K₀ + m)).F,
          (pdmcfAdaptiveIter src tgt c u params F₀ Y₀ (K₀ + m)).Y))
        atTop (𝓝 (FStar, YStar)) := by
  intro st₀ steps₀
  have hω₀_pos : 0 < st₀.omega := pdmcfAdaptiveIter_omega_pos src tgt c u htau F₀ Y₀ K₀
  have hα₀ : 0 < steps₀.1 := div_pos hη_pos hω₀_pos
  have hβ₀ : 0 < steps₀.2 := mul_pos hη_pos hω₀_pos
  have hstep_le : (steps₀.1 : ℝ) * (steps₀.2 : ℝ) * ‖mcfFlowOp src tgt‖ ^ 2 ≤ 1 :=
    pdmcfStepSizes_le_inv_opNorm_sq (mcfFlowOp src tgt) hω₀_pos hη_bound
  have hU_conc : ∀ i j, i ≠ j → ConcaveOn ℝ (Ioi 0) (u i j) :=
    fun i j hij ↦ (hu_conc i j hij).concaveOn
  have hU_mono : ∀ i j, i ≠ j → MonotoneOn (u i j) (Ioi 0) :=
    fun i j hij ↦ (hu_mono i j hij).monotoneOn
  have htail : ∀ m : ℕ,
      pdmcfAdaptiveIter src tgt c u params F₀ Y₀ (K₀ + m) =
        ⟨(pdmcfFixedIter src tgt c u steps₀.1 steps₀.2 params.rho st₀.F st₀.Y m).1,
          (pdmcfFixedIter src tgt c u steps₀.1 steps₀.2 params.rho st₀.F st₀.Y m).2,
          st₀.omega⟩ := by
    intro m
    induction m with
    | zero =>
      dsimp only [st₀, pdmcfFixedIter]
      cases pdmcfAdaptiveIter src tgt c u params F₀ Y₀ K₀
      rfl
    | succ m ih =>
      rw [← Nat.add_assoc, pdmcfAdaptiveIter, ih]
      have hnot_act : ∀ P Q : Prop, ¬((params.freezeAfter.all fun k₀ ↦ K₀ + m < k₀) ∧ P ∧ Q) := by
        intro P Q
        simp [hfreeze, Nat.not_lt_of_ge (Nat.le_add_right K₀ m)]
      set prev := pdmcfFixedIter src tgt c u steps₀.1 steps₀.2 params.rho st₀.F st₀.Y m
      set FHat := mcfFlowProj c (prev.1 + (steps₀.1 : ℝ) •
        (flowToMat V E).symm (trafficToMat V prev.2 * mcfIncMatrix src tgt))
      set FExtrap := (2 : ℝ) • FHat - prev.1
      have hYHat : (WithLp.toLp 2 fun p : V × V ↦
          if p.1 = p.2 then 0 else
            TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (u p.1 p.2)))
              steps₀.2 ((prev.2 + (steps₀.2 : ℝ) • mcfFlowOp src tgt FExtrap) p)) =
          TauCeti.proximalMap
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u))
            steps₀.2 (prev.2 + (steps₀.2 : ℝ) • mcfFlowOp src tgt FExtrap) := by
        ext ⟨i, j⟩
        exact pdmcfDualHalfStep_eq_proximalMap hU_conc hU_mono hβ₀ prev.2 FExtrap i j
      simp only [pdmcfAdaptiveStep, hnot_act _ _, ↓reduceIte, pdmcfFixedIter, pdmcfFixedStep,
        pdmcfFixedHalfStep]
      change PdmcfState.mk (params.rho • FHat + (1 - params.rho) • prev.1)
        (params.rho • (WithLp.toLp 2 fun p : V × V ↦
          if p.1 = p.2 then 0 else
            TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ ℝ) (uExtNeg (u p.1 p.2)))
              steps₀.2 ((prev.2 + (steps₀.2 : ℝ) • mcfFlowOp src tgt FExtrap) p)) +
          (1 - params.rho) • prev.2) st₀.omega =
        PdmcfState.mk (params.rho • FHat + (1 - params.rho) • prev.1)
          (params.rho • TauCeti.proximalMap
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (V × V))) (mcfExtNegUtility u))
            steps₀.2 (prev.2 + (steps₀.2 : ℝ) • mcfFlowOp src tgt FExtrap) +
            (1 - params.rho) • prev.2) st₀.omega
      rw [hYHat]
  obtain ⟨FStar, YStar, hsad, hopt, hlim, _⟩ := tendsto_pdmcfFixedIter hconn hc hu_conc hu_mono
    hu_diff hu_inada hα₀ hβ₀ hstep_le hρ0 hρ2 st₀.F st₀.Y
  refine ⟨FStar, YStar, hsad, hopt, fun m ↦ ?_, ?_⟩
  · rw [htail m]
  · refine hlim.congr fun m ↦ ?_
    rw [htail m]

/-- Stopping criterion `r^{k+1} < n m ε` for `PDMCF` (`L711–713`, `L770–774`). -/
def pdmcfStoppingTest {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (c : E → ℝ) (u : V → V → ℝ → ℝ) (params : PdmcfParams)
    (st : PdmcfState V E) (ε : ℝ) : Prop :=
  let α := (pdmcfStepSizes params.eta st.omega).1
  let Q := st.F + (α : ℝ) •
    (flowToMat V E).symm (trafficToMat V st.Y * mcfIncMatrix src tgt)
  mcfOptResidual src tgt c u Q <
    (((Fintype.card V : ℝ) * (Fintype.card E : ℝ) * ε : ℝ) : EReal)

/-- Held–Wolfe–Crowder sorted-threshold simplex projection formula (`L559–568`, `L784–791`): on
every commodity column `ℓ` whose positive part exceeds `c_ℓ > 0`, `Π(Q)_{·,ℓ} = (q_ℓ - μ_ℓ 1)_+`
with `μ_ℓ = (∑_{i=1}^t q'_{ℓ,i} - c_ℓ) / t` for the largest index `t` with
`q'_{ℓ,t} > (∑_{i=1}^t q'_{ℓ,i} - c_ℓ) / t`. -/
theorem flowCol_mcfFlowProj_apply_eq_sorted {V E : Type*} [Fintype V] [Fintype E] {c : E → ℝ}
    (hc : ∀ e, 0 < c e) (Q : EuclideanSpace ℝ (V × E)) (e : E)
    (hlt : c e < ∑ i : V, max 0 (flowCol Q e i)) (i : V) :
    mcfFlowProj c Q (i, e) =
      max 0 (Q (i, e) - BoxProjection.budgetSortedDualMult (c e) (flowCol Q e)) := by
  have hcol := congr_fun (congrArg WithLp.ofLp
    (flowCol_mcfFlowProj_eq (fun e' ↦ (hc e').le) Q e)) i
  have hlt' : c e < ∑ i : V, max 0 (WithLp.ofLp (flowCol Q e) i) := by
    simpa [flowCol_apply] using hlt
  simpa [flowCol_apply] using hcol.trans
    (BoxProjection.budgetSimplexProj_apply_eq_sorted (hc e) hlt' i)

/-- End-to-end witness on `DirectedGraph.bidirectedTwo` with default `η = 1 / √(2 d_max) = 1 / 2`
and `ρ = 19 / 10`: `d_max = 2`, `η ‖K‖ ≤ 1`, and fixed-parameter `PDMCF` converges to a saddle
point `(F★, Y★)` with `IsMcfOptimal` and `r(Q_k) → 0`. -/
theorem bidirectedTwo_pdmcf_convergence_witness :
    let src := DirectedGraph.bidirectedTwoSrc
    let tgt := DirectedGraph.bidirectedTwoTgt
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let u : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ s ↦ Real.log s
    let η : ℝ≥0 := pdmcfDefaultEta src tgt
    let ρ : ℝ := 19 / 10
    DirectedGraph.directedMaxDegree src tgt = 2 ∧
      (η : ℝ) * ‖mcfFlowOp src tgt‖ ≤ 1 ∧
      ∃ (FStar : EuclideanSpace ℝ (Fin 2 × Fin 2)) (YStar : EuclideanSpace ℝ (Fin 2 × Fin 2)),
        IsMcfOptimal src tgt c u FStar ∧
        Tendsto (pdmcfFixedIter src tgt c u η η ρ 0 (mcfDualInit (Fin 2)))
          atTop (𝓝 (FStar, YStar)) ∧
        Tendsto (fun k ↦
          let z := pdmcfFixedIter src tgt c u η η ρ 0 (mcfDualInit (Fin 2)) k
          mcfOptResidual src tgt c u (z.1 + (η : ℝ) •
            (flowToMat (Fin 2) (Fin 2)).symm
              (trafficToMat (Fin 2) z.2 * mcfIncMatrix src tgt))) atTop (𝓝 0) := by
  intro src tgt c u η ρ
  have hdeg : DirectedGraph.directedMaxDegree src tgt = 2 := by
    rw [DirectedGraph.directedMaxDegree_def]
    decide
  have hd_pos : 0 < DirectedGraph.directedMaxDegree src tgt := by omega
  have hη_pos : 0 < η := pdmcfDefaultEta_pos hd_pos
  have hη_bound : (η : ℝ) * ‖mcfFlowOp src tgt‖ ≤ 1 := pdmcfDefaultEta_le_inv_opNorm hd_pos
  have hstep : (η : ℝ) * (η : ℝ) * ‖mcfFlowOp src tgt‖ ^ 2 ≤ 1 := by
    rw [← sq, ← mul_pow]
    nlinarith [mul_nonneg (NNReal.coe_nonneg η) (norm_nonneg (mcfFlowOp src tgt))]
  have hconn := bidirectedTwo_isMcfOptimal_log.1
  have hc : ∀ e : Fin 2, 0 < c e := bidirectedTwo_isMcfOptimal_log.2.1
  have hu_conc := bidirectedTwo_isMcfOptimal_log.2.2.1
  have hu_mono := bidirectedTwo_isMcfOptimal_log.2.2.2.1
  have hu_c1 : ∀ i j : Fin 2, i ≠ j → ContDiffOn ℝ 1 (u i j) (Ioi 0) :=
    fun _ _ _ ↦ Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx
  have hu_diff : ∀ i j : Fin 2, i ≠ j → DifferentiableOn ℝ (u i j) (Ioi 0) :=
    fun i j hij ↦ (hu_c1 i j hij).differentiableOn one_ne_zero
  have hu_inada := bidirectedTwo_isMcfOptimal_log.2.2.2.2.1
  obtain ⟨FStar, YStar, _, hopt, hz, _⟩ := tendsto_pdmcfFixedIter (ρ := ρ) hconn hc hu_conc
    hu_mono hu_diff hu_inada hη_pos hη_pos hstep (by norm_num) (by norm_num)
    0 (mcfDualInit (Fin 2))
  have hres := tendsto_mcfOptResidual_pdmcfFixedIter (ρ := ρ) hconn hc hu_conc hu_mono
    hu_c1 hu_inada hη_pos hη_pos hstep (by norm_num) (by norm_num) 0 (mcfDualInit (Fin 2))
  exact ⟨hdeg, hη_bound, FStar, YStar, hopt, hz, hres⟩

end AdaptiveAndAlgorithm

end Papers.arxiv_2501_17996
