module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "A $\mathcal
   C^\infty$-structure-based approach to traveling wave solutions of the gKdV equation",
   arXiv:2507.07112, https://arxiv.org/abs/2507.07112. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07112.CInfStructure

import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.Distribution.FlatChart
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Stepwise Pfaffian Integration for $\mathcal{C}^\infty$-Structures

This file formalizes Steps 2–7 of the stepwise Pfaffian integration procedure in Section 2 of
Antonio J. Pan-Collantes, *A $\mathcal{C}^\infty$-structures approach to finding traveling wave
solutions of the gKdV equation* (`arXiv:2507.07112`), under standard Lean axioms.

Given a $\mathcal{C}^\infty$-structure $(X_1, \ldots, X_m)$ for an $m$-th order ODE
$y_m = \phi(z, y, y_1, \ldots, y_{m-1})$ on an open set $U \subseteq J^{m-1}(\mathbb{R},
\mathbb{R})$ with contracted Pfaffian $1$-forms $\omega_1, \ldots, \omega_m$:

1. At any point where $\beta(p) \neq 0$, the wedge equation $\alpha \wedge \beta = 0$ holds iff
   $\ker \beta(p) \subseteq \ker \alpha(p)$; for $dI_m \wedge \omega_m = 0$, this yields the
   linear homogeneous first-order PDE system $Z(I_m) = 0, X_1(I_m) = 0, \ldots, X_{m-1}(I_m) = 0$.
2. Applying the Frobenius flat-chart theorem
   (`TauCeti.IsInvolutiveDistribution.exists_flatChart_extend`) to the smooth involutive rank-$m$
   distribution $\mathcal{S}(\{Z, X_1, \ldots, X_{m-1}\})$ on $U$ produces a local first integral
   $I_m$ with $dI_m \neq 0$ and $dI_m \wedge \omega_m = 0$.
3. Restricting along a level set $\Sigma_{(C)} = \{I = C\}$ where $dI \neq 0$ and $dI \wedge \omega
   = 0$ annihilates the pullback $\iota^* \omega = 0$.
4. Iterating across a nested reduction chain $\iota_m, \ldots, \iota_1$ annihilates all $m$
   Pfaffian $1$-forms under the composed parametrization $\iota_m \circ \cdots \circ \iota_1$.
5. Consequently, $\iota_m \circ \cdots \circ \iota_1$ parametrizes integral curves of $Z$ (hence
   explicit ODE solutions), and an implicit equation $I_1(z, y; C_2, \ldots, C_m) = C_1$ with
   $\partial_y I_1 \neq 0$ defines an implicit general solution of the ODE.

## Main declarations

* `Papers.arxiv_2507_07112.wedgeForm_one_one_eq_zero_iff` and
  `Papers.arxiv_2507_07112.IsCInfStructureOn.wedgeForm_dFunc_last_eq_zero_iff`: kernel-inclusion
  criterion for $1$-form wedge products and the first-order PDE system for
  $dI_m \wedge \omega_m = 0$.
* `Papers.arxiv_2507_07112.IsCInfStructureOn.exists_firstIntegral_last`: local Frobenius existence
  of the first integral $I_m$ with $dI_m \neq 0$ and $dI_m \wedge \omega_m = 0$.
* `Papers.arxiv_2507_07112.levelSet` and
  `Papers.arxiv_2507_07112.pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero`: level sets and
  pullback annihilation from $dI \wedge \omega = 0$.
* `Papers.arxiv_2507_07112.pfaffianComposeFrom`,
  `Papers.arxiv_2507_07112.PfaffianReductionChain`, and
  `Papers.arxiv_2507_07112.PfaffianReductionChain.pullbackForm_eq_zero`: stepwise Pfaffian
  reduction chains and annihilation of all $\omega_1, \ldots, \omega_m$ on $U_1$.
* `Papers.arxiv_2507_07112.IsCInfStructureOn.isODESolutionOn_of_pfaffianIntegralCurve` and
  `Papers.arxiv_2507_07112.IsCInfStructureOn.isODESolutionOn_of_implicitFirstIntegrals`:
  parametric and implicit general solution theorems for $m$-th order ODEs.

## Source correspondence

* `main_arxiv.tex`, Section 2 (`\label{cinfbasesmethod}`,
  lines 253–288): Step 2 (line 253), Steps 3–4 (lines 255–262), Steps 5–6 (lines 263–281), and
  Step 7 (lines 282–287).

## Formalization Notes

None.
-/

public section

noncomputable section

open Set Filter Function Module Bundle VectorField
open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2507_07112

/-! ### 1. Wedge-zero criterion and first-order linear homogeneous PDE system (Step 2) -/

/-- Evaluation of `dFunc f Set.univ` at `p` on a single tangent vector `v`. -/
theorem dFunc_apply_univ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (p v : Fin n → ℝ) :
    dFunc f Set.univ p ![v] = fderiv ℝ f p v := by
  rw [dFunc_apply, fderivWithin_univ]
  rfl

/-- **Wedge-zero criterion for $1$-forms**: if $\beta(p) \neq 0$, then
$(\alpha \wedge \beta)(p) = 0$ if and only if $\ker \beta(p) \subseteq \ker \alpha(p)$. -/
theorem wedgeForm_one_one_eq_zero_iff {n : ℕ} (α β : DiffForm n 1) (p : Fin n → ℝ)
    (hβ : β p ≠ 0) :
    wedgeForm α β p = 0 ↔ oneFormKer β p ≤ oneFormKer α p := by
  have hex : ∃ v₀ : Fin n → ℝ, β p ![v₀] ≠ 0 := by
    by_contra! hall
    apply hβ; ext w
    have hw : w = ![w 0] := by ext k; fin_cases k; rfl
    rw [hw]; exact hall (w 0)
  obtain ⟨v₀, hv₀⟩ := hex
  refine ⟨fun h v hv ↦ ?_, fun hle ↦ ?_⟩
  · rw [mem_oneFormKer_iff] at hv ⊢
    let v' : Fin n → ℝ := v
    have h0 : wedgeForm α β p ![v', v₀] = 0 := by simp [h]
    rw [wedgeForm_apply_one_one, hv, mul_zero, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hv₀
  · ext u
    have hu : u = ![u 0, u 1] := by ext k; fin_cases k <;> rfl
    rw [hu]
    change wedgeForm α β p ![u 0, u 1] = 0
    rw [wedgeForm_apply_one_one]
    set v : Fin n → ℝ := u 0
    set w : Fin n → ℝ := u 1
    let z : TangentSpace 𝓘(ℝ, Fin n → ℝ) p := β p ![w] • v - β p ![v] • w
    have hz_mem : z ∈ oneFormKer β p := by
      rw [mem_oneFormKer_iff, ← oneFormToCLM_apply]
      simp only [map_sub, map_smul, smul_eq_mul, oneFormToCLM_apply]
      ring
    have hzα : α p ![z] = 0 := mem_oneFormKer_iff.mp (hle hz_mem)
    rw [← oneFormToCLM_apply] at hzα
    simp only [map_sub, map_smul, smul_eq_mul, oneFormToCLM_apply] at hzα
    linarith

/-- **First-order PDE system from $dI_m \wedge \omega_m = 0$**: for a $\mathcal{C}^\infty$-structure
$(X_1, \ldots, X_m)$ on an open set $U \subseteq J^{m-1}(\mathbb{R}, \mathbb{R})$ ($m = m' + 1$)
and a function $I$ differentiable on $U$, at every $p \in U$, $dI(p) \wedge \omega_m(p) = 0$ iff
$Z(I)(p) = 0$ and $X_j(I)(p) = 0$ for all $1 \le j \le m - 1$. -/
theorem IsCInfStructureOn.wedgeForm_dFunc_last_eq_zero_iff {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U) (hU : IsOpen U)
    {I : JetSpace (m' + 1) → ℝ} (_hI : DifferentiableOn ℝ I U)
    {p : JetSpace (m' + 1)} (hp : p ∈ U) :
    wedgeForm (dFunc I U) (cinfPfaffianForm φ X (Fin.last m')) p = 0 ↔
      fderiv ℝ I p (odeVectorField φ p) = 0 ∧
        ∀ j : Fin m', fderiv ℝ I p (X ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ p) = 0 := by
  rw [wedgeForm_one_one_eq_zero_iff _ _ p (hC.cinfPfaffianForm_ne_zero (Fin.last m') hp)]
  refine ⟨fun hle ↦ ?_, fun hsys v hv ↦ ?_⟩
  · have hker_d : ∀ w : JetSpace (m' + 1),
        cinfPfaffianForm φ X (Fin.last m') p ![w] = 0 → fderiv ℝ I p w = 0 := by
      intro w hw
      have hw' : (w : TangentSpace 𝓘(ℝ, JetSpace (m' + 1)) p) ∈
          oneFormKer (cinfPfaffianForm φ X (Fin.last m')) p :=
        mem_oneFormKer_iff.mpr hw
      have hd' : dFunc I U p ![w] = 0 := mem_oneFormKer_iff.mp (hle hw')
      rwa [dFunc_apply_of_isOpen I hU hp] at hd'
    refine ⟨hker_d _ (cinfPfaffianForm_apply_odeVectorField φ X (Fin.last m') p), fun j ↦ ?_⟩
    refine hker_d _ (cinfPfaffianForm_apply_vecField_of_ne φ X (fun h ↦ ?_) p)
    have hval := congrArg Fin.val h
    simp at hval
    omega
  · let w : JetSpace (m' + 1) := v
    have hωm : cinfPfaffianForm φ X (Fin.last m') p ![w] = 0 := mem_oneFormKer_iff.mp hv
    have hli := hC.linearIndependent_fullFrame hp
    have hcard : Fintype.card (Fin (m' + 2)) = Module.finrank ℝ (JetSpace (m' + 1)) := by simp
    let B : Module.Basis (Fin (m' + 2)) ℝ (JetSpace (m' + 1)) :=
      basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hw_sum : w = ∑ r : Fin (m' + 2), B.repr w r • cinfFullFrame φ X r p := by
      simpa [B] using (B.sum_repr w).symm
    have hlast_zero : B.repr w (Fin.last (m' + 1)) = 0 := by
      have h1 : oneFormToCLM (cinfPfaffianForm φ X (Fin.last m')) p w = 0 := by
        rw [oneFormToCLM_apply]; exact hωm
      rw [hw_sum, map_sum] at h1
      have hsum_eq : (∑ r : Fin (m' + 2), B.repr w r *
          oneFormToCLM (cinfPfaffianForm φ X (Fin.last m')) p (cinfFullFrame φ X r p)) =
          B.repr w (Fin.last (m' + 1)) *
            cinfPfaffianForm φ X (Fin.last m') p ![X (Fin.last m') p] := by
        rw [Finset.sum_eq_single (Fin.last (m' + 1))]
        · rw [oneFormToCLM_apply]
          have hfl : cinfFullFrame φ X (Fin.last (m' + 1)) p = X (Fin.last m') p := by
            change cinfFullFrame φ X (Fin.last m').succ p = X (Fin.last m') p
            rw [cinfFullFrame_succ]
          rw [hfl]
        · intro r _ hne
          rw [oneFormToCLM_apply]
          rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
          · change (B.repr w) 0 *
              cinfPfaffianForm φ X (Fin.last m') p ![cinfPrefix φ X (Fin.last (m' + 1)) 0 p] = 0
            rw [cinfPrefix_zero, cinfPfaffianForm_apply_odeVectorField, mul_zero]
          · have hjne : j ≠ Fin.last m' := fun heq ↦ hne (congrArg Fin.succ heq)
            rw [cinfFullFrame_succ, cinfPfaffianForm_apply_vecField_of_ne φ X hjne p, mul_zero]
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      simp only [map_smul, smul_eq_mul] at h1
      rw [hsum_eq] at h1
      exact (mul_eq_zero.mp h1).resolve_right
        (hC.cinfPfaffianForm_apply_vecField_self_ne_zero (Fin.last m') hp)
    refine mem_oneFormKer_iff.mpr ?_
    change dFunc I U p ![w] = 0
    rw [dFunc_apply_of_isOpen I hU hp, Matrix.cons_val_zero, hw_sum, map_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
    · change (B.repr w) 0 * fderiv ℝ I p (cinfPrefix φ X (Fin.last (m' + 1)) 0 p) = 0
      rw [cinfPrefix_zero, hsys.1, mul_zero]
    · rcases eq_or_ne j (Fin.last m') with rfl | hjne
      · have hfl : (Fin.last m').succ = Fin.last (m' + 1) := rfl
        rw [hfl, hlast_zero, zero_mul]
      · have hjlt : j.val < m' := Nat.lt_of_le_of_ne (Fin.le_last j) (Fin.val_ne_of_ne hjne)
        have hjeq : j = ⟨j.val, Nat.lt_succ_of_lt hjlt⟩ := Fin.ext rfl
        rw [cinfFullFrame_succ, hjeq, hsys.2 ⟨j.val, hjlt⟩, mul_zero]

/-! ### 2. Frobenius local existence of the first integral $I_m$ (Step 2) -/

/-- The rank-$(m'+1)$ prefix frame $(Z, X_1, \ldots, X_{m'})$ of a $\mathcal{C}^\infty$-structure
on $U$ is a smooth constant-rank distribution frame on $U$ (including when $m' = 0$). -/
private theorem IsCInfStructureOn.smoothRank_prefix_pred {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U) :
    IsSmoothRankDistributionOn U (cinfPrefix φ X ⟨m', by omega⟩) := by
  cases m' with
  | zero =>
    rw [isSmoothRankDistributionOn_iff]
    refine ⟨fun i ↦ ?_, fun p _ ↦ ?_⟩
    · fin_cases i
      simpa [cinfPrefix_zero] using contDiffOn_odeVectorField hC.contDiffOn_rhs
    · have h0 : (fun i : Fin 1 ↦ cinfPrefix φ X (0 : Fin 2) i p) = fun _ ↦ odeVectorField φ p :=
        funext fun i ↦ by fin_cases i; exact congrFun (cinfPrefix_zero φ X (0 : Fin 2)) p
      change LinearIndependent ℝ (fun i : Fin 1 ↦ cinfPrefix φ X (0 : Fin 2) i p)
      rw [h0, linearIndependent_unique_iff]
      exact odeVectorField_ne_zero φ p
  | succ k' =>
    exact hC.smoothRank_prefix ⟨k', by omega⟩

/-- The rank-$(m'+1)$ prefix distribution $\mathcal{S}(\{Z, X_1, \ldots, X_{m'}\})$ of a
$\mathcal{C}^\infty$-structure on $U$ is involutive on $U$ (including when $m' = 0$). -/
private theorem IsCInfStructureOn.involutive_prefix_pred {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U) (hU : IsOpen U) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, JetSpace (m' + 1))
      (spanDist (cinfPrefix φ X ⟨m', by omega⟩)) U := by
  cases m' with
  | zero =>
    rw [isInvolutiveDistributionOn_iff_lieBracketWithin_mem hU hC.smoothRank_prefix_pred]
    intro a b p _
    fin_cases a; fin_cases b
    simp only [VectorField.lieBracketWithin_self, Pi.zero_apply]
    exact Submodule.zero_mem _
  | succ k' =>
    exact hC.involutive_prefix ⟨k', by omega⟩

/-- Existence of a nonzero linear functional vanishing on a proper subspace of a finite-dimensional
real vector space. -/
private theorem exists_linearMap_ne_zero_le_ker {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    (hW : Module.finrank ℝ W < Module.finrank ℝ E) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ W ≤ LinearMap.ker ℓ := by
  obtain ⟨T, hT⟩ := W.exists_isCompl
  have hsum : Module.finrank ℝ W + Module.finrank ℝ T = Module.finrank ℝ E := by
    rw [← Submodule.finrank_sup_add_finrank_inf_eq W T, hT.sup_eq_top, hT.inf_eq_bot,
      finrank_top, finrank_bot, add_zero]
  have hTpos : 0 < Module.finrank ℝ T := by omega
  have : Nontrivial T := Module.finrank_pos_iff.mp hTpos
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  let b := Module.Free.chooseBasis ℝ T
  have hne : b.repr t ≠ 0 := fun h ↦ ht (b.repr.injective (h.trans (map_zero b.repr).symm))
  have hex : ∃ i, b.repr t i ≠ 0 := by
    by_contra! hall; exact hne (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex
  let ψ : T →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
  refine ⟨ψ.comp (T.projectionOnto W hT.symm), fun h0 ↦ hi ?_, fun w hw ↦ ?_⟩
  · have h := DFunLike.congr_fun h0 (t : E)
    simpa [ψ, Submodule.projectionOnto_apply_left] using h
  · simp [LinearMap.mem_ker, Submodule.projectionOnto_apply_right hT.symm ⟨w, hw⟩]

/-- **Local Frobenius existence of $I_m$ (Step 2)**: around any point $p_0 \in U$ of a
$\mathcal{C}^\infty$-structure $(X_1, \ldots, X_m)$ on an open set $U$, there exist an open
neighborhood $V \subseteq U$ of $p_0$ and a smooth first integral $I : J^{m-1}(\mathbb{R},
\mathbb{R}) \to \mathbb{R}$ such that $dI(p) \neq 0$ and $dI(p) \wedge \omega_m(p) = 0$ for all
$p \in V$. -/
theorem IsCInfStructureOn.exists_firstIntegral_last {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hU : IsOpen U) (hC : IsCInfStructureOn φ X U)
    {p₀ : JetSpace (m' + 1)} (hp₀ : p₀ ∈ U) :
    ∃ (V : Set (JetSpace (m' + 1))) (I : JetSpace (m' + 1) → ℝ),
      IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ContDiffOn ℝ ∞ I V ∧
        (∀ p ∈ V, fderiv ℝ I p ≠ 0) ∧
        ∀ p ∈ V, wedgeForm (dFunc I V) (cinfPfaffianForm φ X (Fin.last m')) p = 0 := by
  classical
  let E := JetSpace (m' + 1)
  let U₀ : TopologicalSpace.Opens E := ⟨U, hU⟩
  let x₀ : U₀ := ⟨p₀, hp₀⟩
  have hneU₀ : Nonempty U₀ := ⟨x₀⟩
  let Y : Fin (m' + 1) → E → E := cinfPrefix φ X ⟨m', by omega⟩
  have hY_frame : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ (spanDist Y) Y U := by
    rw [← isSmoothRankDistributionOn_def]
    exact hC.smoothRank_prefix_pred
  have hY_inv : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) (spanDist Y) U :=
    hC.involutive_prefix_pred hU
  let e_chart : OpenPartialHomeomorph U₀ E := chartAt E x₀
  have he_eq : e_chart = U₀.openPartialHomeomorphSubtypeCoe hneU₀ := by
    change chartAt E x₀ = U₀.openPartialHomeomorphSubtypeCoe hneU₀
    rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq]
    exact OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (by ext; simp)
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) U₀ E ω :=
    e_chart.toPartialDiffeomorphOfMemMaximalAtlas (IsManifold.chart_mem_maximalAtlas x₀)
  have hΨ_src : Ψ.source = Set.univ := by
    rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_source, he_eq,
      U₀.openPartialHomeomorphSubtypeCoe_source]
  have hΨ_tgt : Ψ.target = U := by
    rw [OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_target, he_eq,
      U₀.openPartialHomeomorphSubtypeCoe_target]
    ext p
    rfl
  have hΨ_coe : (Ψ : U₀ → E) = Subtype.val := by
    funext x
    simp only [Ψ, OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas_apply, he_eq]
    rfl
  have hΨ_symm_apply : ∀ (p : E) (hp : p ∈ U), (Ψ.symm : E → U₀) p = ⟨p, hp⟩ := fun p hp ↦ by
    apply Subtype.ext
    have hp_tgt : p ∈ Ψ.target := hΨ_tgt.symm ▸ hp
    have hrt := Ψ.right_inv hp_tgt
    rwa [hΨ_coe] at hrt
  let D_U : Π x : U₀, Submodule ℝ (TangentSpace 𝓘(ℝ, E) x) :=
    fun x ↦ (spanDist Y (Ψ x)).comap (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ Ψ.source x).toLinearMap
  let Y_U : Fin (m' + 1) → Π x : U₀, TangentSpace 𝓘(ℝ, E) x :=
    fun i ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ (Y i) Ψ.source
  have hdom : Ψ.source ∩ Ψ ⁻¹' U = Set.univ := by
    rw [hΨ_src, hΨ_coe]
    ext x
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, x.2⟩⟩
  have hY_U_frame : TauCeti.IsDistributionFrameOn 𝓘(ℝ, E) ∞ D_U Y_U Set.univ := by
    rw [← hdom]
    exact hY_frame.comap_mfderivWithin Ψ (by simp)
  have hD_U : TauCeti.IsContMDiffDistribution 𝓘(ℝ, E) ∞ (m' + 1) D_U :=
    TauCeti.IsContMDiffDistribution.of_mem_nhds fun x ↦ ⟨Set.univ, Filter.univ_mem, Y_U, hY_U_frame⟩
  have hD_U_iff : ∀ (z : U₀) (v : TangentSpace 𝓘(ℝ, E) z),
      v ∈ D_U z ↔ (TauCeti.Manifold.tangentSpaceOpenEquiv z v : TangentSpace 𝓘(ℝ, E) (z : E)) ∈
        spanDist Y (z : E) := by
    intro z v
    simp only [D_U, Submodule.mem_comap, ContinuousLinearMap.coe_coe, hΨ_src, mfderivWithin_univ]
    have h1 : (Ψ : U₀ → E) = Subtype.val := hΨ_coe
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Ψ : U₀ → E) z v :
        TangentSpace 𝓘(ℝ, E) ((Ψ : U₀ → E) z)) ∈ spanDist Y ((Ψ : U₀ → E) z) ↔ _
    rw [h1, TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  have hY_inv_src : TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) (spanDist Y) Ψ.symm.source := by
    change TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) (spanDist Y) Ψ.target
    rwa [hΨ_tgt]
  have hinv_U : TauCeti.IsInvolutiveDistribution 𝓘(ℝ, E) D_U := by
    have hinv_all := Ψ.symm.isInvolutiveDistributionOn hY_inv_src (by simp)
      fun p hpU v ↦ by
        have hpU' : p ∈ U := by
          change p ∈ Ψ.target at hpU
          rwa [hΨ_tgt] at hpU
        rw [hΨ_symm_apply p hpU', hD_U_iff]
        have hcomp : (Subtype.val : U₀ → E) ∘ Ψ.symm =ᶠ[𝓝 p] id := by
          filter_upwards [hU.mem_nhds hpU'] with q hq
          change ((Ψ.symm : E → U₀) q : E) = q
          rw [hΨ_symm_apply q hq]
        have hd := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) hcomp
        have hΨs_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ.symm p :=
          (Ψ.symm.contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
            (Ψ.symm.open_source.mem_nhds hpU)
        have hchain := mfderiv_comp p (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) hΨs_md
        rw [hchain, TauCeti.Manifold.mfderiv_subtype_val, mfderiv_id] at hd
        have hval := DFunLike.congr_fun hd v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hval
        rw [Function.comp_apply, hΨ_symm_apply p hpU'] at hval
        change (TauCeti.Manifold.tangentSpaceOpenEquiv (⟨p, hpU'⟩ : U₀)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Ψ.symm p v) : TangentSpace 𝓘(ℝ, E) p) = v at hval
        exact iff_of_eq (congr_arg (· ∈ spanDist Y p) hval.symm)
    have htgt : Ψ.symm.target = Set.univ := by
      change Ψ.source = Set.univ
      exact hΨ_src
    rw [htgt, TauCeti.isInvolutiveDistributionOn_univ] at hinv_all
    exact hinv_all
  obtain ⟨Φ, W, hΦ_src, hx₀_src, hW_dim, hΦ_smooth, hΦ_flat, hΦ_inj⟩ :=
    hinv_U.exists_flatChart_extend (m := (⊤ : ℕ∞)) (by simp) (n := (⊤ : ℕ∞ω)) (by simp) hD_U
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)) (x := x₀))
  obtain ⟨ℓ, hℓ_ne, hW_ker⟩ := exists_linearMap_ne_zero_le_ker W (by
    rw [hW_dim, Module.finrank_fin_fun]; omega)
  let V : Set E := Subtype.val '' Φ.source
  let I : E → ℝ := fun p ↦ if hp : p ∈ U then ℓ (Φ ⟨p, hp⟩) else 0
  have hV_open : IsOpen V := hU.isOpenMap_subtype_val Φ.source hΦ_src
  have hp₀V : p₀ ∈ V := ⟨x₀, hx₀_src, rfl⟩
  have hVU : V ⊆ U := Subtype.coe_image_subset U Φ.source
  have hI_eq : ∀ z ∈ Φ.source, I (z : E) = ℓ.toContinuousLinearMap (Φ z) := fun z _ ↦ by
    simp [I]
  have hI_smooth : ContDiffOn ℝ ∞ I V := by
    have hΨ_V : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Ψ.symm : E → U₀) V :=
      (Ψ.symm.contMDiffOn.mono (by
        change V ⊆ Ψ.target
        rwa [hΨ_tgt])).of_le le_top
    have hcomp : ContDiffOn ℝ ∞ (fun p : E ↦ ℓ.toContinuousLinearMap (Φ (Ψ.symm p))) V := by
      refine contMDiffOn_iff_contDiffOn.mp ?_
      refine ℓ.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn
        (hΦ_smooth.comp hΨ_V ?_)
      rintro p ⟨z, hz, rfl⟩
      change (Ψ.symm : E → U₀) (z : E) ∈ Φ.source
      rw [hΨ_symm_apply (z : E) z.2]
      exact hz
    refine hcomp.congr fun p hpV ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hpV
    rw [hI_eq z hz, hΨ_symm_apply (z : E) z.2]
  have hfderiv_eq : ∀ (z : U₀) (hz : z ∈ Φ.source) (v : E),
      fderiv ℝ I (z : E) v = ℓ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v) := by
    intro z hz v
    have hev : I ∘ (Subtype.val : U₀ → E) =ᶠ[𝓝 z] ℓ.toContinuousLinearMap ∘ Φ := by
      filter_upwards [hΦ_src.mem_nhds hz] with w hw
      exact hI_eq w hw
    have h1 := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)) hev
    have hΦd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z :=
      (hΦ_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (hΦ_src.mem_nhds hz)
    have hchain := mfderiv_comp z
      ((ℓ.toContinuousLinearMap.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)) hΦd
    let v' : TangentSpace 𝓘(ℝ, E) z := v
    have hval := DFunLike.congr_fun h1 v'
    rw [hchain] at hval
    have hleft : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (I ∘ (Subtype.val : U₀ → E)) z v' = fderiv ℝ I (z : E) v := by
      rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply v']
      let v'' : TangentSpace 𝓘(ℝ, E) (z : E) := v
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) I (z : E) v'' = fderiv ℝ I (z : E) v
      rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv]
      rfl
    have hright : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ℓ.toContinuousLinearMap (Φ z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v') = ℓ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v') := by
      rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv, ℓ.toContinuousLinearMap.fderiv]
      rfl
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (I ∘ (Subtype.val : U₀ → E)) z v' =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) ℓ.toContinuousLinearMap (Φ z) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z v') at hval
    rw [hleft, hright] at hval
    exact hval
  refine ⟨V, I, hV_open, hp₀V, hVU, hI_smooth, fun p hpV ↦ ?_, fun p hpV ↦ ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hpV
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z).toLinearMap :=
      LinearMap.injective_iff_surjective.mp (hΦ_inj z hz)
    obtain ⟨w, hw⟩ : ∃ w : E, ℓ w ≠ 0 := by
      by_contra! h0; exact hℓ_ne (LinearMap.ext h0)
    obtain ⟨v, hv⟩ := hsurj w
    intro h0
    have hv0 : fderiv ℝ I (z : E) (v : E) = 0 :=
      (DFunLike.congr_fun h0 (v : E)).trans (zero_apply (x := (v : E)))
    have h1 : fderiv ℝ I (z : E) (v : E) = ℓ ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z).toLinearMap v) :=
      hfderiv_eq z hz (v : E)
    rw [h1, hv] at hv0
    exact hw hv0
  · obtain ⟨z, hz, rfl⟩ := hpV
    rw [(hC.mono hVU).wedgeForm_dFunc_last_eq_zero_iff hV_open
      (hI_smooth.differentiableOn (by simp)) ⟨z, hz, rfl⟩]
    have hmem_ker : ∀ u ∈ spanDist Y (z : E), fderiv ℝ I (z : E) u = 0 := by
      intro u hu
      rw [hfderiv_eq z hz u]
      have hu' : (u : TangentSpace 𝓘(ℝ, E) z) ∈ D_U z :=
        (hD_U_iff z u).mpr ((TauCeti.Manifold.tangentSpaceOpenEquiv_apply z u).symm ▸ hu)
      have hmap : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ z u ∈ W := by
        rw [← hΦ_flat z hz]
        exact Submodule.mem_map_of_mem hu'
      exact hW_ker hmap
    refine ⟨hmem_ker _ ?_, fun j ↦ hmem_ker _ ?_⟩
    · rw [← cinfPrefix_zero φ X ⟨m', by omega⟩]
      exact apply_mem_spanDist Y 0 (z : E)
    · rw [← cinfPrefix_succ φ X ⟨m', by omega⟩ j]
      exact apply_mem_spanDist Y j.succ (z : E)

/-! ### 3. Level sets and pullback annihilation (Steps 3–4) -/

/-- Level set $\Sigma_{(C)} = \{p \in \mathbb{R}^n \mid I(p) = C\}$ of a scalar function $I$. -/
def levelSet {n : ℕ} (I : (Fin n → ℝ) → ℝ) (C : ℝ) : Set (Fin n → ℝ) :=
  {p | I p = C}

/-- Unfolding formula for `levelSet`. -/
theorem levelSet_def {n : ℕ} (I : (Fin n → ℝ) → ℝ) (C : ℝ) :
    levelSet I C = {p | I p = C} := by rfl

/-- Membership in `levelSet I C` is equality `I p = C`. -/
@[simp, grind =]
theorem mem_levelSet_iff {n : ℕ} {I : (Fin n → ℝ) → ℝ} {C : ℝ} {p : Fin n → ℝ} :
    p ∈ levelSet I C ↔ I p = C := by rfl

/-- If $I \circ \iota$ is locally constant near $q$, then its Fréchet derivative at $q$ vanishes. -/
theorem fderiv_comp_eq_zero_of_eventuallyEq_const {k n : ℕ} {I : (Fin n → ℝ) → ℝ}
    {ι : (Fin k → ℝ) → (Fin n → ℝ)} {q : Fin k → ℝ} {C : ℝ}
    (hconst : ∀ᶠ r in 𝓝 q, I (ι r) = C) :
    fderiv ℝ (I ∘ ι) q = 0 :=
  (Filter.EventuallyEq.fderiv_eq hconst).trans (fderiv_const_apply C)

/-- **Pullback annihilation on level sets (Steps 3–4)**: if $dI(\iota(q)) \neq 0$,
$(dI \wedge \eta)(\iota(q)) = 0$, and $D(I \circ \iota)(q) = 0$ (for instance when $\iota$ maps a
neighborhood of $q$ into a level set $\{I = C\}$), then $(\iota^* \eta)(q) = 0$. -/
theorem pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero {k n : ℕ} {η : DiffForm n 1}
    {I : (Fin n → ℝ) → ℝ} {ι : (Fin k → ℝ) → (Fin n → ℝ)} {q : Fin k → ℝ}
    (hI : DifferentiableAt ℝ I (ι q)) (hι : DifferentiableAt ℝ ι q)
    (hcomp0 : fderiv ℝ (I ∘ ι) q = 0) (hdI : fderiv ℝ I (ι q) ≠ 0)
    (hwedge : wedgeForm (dFunc I Set.univ) η (ι q) = 0) :
    pullbackForm ι η q = 0 := by
  have hdI_form : dFunc I Set.univ (ι q) ≠ 0 := by
    intro h0
    apply hdI; ext v
    have hv : dFunc I Set.univ (ι q) ![v] = 0 := by simp [h0]
    rwa [dFunc_apply_univ] at hv
  have hwedge_symm : wedgeForm η (dFunc I Set.univ) (ι q) = 0 := by
    ext u
    have hu : u = ![u 0, u 1] := by ext r; fin_cases r <;> rfl
    have h0 : wedgeForm (dFunc I Set.univ) η (ι q) ![u 0, u 1] = 0 :=
      congrFun (congrArg DFunLike.coe hwedge) ![u 0, u 1]
    rw [hu]
    change wedgeForm η (dFunc I Set.univ) (ι q) ![u 0, u 1] = 0
    rw [wedgeForm_apply_one_one]
    rw [wedgeForm_apply_one_one] at h0
    linarith
  have hker := (wedgeForm_one_one_eq_zero_iff η (dFunc I Set.univ) (ι q) hdI_form).mp hwedge_symm
  ext u
  change pullbackForm ι η q u = 0
  rw [pullbackForm_apply]
  have hu : (fun i : Fin 1 ↦ fderiv ℝ ι q (u i)) = ![fderiv ℝ ι q (u 0)] := by
    ext r; fin_cases r; rfl
  rw [hu]
  let w0 : TangentSpace 𝓘(ℝ, Fin n → ℝ) (ι q) := fderiv ℝ ι q (u 0)
  have hw0 : w0 ∈ oneFormKer (dFunc I Set.univ) (ι q) := by
    rw [mem_oneFormKer_iff, dFunc_apply_univ]
    have hchain := fderiv_comp q hI hι
    have hval := DFunLike.congr_fun hchain (u 0)
    rw [ContinuousLinearMap.comp_apply] at hval
    rw [← hval, hcomp0, zero_apply]
  exact mem_oneFormKer_iff.mp (hker hw0)

/-! ### 4. Inductive stepwise Pfaffian reduction chain (Steps 5–6) -/

/-- Auxiliary downward composition $\iota_m \circ \cdots \circ \iota_{r+1}$ for $r + d = m$. -/
def pfaffianComposeFromAux {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)) :
    ∀ (d r : ℕ), r + d = m → (Fin (r + 1) → ℝ) → JetSpace m
  | 0, _, hdr => hdr ▸ id
  | d + 1, r, hdr =>
    let k : Fin m := ⟨r, by omega⟩
    pfaffianComposeFromAux param d (r + 1) (by omega) ∘ param k

/-- Partial composition $\iota_m \circ \cdots \circ \iota_{j+1} : \mathbb{R}^{j+1} \to
J^{m-1}(\mathbb{R}, \mathbb{R})$ of the reduction parametrizations from stage $j$ up to the
ambient jet space. -/
def pfaffianComposeFrom {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ))
    (j : Fin (m + 1)) : (Fin (j.val + 1) → ℝ) → JetSpace m :=
  pfaffianComposeFromAux param (m - j.val) j.val
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

/-- Unfolding formula for `pfaffianComposeFrom`. -/
theorem pfaffianComposeFrom_def {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ))
    (j : Fin (m + 1)) :
    pfaffianComposeFrom param j =
      pfaffianComposeFromAux param (m - j.val) j.val
        (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) := by rfl

/-- At the top index `Fin.last m`, `pfaffianComposeFrom param (Fin.last m)` is the identity. -/
@[simp, grind =]
theorem pfaffianComposeFrom_last {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)) :
    pfaffianComposeFrom param (Fin.last m) = id := by
  rw [pfaffianComposeFrom_def]
  have hsub : m - (Fin.last m).val = 0 := Nat.sub_self m
  generalize_proofs h1
  revert h1
  rw [hsub]
  intro h1
  rfl

/-- Stepping down from `k.succ` to `k.castSucc` precomposes with `param k`. -/
theorem pfaffianComposeFrom_castSucc {m : ℕ}
    (param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ))
    (k : Fin m) :
    pfaffianComposeFrom param k.castSucc = pfaffianComposeFrom param k.succ ∘ param k := by
  rw [pfaffianComposeFrom_def, pfaffianComposeFrom_def]
  have hsub : m - (k.castSucc).val = (m - (k.succ).val) + 1 := by simp; omega
  generalize_proofs h1 h2
  revert h1
  rw [hsub]
  intro h1
  rfl

/-- **Stepwise Pfaffian reduction chain (Steps 2–6)**: nested open domains $U_1, \ldots, U_{m+1} =
U$, local parametrizations $\iota_k : U_k \to U_{k+1}$, and first integrals $I_k$ on $U_{k+1}$
such that $\iota_k(U_k) \subseteq \{I_k = C_k\}$, $dI_k \neq 0$ on $U_{k+1}$, and
$dI_k \wedge (\iota_m \circ \cdots \circ \iota_{k+1})^* \omega_k = 0$ on $U_{k+1}$. -/
structure PfaffianReductionChain {m : ℕ} (φ : JetSpace m → ℝ)
    (X : Fin m → JetSpace m → JetSpace m) (U : Set (JetSpace m)) where
  /-- Open domains $U_{j+1} \subseteq \mathbb{R}^{j+1}$ for $0 \le j \le m$. -/
  domain : ∀ j : Fin (m + 1), Set (Fin (j.val + 1) → ℝ)
  /-- Each domain $U_{j+1}$ is open. -/
  isOpen_domain : ∀ j : Fin (m + 1), IsOpen (domain j)
  /-- The top domain $U_{m+1}$ equals $U$. -/
  domain_last : domain (Fin.last m) = U
  /-- Local parametrizations $\iota_{k+1} : \mathbb{R}^{k+1} \to \mathbb{R}^{k+2}$ for
  $0 \le k < m$. -/
  param : ∀ k : Fin m, (Fin (k.val + 1) → ℝ) → (Fin (k.val + 2) → ℝ)
  /-- Smoothness of each parametrization $\iota_{k+1}$ on $U_{k+1}$. -/
  contDiffOn_param : ∀ k : Fin m, ContDiffOn ℝ ∞ (param k) (domain k.castSucc)
  /-- Each parametrization $\iota_{k+1}$ maps $U_{k+1}$ into $U_{k+2}$. -/
  mapsTo_param : ∀ k : Fin m, Set.MapsTo (param k) (domain k.castSucc) (domain k.succ)
  /-- First integrals $I_{k+1} : \mathbb{R}^{k+2} \to \mathbb{R}$ at each reduction stage. -/
  firstIntegral : ∀ k : Fin m, (Fin (k.val + 2) → ℝ) → ℝ
  /-- Smoothness of $I_{k+1}$ on $U_{k+2}$. -/
  contDiffOn_firstIntegral : ∀ k : Fin m, ContDiffOn ℝ ∞ (firstIntegral k) (domain k.succ)
  /-- Non-degeneracy $dI_{k+1} \neq 0$ on $U_{k+2}$. -/
  fderiv_firstIntegral_ne_zero : ∀ k : Fin m, ∀ p ∈ domain k.succ,
    fderiv ℝ (firstIntegral k) p ≠ 0
  /-- Level-set constants $C_{k+1} \in \mathbb{R}$. -/
  levelConst : Fin m → ℝ
  /-- Each parametrization $\iota_{k+1}$ maps $U_{k+1}$ into the level set $\{I_{k+1} =
  C_{k+1}\}$. -/
  param_mem_levelSet : ∀ k : Fin m, ∀ q ∈ domain k.castSucc,
    param k q ∈ levelSet (firstIntegral k) (levelConst k)
  /-- Integrability equation $dI_{k+1} \wedge (\iota_m \circ \cdots \circ \iota_{k+2})^*
  \omega_{k+1} = 0$ on $U_{k+2}$. -/
  wedgeForm_firstIntegral_eq_zero : ∀ k : Fin m, ∀ p ∈ domain k.succ,
    wedgeForm (dFunc (firstIntegral k) Set.univ)
      (pullbackForm (pfaffianComposeFrom param k.succ) (cinfPfaffianForm φ X k)) p = 0

/-- Full composed parametrization $\iota_m \circ \cdots \circ \iota_1 : \mathbb{R}^1 \to
J^{m-1}(\mathbb{R}, \mathbb{R})$ of a `PfaffianReductionChain`. -/
def PfaffianReductionChain.fullParam {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) : (Fin 1 → ℝ) → JetSpace m :=
  pfaffianComposeFrom chain.param 0

/-- Unfolding formula for `PfaffianReductionChain.fullParam`. -/
theorem PfaffianReductionChain.fullParam_def {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) :
    chain.fullParam = pfaffianComposeFrom chain.param 0 := by rfl

/-- Each partial composition `pfaffianComposeFrom chain.param j` maps `chain.domain j` into `U`. -/
theorem PfaffianReductionChain.mapsTo_composeFrom {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) (j : Fin (m + 1)) :
    Set.MapsTo (pfaffianComposeFrom chain.param j) (chain.domain j) U := by
  have hall : ∀ (d r : ℕ) (hr : r < m + 1), m - r = d →
      Set.MapsTo (pfaffianComposeFrom chain.param ⟨r, hr⟩) (chain.domain ⟨r, hr⟩) U := by
    intro d
    induction d with
    | zero =>
      intro r hr hd
      have hrm : r = m := by omega
      have hfin : (⟨r, hr⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hrm
      rw [hfin, pfaffianComposeFrom_last]
      intro p hp
      rwa [← chain.domain_last]
    | succ d ih =>
      intro r hr hd
      let k : Fin m := ⟨r, by omega⟩
      change Set.MapsTo (pfaffianComposeFrom chain.param k.castSucc)
        (chain.domain k.castSucc) U
      rw [pfaffianComposeFrom_castSucc]
      exact (ih (r + 1) (by omega) (by omega)).comp (chain.mapsTo_param k)
  exact hall (m - j.val) j.val j.isLt rfl

/-- Each partial composition `pfaffianComposeFrom chain.param j` is $\mathcal{C}^\infty$ on
`chain.domain j`. -/
theorem PfaffianReductionChain.contDiffOn_composeFrom {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) (j : Fin (m + 1)) :
    ContDiffOn ℝ ∞ (pfaffianComposeFrom chain.param j) (chain.domain j) := by
  have hall : ∀ (d r : ℕ) (hr : r < m + 1), m - r = d →
      ContDiffOn ℝ ∞ (pfaffianComposeFrom chain.param ⟨r, hr⟩) (chain.domain ⟨r, hr⟩) := by
    intro d
    induction d with
    | zero =>
      intro r hr hd
      have hrm : r = m := by omega
      have hfin : (⟨r, hr⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hrm
      rw [hfin, pfaffianComposeFrom_last]
      exact contDiffOn_id
    | succ d ih =>
      intro r hr hd
      let k : Fin m := ⟨r, by omega⟩
      change ContDiffOn ℝ ∞ (pfaffianComposeFrom chain.param k.castSucc)
        (chain.domain k.castSucc)
      rw [pfaffianComposeFrom_castSucc]
      exact (ih (r + 1) (by omega) (by omega)).comp
        (chain.contDiffOn_param k) (chain.mapsTo_param k)
  exact hall (m - j.val) j.val j.isLt rfl

/-- At stage $j$, the partial composition $\iota_m \circ \cdots \circ \iota_{j+1}$ annihilates
every Pfaffian $1$-form $\omega_{i+1}$ with $j \le i < m$ on $U_{j+1}$. -/
theorem PfaffianReductionChain.pullbackForm_composeFrom_eq_zero {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) (j : Fin (m + 1)) (i : Fin m)
    (hji : j.val ≤ i.val) {q : Fin (j.val + 1) → ℝ} (hq : q ∈ chain.domain j) :
    pullbackForm (pfaffianComposeFrom chain.param j) (cinfPfaffianForm φ X i) q = 0 := by
  have hall : ∀ (d r : ℕ) (hr : r < m + 1), m - r = d → r ≤ i.val →
      ∀ {q : Fin (r + 1) → ℝ}, q ∈ chain.domain ⟨r, hr⟩ →
        pullbackForm (pfaffianComposeFrom chain.param ⟨r, hr⟩) (cinfPfaffianForm φ X i) q = 0 := by
    intro d
    induction d with
    | zero =>
      intro r hr hd hri _ _
      omega
    | succ d ih =>
      intro r hr hd hri q hq
      let k : Fin m := ⟨r, by omega⟩
      change pullbackForm (pfaffianComposeFrom chain.param k.castSucc)
        (cinfPfaffianForm φ X i) q = 0
      rw [pfaffianComposeFrom_castSucc]
      have hparam_diff : DifferentiableAt ℝ (chain.param k) q :=
        ((chain.contDiffOn_param k).differentiableOn (by simp)).differentiableAt
          ((chain.isOpen_domain k.castSucc).mem_nhds hq)
      have hcomp_diff : DifferentiableAt ℝ (pfaffianComposeFrom chain.param k.succ)
          (chain.param k q) :=
        ((chain.contDiffOn_composeFrom k.succ).differentiableOn (by simp)).differentiableAt
          ((chain.isOpen_domain k.succ).mem_nhds (chain.mapsTo_param k hq))
      rw [pullbackForm_comp_at hparam_diff hcomp_diff]
      rcases Nat.eq_or_lt_of_le hri with heq | hlt
      · have hik : k = i := Fin.ext heq
        have hI_diff : DifferentiableAt ℝ (chain.firstIntegral k) (chain.param k q) :=
          ((chain.contDiffOn_firstIntegral k).differentiableOn (by simp)).differentiableAt
            ((chain.isOpen_domain k.succ).mem_nhds (chain.mapsTo_param k hq))
        have hconst : ∀ᶠ r' in 𝓝 q,
            chain.firstIntegral k (chain.param k r') = chain.levelConst k := by
          filter_upwards [(chain.isOpen_domain k.castSucc).mem_nhds hq] with r' hr'
          exact chain.param_mem_levelSet k r' hr'
        have hres := pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero hI_diff hparam_diff
          (fderiv_comp_eq_zero_of_eventuallyEq_const hconst)
          (chain.fderiv_firstIntegral_ne_zero k (chain.param k q) (chain.mapsTo_param k hq))
          (chain.wedgeForm_firstIntegral_eq_zero k (chain.param k q) (chain.mapsTo_param k hq))
        rwa [← hik]
      · have hih := ih (r + 1) (by omega) (by omega) (by omega) (chain.mapsTo_param k hq)
        change pullbackForm (pfaffianComposeFrom chain.param k.succ) (cinfPfaffianForm φ X i)
          (chain.param k q) = 0 at hih
        ext v
        change pullbackForm (chain.param k)
          (pullbackForm (pfaffianComposeFrom chain.param k.succ) (cinfPfaffianForm φ X i)) q v = 0
        rw [pullbackForm_apply, hih]
        rfl
  exact hall (m - j.val) j.val j.isLt rfl hji hq

/-- **Main reduction theorem (Step 6)**: the composed parametrization
$\iota_m \circ \cdots \circ \iota_1 : U_1 \to U$ annihilates every Pfaffian $1$-form
$\omega_1, \ldots, \omega_m$ on $U_1$. -/
theorem PfaffianReductionChain.pullbackForm_eq_zero {m : ℕ} {φ : JetSpace m → ℝ}
    {X : Fin m → JetSpace m → JetSpace m} {U : Set (JetSpace m)}
    (chain : PfaffianReductionChain φ X U) (i : Fin m) {q : Fin 1 → ℝ} (hq : q ∈ chain.domain 0) :
    pullbackForm chain.fullParam (cinfPfaffianForm φ X i) q = 0 :=
  chain.pullbackForm_composeFrom_eq_zero 0 i (Nat.zero_le _) hq

/-! ### 5. Parametric and implicit general solution theorems (Step 7) -/

/-- Congruence of `IsODESolutionOn` along functions agreeing on an open domain `J`. -/
theorem IsODESolutionOn.congr {m : ℕ} {φ : JetSpace m → ℝ} {U : Set (JetSpace m)}
    {y₁ y₂ : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hsol : IsODESolutionOn φ U y₁ J)
    (hy : Set.EqOn y₁ y₂ J) : IsODESolutionOn φ U y₂ J := by
  have hev : ∀ z ∈ J, y₁ =ᶠ[𝓝 z] y₂ := fun z hz ↦ hy.eventuallyEq_of_mem (hJ.mem_nhds hz)
  have hiter : ∀ (k : ℕ) {z : ℝ} (hz : z ∈ J),
      iteratedDerivWithin k y₁ J z = iteratedDerivWithin k y₂ J z := by
    intro k z hz
    rw [iteratedDerivWithin, iteratedDerivWithin, iteratedFDerivWithin_of_isOpen k hJ hz,
      iteratedFDerivWithin_of_isOpen k hJ hz]
    exact (hev z hz).iteratedDeriv_eq k
  have hprol : ∀ z ∈ J, jetProlong m y₁ J z = jetProlong m y₂ J z := by
    intro z hz; ext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · simp
    · simp [hiter k.val hz]
  rw [isODESolutionOn_iff] at hsol ⊢
  refine ⟨hsol.1.congr hy.symm, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [← hprol z hz]; exact hsol.2.1 z hz
  · rw [← hiter m hz, ← hprol z hz]; exact hsol.2.2 z hz

/-- **Parametric general solution theorem (Step 7, part 1)**: if a differentiable curve
$\gamma : J \to U$ with $\gamma(z)_0 = z$ annihilates all $m$ Pfaffian $1$-forms
$\omega_1, \ldots, \omega_m$, then $\gamma$ is an integral curve of $Z$,
$\gamma = j^{m-1}(\gamma_1)$, and $y(z) = \gamma(z)_1$ solves the $m$-th order ODE
$y_m = \phi(z, y, \ldots, y_{m-1})$ on $J$. -/
theorem IsCInfStructureOn.isODESolutionOn_of_pfaffianIntegralCurve {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U)
    {γ : ℝ → JetSpace (m' + 1)} {J : Set ℝ} (hJ : IsOpen J)
    (hγ : DifferentiableOn ℝ γ J) (hγU : ∀ z ∈ J, γ z ∈ U) (hγ0 : ∀ z ∈ J, γ z 0 = z)
    (hpull : ∀ (i : Fin (m' + 1)) {z : ℝ}, z ∈ J →
      pullbackForm (fun r : Fin 1 → ℝ ↦ γ (r 0)) (cinfPfaffianForm φ X i) ![z] = 0) :
    (∀ z ∈ J, HasDerivWithinAt γ (odeVectorField φ (γ z)) J z) ∧
      (∀ z ∈ J, jetProlong (m' + 1) (fun t ↦ γ t 1) J z = γ z) ∧
      IsODESolutionOn φ U (fun t ↦ γ t 1) J := by
  have hγ' : ∀ z ∈ J, HasDerivWithinAt γ (odeVectorField φ (γ z)) J z := by
    intro z hz
    have hd_at : DifferentiableAt ℝ γ z := hγ.differentiableAt (hJ.mem_nhds hz)
    let g : (Fin 1 → ℝ) → JetSpace (m' + 1) := fun r ↦ γ (r 0)
    let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hfg : fderiv ℝ g ![z] ![1] = deriv γ z := by
      have hcomp := (hd_at.hasFDerivAt.comp ![z] p₀.hasFDerivAt).fderiv
      have hval := DFunLike.congr_fun hcomp ![1]
      rw [Function.comp_def] at hval
      simpa [g, p₀, ContinuousLinearMap.smulRight_apply] using hval
    have hmem_inf : (deriv γ z : TangentSpace 𝓘(ℝ, JetSpace (m' + 1)) (γ z)) ∈
        ⨅ i : Fin (m' + 1), oneFormKer (cinfPfaffianForm φ X i) (γ z) := by
      rw [Submodule.mem_iInf]
      intro i
      rw [mem_oneFormKer_iff]
      have h0 : pullbackForm g (cinfPfaffianForm φ X i) ![z] ![1] = 0 := by simp [g, hpull i hz]
      rw [pullbackForm_apply] at h0
      have hvec : (fun r : Fin 1 ↦ fderiv ℝ g ![z] (![1] r)) = ![deriv γ z] := by
        ext r k; fin_cases r
        have hr0 : (![1] (0 : Fin 1) : Fin 1 → ℝ) = ![1] := by
          ext j; fin_cases j; rfl
        change fderiv ℝ g ![z] (![1] (0 : Fin 1)) k = deriv γ z k
        rw [hr0]
        exact congrFun hfg k
      rw [hvec] at h0
      exact h0
    have hmem_span : deriv γ z ∈
        Submodule.span ℝ ({odeVectorField φ (γ z)} : Set (JetSpace (m' + 1))) := by
      rw [hC.iInf_ker_cinfPfaffianForm_eq_span_odeVectorField (hγU z hz)] at hmem_inf
      exact hmem_inf
    rw [Submodule.mem_span_singleton] at hmem_span
    obtain ⟨c, hc⟩ := hmem_span
    have h0_eq : (deriv γ z) 0 = 1 := by
      have hev : (fun t ↦ γ t 0) =ᶠ[𝓝 z] id :=
        Filter.eventuallyEq_of_mem (hJ.mem_nhds hz) hγ0
      have hcomp0 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m' + 2) ↦ ℝ) 0
        ).hasFDerivAt.comp z hd_at.hasFDerivAt).fderiv
      have hval := DFunLike.congr_fun hcomp0 1
      rw [Function.comp_def] at hval
      have hderiv0 : deriv (fun t ↦ γ t 0) z = 1 := by rw [hev.deriv_eq, deriv_id]
      simpa [ContinuousLinearMap.smulRight_apply, hderiv0] using hval.symm
    have hc1 : c = 1 := by
      have h := congrFun hc 0
      simp only [Pi.smul_apply, odeVectorField_zero, smul_eq_mul, mul_one, h0_eq] at h
      exact h
    rw [hc1, one_smul] at hc
    rw [hc]
    exact hd_at.hasDerivAt.hasDerivWithinAt
  obtain ⟨hprol, hsol⟩ := isODESolutionOn_of_integralCurve
    hC.contDiffOn_rhs.continuousOn hJ hγU hγ0 hγ'
  exact ⟨hγ', hprol, hsol⟩

/-- **Implicit general solution theorem (Step 7, part 2)**: if $y : J \to \mathbb{R}$ is
$\mathcal{C}^{m'+1}$ on an open set $J$ with $j^{m'} y(J) \subseteq U$, annihilates the higher
Pfaffian forms $\omega_2, \ldots, \omega_m$ along $j^{m'} y$, and satisfies an implicit relation
$I_1(z, y(z)) = C_1$ with $\partial_y I_1(z, y(z)) \neq 0$ and $dI_1 \wedge \tilde{\omega}_1 = 0$
along $z \mapsto (z, y(z))$ for a $1$-form $\tilde{\omega}_1$ on $\mathbb{R}^2$ whose pullback
along $z \mapsto (z, y(z))$ agrees with $(j^{m'} y)^* \omega_1$, then $y$ solves the $m$-th order
ODE $y_m = \phi(z, y, \ldots, y_{m-1})$ on $J$. -/
theorem IsCInfStructureOn.isODESolutionOn_of_implicitFirstIntegrals {m' : ℕ}
    {φ : JetSpace (m' + 1) → ℝ} {X : Fin (m' + 1) → JetSpace (m' + 1) → JetSpace (m' + 1)}
    {U : Set (JetSpace (m' + 1))} (hC : IsCInfStructureOn φ X U)
    {y : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hy : ContDiffOn ℝ (m' + 1 : ℕ) y J) (hyU : ∀ z ∈ J, jetProlong (m' + 1) y J z ∈ U)
    {I₁ : ℝ → ℝ → ℝ} {C₁ : ℝ} {ω₁_red : DiffForm 2 1}
    (hI₁_diff : ∀ z ∈ J, DifferentiableAt ℝ (Function.uncurry I₁) (z, y z))
    (hI₁_const : ∀ z ∈ J, I₁ z (y z) = C₁)
    (hI₁_deriv_y : ∀ z ∈ J, deriv (fun u ↦ I₁ z u) (y z) ≠ 0)
    (hω_higher : ∀ (i : Fin (m' + 1)), 1 ≤ i.val → ∀ z ∈ J,
      pullbackForm (fun r : Fin 1 → ℝ ↦ jetProlong (m' + 1) y J (r 0))
        (cinfPfaffianForm φ X i) ![z] = 0)
    (hI₁_wedge : ∀ z ∈ J,
      wedgeForm (dFunc (fun q : Fin 2 → ℝ ↦ I₁ (q 0) (q 1)) Set.univ) ω₁_red ![z, y z] = 0)
    (hω₁_compat : ∀ z ∈ J,
      pullbackForm (fun r : Fin 1 → ℝ ↦ ![r 0, y (r 0)]) ω₁_red ![z] =
        pullbackForm (fun r : Fin 1 → ℝ ↦ jetProlong (m' + 1) y J (r 0))
          (cinfPfaffianForm φ X 0) ![z]) :
    IsODESolutionOn φ U y J := by
  let γ : ℝ → JetSpace (m' + 1) := jetProlong (m' + 1) y J
  have hγ_diff : DifferentiableOn ℝ γ J := fun z hz ↦
    (hasDerivWithinAt_jetProlong hJ.uniqueDiffOn hy hz).differentiableWithinAt
  have hy_diff : DifferentiableOn ℝ y J := hy.differentiableOn (by simp)
  let I₁_vec : (Fin 2 → ℝ) → ℝ := fun q ↦ I₁ (q 0) (q 1)
  let ι : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun r ↦ ![r 0, y (r 0)]
  let p₀ : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have hpull_all : ∀ (i : Fin (m' + 1)) {z : ℝ}, z ∈ J →
      pullbackForm (fun r : Fin 1 → ℝ ↦ γ (r 0)) (cinfPfaffianForm φ X i) ![z] = 0 := by
    intro i z hz
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rw [← hω₁_compat z hz]
      have hιz : ι ![z] = ![z, y z] := by ext r; fin_cases r <;> rfl
      have hI_at : DifferentiableAt ℝ I₁_vec (ι ![z]) := by
        rw [hιz]
        have hp : DifferentiableAt ℝ (fun q : Fin 2 → ℝ ↦ (q 0, q 1)) ![z, y z] :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt.prodMk
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
        exact (hI₁_diff z hz).comp ![z, y z] hp
      have hι_at : DifferentiableAt ℝ ι ![z] := by
        have hy_comp : DifferentiableAt ℝ (fun r : Fin 1 → ℝ ↦ y (r 0)) ![z] :=
          (hy_diff.differentiableAt (hJ.mem_nhds hz)).comp ![z] p₀.differentiableAt
        refine differentiableAt_pi.mpr fun r ↦ ?_
        fin_cases r
        · exact p₀.differentiableAt
        · exact hy_comp
      have hconst : ∀ᶠ r in 𝓝 (![z] : Fin 1 → ℝ), I₁_vec (ι r) = C₁ := by
        have hopen : IsOpen {r : Fin 1 → ℝ | r 0 ∈ J} :=
          hJ.preimage (continuous_apply 0)
        filter_upwards [hopen.mem_nhds (by simpa using hz)] with r hr
        exact hI₁_const (r 0) hr
      have hdI_ne : fderiv ℝ I₁_vec (ι ![z]) ≠ 0 := by
        intro h0
        apply hI₁_deriv_y z hz
        let line : ℝ → Fin 2 → ℝ := fun u ↦ ![z, u]
        have hline_at : line (y z) = ι ![z] := by rw [hιz]
        have hline_diff : DifferentiableAt ℝ line (y z) := by
          refine differentiableAt_pi.mpr fun r ↦ ?_
          fin_cases r
          · exact differentiableAt_const z
          · exact differentiableAt_id
        have hcomp := (hline_at ▸ hI_at).hasFDerivAt.comp (y z) hline_diff.hasFDerivAt
        have hderiv : deriv (fun u ↦ I₁ z u) (y z) =
            fderiv ℝ I₁_vec (ι ![z]) (fderiv ℝ line (y z) 1) := by
          have hd := DFunLike.congr_fun hcomp.fderiv 1
          rw [Function.comp_def, hline_at] at hd
          simpa [line, I₁_vec, ContinuousLinearMap.smulRight_apply] using hd
        rw [hderiv, h0, zero_apply]
      have hw : wedgeForm (dFunc I₁_vec Set.univ) ω₁_red (ι ![z]) = 0 := by
        rw [hιz]; exact hI₁_wedge z hz
      exact pullbackForm_eq_zero_of_wedgeForm_dFunc_eq_zero hI_at hι_at
        (fderiv_comp_eq_zero_of_eventuallyEq_const hconst) hdI_ne hw
    · exact hω_higher k.succ (by simp) z hz
  obtain ⟨_, _, hsol⟩ := hC.isODESolutionOn_of_pfaffianIntegralCurve
    hJ hγ_diff hyU (fun z _ ↦ jetProlong_zero _ _ _ _) hpull_all
  exact hsol.congr hJ fun z _ ↦ jetProlong_one m' y J z

end Papers.arxiv_2507_07112
