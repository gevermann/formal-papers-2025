module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2507_00399.ProductGroupLLT
public import Papers.arxiv_2507_00399.TwistingSpace

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Main Local Limit Theorems on Finitely-Generated Abelian Groups

Section 3 (`\label{sec:MainResults}`, lines 599–738) and the main proofs in Section 4
(lines 1256–1418) of Evan Randles and Yutong Yan, *"The predicable dance of random walk: local
limit theorems on finitely-generated abelian groups"*, `arXiv:2507.00399v1`, under standard Lean
axioms.

## Main declarations
* `hasFiniteSecondMoment_of_finite_walkSubgroup`, `mainLLT_rank_zero`, `walkFreeProj`,
  `mainLLT_rank_pos`, `mainLLT`, `exists_convPow_intVec_approx_heatKernel`: Theorem 3.1 in rank
  zero, positive rank, combined dichotomy, and full-dimensional
  $\mathbb{Z}^d$ specialization.
* `erratumSymmetricWalk`, `not_exists_surjective_mainLLT_uninverted_cov`: genuine counterexample on
  $\mathbb{Z}^1$ disproving the uninverted $\Gamma$ quadratic form printed on line 613 of Theorem
  3.1(2) across all surjective homomorphisms $\varphi : \mathbb{Z}^1 \to \mathbb{Z}^1$.
* `one_le_finrank_walkSubgroup_iff_infinite`,
  `infinite_walkSubgroup_iff_exists_not_isOfFinAddOrder`,
  `canonicalOmegaMeasure_real_univ_eq_danceFn_zero`,
  `canonicalOmegaMeasure_real_univ_eq_walkPeriod_of_isIrreducible`,
  `convPow_approx_indicator_walkFreeProj`, `mainLLT_rank_zero_masked`, `mainLLT_rank_pos_masked`:
  Remarks 1–4 and Proposition 4.10.
* `eventually_support_convPow_eq_support_danceFn`,
  `eventually_mem_support_convPow_of_danceFn_pos`, `limsup_convPow_pos_of_limsup_danceFn_pos`,
  `omegaSubgroup_eq_bot_iff_walkSubgroup_eq_top`,
  `isIrreducible_and_isAperiodic_of_omega_eq_bot_finite`,
  `isIrreducible_and_isAperiodic_of_omega_eq_bot_infinite`, `oneTwoWalk`,
  `not_isIrreducible_oneTwoWalk`: Corollaries 3.2 and 3.3 plus the $p(1) = p(2) = 1/2$ sharpness
  witness.
* `finrank_walkSubgroup_eq_of_isIrreducible`, `timeAverageLLT_finite`, `timeAverageLLT_infinite`,
  `timeAverageLLT_infinite_of_isSymmetricWalk`: Theorem 3.5.
* `sSup_norm_fourierTransform_compl_omega_torsionProj_eq`,
  `pmfTvNorm_convPow_le_of_finite_walkSubgroup`,
  `exists_rho_pmfTvNorm_convPow_le_of_finite_walkSubgroup`: Theorem 3.6.

## Source correspondence
* `arXiv:2507.00399v1`: Section 3 (Theorem 3.1, Remarks 1–4, Corollaries 3.2–3.3, Theorem 3.5,
  Theorem 3.6) and Section 4 (lines 1256–1418, including Proposition 4.10).

## Formalization Notes
* In `arXiv:2507.00399v1`, Theorem 3.1(2) (Section 3, line 613) writes the heat-kernel
  exponent as $\exp(-(y \cdot \Gamma y)/(2t))$ without the matrix inverse on the covariance matrix
  $\Gamma$, whereas Section 4 (`\label{lem:pBLLT}`, line 930 and `\eqref{eq:MainLLT3}`, line 1342)
  defines and proves Theorem 3.1(2) with $\Gamma^{-1}$.
  `not_exists_surjective_mainLLT_uninverted_cov` disproves the uninverted formula on
  `erratumSymmetricWalk` ($\Gamma = (1/4)$ on $\mathbb{Z}^1$), and `mainLLT_rank_pos` proves the
  repaired theorem using `heatKernel` ($\Gamma^{-1}$).
-/

public section
noncomputable section
namespace Papers.arxiv_2507_00399
open Asymptotics Filter MeasureTheory Multiplicative ProbabilityTheory
open scoped BigOperators ENNReal Matrix MeasureTheory NNReal Pointwise Real Topology

/-! ### Pushforward & Finite-Walk-Subgroup Helpers -/
private instance instAddGroupFGProdMain (G₁ G₂ : Type*) [AddCommGroup G₁] [AddCommGroup G₂]
    [AddGroup.FG G₁] [AddGroup.FG G₂] : AddGroup.FG (G₁ × G₂) := by
  have : Module.Finite ℤ G₁ := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have : Module.Finite ℤ G₂ := Module.Finite.iff_addGroup_fg.mpr ‹_›
  exact Module.Finite.iff_addGroup_fg.mp inferInstance
private lemma pmf_map_injective_apply {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (p : PMF α) (x : α) : (p.map f) (f x) = p x := by
  classical
  rw [PMF.map_apply, tsum_eq_single x fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hf h.symm) hy]
  simp
private lemma convPow_map_addEquiv_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (T : G ≃+ H) (p : PMF G) (n : ℕ) (x : G) : convPow (p.map T) n (T x) = convPow p n x := by
  have h1 : convPow (p.map T) n = (convPow p n).map T.toAddMonoidHom :=
    (map_addMonoidHom_convPow T.toAddMonoidHom p n).symm
  exact (congrArg (fun q : PMF H ↦ q (T x)) h1).trans
    (pmf_map_injective_apply T.injective (convPow p n) x)
private lemma eq_zero_of_isOfFinAddOrder_vec {k : ℕ} {c : Fin k → ℤ} (hc : IsOfFinAddOrder c) :
    c = 0 := by
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc; ext i
  exact (mul_eq_zero.mp (by simpa [nsmul_eq_mul] using congrFun h0 i)).resolve_left
    (Nat.cast_ne_zero.mpr hn.ne')
private lemma discreteTopology_torsion {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : DiscreteTopology (AddCommGroup.torsion G) :=
  DiscreteTopology.of_continuous_injective continuous_subtype_val Subtype.val_injective
/-- Whenever `walkSubgroup p` is finite, `p.support` is finite and hence `p ∈ ℳ₂(G)`. -/
theorem hasFiniteSecondMoment_of_finite_walkSubgroup {G : Type*} [AddCommGroup G] {p : PMF G}
    [Finite (walkSubgroup p)] : HasFiniteSecondMoment p := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  exact HasFiniteSecondMoment.of_support_finite
    (((Set.toFinite (walkSubgroup p : Set G)).image (· + x₀)).subset fun x hx ↦
      ⟨x - x₀, sub_mem_walkSubgroup hx hx₀, sub_add_cancel x x₀⟩)

/-! ### Theorem 3.1 (`\label{thm:MainLLT}`, Case 1: $d = 0$, lines 602–606 & 1350–1385) -/
private def torsionZeroModelEquiv {G : Type*} [AddCommGroup G] {k : ℕ}
    (ψ : G ≃+ AddCommGroup.torsion G × (Fin k → ℤ)) :
    G ≃+ ModelGroup (AddCommGroup.torsion G) 0 k where
  toFun x := ((ψ x).1, 0, (ψ x).2); invFun h := ψ.symm (h.1, h.2.2); left_inv x := by simp
  right_inv := fun ⟨a, b, c⟩ ↦ by have hb : b = 0 := funext fun i ↦ Fin.elim0 i; subst hb; simp
  map_add' x y := Prod.ext (by simp) (Prod.ext (funext fun i ↦ Fin.elim0 i) (by simp))
private lemma hasConstThirdFactor_torsionZeroModel {G : Type*} [AddCommGroup G] {k : ℕ}
    (ψ : G ≃+ AddCommGroup.torsion G × (Fin k → ℤ)) {p : PMF G} [Finite (walkSubgroup p)]
    {x₀ : G} (hx₀ : x₀ ∈ p.support) :
    HasConstThirdFactor (p.map (torsionZeroModelEquiv ψ)) (ψ x₀).2 := by
  rw [hasConstThirdFactor_iff, PMF.support_map]; rintro _ ⟨x, hx, rfl⟩
  obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (isOfFinAddOrder_of_finite (⟨x - x₀, sub_mem_walkSubgroup hx hx₀⟩ : walkSubgroup p))
  have h2 : IsOfFinAddOrder ((ψ (x - x₀)).2) := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨n, hn, by simpa using congrArg (fun z ↦ (ψ z).2) (congrArg Subtype.val h0)⟩
  have hz := eq_zero_of_isOfFinAddOrder_vec h2
  rw [map_sub, Prod.snd_sub, sub_eq_zero] at hz; exact hz
/-- Sharp quantitative bound for Case 2 (`d = 0`, `\eqref{eq:MainLLT5}`) along `ψ`. -/
theorem convPow_sub_danceFn_div_card_torsion_le_of_finite_walkSubgroup {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [TopologicalSpace G] [DiscreteTopology G] {k : ℕ}
    (ψ : G ≃+ AddCommGroup.torsion G × (Fin k → ℤ)) {p : PMF G} [Finite (walkSubgroup p)]
    (n : ℕ) (x : G) :
    let pA := p.map ((AddMonoidHom.fst (AddCommGroup.torsion G) (Fin k → ℤ)).comp
      ψ.toAddMonoidHom)
    |(convPow p n x).toReal - danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ)| ≤
      ((Nat.card (AddCommGroup.torsion G) - Nat.card (omegaSubgroup pA) : ℕ) : ℝ) /
        (Nat.card (AddCommGroup.torsion G) : ℝ) * finiteSpectralRadius pA ^ n := by
  have := finite_torsion_of_fg G; have := discreteTopology_torsion (G := G)
  have := fg_of_addSubgroup (AddCommGroup.torsion G)
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty; let T := torsionZeroModelEquiv ψ
  have hc₀ := hasConstThirdFactor_torsionZeroModel ψ hx₀
  have hpA : (p.map T).map (AddMonoidHom.fst (AddCommGroup.torsion G) _) =
      p.map ((AddMonoidHom.fst (AddCommGroup.torsion G) (Fin k → ℤ)).comp ψ.toAddMonoidHom) := by
    change (p.map T.toAddMonoidHom).map (AddMonoidHom.fst _ _) = _; rw [PMF.map_comp]; rfl
  have hbound := convPow_modelGroup_zero_sub_danceFn_div_card_le hc₀ n (T x).1 (T x).2.1 (T x).2.2
  rwa [show ((T x).1, (T x).2.1, (T x).2.2) = T x from rfl, convPow_map_addEquiv_apply T p n x,
    danceFn_map_addEquiv T p n x, hpA] at hbound
/-- Theorem 3.1(1) (`\label{thm:MainLLT}`, `\eqref{eq:MainLLTFinite}`): when
$\mathrm{rank}(G_p) = 0$, $|p^{(n)}(x) - \Theta_p(n, x) / |\mathrm{Tor}(G)|| \le \rho^n$ uniformly
for some $\rho \in [0, 1)$. -/
theorem mainLLT_rank_zero {G : Type*} [AddCommGroup G] [AddGroup.FG G] [TopologicalSpace G]
    [DiscreteTopology G] {p : PMF G} (hd0 : Module.finrank ℤ (walkSubgroup p) = 0) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ (n : ℕ) (x : G),
      |(convPow p n x).toReal - danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ)| ≤
        ρ ^ n := by
  have : Finite (walkSubgroup p) := (finrank_eq_zero_iff_finite (walkSubgroup p)).mp hd0
  have := finite_torsion_of_fg G; have := discreteTopology_torsion (G := G)
  obtain ⟨ψ⟩ := exists_torsion_prod_free_equiv G
  let pA := p.map ((AddMonoidHom.fst (AddCommGroup.torsion G) _).comp ψ.toAddMonoidHom)
  refine ⟨finiteSpectralRadius pA,
    ⟨finiteSpectralRadius_nonneg pA, finiteSpectralRadius_lt_one pA⟩, fun n x ↦ ?_⟩
  have hsharp := convPow_sub_danceFn_div_card_torsion_le_of_finite_walkSubgroup ψ (p := p) n x
  have hcard : (0 : ℝ) < Nat.card (AddCommGroup.torsion G) := Nat.cast_pos.mpr Nat.card_pos
  exact hsharp.trans (mul_le_of_le_one_left (pow_nonneg (finiteSpectralRadius_nonneg pA) n)
    ((div_le_one hcard).mpr (by exact_mod_cast Nat.sub_le _ _)))

/-! ### Theorem 3.1 (`\label{thm:MainLLT}`, Case 2: $d \ge 1$, lines 607–617 & 1270–1345) -/
private theorem exists_modelGroup_alignment {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (p : PMF G) :
    ∃ (T : G ≃+ ModelGroup (AddCommGroup.torsion G) (Module.finrank ℤ (walkSubgroup p))
        (Module.finrank ℤ G - Module.finrank ℤ (walkSubgroup p)))
      (c₀ : Fin (Module.finrank ℤ G - Module.finrank ℤ (walkSubgroup p)) → ℤ),
      HasConstThirdFactor (p.map T) c₀ ∧
        IsIntSetOfDim ((fun h ↦ h.2.1) '' (p.map T).support)
          (Module.finrank ℤ (walkSubgroup p)) := by
  set d := Module.finrank ℤ (walkSubgroup p); set k := Module.finrank ℤ G
  obtain ⟨ψ⟩ := exists_torsion_prod_free_equiv G; obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hrank : Module.finrank ℤ (AddSubgroup.closure ((· - x₀) '' p.support)) = d := by
    rw [← walkSubgroup_eq_closure_sub hx₀]
  have hS : IsIntSetOfDim ((Prod.snd ∘ ψ) '' p.support) d :=
    isIntSetOfDim_snd_image_of_finrank_closure_sub_eq ψ hx₀ hrank
  obtain ⟨Ψ, c₀, hsub, hdimB⟩ := exists_split_addEquiv_of_isIntSetOfDim hS hS.le
  let T : G ≃+ ModelGroup (AddCommGroup.torsion G) d (k - d) :=
    ψ.trans ((AddEquiv.refl (AddCommGroup.torsion G)).prodCongr Ψ)
  have hc₀ : HasConstThirdFactor (p.map T) c₀ := (hasConstThirdFactor_iff _ _).mpr <| by
    rw [PMF.support_map]; rintro _ ⟨x, hx, rfl⟩; exact (hsub ⟨(ψ x).2, ⟨x, hx, rfl⟩, rfl⟩).2
  have himg : (fun h : ModelGroup (AddCommGroup.torsion G) d (k - d) ↦ h.2.1) ''
      (p.map T).support = Prod.fst '' (Ψ '' ((Prod.snd ∘ ψ) '' p.support)) := by
    rw [PMF.support_map]; ext b; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨Ψ (ψ x).2, ⟨(ψ x).2, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩
  exact ⟨T, c₀, hc₀, himg ▸ hdimB⟩
private def modelGroupAlignment {G : Type*} [AddCommGroup G] [AddGroup.FG G] (p : PMF G) :
    G ≃+ ModelGroup (AddCommGroup.torsion G) (Module.finrank ℤ (walkSubgroup p))
      (Module.finrank ℤ G - Module.finrank ℤ (walkSubgroup p)) :=
  Classical.choose (exists_modelGroup_alignment p)
/-- Canonical epimorphism $\varphi : G \to \mathbb{Z}^d$ ($d = \mathrm{rank}(G_p)$) onto the
effective free walk coordinates constructed in Theorem 3.1(2). -/
def walkFreeProj {G : Type*} [AddCommGroup G] [AddGroup.FG G] (p : PMF G) :
    G →+ (Fin (Module.finrank ℤ (walkSubgroup p)) → ℤ) :=
  projBHom.comp (modelGroupAlignment p).toAddMonoidHom
private lemma map_walkFreeProj_eq_projB {G : Type*} [AddCommGroup G] [AddGroup.FG G] (p : PMF G) :
    p.map (walkFreeProj p) = projB (p.map (modelGroupAlignment p)) := by
  let T := modelGroupAlignment p
  change p.map (projBHom.comp T.toAddMonoidHom) = projB (p.map T.toAddMonoidHom)
  rw [projB_def, PMF.map_comp]; rfl
/-- `walkFreeProj p` is surjective onto $\mathbb{Z}^d$. -/
theorem surjective_walkFreeProj {G : Type*} [AddCommGroup G] [AddGroup.FG G] (p : PMF G) :
    Function.Surjective (walkFreeProj p) := fun b ↦
  let T := modelGroupAlignment p
  ⟨T.symm (0, b, 0), by change projBHom (T (T.symm (0, b, 0))) = b; simp⟩
/-- Under `p ∈ ℳ₂(G)`, `p.map (walkFreeProj p)` has finite second moments. -/
theorem hasFiniteSecondMoment_map_walkFreeProj {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {p : PMF G} (hp2 : HasFiniteSecondMoment p) : HasFiniteSecondMoment (p.map (walkFreeProj p)) :=
  hp2.map_addMonoidHom (walkFreeProj p)
/-- `p.map (walkFreeProj p)` drives a genuinely $d$-dimensional walk on $\mathbb{Z}^d$. -/
theorem isGenuinelyFullDimWalk_map_walkFreeProj {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (p : PMF G) : IsGenuinelyFullDimWalk (p.map (walkFreeProj p)) := by
  obtain ⟨c₀, _, hdim⟩ := Classical.choose_spec (exists_modelGroup_alignment p)
  rw [map_walkFreeProj_eq_projB, isGenuinelyFullDimWalk_iff, projB_def, PMF.support_map]
  simpa [modelGroupAlignment] using hdim
/-- Under $p \in \mathcal{M}_2(G)$, `walkCovMatrix (p.map (walkFreeProj p))` is positive definite.
-/
theorem posDef_walkCovMatrix_map_walkFreeProj {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {p : PMF G} (hp2 : HasFiniteSecondMoment p) :
    (walkCovMatrix (p.map (walkFreeProj p))).PosDef :=
  posDef_walkCovMatrix (hasFiniteSecondMoment_map_walkFreeProj hp2)
    (isGenuinelyFullDimWalk_map_walkFreeProj p)
/-- Uniform Gaussian local limit approximation along `walkFreeProj p` when $\mathrm{rank}(G_p) \ge
1$ (`\eqref{eq:MainLLTInfinite}`). -/
theorem convPow_approx_heatKernel_walkFreeProj {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hd : 1 ≤ Module.finrank ℤ (walkSubgroup p)) {ε : ℝ} (hε : 0 < ε) :
    let d := Module.finrank ℤ (walkSubgroup p); let φ := walkFreeProj p
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : G,
      |(convPow p n x).toReal - danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
          heatKernel (p.map φ) n (intCastVec (φ x) - (n : ℝ) • walkMean (p.map φ))| <
        ε / (n : ℝ) ^ ((d : ℝ) / 2) := by
  have := finite_torsion_of_fg G; have := discreteTopology_torsion (G := G)
  have := fg_of_addSubgroup (AddCommGroup.torsion G)
  let T := modelGroupAlignment p
  obtain ⟨c₀, hc₀, hdim⟩ := Classical.choose_spec (exists_modelGroup_alignment p)
  have hq2 : HasFiniteSecondMoment (p.map T) :=
    (hasFiniteSecondMoment_map_addEquiv_iff T p).mpr hp2
  have hqdim : HasFullDimSecondProj (p.map T) := (hasFullDimSecondProj_iff _).mpr ⟨hd, hdim⟩
  obtain ⟨N, hN⟩ := exists_convPow_modelGroup_approx_heatKernel hq2 hc₀ hqdim hε
  refine ⟨N, fun n hn x ↦ ?_⟩
  have hx := hN n hn (T x)
  have hφx : walkFreeProj p x = (T x).2.1 := by change projBHom (T x) = (T x).2.1; simp
  rwa [convPow_map_addEquiv_apply T p n x, danceFn_map_addEquiv T p n x,
    ← map_walkFreeProj_eq_projB p, ← hφx] at hx
/-- Theorem 3.1(2) (`\label{thm:MainLLT}`, `\eqref{eq:MainLLTInfinite}`): existential epimorphism
formulation for $d = \mathrm{rank}(G_p) \ge 1$. -/
theorem mainLLT_rank_pos {G : Type*} [AddCommGroup G] [AddGroup.FG G] [TopologicalSpace G]
    [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hd : 1 ≤ Module.finrank ℤ (walkSubgroup p)) :
    let d := Module.finrank ℤ (walkSubgroup p)
    ∃ φ : G →+ (Fin d → ℤ), Function.Surjective φ ∧ HasFiniteSecondMoment (p.map φ) ∧
      IsGenuinelyFullDimWalk (p.map φ) ∧ (walkCovMatrix (p.map φ)).PosDef ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : G,
        |(convPow p n x).toReal - danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
            heatKernel (p.map φ) n (intCastVec (φ x) - (n : ℝ) • walkMean (p.map φ))| <
          ε / (n : ℝ) ^ ((d : ℝ) / 2) :=
  ⟨walkFreeProj p, surjective_walkFreeProj p, hasFiniteSecondMoment_map_walkFreeProj hp2,
    isGenuinelyFullDimWalk_map_walkFreeProj p, posDef_walkCovMatrix_map_walkFreeProj hp2,
    fun hε ↦ convPow_approx_heatKernel_walkFreeProj hp2 hd hε⟩
/-- Theorem 3.1 (`\label{thm:MainLLT}`, full dichotomy). -/
theorem mainLLT {G : Type*} [AddCommGroup G] [AddGroup.FG G] [TopologicalSpace G]
    [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p) :
    let d := Module.finrank ℤ (walkSubgroup p)
    (d = 0 ∧ ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ (n : ℕ) (x : G),
      |(convPow p n x).toReal - danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ)| ≤
        ρ ^ n) ∨
    (1 ≤ d ∧ ∃ φ : G →+ (Fin d → ℤ), Function.Surjective φ ∧ HasFiniteSecondMoment (p.map φ) ∧
      IsGenuinelyFullDimWalk (p.map φ) ∧ (walkCovMatrix (p.map φ)).PosDef ∧
      ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x : G,
        |(convPow p n x).toReal - danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
            heatKernel (p.map φ) n (intCastVec (φ x) - (n : ℝ) • walkMean (p.map φ))| <
          ε / (n : ℝ) ^ ((d : ℝ) / 2)) := by
  by_cases hd0 : Module.finrank ℤ (walkSubgroup p) = 0
  · exact Or.inl ⟨hd0, mainLLT_rank_zero hd0⟩
  · exact Or.inr ⟨Nat.one_le_iff_ne_zero.mpr hd0,
      mainLLT_rank_pos hp2 (Nat.one_le_iff_ne_zero.mpr hd0)⟩
/-- Full-dimensional $\mathbb{Z}^d$ specialization (`[RSC17, Theorem 7.6]`, $\varphi =
\mathrm{id}$). -/
theorem exists_convPow_intVec_approx_heatKernel {d : ℕ} (hd : 1 ≤ d) {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (hdim : IsGenuinelyFullDimWalk p) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ b : Fin d → ℤ,
      |(convPow p n b).toReal -
          danceFn p n b * heatKernel p n (intCastVec b - (n : ℝ) • walkMean p)| <
        ε / (n : ℝ) ^ ((d : ℝ) / 2) := by
  let T : (Fin d → ℤ) ≃+ ModelGroup Unit d 0 :=
    { toFun := fun b ↦ ((), b, 0), invFun := fun h ↦ h.2.1, left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟩, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i))
      map_add' := fun _ _ ↦ Prod.ext rfl (Prod.ext rfl (funext fun i ↦ Fin.elim0 i)) }
  have : AddGroup.FG Unit := AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
  have hq2 : HasFiniteSecondMoment (p.map T) :=
    (hasFiniteSecondMoment_map_addEquiv_iff T p).mpr hp2
  have hc₀ : HasConstThirdFactor (p.map T) 0 := hasConstThirdFactor_zero (p.map T)
  have hpB : projB (p.map T) = p := by
    rw [projB_def, show p.map T = p.map T.toAddMonoidHom from rfl, PMF.map_comp]
    exact (congrArg (PMF.map · p) (funext fun b ↦ by simp [T])).trans p.map_id
  have hqdim : HasFullDimSecondProj (p.map T) := (hasFullDimSecondProj_iff _).mpr ⟨hd, by
    have hsupp : (fun h : ModelGroup Unit d 0 ↦ h.2.1) '' (p.map T).support = p.support := by
      rw [PMF.support_map]; ext b; simp [T]
    rw [hsupp]; exact (isGenuinelyFullDimWalk_iff p).mp hdim⟩
  obtain ⟨N, hN⟩ := exists_convPow_modelGroup_approx_heatKernel hq2 hc₀ hqdim hε
  refine ⟨N, fun n hn b ↦ ?_⟩
  have hb := hN n hn (T b)
  rwa [convPow_map_addEquiv_apply T p n b, danceFn_map_addEquiv T p n b, hpB,
    Nat.card_unique, Nat.cast_one, div_one] at hb

/-! ### Remarks 1–4 (`lines 621–638`) & Proposition 4.10 -/
/-- Remark 1 (rank vs. cardinality): $\mathrm{rank}(G_p) \ge 1$ iff $G_p$ is infinite. -/
theorem one_le_finrank_walkSubgroup_iff_infinite {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (p : PMF G) : 1 ≤ Module.finrank ℤ (walkSubgroup p) ↔ Infinite (walkSubgroup p) := by
  rw [Nat.one_le_iff_ne_zero, ← not_finite_iff_infinite]
  exact (finrank_eq_zero_iff_finite (walkSubgroup p)).not
/-- Remark 1 (infinite-order witness): for $x_0 \in \mathrm{supp}(p)$, $G_p$ is infinite iff
$\mathrm{supp}(p) - x_0$ contains an element of infinite additive order. -/
theorem infinite_walkSubgroup_iff_exists_not_isOfFinAddOrder {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] {p : PMF G} {x₀ : G} (hx₀ : x₀ ∈ p.support) :
    Infinite (walkSubgroup p) ↔ ∃ x ∈ p.support, ¬ IsOfFinAddOrder (x - x₀) := by
  rw [← not_finite_iff_infinite]
  refine ⟨fun hinf ↦ by_contra fun hall ↦ hinf ?_, fun ⟨x, hx, hnot⟩ hfin ↦ hnot ?_⟩
  · push Not at hall
    have hle : walkSubgroup p ≤ AddCommGroup.torsion G := by
      rw [walkSubgroup_eq_closure_sub hx₀, AddSubgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩; exact hall x hx
    have := finite_torsion_of_fg G
    exact Finite.of_injective (fun y : walkSubgroup p ↦ (⟨y.1, hle y.2⟩ : AddCommGroup.torsion G))
      fun _ _ h ↦ Subtype.ext (by simpa using h)
  · obtain ⟨n, hn, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
      (isOfFinAddOrder_of_finite (⟨x - x₀, sub_mem_walkSubgroup hx hx₀⟩ : walkSubgroup p))
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, congrArg Subtype.val h0⟩
/-- Remark 2: $\omega_p(\Omega(p)) = \Theta_p(0, 0)$. -/
theorem canonicalOmegaMeasure_real_univ_eq_danceFn_zero {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [TopologicalSpace G] [DiscreteTopology G] (p : PMF G) :
    (canonicalOmegaMeasure p).real Set.univ = danceFn p 0 0 := by simp
/-- Remark 2 & Proposition 4.10: for an irreducible walk,
$\omega_p$ is counting measure and $\omega_p(\Omega(p)) = \mathrm{walkPeriod}(p)$. -/
theorem canonicalOmegaMeasure_real_univ_eq_walkPeriod_of_isIrreducible {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hirr : IsIrreducible p) :
    canonicalOmegaMeasure p = Measure.count ∧
      (canonicalOmegaMeasure p).real Set.univ = walkPeriod p := by
  refine ⟨canonicalOmegaMeasure_eq_count_of_isIrreducible hirr, ?_⟩
  have : Finite (G ⧸ walkSubgroup p) :=
    (finite_omegaSubgroup_iff_finite_quotient p).mp (finite_omegaSubgroup_of_isIrreducible hirr)
  rw [canonicalOmegaMeasure_real_univ, show AddCommGroup.torsion (G ⧸ walkSubgroup p) = ⊤ from
    eq_top_iff.mpr fun q _ ↦ isOfFinAddOrder_of_finite q,
    Nat.card_congr AddSubgroup.topEquiv.toEquiv, card_quotient_walkSubgroup_eq_walkPeriod hirr]
/-- Remark 3: coset-indicator form of Theorem 3.1(2). -/
theorem convPow_approx_indicator_walkFreeProj {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hd : 1 ≤ Module.finrank ℤ (walkSubgroup p)) {x₀ : G} (hx₀ : x₀ ∈ p.support) {ε : ℝ}
    (hε : 0 < ε) :
    let d := Module.finrank ℤ (walkSubgroup p); let φ := walkFreeProj p
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : G,
      |(convPow p n x).toReal - ((canonicalOmegaMeasure p).real Set.univ /
          (Nat.card (AddCommGroup.torsion G) : ℝ)) *
            (walkSubgroup p : Set G).indicator (fun _ ↦ (1 : ℝ)) (x - n • x₀) *
            heatKernel (p.map φ) n (intCastVec (φ x) - (n : ℝ) • walkMean (p.map φ))| <
        ε / (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨N, hN⟩ := convPow_approx_heatKernel_walkFreeProj hp2 hd hε
  refine ⟨N, fun n hn x ↦ ?_⟩
  have hθ : danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) =
      ((canonicalOmegaMeasure p).real Set.univ / (Nat.card (AddCommGroup.torsion G) : ℝ)) *
        (walkSubgroup p : Set G).indicator (fun _ ↦ (1 : ℝ)) (x - n • x₀) := by
    rw [danceFn_eq_indicator hx₀, canonicalOmegaMeasure_real_univ]
    by_cases h : x - n • x₀ ∈ walkSubgroup p <;> simp [h]
  simpa only [← hθ] using hN n hn x
/-- Remark 4 (`\label{rmk:LLTIndicatorError}`, rank-zero support-masked error). -/
theorem mainLLT_rank_zero_masked {G : Type*} [AddCommGroup G] [AddGroup.FG G] [TopologicalSpace G]
    [DiscreteTopology G] {p : PMF G} (hd0 : Module.finrank ℤ (walkSubgroup p) = 0) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ (n : ℕ) (x : G),
      |(convPow p n x).toReal - danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ)| ≤
        ρ ^ n * danceFn p n x := by
  obtain ⟨ρ, hρ, hbound⟩ := mainLLT_rank_zero hd0; obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have := finite_torsion_of_fg (G ⧸ walkSubgroup p)
  have htor_ge : (1 : ℝ) ≤ Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by
    exact_mod_cast Nat.succ_le_of_lt Nat.card_pos
  refine ⟨ρ, hρ, fun n x ↦ ?_⟩
  by_cases hmem : x - n • x₀ ∈ walkSubgroup p
  · have hθ : (1 : ℝ) ≤ danceFn p n x := by
      rw [danceFn_eq_indicator hx₀, Set.indicator_of_mem hmem]; exact htor_ge
    exact (hbound n x).trans (le_mul_of_one_le_right (pow_nonneg hρ.1 n) hθ)
  · have hθ0 : danceFn p n x = 0 := by rw [danceFn_eq_indicator hx₀, Set.indicator_of_notMem hmem]
    simp [convPow_eq_zero_of_danceFn_eq_zero hθ0, hθ0]
/-- Remark 4 (`\label{rmk:LLTIndicatorError}`, positive-rank support-masked error). -/
theorem mainLLT_rank_pos_masked {G : Type*} [AddCommGroup G] [AddGroup.FG G] [TopologicalSpace G]
    [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hd : 1 ≤ Module.finrank ℤ (walkSubgroup p)) {ε : ℝ} (hε : 0 < ε) :
    let d := Module.finrank ℤ (walkSubgroup p); let φ := walkFreeProj p
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : G,
      |(convPow p n x).toReal - danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
          heatKernel (p.map φ) n (intCastVec (φ x) - (n : ℝ) • walkMean (p.map φ))| ≤
        (ε / (n : ℝ) ^ ((d : ℝ) / 2)) * danceFn p n x := by
  obtain ⟨N, hN⟩ := convPow_approx_heatKernel_walkFreeProj hp2 hd hε
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have := finite_torsion_of_fg (G ⧸ walkSubgroup p)
  have htor_ge : (1 : ℝ) ≤ Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by
    exact_mod_cast Nat.succ_le_of_lt Nat.card_pos
  refine ⟨N, fun n hn x ↦ ?_⟩
  by_cases hmem : x - n • x₀ ∈ walkSubgroup p
  · have hθ : (1 : ℝ) ≤ danceFn p n x := by
      rw [danceFn_eq_indicator hx₀, Set.indicator_of_mem hmem]; exact htor_ge
    have herr_nn : 0 ≤ ε / (n : ℝ) ^ ((Module.finrank ℤ (walkSubgroup p) : ℝ) / 2) :=
      div_nonneg hε.le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact (hN n hn x).le.trans (le_mul_of_one_le_right herr_nn hθ)
  · have hθ0 : danceFn p n x = 0 := by rw [danceFn_eq_indicator hx₀, Set.indicator_of_notMem hmem]
    simp [convPow_eq_zero_of_danceFn_eq_zero hθ0, hθ0]

/-! ### Corollary 3.2 (`\label{cor:RWSupport}`, lines 642–655) -/
/-- Corollary 3.2(1): when $\mathrm{rank}(G_p) = 0$,
$\mathrm{supp}(p^{(n)}) = \mathrm{supp}(\Theta_p(n, \cdot))$ eventually. -/
theorem eventually_support_convPow_eq_support_danceFn {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G}
    (hd0 : Module.finrank ℤ (walkSubgroup p) = 0) :
    ∃ N : ℕ, ∀ n ≥ N, (convPow p n).support = Function.support (danceFn p n) := by
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hbound⟩ := mainLLT_rank_zero hd0; obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have := finite_torsion_of_fg G; have := finite_torsion_of_fg (G ⧸ walkSubgroup p)
  have hA_pos : (0 : ℝ) < Nat.card (AddCommGroup.torsion G) := Nat.cast_pos.mpr Nat.card_pos
  have htor_ge : (1 : ℝ) ≤ Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by
    exact_mod_cast Nat.succ_le_of_lt Nat.card_pos
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually
      (Iio_mem_nhds (one_div_pos.mpr hA_pos))
  refine ⟨N, fun n hn ↦ Set.Subset.antisymm (support_convPow_subset_support_danceFn p n) ?_⟩
  intro x hx; rw [Function.mem_support, danceFn_eq_indicator hx₀] at hx
  have hmem : x - n • x₀ ∈ walkSubgroup p :=
    by_contra fun hnot ↦ hx (Set.indicator_of_notMem hnot _)
  have hθ_ge : 1 / (Nat.card (AddCommGroup.torsion G) : ℝ) ≤
      danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) := by
    rw [danceFn_eq_indicator hx₀, Set.indicator_of_mem hmem]
    exact div_le_div_of_nonneg_right htor_ge hA_pos.le
  have habs := (abs_lt.mp ((hbound n x).trans_lt (hN n hn))).1
  have hpos : 0 < (convPow p n x).toReal := by linarith
  exact ((convPow p n).mem_support_iff x).mpr fun h0 ↦ by simp [h0] at hpos

private lemma exists_lower_bound_convPow_of_mean_zero {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hd : 1 ≤ Module.finrank ℤ (walkSubgroup p)) (hmean : walkMean (p.map (walkFreeProj p)) = 0)
    (x : G) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, 0 < danceFn p n x →
      c ≤ (n : ℝ) ^ ((Module.finrank ℤ (walkSubgroup p) : ℝ) / 2) * (convPow p n x).toReal := by
  let d := Module.finrank ℤ (walkSubgroup p)
  let φ := walkFreeProj p; let pφ := p.map φ; let Γ := walkCovMatrix pφ
  have hpos : Γ.PosDef := posDef_walkCovMatrix_map_walkFreeProj hp2
  have := finite_torsion_of_fg G; have := finite_torsion_of_fg (G ⧸ walkSubgroup p)
  have hA_pos : (0 : ℝ) < Nat.card (AddCommGroup.torsion G) := Nat.cast_pos.mpr Nat.card_pos
  have htor_ge : (1 : ℝ) ≤ Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) := by
    exact_mod_cast Nat.succ_le_of_lt Nat.card_pos
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty; let y : Fin d → ℝ := intCastVec (φ x)
  have hdet : 0 < Γ.det := hpos.det_pos
  let c₀ : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹ *
    Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y) / 2) / (Nat.card (AddCommGroup.torsion G) : ℝ)
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨N, hN⟩ := convPow_approx_heatKernel_walkFreeProj hp2 hd (half_pos hc₀_pos)
  refine ⟨c₀ / 2, half_pos hc₀_pos, max N 1, fun n hn hθ_pos ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left _ _).trans hn; have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hmem : x - n • x₀ ∈ walkSubgroup p := by_contra fun hnot ↦ by
    rw [danceFn_eq_indicator hx₀, Set.indicator_of_notMem hnot] at hθ_pos; linarith
  have hθ_ge : (1 : ℝ) ≤ danceFn p n x := by
    rw [danceFn_eq_indicator hx₀, Set.indicator_of_mem hmem]; exact htor_ge
  have hquad_nn : 0 ≤ y ⬝ᵥ Γ⁻¹ *ᵥ y := hpos.inv.posSemidef.dotProduct_mulVec_nonneg y
  have hexp_ge : Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y) / 2) ≤ Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y) / (2 * (n : ℝ))) := by
    refine Real.exp_le_exp.mpr ?_
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hdiv : (y ⬝ᵥ Γ⁻¹ *ᵥ y) / (2 * (n : ℝ)) ≤ (y ⬝ᵥ Γ⁻¹ *ᵥ y) / 2 :=
      div_le_div_of_nonneg_left hquad_nn (by norm_num) (by linarith)
    rw [neg_div, neg_div]; linarith
  have hk_eq : (n : ℝ) ^ ((d : ℝ) / 2) * heatKernel pφ n y =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹ *
        Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y) / (2 * (n : ℝ))) := by
    rw [heatKernel_def, Real.mul_rpow Real.two_pi_pos.le hn_pos.le]
    have hcancel : (n : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hn_pos, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    linear_combination (2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹ *
      Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y) / (2 * (n : ℝ))) * hcancel
  have hmain_ge : c₀ ≤ (n : ℝ) ^ ((d : ℝ) / 2) *
      (danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) * heatKernel pφ n y) := by
    rw [show (n : ℝ) ^ ((d : ℝ) / 2) * (danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
        heatKernel pφ n y) = (danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ)) *
        ((n : ℝ) ^ ((d : ℝ) / 2) * heatKernel pφ n y) by ring, hk_eq]
    calc c₀ = (1 / (Nat.card (AddCommGroup.torsion G) : ℝ)) *
            ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹ *
              Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y) / 2)) := by dsimp [c₀]; ring
      _ ≤ (danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ)) *
            ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (Real.sqrt Γ.det)⁻¹ *
              Real.exp (-(y ⬝ᵥ Γ⁻¹ *ᵥ y) / (2 * (n : ℝ)))) :=
          mul_le_mul (div_le_div_of_nonneg_right hθ_ge hA_pos.le)
            (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (by positivity) (by positivity)
  have happrox := hN n hnN x
  rw [hmean, smul_zero, sub_zero, lt_div_iff₀' hnd_pos, ← abs_of_pos hnd_pos, ← abs_mul] at happrox
  have hlow := (abs_lt.mp happrox).1
  linarith [show (n : ℝ) ^ ((d : ℝ) / 2) * ((convPow p n x).toReal -
      danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) * heatKernel pφ n y) =
    (n : ℝ) ^ ((d : ℝ) / 2) * (convPow p n x).toReal - (n : ℝ) ^ ((d : ℝ) / 2) *
      (danceFn p n x / (Nat.card (AddCommGroup.torsion G) : ℝ) * heatKernel pφ n y) by ring]

/-- Corollary 3.2(2a): when $d \ge 1$ and $\mathbb{E}[\varphi_*(p)] = 0$,
any sequence $n_k \to \infty$ with $\Theta_p(n_k, x) > 0$ satisfies $x \in \mathrm{supp}(p^{(n_k)})$
eventually. -/
theorem eventually_mem_support_convPow_of_danceFn_pos {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hd : 1 ≤ Module.finrank ℤ (walkSubgroup p)) (hmean : walkMean (p.map (walkFreeProj p)) = 0)
    {x : G} {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) (hθ : ∀ k, 0 < danceFn p (u k) x) :
    ∀ᶠ k in atTop, x ∈ (convPow p (u k)).support := by
  obtain ⟨c, hc_pos, N, hN⟩ := exists_lower_bound_convPow_of_mean_zero hp2 hd hmean x
  filter_upwards [hu.eventually_ge_atTop (max N 1)] with k hk
  have hle := hN (u k) ((le_max_left _ _).trans hk) (hθ k)
  have hnd_pos : (0 : ℝ) < (u k : ℝ) ^ ((Module.finrank ℤ (walkSubgroup p) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr ((le_max_right _ _).trans hk)) _
  have hpos : 0 < (convPow p (u k) x).toReal :=
    pos_of_mul_pos_right (hc_pos.trans_le hle) hnd_pos.le
  exact ((convPow p (u k)).mem_support_iff x).mpr fun h0 ↦ by simp [h0] at hpos

/-- Corollary 3.2(2b): when $d \ge 1$ and $\mathbb{E}[\varphi_*(p)] = 0$,
$\limsup_n \Theta_p(n, x) > 0$ implies $\limsup_n n^{d/2} p^{(n)}(x) > 0$. -/
theorem limsup_convPow_pos_of_limsup_danceFn_pos {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hd : 1 ≤ Module.finrank ℤ (walkSubgroup p)) (hmean : walkMean (p.map (walkFreeProj p)) = 0)
    {x : G} (hlim : (0 : EReal) < Filter.limsup (fun n : ℕ ↦ (danceFn p n x : EReal)) atTop) :
    (0 : EReal) < Filter.limsup (fun n : ℕ ↦
      (((n : ℝ) ^ ((Module.finrank ℤ (walkSubgroup p) : ℝ) / 2) *
        (convPow p n x).toReal : ℝ) : EReal)) atTop := by
  obtain ⟨c, hc_pos, N, hN⟩ := exists_lower_bound_convPow_of_mean_zero hp2 hd hmean x
  have hfreq : ∃ᶠ n in atTop, 0 < danceFn p n x := by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    have hle : Filter.limsup (fun n : ℕ ↦ (danceFn p n x : EReal)) atTop ≤ 0 :=
      Filter.limsup_le_of_le (by isBoundedDefault)
        (hnot.mono fun n hn ↦ EReal.coe_le_coe_iff.mpr (not_lt.mp hn))
    exact not_lt_of_ge hle hlim
  have hfreq_c : ∃ᶠ n : ℕ in atTop, (c : EReal) ≤
      (((n : ℝ) ^ ((Module.finrank ℤ (walkSubgroup p) : ℝ) / 2) *
        (convPow p n x).toReal : ℝ) : EReal) :=
    (hfreq.and_eventually (eventually_ge_atTop N)).mono fun n ⟨hθ, hn⟩ ↦
      EReal.coe_le_coe_iff.mpr (hN n hn hθ)
  exact (EReal.coe_pos.mpr hc_pos).trans_le
    (Filter.le_limsup_of_frequently_le hfreq_c (by isBoundedDefault))
/-- Symmetric-walk specialization of Corollary 3.2(2b). -/
theorem limsup_convPow_pos_of_isSymmetricWalk {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hd : 1 ≤ Module.finrank ℤ (walkSubgroup p)) (hsym : IsSymmetricWalk p) {x : G}
    (hlim : (0 : EReal) < Filter.limsup (fun n : ℕ ↦ (danceFn p n x : EReal)) atTop) :
    (0 : EReal) < Filter.limsup (fun n : ℕ ↦
      (((n : ℝ) ^ ((Module.finrank ℤ (walkSubgroup p) : ℝ) / 2) *
        (convPow p n x).toReal : ℝ) : EReal)) atTop :=
  limsup_convPow_pos_of_limsup_danceFn_pos hp2 hd
    (walkMean_eq_zero_of_isSymmetricWalk (hasFiniteSecondMoment_map_walkFreeProj hp2)
      (hsym.map (walkFreeProj p))) hlim

/-! ### Corollary 3.3 (`\label{cor:AperAndIrreducPartialConverse}`, lines 659–667) -/
/-- Equivalence $\Omega(p) = \bot \iff G_p = \top$ on any finitely-generated discrete abelian group.
-/
theorem omegaSubgroup_eq_bot_iff_walkSubgroup_eq_top {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] (p : PMF G) :
    omegaSubgroup p = ⊥ ↔ walkSubgroup p = ⊤ := by
  refine ⟨fun hbot ↦ eq_top_iff.mpr fun x _ ↦ ?_, fun htop ↦ eq_bot_iff.mpr fun ξ hξ ↦ ?_⟩
  · rw [mem_walkSubgroup_iff_forall_omegaSubgroup, hbot]; rintro _ rfl; exact charEval_one x
  · rw [Subgroup.mem_bot]; refine PontryaginDual.ext fun g ↦ ?_
    have h2 : charEval ξ g.toAdd = 1 :=
      (mem_walkSubgroup_iff_forall_omegaSubgroup p _).mp (htop ▸ AddSubgroup.mem_top _) ξ hξ
    rw [charEval_def] at h2; rw [← ofAdd_toAdd g]; exact Subtype.ext h2
private lemma danceFn_eq_one_of_walkSubgroup_eq_top {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (htop : walkSubgroup p = ⊤)
    (n : ℕ) (x : G) : danceFn p n x = 1 := by
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have : Subsingleton (G ⧸ walkSubgroup p) := ⟨fun a b ↦ by
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup p) a
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk'_surjective (walkSubgroup p) b
    exact QuotientAddGroup.eq.mpr (by simp [htop])⟩
  rw [danceFn_eq_indicator hx₀, Nat.card_unique,
    Set.indicator_of_mem (htop ▸ AddSubgroup.mem_top _), Nat.cast_one]
private lemma isIrreducible_and_isAperiodic_of_eventually_pos {G : Type*} [AddCommGroup G]
    {p : PMF G} (hall : ∀ x : G, ∀ᶠ n in atTop, 0 < convPow p n x) :
    IsIrreducible p ∧ IsAperiodic p := by
  refine ⟨(isIrreducible_iff p).mpr fun x ↦ ((eventually_gt_atTop 0).and (hall x)).exists, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hall 0)
  let m := max N 1
  have hm : m ∈ returnTimes p := (mem_returnTimes p m).mpr ⟨by omega, hN m (le_max_left _ _)⟩
  have hm1 : m + 1 ∈ returnTimes p :=
    (mem_returnTimes p (m + 1)).mpr ⟨by omega, hN (m + 1) (by have := le_max_left N 1; omega)⟩
  have hdvd : walkPeriod p ∣ 1 :=
    (Nat.dvd_add_right (walkPeriod_dvd_of_mem_returnTimes hm)).mp
      (walkPeriod_dvd_of_mem_returnTimes hm1)
  exact (isAperiodic_iff p).mpr (Nat.dvd_one.mp hdvd)
/-- Corollary 3.3(1): on a finite abelian group $G$,
$\Omega(p) = \bot$ implies that $p$ is irreducible and aperiodic. -/
theorem isIrreducible_and_isAperiodic_of_omega_eq_bot_finite {G : Type*} [AddCommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hbot : omegaSubgroup p = ⊥) :
    IsIrreducible p ∧ IsAperiodic p := by
  have : AddGroup.FG G := AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
  have htop := (omegaSubgroup_eq_bot_iff_walkSubgroup_eq_top p).mp hbot
  obtain ⟨N, hN⟩ := eventually_support_convPow_eq_support_danceFn
    ((finrank_eq_zero_iff_finite (walkSubgroup p)).mpr inferInstance)
  refine isIrreducible_and_isAperiodic_of_eventually_pos fun x ↦ ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hmem : x ∈ (convPow p n).support := by
    rw [hN n hn, Function.mem_support, danceFn_eq_one_of_walkSubgroup_eq_top htop]
    exact one_ne_zero
  exact pos_iff_ne_zero.mpr (((convPow p n).mem_support_iff x).mp hmem)
/-- Corollary 3.3(2): on an infinite FG abelian group
$G$, if $p \in \mathcal{M}_2(G)$, $\Omega(p) = \bot$, and $\mathbb{E}[\varphi_*(p)] = 0$, then $p$
is irreducible and aperiodic. -/
theorem isIrreducible_and_isAperiodic_of_omega_eq_bot_infinite {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [Infinite G] [TopologicalSpace G] [DiscreteTopology G] {p : PMF G}
    (hp2 : HasFiniteSecondMoment p) (hbot : omegaSubgroup p = ⊥)
    (hmean : walkMean (p.map (walkFreeProj p)) = 0) : IsIrreducible p ∧ IsAperiodic p := by
  have htop := (omegaSubgroup_eq_bot_iff_walkSubgroup_eq_top p).mp hbot
  have hinf : Infinite (walkSubgroup p) :=
    Infinite.of_surjective (fun x : walkSubgroup p ↦ x.1) fun g ↦ ⟨⟨g, htop ▸ trivial⟩, rfl⟩
  have hd1 : 1 ≤ Module.finrank ℤ (walkSubgroup p) :=
    (one_le_finrank_walkSubgroup_iff_infinite p).mpr hinf
  refine isIrreducible_and_isAperiodic_of_eventually_pos fun x ↦ ?_
  have hmem := eventually_mem_support_convPow_of_danceFn_pos hp2 hd1 hmean (x := x) (u := id)
    tendsto_id fun n ↦ by
      rw [id, danceFn_eq_one_of_walkSubgroup_eq_top htop]; exact zero_lt_one
  exact hmem.mono fun n hn ↦ pos_iff_ne_zero.mpr (((convPow p n).mem_support_iff x).mp hn)
/-- Symmetric-walk specialization of Corollary 3.3(2). -/
theorem isIrreducible_and_isAperiodic_of_omega_eq_bot_of_isSymmetricWalk {G : Type*}
    [AddCommGroup G] [AddGroup.FG G] [Infinite G] [TopologicalSpace G] [DiscreteTopology G]
    {p : PMF G} (hp2 : HasFiniteSecondMoment p) (hbot : omegaSubgroup p = ⊥)
    (hsym : IsSymmetricWalk p) : IsIrreducible p ∧ IsAperiodic p :=
  isIrreducible_and_isAperiodic_of_omega_eq_bot_infinite hp2 hbot
    (walkMean_eq_zero_of_isSymmetricWalk (hasFiniteSecondMoment_map_walkFreeProj hp2)
      (hsym.map (walkFreeProj p)))

private def oneTwoFun (z : ℤ) : ℝ≥0∞ :=
  if z = 1 then ((1 / 2 : ℝ≥0) : ℝ≥0∞) else if z = 2 then ((1 / 2 : ℝ≥0) : ℝ≥0∞) else 0
/-- Sharpness witness $p(1) = p(2) = 1/2$ on $\mathbb{Z}$ (Section 3, line 667). -/
def oneTwoWalk : PMF ℤ :=
  ⟨oneTwoFun, by
    have hsum : ∑ z ∈ ({1, 2} : Finset ℤ), oneTwoFun z = 1 := by
      rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
      change ((1 / 2 : ℝ≥0) : ℝ≥0∞) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞)
      rw [← ENNReal.coe_add]; congr 1; norm_num
    exact hsum ▸ hasSum_sum_of_ne_finset_zero fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [oneTwoFun, hz.1, hz.2]⟩
@[simp] private lemma oneTwoWalk_apply (z : ℤ) : oneTwoWalk z = oneTwoFun z := rfl
/-- `oneTwoWalk` satisfies $p \in \mathcal{M}_2(\mathbb{Z})$, $G_p = \top$, $\Omega(p) = \bot$, and
$\neg \mathrm{IsIrreducible}(p)$ (showing mean-zero cannot be dropped in Corollary 3.3(2)). -/
theorem not_isIrreducible_oneTwoWalk :
    HasFiniteSecondMoment oneTwoWalk ∧ walkSubgroup oneTwoWalk = ⊤ ∧
      omegaSubgroup oneTwoWalk = ⊥ ∧ ¬ IsIrreducible oneTwoWalk := by
  have hsupp : oneTwoWalk.support = ({1, 2} : Set ℤ) := by
    ext z; rw [PMF.mem_support_iff, oneTwoWalk_apply]
    by_cases h1 : z = 1
    · subst h1; simp [oneTwoFun]
    · by_cases h2 : z = 2
      · subst h2; simp [oneTwoFun]
      · simp [oneTwoFun, h1, h2]
  have hp2 : HasFiniteSecondMoment oneTwoWalk :=
    HasFiniteSecondMoment.of_support_finite (hsupp ▸ (Set.finite_singleton 2).insert 1)
  have htop : walkSubgroup oneTwoWalk = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    have h1 : (1 : ℤ) ∈ walkSubgroup oneTwoWalk := by
      simpa using sub_mem_walkSubgroup (p := oneTwoWalk) (x := 2) (y := 1)
        (by simp [hsupp]) (by simp [hsupp])
    simpa using zsmul_mem h1 z
  have hbot : omegaSubgroup oneTwoWalk = ⊥ :=
    (omegaSubgroup_eq_bot_iff_walkSubgroup_eq_top oneTwoWalk).mpr htop
  have hnonneg (n : ℕ) : ∀ z ∈ (convPow oneTwoWalk n).support, 0 ≤ z := by
    induction n with
    | zero => intro z hz; simp [convPow_zero] at hz; omega
    | succ n ih =>
      intro z hz; rw [convPow_succ, support_conv] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hz
      have := ih x hx; rcases (hsupp ▸ hy : y ∈ ({1, 2} : Set ℤ)) with rfl | rfl <;> omega
  refine ⟨hp2, htop, hbot, fun hirr ↦ ?_⟩
  obtain ⟨n, _, hn⟩ := (isIrreducible_iff oneTwoWalk).mp hirr (-1)
  have := hnonneg n (-1) (((convPow oneTwoWalk n).mem_support_iff (-1)).mpr hn.ne'); omega

/-! ### Erratum Counterexample for Theorem 3.1(2) Display Exponent (line 613) -/
private def erratumFun (x : Fin 1 → ℤ) : ℝ≥0∞ :=
  if x = ![1] then ((1 / 8 : ℝ≥0) : ℝ≥0∞)
  else if x = ![-1] then ((1 / 8 : ℝ≥0) : ℝ≥0∞)
  else if x = 0 then ((3 / 4 : ℝ≥0) : ℝ≥0∞) else 0
/-- Symmetric three-point random walk on $\mathbb{Z}^1$ (`Fin 1 → ℤ`) with weights $1/8$ at
$\pm e_1$ and $3/4$ at $0$, having covariance $\Gamma = (1/4)$ and $\Gamma^{-1} = (4)$. -/
def erratumSymmetricWalk : PMF (Fin 1 → ℤ) :=
  ⟨erratumFun, by
    have hne1 : (![1] : Fin 1 → ℤ) ≠ ![-1] := fun h ↦ by have := congrFun h 0; simp at this
    have hne2 : (![1] : Fin 1 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
    have hne3 : (![-1] : Fin 1 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
    let s : Finset (Fin 1 → ℤ) := {![1], ![-1], 0}
    have hsum : ∑ x ∈ s, erratumFun x = 1 := by
      rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3]
      have v1 : erratumFun ![1] = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by simp [erratumFun]
      have v2 : erratumFun ![-1] = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by simp [erratumFun, hne1.symm]
      have v3 : erratumFun 0 = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by simp [erratumFun, hne2.symm, hne3.symm]
      rw [v1, v2, v3, ← ENNReal.coe_add, ← ENNReal.coe_add]
      change ((1 / 8 + (1 / 8 + 3 / 4) : ℝ≥0) : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞); congr 1; norm_num
    exact hsum ▸ hasSum_sum_of_ne_finset_zero fun x hx ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [erratumFun, hx.1, hx.2.1, hx.2.2]⟩
@[simp] private lemma erratumSymmetricWalk_apply (x : Fin 1 → ℤ) :
    erratumSymmetricWalk x = erratumFun x := rfl

/-- Genuine counterexample to the uninverted covariance exponent printed on line 613 of Theorem
3.1(2) in `arXiv:2507.00399v1`: `erratumSymmetricWalk` satisfies $p \in \mathcal{M}_2(\mathbb{Z}^1)$
and $\mathrm{rank}(G_p) = 1 \ge 1$, yet no surjective homomorphism $\varphi : \mathbb{Z}^1 \to
\mathbb{Z}^1$ satisfies the display approximation with $\exp(-(y \cdot \Gamma y)/(2n))$. -/
theorem not_exists_surjective_mainLLT_uninverted_cov :
    let p := erratumSymmetricWalk
    HasFiniteSecondMoment p ∧ Module.finrank ℤ (walkSubgroup p) = 1 ∧
      ¬ ∃ φ : (Fin 1 → ℤ) →+ (Fin 1 → ℤ), Function.Surjective φ ∧
        ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : Fin 1 → ℤ,
          |(convPow p n x).toReal -
              danceFn p n x / (Nat.card (AddCommGroup.torsion (Fin 1 → ℤ)) : ℝ) *
                ((2 * Real.pi * (n : ℝ)) ^ (-(1 : ℝ) / 2) *
                  (Real.sqrt (walkCovMatrix (p.map φ)).det)⁻¹ *
                  Real.exp (-((intCastVec (φ x) - (n : ℝ) • walkMean (p.map φ)) ⬝ᵥ
                    walkCovMatrix (p.map φ) *ᵥ
                    (intCastVec (φ x) - (n : ℝ) • walkMean (p.map φ))) / (2 * (n : ℝ))))| <
            ε / (n : ℝ) ^ ((1 : ℝ) / 2) := by
  let p := erratumSymmetricWalk
  have hne1 : (![1] : Fin 1 → ℤ) ≠ ![-1] := fun h ↦ by have := congrFun h 0; simp at this
  have hne2 : (![1] : Fin 1 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
  have hne3 : (![-1] : Fin 1 → ℤ) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
  have hv1 : p ![1] = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by simp [p, erratumFun]
  have hv2 : p ![-1] = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by simp [p, erratumFun, hne1.symm]
  have hv3 : p 0 = ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by simp [p, erratumFun, hne2.symm, hne3.symm]
  have hsupp : p.support = ({![1], ![-1], 0} : Set (Fin 1 → ℤ)) := by
    ext x; rw [PMF.mem_support_iff]
    by_cases h1 : x = ![1]
    · subst h1; simp [hv1]
    · by_cases h2 : x = ![-1]
      · subst h2; simp [hv2, h1]
      · by_cases h3 : x = 0
        · subst h3; simp [hv3, h1, h2]
        · simp [p, erratumFun, h1, h2, h3]
  have hp2 : HasFiniteSecondMoment p := HasFiniteSecondMoment.of_support_finite
    (hsupp ▸ ((Set.finite_singleton 0).insert ![-1]).insert ![1])
  have htop : walkSubgroup p = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have he1 : (![1] : Fin 1 → ℤ) ∈ walkSubgroup p := by
      simpa using sub_mem_walkSubgroup (p := p) (x := ![1]) (y := 0)
        (by simp [hsupp]) (by simp [hsupp])
    exact (show x = (x 0) • (![1] : Fin 1 → ℤ) by ext i; fin_cases i; simp) ▸ zsmul_mem he1 (x 0)
  have hrank : Module.finrank ℤ (walkSubgroup p) = 1 := by
    rw [htop]; exact (LinearEquiv.finrank_eq AddSubgroup.topEquiv.toIntLinearEquiv).trans (by simp)
  have hsym : IsSymmetricWalk p := (isSymmetricWalk_iff p).mpr fun x ↦ by
    have hneg1 : -![1] = (![-1] : Fin 1 → ℤ) := by ext i; fin_cases i; simp
    have hneg2 : -![-1] = (![1] : Fin 1 → ℤ) := by ext i; fin_cases i; simp
    by_cases hx1 : x = ![1]
    · subst hx1; rw [hneg1, hv1, hv2]
    · by_cases hx2 : x = ![-1]
      · subst hx2; rw [hneg2, hv1, hv2]
      · by_cases hx3 : x = 0
        · subst hx3; rw [neg_zero]
        · have hn1 : -x ≠ ![1] := fun h ↦ hx2 (by rw [← neg_neg x, h, hneg1])
          have hn2 : -x ≠ ![-1] := fun h ↦ hx1 (by rw [← neg_neg x, h, hneg2])
          have hn3 : -x ≠ 0 := neg_ne_zero.mpr hx3
          simp [p, erratumFun, hx1, hx2, hx3, hn1, hn2, hn3]
  have hmean : walkMean p = 0 := walkMean_eq_zero_of_isSymmetricWalk hp2 hsym
  have hdim : IsGenuinelyFullDimWalk p := by
    rw [isGenuinelyFullDimWalk_iff,
      isIntSetOfDim_iff_finrank_int_span_sub (x₀ := 0) (by simp [hsupp])]
    have hspan : Submodule.span ℤ ((· - (0 : Fin 1 → ℤ)) '' p.support) = ⊤ := by
      rw [← Submodule.toAddSubgroup_inj, Submodule.span_int_eq_addSubgroupClosure,
        ← walkSubgroup_eq_closure_sub (by simp [hsupp] : (0 : Fin 1 → ℤ) ∈ p.support), htop]; rfl
    rw [hspan, finrank_top]; simp
  have hθ_one (n : ℕ) (x : Fin 1 → ℤ) : danceFn p n x = 1 :=
    danceFn_eq_one_of_walkSubgroup_eq_top htop n x
  have htor1 : Nat.card (AddCommGroup.torsion (Fin 1 → ℤ)) = 1 := by
    have : Unique (AddCommGroup.torsion (Fin 1 → ℤ)) :=
      { default := 0, uniq := fun u ↦ Subtype.ext (eq_zero_of_isOfFinAddOrder_vec u.2) }
    exact Nat.card_unique
  have hcov00 : walkCovMatrix p 0 0 = 1 / 4 := by
    rw [walkCovMatrix_apply, hmean]; simp only [Pi.zero_apply, sub_zero]
    let s : Finset (Fin 1 → ℤ) := {![1], ![-1], 0}
    rw [tsum_eq_sum (s := s) fun x hx ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have hp0 : p x = 0 := by simp [p, erratumFun, hx.1, hx.2.1, hx.2.2]
      simp [hp0]]
    rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3, hv1, hv2, hv3]; norm_num
  have hdet : (walkCovMatrix p).det = 1 / 4 := by rw [Matrix.det_fin_one, hcov00]
  have hinv00 : (walkCovMatrix p)⁻¹ 0 0 = 4 := by
    let _ := (posDef_walkCovMatrix hp2 hdim).isUnit.invertible
    have hmul := congrFun (congrFun (Matrix.mul_inv_of_invertible (walkCovMatrix p)) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one, hcov00, Matrix.one_apply_eq] at hmul; linarith
  refine ⟨hp2, hrank, ?_⟩
  rintro ⟨φ, hsurj, hwrong⟩
  obtain ⟨z₀, hz₀⟩ := hsurj ![1]
  have hφ_rep (x : Fin 1 → ℤ) : φ x = (x 0) • φ ![1] := by
    conv_lhs => rw [show x = (x 0) • (![1] : Fin 1 → ℤ) by ext i; fin_cases i; simp]
    exact map_zsmul φ (x 0) ![1]
  have hunit : φ ![1] 0 = 1 ∨ φ ![1] 0 = -1 := by
    have h1 : (z₀ 0) * (φ ![1] 0) = 1 := by
      have := (congrFun (hφ_rep z₀) 0).symm; rw [hz₀] at this; simpa [zsmul_eq_mul] using this
    exact (Int.eq_one_or_neg_one_of_mul_eq_one' h1).imp (fun h ↦ h.2) (fun h ↦ h.2)
  have hpφ : p.map φ = p := by
    rcases hunit with h1 | hm1
    · have hid : (φ : (Fin 1 → ℤ) → (Fin 1 → ℤ)) = id := funext fun x ↦ by
        ext i; fin_cases i; simp [congrFun (hφ_rep x) 0, h1]
      exact (congrArg (PMF.map · p) hid).trans p.map_id
    · have hneg : (φ : (Fin 1 → ℤ) → (Fin 1 → ℤ)) = (- ·) := funext fun x ↦ by
        ext i; fin_cases i; simp [congrFun (hφ_rep x) 0, hm1]
      rw [hneg]; ext x; rw [PMF.map_apply, ← (Equiv.neg (Fin 1 → ℤ)).tsum_eq]
      rw [tsum_eq_single x fun y hy ↦ by simp [hy.symm]]
      simp [(isSymmetricWalk_iff p).mp hsym x]
  have hφ_sq (x : Fin 1 → ℤ) : (φ x 0 : ℝ) ^ 2 = (x 0 : ℝ) ^ 2 := by
    have h := congrFun (hφ_rep x) 0; simp only [Pi.smul_apply, zsmul_eq_mul] at h
    rcases hunit with h1 | hm1 <;> [rw [h, h1]; rw [h, hm1]] <;> push_cast <;> ring
  let Δ : ℝ := (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * (Real.exp (-1 / 8) - Real.exp (-2))
  have hΔ_pos : 0 < Δ := by
    have hexp : Real.exp (-2) < Real.exp (-1 / 8) := Real.exp_lt_exp.mpr (by norm_num)
    have : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
    dsimp [Δ]; nlinarith
  obtain ⟨N₁, hN₁⟩ := exists_convPow_intVec_approx_heatKernel (le_refl 1) hp2 hdim (half_pos hΔ_pos)
  obtain ⟨N₂, hN₂⟩ := hwrong (Δ / 2) (half_pos hΔ_pos)
  let m : ℕ := max 1 (max N₁ N₂)
  have hm1 : 1 ≤ m := le_max_left _ _; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm2_ge : m ≤ m ^ 2 := by nlinarith
  let xm : Fin 1 → ℤ := ![(m : ℤ)]
  have hrpow_m2 : ((m ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) = (m : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul hm_pos.le]; norm_num
  have hrpow_neg : (2 * Real.pi * ((m ^ 2 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 2) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (m : ℝ)⁻¹ := by
    rw [Real.mul_rpow Real.two_pi_pos.le (Nat.cast_nonneg _), neg_div,
      Real.rpow_neg (Nat.cast_nonneg _), hrpow_m2, ← neg_div]
  have hsqrt_inv : (Real.sqrt (walkCovMatrix p).det)⁻¹ = 2 := by
    rw [hdet, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have ht1 := hN₁ (m ^ 2) (((le_max_left _ _).trans (le_max_right _ _)).trans hm2_ge) xm
  have ht2 := hN₂ (m ^ 2) (((le_max_right _ _).trans (le_max_right _ _)).trans hm2_ge) xm
  rw [Nat.cast_one, hθ_one, one_mul, hmean, smul_zero, sub_zero, hrpow_m2,
    lt_div_iff₀ hm_pos] at ht1
  rw [hθ_one, htor1, Nat.cast_one, div_one, one_mul, hpφ, hmean, smul_zero, sub_zero, hrpow_m2,
    lt_div_iff₀ hm_pos] at ht2
  have htrue_val : heatKernel p (m ^ 2 : ℕ) (intCastVec xm) * (m : ℝ) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-2) := by
    rw [heatKernel_def, Nat.cast_one, hrpow_neg, hsqrt_inv]
    have hq : intCastVec xm ⬝ᵥ (walkCovMatrix p)⁻¹ *ᵥ intCastVec xm = 4 * (m : ℝ) ^ 2 := by
      rw [dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hinv00]
      simp [xm]; ring
    rw [hq, Nat.cast_pow]; field_simp [hm_pos.ne']; ring_nf
  have hwrong_val : ((2 * Real.pi * ((m ^ 2 : ℕ) : ℝ)) ^ (-(1 : ℝ) / 2) *
      (Real.sqrt (walkCovMatrix p).det)⁻¹ *
      Real.exp (-(intCastVec (φ xm) ⬝ᵥ walkCovMatrix p *ᵥ intCastVec (φ xm)) /
        (2 * ((m ^ 2 : ℕ) : ℝ)))) * (m : ℝ) =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-1 / 8) := by
    rw [hrpow_neg, hsqrt_inv]
    have hq : intCastVec (φ xm) ⬝ᵥ walkCovMatrix p *ᵥ intCastVec (φ xm) = (m : ℝ) ^ 2 / 4 := by
      rw [dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hcov00,
        intCastVec_apply]
      have hsq := hφ_sq xm; simp only [xm, Matrix.cons_val_zero, Int.cast_natCast] at hsq; linarith
    rw [hq, Nat.cast_pow]
    have hexp_arg : -((m : ℝ) ^ 2 / 4) / (2 * (m : ℝ) ^ 2) = -1 / 8 := by
      field_simp [hm_pos.ne']; ring
    rw [hexp_arg]; field_simp [hm_pos.ne']
  have h1 : |(convPow p (m ^ 2) xm).toReal * (m : ℝ) -
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-2)| < Δ / 2 := by
    rw [← htrue_val, ← sub_mul, abs_mul, abs_of_pos hm_pos]; exact ht1
  have h2 : |(convPow p (m ^ 2) xm).toReal * (m : ℝ) -
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-1 / 8)| < Δ / 2 := by
    rw [← hwrong_val, ← sub_mul, abs_mul, abs_of_pos hm_pos]; exact ht2
  have htri := abs_sub_le ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-1 / 8))
    ((convPow p (m ^ 2) xm).toReal * (m : ℝ))
    ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-2))
  rw [abs_sub_comm] at h2
  have hΔ_eq : |(2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-1 / 8) -
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-2)| = Δ := by
    rw [show (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-1 / 8) -
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * 2 * Real.exp (-2) = Δ by dsimp [Δ]; ring,
      abs_of_pos hΔ_pos]
  linarith

/-! ### Theorem 3.5 (`\label{thm:TimeAverageLLT}`, lines 683–715) -/
/-- For an irreducible random walk on a finitely-generated abelian group $G$,
$\mathrm{rank}(G_p) = \mathrm{rank}(G)$. -/
theorem finrank_walkSubgroup_eq_of_isIrreducible {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hirr : IsIrreducible p) :
    Module.finrank ℤ (walkSubgroup p) = Module.finrank ℤ G :=
  finrank_eq_of_finite_quotient (walkSubgroup p)
    ((finite_omegaSubgroup_iff_finite_quotient p).mp (finite_omegaSubgroup_of_isIrreducible hirr))
/-- Theorem 3.5(1): uniform exponential Cesàro convergence on a
finite abelian group $G$. -/
theorem timeAverageLLT_finite {G : Type*} [AddCommGroup G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] {p : PMF G} (hirr : IsIrreducible p) :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ (n : ℕ) (x : G),
      |(∑ k ∈ Finset.range (walkPeriod p), (convPow p (n + k) x).toReal) / (walkPeriod p : ℝ) -
          1 / (Nat.card G : ℝ)| ≤ ρ ^ n := by
  have : AddGroup.FG G := AddGroup.fg_iff.mpr ⟨Set.univ, by simp, Set.toFinite _⟩
  let ρ := finiteSpectralRadius p
  have hρ0 : 0 ≤ ρ := finiteSpectralRadius_nonneg p
  have hs_pos : (0 : ℝ) < walkPeriod p := Nat.cast_pos.mpr (walkPeriod_pos_of_isIrreducible hirr)
  refine ⟨ρ, ⟨hρ0, finiteSpectralRadius_lt_one p⟩, fun n x ↦ ?_⟩
  have havg : 1 / (Nat.card G : ℝ) =
      (∑ k ∈ Finset.range (walkPeriod p), danceFn p (n + k) x / (Nat.card G : ℝ)) /
        (walkPeriod p : ℝ) := by
    rw [← Finset.sum_div, div_right_comm, sum_danceFn_div_walkPeriod_eq_one hirr n x]
  rw [havg, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range (walkPeriod p),
          |(convPow p (n + k) x).toReal - danceFn p (n + k) x / (Nat.card G : ℝ)|
      ≤ ∑ k ∈ Finset.range (walkPeriod p), ρ ^ n := Finset.sum_le_sum fun k _ ↦
        (convPow_sub_danceFn_div_card_le p (n + k) x).trans <| by
          rw [pow_add]
          exact mul_le_of_le_one_right (pow_nonneg hρ0 n)
            (pow_le_one₀ hρ0 (finiteSpectralRadius_lt_one p).le)
    _ = ρ ^ n * (walkPeriod p : ℝ) := by simp [mul_comm]

/-- Theorem 3.5(2): uniform Gaussian time-average local limit
theorem on an infinite FG abelian group $G$. -/
theorem timeAverageLLT_infinite {G : Type*} [AddCommGroup G] [AddGroup.FG G] [Infinite G]
    [TopologicalSpace G] [DiscreteTopology G] {p : PMF G} (hp2 : HasFiniteSecondMoment p)
    (hirr : IsIrreducible p) (hmean : walkMean (p.map (walkFreeProj p)) = 0) {ε : ℝ}
    (hε : 0 < ε) :
    let d := Module.finrank ℤ (walkSubgroup p); let φ := walkFreeProj p
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : G,
      |(∑ k ∈ Finset.range (walkPeriod p), (convPow p (n + k) x).toReal) / (walkPeriod p : ℝ) -
          heatKernel (p.map φ) n (intCastVec (φ x)) /
            (Nat.card (AddCommGroup.torsion G) : ℝ)| <
        ε / (n : ℝ) ^ ((d : ℝ) / 2) := by
  let d := Module.finrank ℤ (walkSubgroup p); let s := walkPeriod p
  let φ := walkFreeProj p; let pφ := p.map φ
  have hd_eq : d = Module.finrank ℤ G := finrank_walkSubgroup_eq_of_isIrreducible hirr
  have hd1 : 1 ≤ d := by
    rw [hd_eq, Nat.one_le_iff_ne_zero]; intro h0
    have := (finrank_int_eq_zero_iff_finite G).mp h0; exact not_finite G
  have hs_pos_nat : 0 < s := walkPeriod_pos_of_isIrreducible hirr
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs_pos_nat
  have := finite_torsion_of_fg G
  have hA_pos : (0 : ℝ) < Nat.card (AddCommGroup.torsion G) := Nat.cast_pos.mpr Nat.card_pos
  have hpos : (walkCovMatrix pφ).PosDef := posDef_walkCovMatrix_map_walkFreeProj hp2
  obtain ⟨N₁, hN₁⟩ := convPow_approx_heatKernel_walkFreeProj hp2 hd1 (half_pos hε)
  have hshift_ex (k : Fin s) : ∃ Nk : ℕ, ∀ n ≥ Nk, ∀ y : Fin d → ℝ,
      (n : ℝ) ^ ((d : ℝ) / 2) * |heatKernel pφ (n + (k : ℕ)) y - heatKernel pφ n y| <
        (Nat.card (AddCommGroup.torsion G) : ℝ) * ε / (2 * (s : ℝ)) :=
    tendsto_uniform_heatKernel_shift hd1 hpos (k : ℕ) (by positivity)
  choose Nk hNk using hshift_ex
  let N₂ : ℕ := Finset.univ.sup Nk
  have htor_s : Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) = s := by
    have : Finite (G ⧸ walkSubgroup p) :=
      (finite_omegaSubgroup_iff_finite_quotient p).mp (finite_omegaSubgroup_of_isIrreducible hirr)
    rw [show AddCommGroup.torsion (G ⧸ walkSubgroup p) = ⊤ from
      eq_top_iff.mpr fun q _ ↦ isOfFinAddOrder_of_finite q,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, card_quotient_walkSubgroup_eq_walkPeriod hirr]
  refine ⟨max 1 (max N₁ N₂), fun n hn x ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  let y := intCastVec (φ x)
  have hrewrite : (∑ k ∈ Finset.range s, (convPow p (n + k) x).toReal) / (s : ℝ) -
      heatKernel pφ n y / (Nat.card (AddCommGroup.torsion G) : ℝ) =
      (∑ k ∈ Finset.range s,
        (((convPow p (n + k) x).toReal -
            danceFn p (n + k) x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
              heatKernel pφ ((n + k : ℕ) : ℝ) y) +
          danceFn p (n + k) x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
            (heatKernel pφ ((n + k : ℕ) : ℝ) y - heatKernel pφ n y))) / (s : ℝ) := by
    have h1 := sum_danceFn_div_walkPeriod_eq_one hirr n x
    have hsum : (∑ k ∈ Finset.range s,
        ((convPow p (n + k) x).toReal -
          danceFn p (n + k) x / (Nat.card (AddCommGroup.torsion G) : ℝ) * heatKernel pφ n y)) /
        (s : ℝ) = (∑ k ∈ Finset.range s, (convPow p (n + k) x).toReal) / (s : ℝ) -
          heatKernel pφ n y / (Nat.card (AddCommGroup.torsion G) : ℝ) := by
      rw [Finset.sum_sub_distrib, sub_div, ← Finset.sum_mul, ← Finset.sum_div, mul_div_right_comm,
        div_right_comm _ _ (s : ℝ), h1, one_div, inv_mul_eq_div]
    rw [← hsum]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrewrite, abs_div, abs_of_pos hs_pos, div_lt_iff₀ hs_pos, ← Fin.sum_univ_eq_sum_range]
  have hterm (k : Fin s) :
      |((convPow p (n + (k : ℕ)) x).toReal -
          danceFn p (n + (k : ℕ)) x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
            heatKernel pφ ((n + (k : ℕ) : ℕ) : ℝ) y) +
        danceFn p (n + (k : ℕ)) x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
          (heatKernel pφ ((n + (k : ℕ) : ℕ) : ℝ) y - heatKernel pφ n y)| <
        ε / (n : ℝ) ^ ((d : ℝ) / 2) := by
    have h1 := hN₁ (n + (k : ℕ)) (by omega) x
    rw [hmean, smul_zero, sub_zero] at h1
    have hrpow_le : (n : ℝ) ^ ((d : ℝ) / 2) ≤ ((n + (k : ℕ) : ℕ) : ℝ) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_add_right n k) (by positivity)
    have h1' : |(convPow p (n + (k : ℕ)) x).toReal -
        danceFn p (n + (k : ℕ)) x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
          heatKernel pφ ((n + (k : ℕ) : ℕ) : ℝ) y| < (ε / 2) / (n : ℝ) ^ ((d : ℝ) / 2) :=
      h1.trans_le (div_le_div_of_nonneg_left (half_pos hε).le hnd_pos hrpow_le)
    have hnk_le : Nk k ≤ n := (Finset.le_sup (Finset.mem_univ k)).trans hnN₂
    have h2_raw : |heatKernel pφ ((n + (k : ℕ) : ℕ) : ℝ) y - heatKernel pφ n y| <
        ((Nat.card (AddCommGroup.torsion G) : ℝ) * ε / (2 * (s : ℝ))) /
          (n : ℝ) ^ ((d : ℝ) / 2) := by
      rw [lt_div_iff₀' hnd_pos, Nat.cast_add]; exact hNk k n hnk_le y
    have hθ_le : danceFn p (n + (k : ℕ)) x ≤ s :=
      (danceFn_le_card_torsion_quotient p (n + (k : ℕ)) x).trans_eq (by exact_mod_cast htor_s)
    have h2' : |danceFn p (n + (k : ℕ)) x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
        (heatKernel pφ ((n + (k : ℕ) : ℕ) : ℝ) y - heatKernel pφ n y)| ≤
        (ε / 2) / (n : ℝ) ^ ((d : ℝ) / 2) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (danceFn_nonneg p _ x) hA_pos.le)]
      calc danceFn p (n + (k : ℕ)) x / (Nat.card (AddCommGroup.torsion G) : ℝ) *
              |heatKernel pφ ((n + (k : ℕ) : ℕ) : ℝ) y - heatKernel pφ n y|
          ≤ ((s : ℝ) / (Nat.card (AddCommGroup.torsion G) : ℝ)) *
              (((Nat.card (AddCommGroup.torsion G) : ℝ) * ε / (2 * (s : ℝ))) /
                (n : ℝ) ^ ((d : ℝ) / 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right hθ_le hA_pos.le) h2_raw.le
              (abs_nonneg _) (by positivity)
        _ = (ε / 2) / (n : ℝ) ^ ((d : ℝ) / 2) := by field_simp [hA_pos.ne', hs_pos.ne']
    exact (abs_add_le _ _).trans_lt ((add_lt_add_of_lt_of_le h1' h2').trans_eq (by ring))
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs_pos_nat⟩, Finset.mem_univ _⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
    ((Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ hterm k).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
/-- Symmetric-walk specialization of Theorem 3.5(2). -/
theorem timeAverageLLT_infinite_of_isSymmetricWalk {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [Infinite G] [TopologicalSpace G] [DiscreteTopology G] {p : PMF G}
    (hp2 : HasFiniteSecondMoment p) (hirr : IsIrreducible p) (hsym : IsSymmetricWalk p) {ε : ℝ}
    (hε : 0 < ε) :
    let d := Module.finrank ℤ (walkSubgroup p); let φ := walkFreeProj p
    ∃ N : ℕ, ∀ n ≥ N, ∀ x : G,
      |(∑ k ∈ Finset.range (walkPeriod p), (convPow p (n + k) x).toReal) / (walkPeriod p : ℝ) -
          heatKernel (p.map φ) n (intCastVec (φ x)) /
            (Nat.card (AddCommGroup.torsion G) : ℝ)| <
        ε / (n : ℝ) ^ ((d : ℝ) / 2) :=
  timeAverageLLT_infinite hp2 hirr
    (walkMean_eq_zero_of_isSymmetricWalk (hasFiniteSecondMoment_map_walkFreeProj hp2)
      (hsym.map (walkFreeProj p))) hε

/-! ### Theorem 3.6 (`\label{thm:ConvergenceToUniform}`, lines 728–738 & 1397–1418) -/
/-- When $G_p$ is finite, the non-unit Fourier modulus spectrum
$\{|\widehat{p_A}(\alpha)| : \alpha \in \widehat{A} \setminus \Omega(p_A)\}$ and its supremum
$\rho$ (Theorem 3.6, line 731) are independent of the splitting isomorphism
$\psi : G \simeq+ \mathrm{Tor}(G) \times \mathbb{Z}^k$. -/
theorem sSup_norm_fourierTransform_compl_omega_torsionProj_eq {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [TopologicalSpace G] [DiscreteTopology G] {k₁ k₂ : ℕ}
    (ψ₁ : G ≃+ AddCommGroup.torsion G × (Fin k₁ → ℤ))
    (ψ₂ : G ≃+ AddCommGroup.torsion G × (Fin k₂ → ℤ)) {p : PMF G} [Finite (walkSubgroup p)] :
    let A := AddCommGroup.torsion G
    let p₁ := p.map ((AddMonoidHom.fst A (Fin k₁ → ℤ)).comp ψ₁.toAddMonoidHom)
    let p₂ := p.map ((AddMonoidHom.fst A (Fin k₂ → ℤ)).comp ψ₂.toAddMonoidHom)
    ((fun α ↦ ‖fourierTransform p₁ α‖) '' (omegaSubgroup p₁ : Set _)ᶜ) =
      ((fun α ↦ ‖fourierTransform p₂ α‖) '' (omegaSubgroup p₂ : Set _)ᶜ) ∧
    sSup ((fun α ↦ ‖fourierTransform p₁ α‖) '' (omegaSubgroup p₁ : Set _)ᶜ) =
      sSup ((fun α ↦ ‖fourierTransform p₂ α‖) '' (omegaSubgroup p₂ : Set _)ᶜ) := by
  classical
  let A := AddCommGroup.torsion G
  have := finite_torsion_of_fg G; have := discreteTopology_torsion (G := G)
  let θ : A × (Fin k₁ → ℤ) ≃+ A × (Fin k₂ → ℤ) := ψ₁.symm.trans ψ₂
  let σ : A ≃+ A :=
    { toFun := fun a ↦ (θ (a, 0)).1, invFun := fun a ↦ (θ.symm (a, 0)).1
      left_inv := fun a ↦ by
        have h0 : (θ (a, 0)).2 = 0 := eq_zero_of_isOfFinAddOrder_vec <| by
          obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite a)
          have hp0 : n • (a, (0 : Fin k₁ → ℤ)) = 0 := Prod.ext h (nsmul_zero n)
          exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by
            calc n • (θ (a, 0)).2 = (n • θ (a, 0)).2 := rfl
              _ = (θ (n • (a, 0))).2 := by rw [← map_nsmul]
              _ = 0 := by rw [hp0, map_zero]; rfl⟩
        have hpair : θ (a, 0) = ((θ (a, 0)).1, 0) := Prod.ext rfl h0
        simp [← hpair]
      right_inv := fun a ↦ by
        have h0 : (θ.symm (a, 0)).2 = 0 := eq_zero_of_isOfFinAddOrder_vec <| by
          obtain ⟨n, hn, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite a)
          have hp0 : n • (a, (0 : Fin k₂ → ℤ)) = 0 := Prod.ext h (nsmul_zero n)
          exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by
            calc n • (θ.symm (a, 0)).2 = (n • θ.symm (a, 0)).2 := rfl
              _ = (θ.symm (n • (a, 0))).2 := by rw [← map_nsmul]
              _ = 0 := by rw [hp0, map_zero]; rfl⟩
        have hpair : θ.symm (a, 0) = ((θ.symm (a, 0)).1, 0) := Prod.ext rfl h0
        simp [← hpair]
      map_add' := fun a₁ a₂ ↦ by simpa using congrArg Prod.fst (map_add θ (a₁, 0) (a₂, 0)) }
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  let p₁ := p.map ((AddMonoidHom.fst A (Fin k₁ → ℤ)).comp ψ₁.toAddMonoidHom)
  let p₂ := p.map ((AddMonoidHom.fst A (Fin k₂ → ℤ)).comp ψ₂.toAddMonoidHom)
  let d₀ : A := (ψ₂ x₀).1 - σ (ψ₁ x₀).1
  have hp₂_eq : p₂ = translatePMF d₀ (p₁.map (σ : A →+ A)) := by
    have hsupp_eq (x : G) (hx : x ∈ p.support) : (ψ₂ x).1 = σ (ψ₁ x).1 + d₀ := by
      have hc1 : (ψ₁ x).2 = (ψ₁ x₀).2 := (hasConstThirdFactor_iff _ _).mp
        (hasConstThirdFactor_torsionZeroModel ψ₁ hx₀) (torsionZeroModelEquiv ψ₁ x)
        ((PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩)
      have hdiff : ψ₁ x - ψ₁ x₀ = ((ψ₁ x).1 - (ψ₁ x₀).1, 0) :=
        Prod.ext rfl (sub_eq_zero.mpr hc1)
      have hθ : (ψ₂ x).1 - (ψ₂ x₀).1 = σ ((ψ₁ x).1 - (ψ₁ x₀).1) := by
        have := congrArg Prod.fst (map_sub θ (ψ₁ x) (ψ₁ x₀))
        rw [hdiff] at this; simpa [θ, σ] using this.symm
      rw [map_sub] at hθ; dsimp [d₀]; rw [sub_eq_iff_eq_add] at hθ
      calc (ψ₂ x).1 = σ (ψ₁ x).1 - σ (ψ₁ x₀).1 + (ψ₂ x₀).1 := hθ
        _ = σ (ψ₁ x).1 + ((ψ₂ x₀).1 - σ (ψ₁ x₀).1) := by abel
    rw [translatePMF_def, show (p₁.map (σ : A →+ A)).map (· + d₀) =
      p.map ((· + d₀) ∘ σ ∘ (AddMonoidHom.fst A (Fin k₁ → ℤ)).comp ψ₁.toAddMonoidHom) by
        dsimp [p₁]; rw [PMF.map_comp, PMF.map_comp]; rfl]
    ext a; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ p.support
    · by_cases ha : a = σ (ψ₁ x).1 + d₀ <;> simp [hsupp_eq x hx, ha]
    · have hp0 : p x = 0 := not_not.mp ((p.mem_support_iff x).not.mp hx); simp [hp0]
  have hft_norm (α : PontryaginDual (Multiplicative A)) :
      ‖fourierTransform p₂ α‖ = ‖fourierTransform p₁ (dualEquiv σ α)‖ := by
    rw [hp₂_eq, translatePMF_def, fourierTransform_def]
    have hsum : ∑' b : A, (((p₁.map (σ : A →+ A)).map (· + d₀) b).toReal : ℂ) * charEval α b =
        charEval α d₀ * fourierTransform (p₁.map (σ : A →+ A)) α := by
      rw [fourierTransform_def, ← tsum_mul_left, ← (Equiv.addRight d₀).tsum_eq]
      refine tsum_congr fun c ↦ ?_
      have htr : ((p₁.map (σ : A →+ A)).map (· + d₀)) (c + d₀) = p₁.map (σ : A →+ A) c :=
        pmf_map_injective_apply (add_left_injective d₀) _ c
      change (((p₁.map (σ : A →+ A)).map (· + d₀) (c + d₀)).toReal : ℂ) *
        charEval α (c + d₀) = _
      rw [htr, charEval_add]; ring
    rw [hsum, norm_mul, norm_charEval, one_mul, fourierTransform_map_addMonoidHom, dualEquiv_apply]
  have hω_iff (α : PontryaginDual (Multiplicative A)) :
      α ∈ omegaSubgroup p₂ ↔ dualEquiv σ α ∈ omegaSubgroup p₁ := by
    rw [mem_omegaSubgroup, mem_omegaSubgroup, hft_norm]
  have hset : ((fun ξ ↦ ‖fourierTransform p₁ ξ‖) '' (omegaSubgroup p₁ : Set _)ᶜ) =
      ((fun α ↦ ‖fourierTransform p₂ α‖) '' (omegaSubgroup p₂ : Set _)ᶜ) := by
    ext r; simp only [Set.mem_image, Set.mem_compl_iff, SetLike.mem_coe, hω_iff, hft_norm]
    exact ⟨fun ⟨ξ, hξ, hr⟩ ↦ ⟨(dualEquiv σ).symm ξ, by simpa using hξ, by simpa using hr⟩,
      fun ⟨α, hα, hr⟩ ↦ ⟨dualEquiv σ α, hα, hr⟩⟩
  exact ⟨hset, congrArg sSup hset⟩

/-- When $G_p$ is finite, `finiteSpectralRadius` of the torsion pushforward $p_A$ is independent
of the splitting isomorphism $\psi : G \simeq+ \mathrm{Tor}(G) \times \mathbb{Z}^k$. -/
theorem finiteSpectralRadius_torsionProj_eq {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [TopologicalSpace G] [DiscreteTopology G] {k₁ k₂ : ℕ}
    (ψ₁ : G ≃+ AddCommGroup.torsion G × (Fin k₁ → ℤ))
    (ψ₂ : G ≃+ AddCommGroup.torsion G × (Fin k₂ → ℤ)) {p : PMF G} [Finite (walkSubgroup p)] :
    finiteSpectralRadius
        (p.map ((AddMonoidHom.fst (AddCommGroup.torsion G) (Fin k₁ → ℤ)).comp ψ₁.toAddMonoidHom)) =
      finiteSpectralRadius
        (p.map ((AddMonoidHom.fst (AddCommGroup.torsion G) (Fin k₂ → ℤ)).comp
          ψ₂.toAddMonoidHom)) := by
  rw [finiteSpectralRadius_def, finiteSpectralRadius_def]
  exact (sSup_norm_fourierTransform_compl_omega_torsionProj_eq ψ₁ ψ₂).2

/-- Theorem 3.6 (`\label{thm:ConvergenceToUniform}`, lines 728–738 & 1397–1418): for any walk $p$
on a finitely-generated abelian group $G$ with finite $G_p$, any $x_0 \in \mathrm{supp}(p)$, and
any splitting isomorphism $\psi : G \simeq+ \mathrm{Tor}(G) \times \mathbb{Z}^k$,
$\|p^{(n)} - \tau_{n x_0}(U_{G_p})\| \le \frac{|G_p| - 1}{2} \rho^n$ for all $n \in \mathbb{N}$. -/
theorem pmfTvNorm_convPow_le_of_finite_walkSubgroup {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    [TopologicalSpace G] [DiscreteTopology G] {k : ℕ}
    (ψ : G ≃+ AddCommGroup.torsion G × (Fin k → ℤ)) {p : PMF G} [Finite (walkSubgroup p)]
    {x₀ : G} (hx₀ : x₀ ∈ p.support) (n : ℕ) :
    let pA := p.map ((AddMonoidHom.fst (AddCommGroup.torsion G) (Fin k → ℤ)).comp
      ψ.toAddMonoidHom)
    0 ≤ finiteSpectralRadius pA ∧ finiteSpectralRadius pA < 1 ∧
      pmfTvNorm (convPow p n) (translatePMF (n • x₀) (uniformOnAddSubgroup (walkSubgroup p))) ≤
        ((Nat.card (walkSubgroup p) : ℝ) - 1) / 2 * finiteSpectralRadius pA ^ n := by
  classical
  let A := AddCommGroup.torsion G
  have := finite_torsion_of_fg G; have := discreteTopology_torsion (G := G)
  have := fg_of_addSubgroup A
  let pA := p.map ((AddMonoidHom.fst A (Fin k → ℤ)).comp ψ.toAddMonoidHom)
  refine ⟨finiteSpectralRadius_nonneg pA, finiteSpectralRadius_lt_one pA, ?_⟩
  let T := torsionZeroModelEquiv ψ
  have hc₀ := hasConstThirdFactor_torsionZeroModel ψ hx₀
  have hpA : (p.map T).map (AddMonoidHom.fst A _) = pA := by
    change (p.map T.toAddMonoidHom).map (AddMonoidHom.fst _ _) = _; rw [PMF.map_comp]; rfl
  have hcard_Gp : Nat.card (walkSubgroup p) = Nat.card (walkSubgroup pA) := by
    have hmap : walkSubgroup (p.map T) = (walkSubgroup p).map T.toAddMonoidHom :=
      walkSubgroup_map T.toAddMonoidHom p
    have heq1 : Nat.card (walkSubgroup p) = Nat.card (walkSubgroup (p.map T)) :=
      Nat.card_congr { toFun := fun ⟨z, hz⟩ ↦ ⟨T z, hmap ▸ ⟨z, hz, rfl⟩⟩
                       invFun := fun ⟨w, hw⟩ ↦ ⟨T.symm w, by
                         obtain ⟨z, hz, rfl⟩ := hmap ▸ hw; simpa using hz⟩
                       left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (T.symm_apply_apply z)
                       right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (T.apply_symm_apply w) }
    exact heq1.trans (hpA ▸ natCard_walkSubgroup_modelGroup_zero_eq hc₀)
  have hmul_card : Nat.card (omegaSubgroup pA) * Nat.card (walkSubgroup p) = Nat.card A := by
    rw [hcard_Gp, card_omegaSubgroup_mul_card_walkSubgroup pA]
  have hcard_omega : Nat.card (AddCommGroup.torsion (G ⧸ walkSubgroup p)) =
      Nat.card (omegaSubgroup pA) := by
    have h1 : danceFn p 0 0 = danceFn (p.map T) 0 0 := by
      simpa using (danceFn_map_addEquiv T p 0 0).symm
    have h2 : danceFn (p.map T) 0 0 = Nat.card (omegaSubgroup (projAB (p.map T))) := by
      rw [danceFn_zero_zero, natCard_torsion_quotient_walkSubgroup_eq_card_omega_projAB hc₀]
    let eAB : A × (Fin 0 → ℤ) ≃+ A :=
      { toFun := Prod.fst, invFun := fun a ↦ (a, 0), map_add' := fun _ _ ↦ rfl
        left_inv := fun ⟨_, b⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
        right_inv := fun _ ↦ rfl }
    have hpAB : (projAB (p.map T)).map eAB = pA := by
      change (projAB (p.map T)).map eAB.toAddMonoidHom = pA
      rw [projAB_def, PMF.map_comp, ← hpA]
      exact congrArg (PMF.map · (p.map T)) (funext fun ⟨_, _, _⟩ ↦ by simp [eAB])
    have h3 : Nat.card (omegaSubgroup (projAB (p.map T))) = Nat.card (omegaSubgroup pA) :=
      Nat.card_congr (hpAB ▸ omegaEquiv eAB (projAB (p.map T))).toEquiv.symm
    rw [danceFn_zero_zero] at h1
    exact Nat.cast_inj.mp (h1.trans (h2.trans (congrArg Nat.cast h3)))
  let u := translatePMF (n • x₀) (uniformOnAddSubgroup (walkSubgroup p))
  have hω_pos : (0 : ℝ) < Nat.card (omegaSubgroup pA) := Nat.cast_pos.mpr Nat.card_pos
  have hGp_pos : (0 : ℝ) < Nat.card (walkSubgroup p) := Nat.cast_pos.mpr Nat.card_pos
  have hu_eq_dance (x : G) : (u x).toReal = danceFn p n x / (Nat.card A : ℝ) := by
    rw [show (u x).toReal = if x - n • x₀ ∈ walkSubgroup p
        then (Nat.card (walkSubgroup p) : ℝ)⁻¹ else 0 by
      dsimp [u]; rw [translatePMF_apply, toReal_uniformOnAddSubgroup_apply],
      danceFn_eq_indicator hx₀, hcard_omega]
    have hmul_R : (Nat.card A : ℝ) =
        (Nat.card (omegaSubgroup pA) : ℝ) * (Nat.card (walkSubgroup p) : ℝ) := by
      exact_mod_cast hmul_card.symm
    split_ifs with hmem
    · rw [Set.indicator_of_mem hmem, hmul_R]; field_simp [hω_pos.ne', hGp_pos.ne']
    · simp [hmem]
  let hfin := (Set.toFinite (walkSubgroup p : Set G)).image (· + n • x₀)
  let C := hfin.toFinset
  have hC_mem (x : G) : x ∈ C ↔ x - n • x₀ ∈ walkSubgroup p := by
    rw [Set.Finite.mem_toFinset, Set.mem_image]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ by subst hzx; simpa using hz,
      fun h ↦ ⟨x - n • x₀, h, sub_add_cancel x (n • x₀)⟩⟩
  have hC_card : C.card = Nat.card (walkSubgroup p) := by
    let bij : walkSubgroup p ≃ C :=
      { toFun := fun z ↦ ⟨z.1 + n • x₀, (hC_mem _).mpr (by simp [z.2])⟩
        invFun := fun x ↦ ⟨x.1 - n • x₀, (hC_mem x.1).mp x.2⟩
        left_inv := fun z ↦ Subtype.ext (add_sub_cancel_right z.1 (n • x₀))
        right_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 (n • x₀)) }
    exact (Fintype.card_coe C).symm.trans
      ((Nat.card_eq_fintype_card (α := C)).symm.trans (Nat.card_congr bij.symm))
  rw [pmfTvNorm_def, tsum_eq_sum (s := C) fun x hx ↦ by
    have hnot : x - n • x₀ ∉ walkSubgroup p := (hC_mem x).not.mp hx
    have hθ0 : danceFn p n x = 0 := by rw [danceFn_eq_indicator hx₀, Set.indicator_of_notMem hnot]
    rw [hu_eq_dance, convPow_eq_zero_of_danceFn_eq_zero hθ0, hθ0]; simp]
  have hω_le : Nat.card (omegaSubgroup pA) ≤ Nat.card A :=
    hmul_card ▸ Nat.le_mul_of_pos_right _ Nat.card_pos
  have hpref : ((Nat.card A - Nat.card (omegaSubgroup pA) : ℕ) : ℝ) / (Nat.card A : ℝ) =
      ((Nat.card (walkSubgroup p) : ℝ) - 1) / (Nat.card (walkSubgroup p) : ℝ) := by
    have hmul_R : (Nat.card A : ℝ) =
        (Nat.card (omegaSubgroup pA) : ℝ) * (Nat.card (walkSubgroup p) : ℝ) := by
      exact_mod_cast hmul_card.symm
    rw [Nat.cast_sub hω_le, hmul_R]; field_simp [hGp_pos.ne', hω_pos.ne']
  have hsum_le : ∑ x ∈ C, |(convPow p n x).toReal - (u x).toReal| ≤
      (C.card : ℝ) * (((Nat.card (walkSubgroup p) : ℝ) - 1) / (Nat.card (walkSubgroup p) : ℝ) *
        finiteSpectralRadius pA ^ n) := by
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [hu_eq_dance, ← hpref]
    exact convPow_sub_danceFn_div_card_torsion_le_of_finite_walkSubgroup ψ n x
  rw [hC_card] at hsum_le
  calc (1 / 2 : ℝ) * ∑ x ∈ C, |(convPow p n x).toReal - (u x).toReal|
      ≤ (1 / 2 : ℝ) * ((Nat.card (walkSubgroup p) : ℝ) *
          (((Nat.card (walkSubgroup p) : ℝ) - 1) / (Nat.card (walkSubgroup p) : ℝ) *
            finiteSpectralRadius pA ^ n)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = ((Nat.card (walkSubgroup p) : ℝ) - 1) / 2 * finiteSpectralRadius pA ^ n := by
          field_simp [hGp_pos.ne']

/-- Isomorphism-free corollary of Theorem 3.6. -/
theorem exists_rho_pmfTvNorm_convPow_le_of_finite_walkSubgroup {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [TopologicalSpace G] [DiscreteTopology G] {p : PMF G}
    [Finite (walkSubgroup p)] :
    ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∀ {x₀ : G}, x₀ ∈ p.support → ∀ n : ℕ,
      pmfTvNorm (convPow p n) (translatePMF (n • x₀) (uniformOnAddSubgroup (walkSubgroup p))) ≤
        ((Nat.card (walkSubgroup p) : ℝ) - 1) / 2 * ρ ^ n := by
  obtain ⟨ψ⟩ := exists_torsion_prod_free_equiv G
  let pA := p.map ((AddMonoidHom.fst (AddCommGroup.torsion G) _).comp ψ.toAddMonoidHom)
  have := finite_torsion_of_fg G; have := discreteTopology_torsion (G := G)
  exact ⟨finiteSpectralRadius pA,
    ⟨finiteSpectralRadius_nonneg pA, finiteSpectralRadius_lt_one pA⟩,
    fun hx₀ n ↦ (pmfTvNorm_convPow_le_of_finite_walkSubgroup ψ hx₀ n).2.2⟩

end Papers.arxiv_2507_00399
end
end
