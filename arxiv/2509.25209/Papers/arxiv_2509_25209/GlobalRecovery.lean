module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, "Learning the Maximum of a
   Hölder Function from Inexact Data", arXiv:2509.25209 (v1), https://arxiv.org/abs/2509.25209.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25209.GlobalLinear
public import Papers.arxiv_2509_25209.GlobalMax
public import Papers.arxiv_2509_25209.GeneralMinimax

/-!
# Globally Optimal Recovery and Jittered Observations

This module re-exports `Papers.arxiv_2509_25209.GlobalLinear` and
`Papers.arxiv_2509_25209.GlobalMax` and formalizes the jittered-observation error analysis from
Section 3.2 (`OR_Max_final.tex`, lines 1097–1128) of Simon Foucart, *"Learning the Maximum of a
Hölder Function from Inexact Data"* (`arXiv:2509.25209v1`).

## Main declarations

* `Papers.arxiv_2509_25209.gwceJitteredSet`, `Papers.arxiv_2509_25209.gwceJittered`,
  `Papers.arxiv_2509_25209.egwceJittered`, `Papers.arxiv_2509_25209.gwceJitteredSet_nonempty`,
  `Papers.arxiv_2509_25209.ofReal_gwceJittered_eq_egwceJittered`: jittered global worst-case
  error definitions and real/extended-real bridge.
* `Papers.arxiv_2509_25209.gwce_le_gwceJittered`,
  `Papers.arxiv_2509_25209.egwce_le_egwceJittered`,
  `Papers.arxiv_2509_25209.remarkJitteredMax`,
  `Papers.arxiv_2509_25209.bddAbove_gwceJitteredSet_globalMaxRecovery`,
  `Papers.arxiv_2509_25209.gwceJittered_globalMaxRecovery_le`,
  `Papers.arxiv_2509_25209.egwceJittered_globalMaxRecovery_le`,
  `Papers.arxiv_2509_25209.remarkJitteredMax_literal_counterexample`: jittered observation
  error bounds and literal `+ δ` counterexample (`README.md`, `## Formalization Notes`).
* `Papers.arxiv_2509_25209.remarkJitteredMax_volumetric_bound`,
  `Papers.arxiv_2509_25209.remarkJitteredMax_delta_rpow_le`,
  `Papers.arxiv_2509_25209.gwceJittered_nearOptimal`,
  `Papers.arxiv_2509_25209.remarkJitteredMax_nearOptimal`,
  `Papers.arxiv_2509_25209.remarkJitteredMax_nearOptimal_of_two_le`,
  `Papers.arxiv_2509_25209.remarkJitteredMax_witness`: volumetric ball packing, factor-9
  near-optimality, and non-degenerate joint-hypothesis witness.
-/

public section

open Filter Set Metric MeasureTheory
open scoped NNReal ENNReal

namespace Papers.arxiv_2509_25209

section JitteredObservations

/-- The set of worst-case error values `‖Γ(f) - Δ(f(x^{(m)} + ξ^{(m)}) + e_m)‖` under jittered
observations `‖ξ^{(m)}‖ ≤ δ` and noise `|e_m| ≤ ε₀`. -/
@[expose] def gwceJitteredSet {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → E) (α : ℝ≥0) (hα : 0 < α) (ε₀ δ : ℝ≥0)
    (Γ : BoundedFun (Metric.closedBall (0 : E) 1) → Z) (Δ : (Fin M → ℝ) → Z) : Set ℝ :=
  { ‖Γ (BoundedFun.ofHolder hα (fun x x' : Metric.closedBall (0 : E) 1 ↦ hf x x')) -
      Δ (fun m ↦ f (sites m + ξ m) + e m)‖ |
    (f : E → ℝ) (hf : HolderWith 1 α f)
    (e : Fin M → ℝ) (_ : ∀ m, |e m| ≤ ε₀)
    (ξ : Fin M → E) (_ : ∀ m, ‖ξ m‖ ≤ δ) }

/-- Real-valued jittered global worst-case error `gwce_{ε₀,δ}(Δ)` (`OR_Max_final.tex`,
line 1102). -/
@[expose] noncomputable def gwceJittered {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → E) (α : ℝ≥0) (hα : 0 < α) (ε₀ δ : ℝ≥0)
    (Γ : BoundedFun (Metric.closedBall (0 : E) 1) → Z) (Δ : (Fin M → ℝ) → Z) : ℝ :=
  sSup (gwceJitteredSet sites α hα ε₀ δ Γ Δ)

/-- Extended-real jittered global worst-case error `egwce_{ε₀,δ}(Δ)` (`OR_Max_final.tex`,
line 1102). -/
@[expose] noncomputable def egwceJittered {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → E) (α : ℝ≥0) (hα : 0 < α) (ε₀ δ : ℝ≥0)
    (Γ : BoundedFun (Metric.closedBall (0 : E) 1) → Z) (Δ : (Fin M → ℝ) → Z) : ℝ≥0∞ :=
  ⨆ (f : {f : E → ℝ // HolderWith 1 α f})
    (e : {e : Fin M → ℝ // ∀ m, |e m| ≤ ε₀})
    (ξ : {ξ : Fin M → E // ∀ m, ‖ξ m‖ ≤ δ}),
    edist (Γ (BoundedFun.ofHolder hα (fun x x' : Metric.closedBall (0 : E) 1 ↦ f.2 x x')))
      (Δ (fun m ↦ f.1 (sites m + ξ.1 m) + e.1 m))

theorem gwceJitteredSet_nonempty {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → E) (α : ℝ≥0) (hα : 0 < α) (ε₀ δ : ℝ≥0)
    (Γ : BoundedFun (Metric.closedBall (0 : E) 1) → Z) (Δ : (Fin M → ℝ) → Z) :
    (gwceJitteredSet sites α hα ε₀ δ Γ Δ).Nonempty :=
  ⟨‖Γ (BoundedFun.ofHolder hα
      (fun x x' : Metric.closedBall (0 : E) 1 ↦ HolderWith.zero (C := 1) (r := α) x x')) -
      Δ 0‖,
    0, HolderWith.zero (C := 1) (r := α), 0, fun _ ↦ by simp, 0, fun _ ↦ by simp,
    by simp; rfl⟩

theorem ofReal_gwceJittered_eq_egwceJittered {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} {sites : Fin M → E} {α : ℝ≥0} {hα : 0 < α} {ε₀ δ : ℝ≥0}
    {Γ : BoundedFun (Metric.closedBall (0 : E) 1) → Z} {Δ : (Fin M → ℝ) → Z}
    (hbdd : BddAbove (gwceJitteredSet sites α hα ε₀ δ Γ Δ)) :
    ENNReal.ofReal (gwceJittered sites α hα ε₀ δ Γ Δ) =
      egwceJittered sites α hα ε₀ δ Γ Δ := by
  have hle_of_forall : ∀ c ∈ upperBounds (gwceJitteredSet sites α hα ε₀ δ Γ Δ),
      egwceJittered sites α hα ε₀ δ Γ Δ ≤ ENNReal.ofReal c := by
    intro c hc
    refine iSup_le fun f ↦ iSup_le fun e ↦ iSup_le fun ξ ↦ ?_
    rw [edist_dist, dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (hc ⟨f.1, f.2, e.1, e.2, ξ.1, ξ.2, rfl⟩)
  have hne_top : egwceJittered sites α hα ε₀ δ Γ Δ ≠ ⊤ :=
    let ⟨C, hC⟩ := hbdd
    (lt_of_le_of_lt (hle_of_forall C hC) ENNReal.ofReal_lt_top).ne
  refine le_antisymm ?_ ?_
  · rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
    refine csSup_le (gwceJitteredSet_nonempty _ _ _ _ _ _ _) ?_
    rintro _ ⟨f, hf, e, he, ξ, hξ, rfl⟩
    refine (ENNReal.ofReal_le_iff_le_toReal hne_top).mp ?_
    rw [← dist_eq_norm, ← edist_dist]
    exact le_iSup_of_le ⟨f, hf⟩ (le_iSup_of_le ⟨e, he⟩ (le_iSup_of_le ⟨ξ, hξ⟩ le_rfl))
  · exact hle_of_forall _ fun _ h ↦ le_csSup hbdd h

private lemma rpow_add_le_of_le_one' {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (a + b) ^ r ≤ a ^ r + b ^ r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr0'; · simp
  rcases eq_or_lt_of_le ha with rfl | ha'; · simp [Real.zero_rpow hr0'.ne']
  rcases eq_or_lt_of_le hb with rfl | hb'; · simp [Real.zero_rpow hr0'.ne']
  have step : ∀ u v : ℝ, 0 < u → 0 < v → u * (u + v) ^ r ≤ (u + v) * u ^ r := by
    intro u v hu hv
    have huv : 0 < u + v := add_pos hu hv
    have hpow := Real.rpow_le_rpow_of_exponent_le ((one_le_div hu).2 (by linarith : u ≤ u + v)) hr1
    rw [Real.rpow_one, Real.div_rpow huv.le hu.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hu r) hu] at hpow; linarith
  exact (mul_le_mul_iff_of_pos_left (add_pos ha' hb')).mp (by
    linarith [step a b ha' hb', show b * (a + b) ^ r ≤ (a + b) * b ^ r from by
      simpa [add_comm] using step b a hb' ha'])

private lemma holderWith_closedBall_extend {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {fX : Metric.closedBall (0 : E) 1 → ℝ} (hfX : HolderWith 1 α fX) :
    ∃ f : E → ℝ, HolderWith 1 α f ∧ ∀ x : Metric.closedBall (0 : E) 1, f x = fX x := by
  let X := Metric.closedBall (0 : E) 1
  let z₀ : X := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : Nonempty X := ⟨z₀⟩
  let g : E → X → ℝ := fun x z ↦ fX z + dist x (z : E) ^ (α : ℝ)
  let f : E → ℝ := fun x ↦ sInf (Set.range (g x))
  have hbdd : ∀ x : E, BddBelow (Set.range (g x)) := by
    intro x; refine ⟨fX z₀ - dist x (z₀ : E) ^ (α : ℝ), ?_⟩; rintro _ ⟨z, rfl⟩
    have hlip : |fX z₀ - fX z| ≤ dist z₀ z ^ (α : ℝ) := by
      simpa [Real.dist_eq] using hfX.dist_le z₀ z
    have htri : dist z₀ z ≤ dist x (z₀ : E) + dist x (z : E) := by
      simpa [Subtype.dist_eq, dist_comm] using dist_triangle (z₀ : E) x (z : E)
    have hrpow : dist z₀ z ^ (α : ℝ) ≤ dist x (z₀ : E) ^ (α : ℝ) + dist x (z : E) ^ (α : ℝ) :=
      (Real.rpow_le_rpow dist_nonneg htri α.coe_nonneg).trans
        (rpow_add_le_of_le_one' dist_nonneg dist_nonneg α.coe_nonneg hα1)
    dsimp [g]; linarith [(abs_le.mp hlip).2]
  have hf_eq : ∀ z : X, f z = fX z := by
    intro z; apply le_antisymm
    · have hle := csInf_le (hbdd (z : E)) ⟨z, rfl⟩
      simp only [g, dist_self, Real.zero_rpow (NNReal.coe_ne_zero.mpr hα0.ne'), add_zero] at hle
      exact hle
    · refine le_csInf (Set.range_nonempty (g (z : E))) ?_; rintro _ ⟨w, rfl⟩
      have hlip : |fX z - fX w| ≤ dist (z : E) (w : E) ^ (α : ℝ) := by
        simpa [Real.dist_eq, Subtype.dist_eq] using hfX.dist_le z w
      dsimp [g]; linarith [(abs_le.mp hlip).2]
  have hf_hol : HolderWith 1 α f := by
    intro x x'
    simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist x x') α.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal (abs_le.mpr ?_)
    have h1 : ∀ a b : E, f a - f b ≤ dist a b ^ (α : ℝ) := by
      intro a b
      have hfb : f a - dist a b ^ (α : ℝ) ≤ f b := by
        refine le_csInf (Set.range_nonempty (g b)) ?_; rintro _ ⟨z, rfl⟩
        have hle := csInf_le (hbdd a) ⟨z, rfl⟩
        have hrpow : dist a (z : E) ^ (α : ℝ) ≤ dist a b ^ (α : ℝ) + dist b (z : E) ^ (α : ℝ) :=
          (Real.rpow_le_rpow dist_nonneg (dist_triangle a b (z : E)) α.coe_nonneg).trans
            (rpow_add_le_of_le_one' dist_nonneg dist_nonneg α.coe_nonneg hα1)
        dsimp [g] at hle ⊢; linarith
      linarith
    exact ⟨by have h := h1 x' x; rw [dist_comm] at h; linarith, h1 x x'⟩
  exact ⟨f, hf_hol, hf_eq⟩

/-- Jittered global worst-case error dominates unjittered global worst-case error:
`gwce_{ε₀}(Δ) ≤ gwce_{ε₀,δ}(Δ)` (`OR_Max_final.tex`, lines 1103–1104). -/
theorem gwce_le_gwceJittered {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → E) (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ δ : ℝ≥0)
    (Γ : BoundedFun (Metric.closedBall (0 : E) 1) → Z) (Δ : (Fin M → ℝ) → Z)
    (hbdd : BddAbove (gwceJitteredSet sites α hα0 ε₀ δ Γ Δ)) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    gwce sitesX α hα0 (fun _ ↦ ε₀) Γ Δ ≤ gwceJittered sites α hα0 ε₀ δ Γ Δ := by
  intro sitesX
  refine gwce_le_of_forall sitesX α hα0 (fun _ ↦ ε₀) Γ Δ fun fX hfX e he ↦ ?_
  obtain ⟨f, hf, hf_eq⟩ := holderWith_closedBall_extend hα0 hα1 hfX
  have hsub : BoundedFun.ofHolder hα0 (fun x x' : Metric.closedBall (0 : E) 1 ↦ hf x x') =
      BoundedFun.ofHolder hα0 hfX := by ext x; exact hf_eq x
  have heval : (fun m ↦ f (sites m + (0 : Fin M → E) m) + e m) = evalAt sitesX fX + e := by
    ext m; simp [sitesX, hf_eq (sitesX m)]
  have hmem : ‖Γ (BoundedFun.ofHolder hα0 hfX) - Δ (evalAt sitesX fX + e)‖ ∈
      gwceJitteredSet sites α hα0 ε₀ δ Γ Δ := by
    refine ⟨f, hf, e, he, 0, fun _ ↦ by simp, ?_⟩; rw [hsub, heval]
  exact le_csSup hbdd hmem

/-- Jittered extended global worst-case error dominates unjittered extended global worst-case
error: `egwce_{ε₀}(Δ) ≤ egwce_{ε₀,δ}(Δ)` (`OR_Max_final.tex`, lines 1103–1104). -/
theorem egwce_le_egwceJittered {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)] {Z : Type*} [NormedAddCommGroup Z]
    {M : ℕ} (sites : Fin M → E) (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ δ : ℝ≥0)
    (Γ : BoundedFun (Metric.closedBall (0 : E) 1) → Z) (Δ : (Fin M → ℝ) → Z) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    egwce sitesX α hα0 (fun _ ↦ ε₀) Γ Δ ≤ egwceJittered sites α hα0 ε₀ δ Γ Δ := by
  intro sitesX
  refine iSup_le fun fX ↦ iSup_le fun e ↦ ?_
  obtain ⟨f, hf, hf_eq⟩ := holderWith_closedBall_extend hα0 hα1 fX.2
  have hsub : BoundedFun.ofHolder hα0 (fun x x' : Metric.closedBall (0 : E) 1 ↦ hf x x') =
      BoundedFun.ofHolder hα0 fX.2 := by ext x; exact hf_eq x
  have heval : (fun m ↦ f (sites m + (0 : Fin M → E) m) + e.1 m) = evalAt sitesX fX.1 + e.1 := by
    ext m; simp [sitesX, hf_eq (sitesX m)]
  have hle : edist
      (Γ (BoundedFun.ofHolder hα0 (fun x x' : Metric.closedBall (0 : E) 1 ↦ hf x x')))
      (Δ (fun m ↦ f (sites m + (0 : Fin M → E) m) + e.1 m)) ≤
      egwceJittered sites α hα0 ε₀ δ Γ Δ :=
    le_iSup_of_le ⟨f, hf⟩ (le_iSup_of_le e (le_iSup_of_le ⟨0, fun _ ↦ by simp⟩ le_rfl))
  rwa [hsub, heval] at hle

/-- Jittered observation error bound (`OR_Max_final.tex`, Remark at lines 1097–1128):
when `f : E → ℝ` is `α`-Hölder on a normed additive group `E` with compact closed unit ball
`X = Metric.closedBall (0 : E) 1` and observations are jittered as
`y_m = f(x^{(m)} + ξ^{(m)}) + e_m` with `‖ξ^{(m)}‖ ≤ δ` and `|e_m| ≤ ε₀`, the uniform-noise
global maximum estimator `Δ^glo(y) = max_m y_m + (1/2) max[U]` satisfies
`|max_{x ∈ X} f(x) - Δ^glo(y)| ≤ (1/2) max[U] + ε₀ + δ^α`. -/
theorem remarkJitteredMax {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)]
    {M : ℕ} [NeZero M] (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ δ : ℝ≥0)
    {f : E → ℝ} (hf : HolderWith 1 α f)
    {e : Fin M → ℝ} (he : ∀ m, |e m| ≤ ε₀)
    {ξ : Fin M → E} (hξ : ∀ m, ‖ξ m‖ ≤ δ)
    {y : Fin M → ℝ} (hy : ∀ m, y m = f (sites m + ξ m) + e m) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    let hfX : HolderWith 1 α (fun x : Metric.closedBall (0 : E) 1 ↦ f x) :=
      fun x x' ↦ hf x x'
    |BoundedFun.maxVal (BoundedFun.ofHolder hα0 hfX) -
      globalMaxRecovery sitesX α hα0 hα1 y| ≤
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) +
        (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ) := by
  intro sitesX hfX
  have : Nonempty (Metric.closedBall (0 : E) 1) := ⟨sitesX 0⟩
  let fb := BoundedFun.ofHolder hα0 hfX
  let u₀ := fillBoundedFun sitesX hα0 hα1
  let yMax : ℝ := Finset.univ.sup' Finset.univ_nonempty y
  have hjit : ∀ m : Fin M, |f (sites m + ξ m) - f (sites m)| ≤ (δ : ℝ) ^ (α : ℝ) := by
    intro m
    have h1 : |f (sites m + ξ m) - f (sites m)| ≤ dist (sites m + ξ m) (sites m) ^ (α : ℝ) := by
      simpa [Real.dist_eq] using hf.dist_le (sites m + ξ m) (sites m)
    rw [dist_eq_norm, add_sub_cancel_left] at h1
    exact h1.trans (Real.rpow_le_rpow (norm_nonneg _) (hξ m) α.coe_nonneg)
  have hlow : yMax - ((ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ)) ≤ BoundedFun.maxVal fb := by
    have hy_le : yMax ≤ BoundedFun.maxVal fb + ((ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ)) := by
      refine Finset.sup'_le Finset.univ_nonempty y fun m _ ↦ ?_
      have hym := hy m; have hem := (abs_le.mp (he m)).2; have hjm := (abs_le.mp (hjit m)).2
      have hfbm : f (sites m) ≤ BoundedFun.maxVal fb := BoundedFun.le_maxVal fb (sitesX m)
      linarith
    linarith
  have hhigh : BoundedFun.maxVal fb ≤
      yMax + BoundedFun.maxVal u₀ + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ) := by
    refine BoundedFun.maxVal_le fb fun x ↦ ?_
    have hub : f x ≤ yMax + fillEnvelope sitesX α x + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ) := by
      rw [fillEnvelope_def]
      have hsub : f x - (yMax + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ)) ≤
          Finset.univ.inf' Finset.univ_nonempty fun m ↦ dist x (sitesX m) ^ (α : ℝ) := by
        refine Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ ?_
        have hlip : |f x - f (sites m)| ≤ dist x (sitesX m) ^ (α : ℝ) := by
          simpa [Real.dist_eq, Subtype.dist_eq] using hf.dist_le x (sites m)
        have hym := hy m; have hy_le : y m ≤ yMax := Finset.le_sup' y (Finset.mem_univ m)
        have hem := (abs_le.mp (he m)).1; have hjm := (abs_le.mp (hjit m)).1
        linarith [(abs_le.mp hlip).2]
      linarith
    have hu₀_le : fillEnvelope sitesX α x ≤ BoundedFun.maxVal u₀ :=
      (fillBoundedFun_apply sitesX hα0 hα1 x).symm.trans_le (BoundedFun.le_maxVal u₀ x)
    change f x ≤ yMax + BoundedFun.maxVal u₀ + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ); linarith
  rw [abs_le]
  change -((1 / 2 : ℝ) * BoundedFun.maxVal u₀ + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ)) ≤
      BoundedFun.maxVal fb - (yMax + (1 / 2 : ℝ) * BoundedFun.maxVal u₀) ∧
    BoundedFun.maxVal fb - (yMax + (1 / 2 : ℝ) * BoundedFun.maxVal u₀) ≤
      (1 / 2 : ℝ) * BoundedFun.maxVal u₀ + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ)
  refine ⟨?_, ?_⟩ <;> linarith

theorem bddAbove_gwceJitteredSet_globalMaxRecovery {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)]
    {M : ℕ} [NeZero M] (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ δ : ℝ≥0) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    BddAbove (gwceJitteredSet sites α hα0 ε₀ δ BoundedFun.maxVal
      (globalMaxRecovery sitesX α hα0 hα1)) := by
  intro sitesX
  refine ⟨(1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) +
    (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ), ?_⟩
  rintro _ ⟨f, hf, e, he, ξ, hξ, rfl⟩
  rw [Real.norm_eq_abs]
  exact remarkJitteredMax sites hsites hα0 hα1 ε₀ δ hf he hξ fun _ ↦ rfl

/-- Real-valued jittered global worst-case error upper bound for `globalMaxRecovery`:
`gwce_{ε₀,δ}(Δ^glo) ≤ (1/2) max[U] + ε₀ + δ^α` (`OR_Max_final.tex`, line 1106 repaired). -/
theorem gwceJittered_globalMaxRecovery_le {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)]
    {M : ℕ} [NeZero M] (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ δ : ℝ≥0) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    gwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1) ≤
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) +
        (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ) := by
  intro sitesX
  refine csSup_le (gwceJitteredSet_nonempty _ _ _ _ _ _ _) ?_
  rintro _ ⟨f, hf, e, he, ξ, hξ, rfl⟩
  rw [Real.norm_eq_abs]
  exact remarkJitteredMax sites hsites hα0 hα1 ε₀ δ hf he hξ fun _ ↦ rfl

/-- Extended-real jittered global worst-case error upper bound for `globalMaxRecovery`:
`egwce_{ε₀,δ}(Δ^glo) ≤ (1/2) max[U] + ε₀ + δ^α` (`OR_Max_final.tex`, line 1106 repaired). -/
theorem egwceJittered_globalMaxRecovery_le {E : Type*} [NormedAddCommGroup E]
    [CompactSpace (Metric.closedBall (0 : E) 1)]
    {M : ℕ} [NeZero M] (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ δ : ℝ≥0) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1) ≤
      ENNReal.ofReal
        ((1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) +
          (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ)) := by
  intro sitesX
  refine iSup_le fun f ↦ iSup_le fun e ↦ iSup_le fun ξ ↦ ?_
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal
    (remarkJitteredMax sites hsites hα0 hα1 ε₀ δ f.2 e.2 ξ.2 fun _ ↦ rfl)

private lemma holderWith_half_spike :
    HolderWith 1 (⟨1 / 2, by norm_num⟩ : ℝ≥0)
      (fun x : ℝ ↦ max (1 / 2 - |x| ^ (1 / 2 : ℝ)) 0) := by
  intro a b
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  refine le_trans ?_
    (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg (a - b)) (p := 1 / 2) (by norm_num)).symm.le
  refine ENNReal.ofReal_le_ofReal ?_
  have hab : ∀ u v : ℝ, |u| ^ (1 / 2 : ℝ) ≤ |u - v| ^ (1 / 2 : ℝ) + |v| ^ (1 / 2 : ℝ) := by
    intro u v
    have htri : |u| ≤ |u - v| + |v| := by simpa [sub_add_cancel] using abs_add_le (u - v) v
    exact (Real.rpow_le_rpow (abs_nonneg u) htri (by norm_num)).trans
      (rpow_add_le_of_le_one' (abs_nonneg _) (abs_nonneg _) (by norm_num) (by norm_num))
  have hdiff : |(1 / 2 - |a| ^ (1 / 2 : ℝ)) - (1 / 2 - |b| ^ (1 / 2 : ℝ))| ≤
      |a - b| ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 - |a| ^ (1 / 2 : ℝ)) - (1 / 2 - |b| ^ (1 / 2 : ℝ)) =
      |b| ^ (1 / 2 : ℝ) - |a| ^ (1 / 2 : ℝ) from by ring, abs_le]
    have h1 := hab a b; have h2 := hab b a; rw [abs_sub_comm b a] at h2
    constructor <;> linarith
  exact (abs_max_sub_max_le_abs _ _ 0).trans hdiff

/-- Explicit counterexample showing that the literal `+ δ` jittered bound in `OR_Max_final.tex`
(line 1106) fails when `α < 1`: on `[-1, 1]` with `α = 1/2`, `ε₀ = 0`, `δ = 1/4`, and `M = 33`
evenly spaced sites `x_m = -1 + m / 16`, `f(x) = max(1/2 - |x|^{1/2}, 0)` satisfies
`|max[f] - Δ^glo(y)| > (1/2) max[U] + ε₀ + δ` (`README.md`, `## Formalization Notes`). -/
theorem remarkJitteredMax_literal_counterexample :
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let hα0 : 0 < α := Subtype.mk_lt_mk.mpr (by norm_num)
    let hα1 : α ≤ 1 := Subtype.mk_le_mk.mpr (by norm_num)
    let ε₀ : ℝ≥0 := 0
    let δ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    let sites : Fin 33 → ℝ := fun m ↦ -1 + (m : ℝ) / 16
    let hsites : ∀ m, sites m ∈ Metric.closedBall (0 : ℝ) 1 := fun m ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      have _hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m.1
      have hm32 : (m : ℝ) ≤ 32 := by exact_mod_cast Nat.le_of_lt_succ m.2
      dsimp only [sites]; constructor <;> linarith
    let sitesX : Fin 33 → Metric.closedBall (0 : ℝ) 1 := fun m ↦ ⟨sites m, hsites m⟩
    ∃ (f : ℝ → ℝ) (hf : HolderWith 1 α f) (e : Fin 33 → ℝ) (_ : ∀ m, |e m| ≤ ε₀)
      (ξ : Fin 33 → ℝ) (_ : ∀ m, ‖ξ m‖ ≤ δ),
      let hfX : HolderWith 1 α (fun x : Metric.closedBall (0 : ℝ) 1 ↦ f x) :=
        fun x x' ↦ hf x x'
      let y : Fin 33 → ℝ := fun m ↦ f (sites m + ξ m) + e m
      (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) + (ε₀ : ℝ) + (δ : ℝ) <
        |BoundedFun.maxVal (BoundedFun.ofHolder hα0 hfX) -
          globalMaxRecovery sitesX α hα0 hα1 y| ∧
      ENNReal.ofReal
        ((1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) + (ε₀ : ℝ) + (δ : ℝ)) <
        egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1) := by
  intro α hα0 hα1 ε₀ δ sites hsites sitesX
  have : Nonempty (Metric.closedBall (0 : ℝ) 1) := ⟨sitesX 0⟩
  let f : ℝ → ℝ := fun x ↦ max (1 / 2 - |x| ^ (1 / 2 : ℝ)) 0
  let e : Fin 33 → ℝ := 0
  let ξ : Fin 33 → ℝ := fun m ↦
    if sites m < 0 then -1 / 4 else if sites m < 1 / 4 then 1 / 4 else 0
  have hξ : ∀ m, ‖ξ m‖ ≤ δ := fun m ↦ by
    rw [Real.norm_eq_abs]
    change |if sites m < 0 then -1 / 4 else if sites m < 1 / 4 then 1 / 4 else 0| ≤ (1 / 4 : ℝ)
    split_ifs <;> norm_num
  refine ⟨f, holderWith_half_spike, e, fun _ ↦ by simp [e, ε₀], ξ, hξ, ?_⟩
  intro hfX y
  have hy_zero : ∀ m : Fin 33, y m = 0 := by
    intro m
    have hge : (1 / 4 : ℝ) ≤ |sites m + ξ m| := by
      by_cases h1 : sites m < 0
      · have hξm : ξ m = -1 / 4 := by dsimp only [ξ]; exact ite_eq_left_iff.mpr fun h ↦ absurd h1 h
        rw [hξm, abs_of_neg (by linarith)]; linarith
      · by_cases h2 : sites m < 1 / 4
        · have hξm : ξ m = 1 / 4 := by
            dsimp only [ξ]
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h h1).trans
              (ite_eq_left_iff.mpr fun h ↦ absurd h2 h)
          rw [hξm, abs_of_nonneg (by linarith)]; linarith
        · have hξm : ξ m = 0 := by
            dsimp only [ξ]
            exact (ite_eq_right_iff.mpr fun h ↦ absurd h h1).trans
              (ite_eq_right_iff.mpr fun h ↦ absurd h h2)
          push Not at h1 h2; rw [hξm, add_zero, abs_of_nonneg (by linarith)]; linarith
    have hrpow : (1 / 2 : ℝ) ≤ |sites m + ξ m| ^ (1 / 2 : ℝ) := by
      have h12 : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) from by norm_num,
          ← Real.rpow_mul (by norm_num)]; norm_num
      calc (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := h12
        _ ≤ |sites m + ξ m| ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hge (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simp only [y, e, Pi.zero_apply, add_zero, f, max_eq_right_iff]; linarith
  have hyMax : Finset.univ.sup' Finset.univ_nonempty y = 0 :=
    le_antisymm (Finset.sup'_le _ _ fun m _ ↦ (hy_zero m).le)
      ((hy_zero 0).symm.le.trans (Finset.le_sup' y (Finset.mem_univ 0)))
  have hmaxU_nonneg : 0 ≤ BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) := by
    have h0 : 0 ≤ fillEnvelope sitesX α (sitesX 0) := by
      rw [fillEnvelope_def]
      exact Finset.le_inf' Finset.univ_nonempty _ fun m _ ↦ Real.rpow_nonneg dist_nonneg _
    exact h0.trans ((fillBoundedFun_apply sitesX hα0 hα1 (sitesX 0)).symm.trans_le
      (BoundedFun.le_maxVal (fillBoundedFun sitesX hα0 hα1) (sitesX 0)))
  have hmaxU_lt : BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) < 1 / 4 := by
    have hle32 : BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) ≤
      (1 / 32 : ℝ) ^ (1 / 2 : ℝ) := by
      refine BoundedFun.maxVal_le _ fun x ↦ ?_
      rw [fillBoundedFun_apply, fillEnvelope_def]
      have hx_mem := x.2
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx_mem
      let u : ℝ := 16 * ((x : ℝ) + 1)
      let k : ℕ := Nat.floor (u + 1 / 2)
      have hk_le : (k : ℝ) ≤ u + 1 / 2 := Nat.floor_le (by dsimp [u]; linarith [hx_mem.1])
      have hk_lt_add : u + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (u + 1 / 2)
      have hk33 : k < 33 := by
        exact_mod_cast (by dsimp [u] at hk_le; linarith [hx_mem.2] : (k : ℝ) < 33)
      let m : Fin 33 := ⟨k, hk33⟩
      have hdist : dist x (sitesX m) ≤ 1 / 32 := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_le]
        change -(1 / 32 : ℝ) ≤ (x : ℝ) - (-1 + (k : ℝ) / 16) ∧
          (x : ℝ) - (-1 + (k : ℝ) / 16) ≤ 1 / 32
        rw [show (x : ℝ) - (-1 + (k : ℝ) / 16) = (u - (k : ℝ)) / 16 from by dsimp [u]; ring]
        constructor <;> linarith
      exact (Finset.inf'_le (fun n ↦ dist x (sitesX n) ^ (α : ℝ)) (Finset.mem_univ m)).trans
        (Real.rpow_le_rpow dist_nonneg hdist (by norm_num))
    have h16 : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) from by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith [Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1 / 32)
      (by norm_num : (1 / 32 : ℝ) < 1 / 16) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hmaxf : BoundedFun.maxVal (BoundedFun.ofHolder hα0 hfX) = 1 / 2 := by
    apply le_antisymm
    · refine BoundedFun.maxVal_le _ fun x ↦ ?_
      change max (1 / 2 - |(x : ℝ)| ^ (1 / 2 : ℝ)) 0 ≤ 1 / 2
      exact max_le (by linarith [Real.rpow_nonneg (abs_nonneg (x : ℝ)) (1 / 2 : ℝ)]) (by norm_num)
    · let x₀ : Metric.closedBall (0 : ℝ) 1 := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      have hfx₀ : BoundedFun.ofHolder hα0 hfX x₀ = 1 / 2 := by
        change max (1 / 2 - |(0 : ℝ)| ^ (1 / 2 : ℝ)) 0 = 1 / 2; norm_num
      exact hfx₀.symm.le.trans (BoundedFun.le_maxVal (BoundedFun.ofHolder hα0 hfX) x₀)
  have hpt_lt : (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) +
      (ε₀ : ℝ) + (δ : ℝ) <
      |BoundedFun.maxVal (BoundedFun.ofHolder hα0 hfX) -
        globalMaxRecovery sitesX α hα0 hα1 y| := by
    change (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) + (ε₀ : ℝ) + (δ : ℝ) <
      |BoundedFun.maxVal (BoundedFun.ofHolder hα0 hfX) -
        (Finset.univ.sup' Finset.univ_nonempty y +
          (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1))|
    rw [hyMax, zero_add, hmaxf, abs_of_pos (by linarith)]
    change (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) + 0 + 1 / 4 <
      1 / 2 - (1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1)
    linarith
  refine ⟨hpt_lt, ?_⟩
  have hofReal_lt : ENNReal.ofReal
      ((1 / 2 : ℝ) * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) + (ε₀ : ℝ) + (δ : ℝ)) <
      ENNReal.ofReal |BoundedFun.maxVal (BoundedFun.ofHolder hα0 hfX) -
        globalMaxRecovery sitesX α hα0 hα1 y| :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hpt_lt
  have hle_eg : ENNReal.ofReal |BoundedFun.maxVal (BoundedFun.ofHolder hα0 hfX) -
      globalMaxRecovery sitesX α hα0 hα1 y| ≤
      egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1) := by
    rw [← Real.dist_eq, ← edist_dist]
    exact le_iSup_of_le ⟨f, holderWith_half_spike⟩
      (le_iSup_of_le ⟨e, fun _ ↦ by simp [e, ε₀]⟩ (le_iSup_of_le ⟨ξ, hξ⟩ le_rfl))
  exact hofReal_lt.trans_le hle_eg

/-- Volumetric ball-packing upper bound on the jitter radius `δ ≤ 2 / M^{1/d}` when the open
balls `B(x^{(m)}, δ)` (`0 < δ ≤ 1`, `x^{(m)} ∈ B̄(0, 1)`) are pairwise disjoint in a nontrivial
`d`-dimensional real normed space (`OR_Max_final.tex`, lines 1109–1119). -/
theorem remarkJitteredMax_volumetric_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {M : ℕ} [NeZero M] (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdisj : Pairwise fun m n ↦
      Disjoint (Metric.ball (sites m) (δ : ℝ)) (Metric.ball (sites n) (δ : ℝ))) :
    (δ : ℝ) ≤ 2 / (M : ℝ) ^ ((1 : ℝ) / Module.finrank ℝ E) := by
  borelize E
  let d := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := hδ0
  have hδ_le1 : (δ : ℝ) ≤ 1 := hδ1
  have hsub : (⋃ m : Fin M, Metric.ball (sites m) (δ : ℝ)) ⊆
      Metric.ball (0 : E) (1 + (δ : ℝ)) := by
    intro x hx; rw [mem_iUnion] at hx; obtain ⟨m, hm⟩ := hx; rw [Metric.mem_ball] at hm ⊢
    linarith [Metric.mem_closedBall.mp (hsites m), dist_triangle x (sites m) 0]
  have hmeas_union : Measure.addHaar (⋃ m : Fin M, Metric.ball (sites m) (δ : ℝ)) =
      ∑ m : Fin M, Measure.addHaar (Metric.ball (sites m) (δ : ℝ)) := by
    rw [measure_iUnion (fun m n hmn ↦ hdisj hmn) (fun _ ↦ measurableSet_ball), tsum_fintype]
  have hmeas_le : (M : ℝ≥0∞) * ENNReal.ofReal ((δ : ℝ) ^ d) *
      Measure.addHaar (Metric.ball (0 : E) 1) ≤
      ENNReal.ofReal ((1 + (δ : ℝ)) ^ d) * Measure.addHaar (Metric.ball (0 : E) 1) := by
    have hmono := measure_mono (μ := Measure.addHaar) hsub
    rw [hmeas_union] at hmono
    have hball_m : ∀ m : Fin M, Measure.addHaar (Metric.ball (sites m) (δ : ℝ)) =
        ENNReal.ofReal ((δ : ℝ) ^ d) * Measure.addHaar (Metric.ball (0 : E) 1) := fun m ↦
      Measure.addHaar_ball Measure.addHaar (sites m) hδ_pos.le
    have hball_big : Measure.addHaar (Metric.ball (0 : E) (1 + (δ : ℝ))) =
        ENNReal.ofReal ((1 + (δ : ℝ)) ^ d) * Measure.addHaar (Metric.ball (0 : E) 1) :=
      Measure.addHaar_ball Measure.addHaar (0 : E) (by positivity)
    rw [Finset.sum_congr rfl fun m _ ↦ hball_m m, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hball_big, ← mul_assoc] at hmono
    exact hmono
  have hcancel : (M : ℝ≥0∞) * ENNReal.ofReal ((δ : ℝ) ^ d) ≤
      ENNReal.ofReal ((1 + (δ : ℝ)) ^ d) :=
    (ENNReal.mul_le_mul_iff_left (measure_ball_pos Measure.addHaar (0 : E) zero_lt_one).ne'
      measure_ball_lt_top.ne).mp hmeas_le
  have hofReal : ENNReal.ofReal ((M : ℝ) * (δ : ℝ) ^ d) ≤
      ENNReal.ofReal ((1 + (δ : ℝ)) ^ d) := by
    rwa [ENNReal.ofReal_mul hM_pos.le, ENNReal.ofReal_natCast]
  have hreal : (M : ℝ) * (δ : ℝ) ^ d ≤ (2 : ℝ) ^ d :=
    ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) d)
  have hrpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ (1 : ℝ) / d)
  rw [Real.mul_rpow hM_pos.le (pow_nonneg hδ_pos.le d),
    ← Real.rpow_natCast (δ : ℝ) d, ← Real.rpow_mul hδ_pos.le,
    ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul zero_le_two,
    mul_one_div_cancel hd_ne, Real.rpow_one, Real.rpow_one] at hrpow
  rwa [le_div_iff₀' (Real.rpow_pos_of_pos hM_pos _)]

/-- Under pairwise disjoint jitter balls of radius `δ ∈ (0, 1]`, `δ^α ≤ 4 max[U]` for all
`α ∈ (0, 1]` (`OR_Max_final.tex`, line 1122). -/
theorem remarkJitteredMax_delta_rpow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {M : ℕ} [NeZero M] (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdisj : Pairwise fun m n ↦
      Disjoint (Metric.ball (sites m) (δ : ℝ)) (Metric.ball (sites n) (δ : ℝ))) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    (δ : ℝ) ^ (α : ℝ) ≤ 4 * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) := by
  intro sitesX
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hrpow1 : (δ : ℝ) ^ (α : ℝ) ≤
      (2 / (M : ℝ) ^ ((1 : ℝ) / Module.finrank ℝ E)) ^ (α : ℝ) :=
    Real.rpow_le_rpow δ.coe_nonneg
      (remarkJitteredMax_volumetric_bound sites hsites hδ0 hδ1 hdisj) α.coe_nonneg
  have hrpow2 : (2 / (M : ℝ) ^ ((1 : ℝ) / Module.finrank ℝ E)) ^ (α : ℝ) ≤
      2 / (M : ℝ) ^ ((α : ℝ) / Module.finrank ℝ E) := by
    rw [Real.div_rpow zero_le_two (by positivity), ← Real.rpow_mul hM_pos.le, one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ (α : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
      _ = 2 := Real.rpow_one 2
  have hfill := maxVal_fillEnvelope_ge_of_unitBall sitesX hα0 hα1
  dsimp only at hfill
  have hmul : (2 : ℝ) / (M : ℝ) ^ ((α : ℝ) / Module.finrank ℝ E) =
      4 * ((1 / 2 : ℝ) / (M : ℝ) ^ ((α : ℝ) / Module.finrank ℝ E)) := by ring
  linarith [hrpow1.trans hrpow2]

/-- Factor-9 near-optimality of `Δ^glo` under jittered observations with pairwise disjoint
jitter balls of radius `δ ∈ (0, 1]` (`OR_Max_final.tex`, lines 1123–1127). -/
theorem remarkJitteredMax_nearOptimal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {M : ℕ} [NeZero M] (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ : ℝ≥0)
    {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdisj : Pairwise fun m n ↦
      Disjoint (Metric.ball (sites m) (δ : ℝ)) (Metric.ball (sites n) (δ : ℝ)))
    (Δ : (Fin M → ℝ) → ℝ) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1) ≤
      9 * egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal Δ := by
  intro sitesX
  have hup := egwceJittered_globalMaxRecovery_le sites hsites hα0 hα1 ε₀ δ
  have hδ4 := remarkJitteredMax_delta_rpow_le sites hsites hα0 hα1 hδ0 hδ1 hdisj
  let uMax := BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1)
  have hreal9 : (1 / 2 : ℝ) * uMax + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ) ≤
      9 * ((1 / 2 : ℝ) * uMax + (ε₀ : ℝ)) := by linarith [ε₀.coe_nonneg]
  have hed9 : ENNReal.ofReal ((1 / 2 : ℝ) * uMax + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ)) ≤
      9 * ENNReal.ofReal ((1 / 2 : ℝ) * uMax + (ε₀ : ℝ)) := by
    have h := ENNReal.ofReal_le_ofReal hreal9
    rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h
  have hlo_unjit : ENNReal.ofReal ((1 / 2 : ℝ) * uMax + (ε₀ : ℝ)) ≤
      egwce sitesX α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ := by
    rw [← thmGloMax_iInf sitesX hα0 hα1 ε₀]; exact iInf_le _ Δ
  calc egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) * uMax + (ε₀ : ℝ) + (δ : ℝ) ^ (α : ℝ)) := hup
    _ ≤ 9 * ENNReal.ofReal ((1 / 2 : ℝ) * uMax + (ε₀ : ℝ)) := hed9
    _ ≤ 9 * egwce sitesX α hα0 (fun _ ↦ ε₀) BoundedFun.maxVal Δ := by gcongr
    _ ≤ 9 * egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal Δ := by
        gcongr; exact egwce_le_egwceJittered sites hsites hα0 hα1 ε₀ δ BoundedFun.maxVal Δ

/-- Real-valued factor-9 near-optimality of `Δ^glo` under jittered observations with pairwise
disjoint jitter balls of radius `δ ∈ (0, 1]` (`OR_Max_final.tex`, lines 1123–1127). -/
theorem gwceJittered_nearOptimal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {M : ℕ} [NeZero M] (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ : ℝ≥0)
    {δ : ℝ≥0} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hdisj : Pairwise fun m n ↦
      Disjoint (Metric.ball (sites m) (δ : ℝ)) (Metric.ball (sites n) (δ : ℝ)))
    (Δ : (Fin M → ℝ) → ℝ)
    (hbdd : BddAbove (gwceJitteredSet sites α hα0 ε₀ δ BoundedFun.maxVal Δ)) :
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    gwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1) ≤
      9 * gwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal Δ := by
  intro sitesX
  have hed := remarkJitteredMax_nearOptimal sites hsites hα0 hα1 ε₀ hδ0 hδ1 hdisj Δ
  dsimp only at hed
  rw [← ofReal_gwceJittered_eq_egwceJittered
      (bddAbove_gwceJitteredSet_globalMaxRecovery sites hsites hα0 hα1 ε₀ δ),
    ← ofReal_gwceJittered_eq_egwceJittered hbdd] at hed
  have hnonneg : 0 ≤ gwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal Δ := by
    obtain ⟨_, ⟨f, hf, e, he, ξ, hξ, rfl⟩⟩ :=
      gwceJitteredSet_nonempty sites α hα0 ε₀ δ BoundedFun.maxVal Δ
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨f, hf, e, he, ξ, hξ, rfl⟩)
  have h9 : ENNReal.ofReal (gwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal
      (globalMaxRecovery sitesX α hα0 hα1)) ≤
      ENNReal.ofReal (9 * gwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal Δ) := by
    rwa [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hnonneg)).mp h9

/-- Factor-9 near-optimality of `Δ^glo` under jittered observations when `2 ≤ M`, deriving `δ ≤ 1`
automatically from pairwise disjointness of `B(x^{(m)}, δ)` inside `B̄(0, 1)`. -/
theorem remarkJitteredMax_nearOptimal_of_two_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {M : ℕ} (hM : 2 ≤ M) (sites : Fin M → E)
    (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) (ε₀ : ℝ≥0)
    {δ : ℝ≥0} (hδ0 : 0 < δ)
    (hdisj : Pairwise fun m n ↦
      Disjoint (Metric.ball (sites m) (δ : ℝ)) (Metric.ball (sites n) (δ : ℝ)))
    (Δ : (Fin M → ℝ) → ℝ) :
    let _ : NeZero M := ⟨by omega⟩
    let sitesX : Fin M → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
    egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1) ≤
      9 * egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal Δ := by
  let _ : NeZero M := ⟨by omega⟩
  have hδ1 : δ ≤ 1 := by
    by_contra! hgt
    have hgt' : (1 : ℝ) < (δ : ℝ) := hgt
    let m₀ : Fin M := ⟨0, by omega⟩
    let m₁ : Fin M := ⟨1, by omega⟩
    have hne : m₀ ≠ m₁ := fun h ↦ by
      have hval : m₀.1 = m₁.1 := congrArg Fin.val h; simp [m₀, m₁] at hval
    have hmid : ∀ a b : E, a ∈ Metric.closedBall (0 : E) 1 → b ∈ Metric.closedBall (0 : E) 1 →
        (1 / 2 : ℝ) • (a + b) ∈ Metric.ball a (δ : ℝ) := by
      intro a b ha hb
      rw [Metric.mem_ball, dist_eq_norm,
        show (1 / 2 : ℝ) • (a + b) - a = (1 / 2 : ℝ) • (b - a) from by module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [show ‖a‖ ≤ 1 from by simpa [dist_zero_right] using ha,
        show ‖b‖ ≤ 1 from by simpa [dist_zero_right] using hb, norm_sub_le b a]
    exact Set.disjoint_left.mp (hdisj hne)
      (hmid (sites m₀) (sites m₁) (hsites m₀) (hsites m₁))
      (by simpa [add_comm] using hmid (sites m₁) (sites m₀) (hsites m₁) (hsites m₀))
  exact remarkJitteredMax_nearOptimal sites hsites hα0 hα1 ε₀ hδ0 hδ1 hdisj Δ

end JitteredObservations

section JointNonDegeneracyWitnesses

/-- Non-degenerate joint-hypothesis witness inhabiting `remarkJitteredMax`,
`remarkJitteredMax_volumetric_bound`, `remarkJitteredMax_delta_rpow_le`, and
`remarkJitteredMax_nearOptimal` on `E = Fin 2 → ℝ` with `M = 4`, `δ = 1/4`, `α = 1/2`, and
`ε₀ = 1/8`. -/
theorem remarkJitteredMax_witness :
    let E := Fin 2 → ℝ
    let sites : Fin 4 → E :=
      ![ ![1 / 2, 1 / 2], ![1 / 2, -1 / 2], ![-1 / 2, 1 / 2], ![-1 / 2, -1 / 2] ]
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let ε₀ : ℝ≥0 := ⟨1 / 8, by norm_num⟩
    let δ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    ∃ (hα0 : 0 < α) (hα1 : α ≤ 1), 0 < δ ∧ δ ≤ 1 ∧
      ∃ (hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1),
      let sitesX : Fin 4 → Metric.closedBall (0 : E) 1 := fun m ↦ ⟨sites m, hsites m⟩
      (Pairwise fun m n ↦
        Disjoint (Metric.ball (sites m) (δ : ℝ)) (Metric.ball (sites n) (δ : ℝ))) ∧
      (δ : ℝ) ≤ 2 / (4 : ℝ) ^ ((1 : ℝ) / Module.finrank ℝ E) ∧
      (δ : ℝ) ^ (α : ℝ) ≤ 4 * BoundedFun.maxVal (fillBoundedFun sitesX hα0 hα1) ∧
      ∀ Δ : (Fin 4 → ℝ) → ℝ,
        egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal (globalMaxRecovery sitesX α hα0 hα1) ≤
          9 * egwceJittered sites α hα0 ε₀ δ BoundedFun.maxVal Δ := by
  intro E sites α ε₀ δ
  have hα0 : 0 < α := Subtype.mk_lt_mk.mpr (by norm_num)
  have hα1 : α ≤ 1 := Subtype.mk_le_mk.mpr (by norm_num)
  have hδ0 : 0 < δ := Subtype.mk_lt_mk.mpr (by norm_num)
  have hδ1 : δ ≤ 1 := Subtype.mk_le_mk.mpr (by norm_num)
  have hsites : ∀ m, sites m ∈ Metric.closedBall (0 : E) 1 := by
    intro m; rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    fin_cases m <;> intro i <;> fin_cases i <;> norm_num [sites]
  have hdisj : Pairwise fun m n ↦
      Disjoint (Metric.ball (sites m) (δ : ℝ)) (Metric.ball (sites n) (δ : ℝ)) := by
    intro m n _; rw [Set.disjoint_left]; intro z hzm hzn
    rw [Metric.mem_ball, dist_eq_norm] at hzm hzn
    have hdist1 : (1 : ℝ) ≤ ‖sites m - sites n‖ := by
      have hcoord : ∃ i : Fin 2, (1 : ℝ) ≤ |sites m i - sites n i| := by
        rw [Fin.exists_fin_two]; fin_cases m <;> fin_cases n <;> simp_all [sites] <;> norm_num
      obtain ⟨i, hi⟩ := hcoord
      exact hi.trans ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (sites m - sites n) i))
    have htri : ‖sites m - sites n‖ ≤ ‖z - sites m‖ + ‖z - sites n‖ := by
      rw [← norm_sub_rev (sites m) z, ← norm_sub_rev (sites n) z]
      simpa using norm_sub_le (sites m - z) (sites n - z)
    linarith [show (δ : ℝ) = 1 / 4 from rfl]
  exact ⟨hα0, hα1, hδ0, hδ1, hsites, hdisj,
    remarkJitteredMax_volumetric_bound sites hsites hδ0 hδ1 hdisj,
    remarkJitteredMax_delta_rpow_le sites hsites hα0 hα1 hδ0 hδ1 hdisj,
    remarkJitteredMax_nearOptimal sites hsites hα0 hα1 ε₀ hδ0 hδ1 hdisj⟩

end JointNonDegeneracyWitnesses

end Papers.arxiv_2509_25209
