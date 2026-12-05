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

public import Papers.arxiv_2509_25209.Defs

/-!
# Locally Optimal Recovery of Hölder Functions and Their Maxima

This module formalizes the general local-optimality theory in Section 2 of
Simon Foucart, "Learning the Maximum of a Hölder Function from Inexact Data" (`arXiv:2509.25209v1`),
characterizing locally worst-case optimal recovery via Chebyshev centers and radii in Banach
lattices and specializing to full function recovery, linear quantities of interest, and the
function maximum.

## Main declarations

* `Papers.arxiv_2509_25209.thmLoc`, `Papers.arxiv_2509_25209.sInf_lwce_eq_localRecoveryRadius`:
  optimality of the Chebyshev center `\hat{z}_{y,ε} = (Γ(ℓ_{y,ε}) + Γ(u_{y,ε})) / 2` and minimal
  local worst-case error `\hat{r}_{y,ε} = ‖Γ(u_{y,ε}) - Γ(ℓ_{y,ε})‖ / 2` for any monotone
  quantity of interest `Γ : BoundedFun X → Z` into a Banach lattice `Z` (Theorem 1).
* `Papers.arxiv_2509_25209.thmLoc_id`, `Papers.arxiv_2509_25209.localRecoveryPoint_linear_eq`:
  full-recovery specialization `Γ = id` in `ℓ^∞(X, ℝ)` and plug-in commutativity
  `\hat{z}_{y,ε} = Γ(\hat{f}_{y,ε})` for linear `Γ`.
* `Papers.arxiv_2509_25209.thmLoc_max`,
  `Papers.arxiv_2509_25209.maxVal_plugin_le_localRecoveryPoint`,
  `Papers.arxiv_2509_25209.maxVal_plugin_lt_localRecoveryPoint_example`: specialization of
  `thmLoc` to `Γ = BoundedFun.maxVal` together with the suboptimality inequality
  `max[\hat{f}_{y,ε}] ≤ \hat{z}_{y,ε}` and strict inequality example on `[-1, 1]`.
* `Papers.arxiv_2509_25209.thmLoc_witness`: non-degenerate joint-hypothesis witness inhabiting
  `thmLoc`.

## Source correspondence

* `OR_Max_final.tex` (`arXiv:2509.25209v1`): Section 2
  (lines 496–682), Theorem 1 (lines 538–647), and linear vs. nonlinear plug-in
  discussion (lines 660–682, Figure 1).
-/

public section

open Filter Set Metric
open scoped NNReal ENNReal

namespace Papers.arxiv_2509_25209

section GeneralLocalOptimality

private lemma add_self_le_add_self_of_lattice {Z : Type*} [AddCommGroup Z] [Lattice Z]
    [IsOrderedAddMonoid Z] {a b : Z} (h : a + a ≤ b + b) : a ≤ b := by
  set d : Z := b - a
  have hd : 0 ≤ d + d := by
    have hsub : 0 ≤ (b + b) - (a + a) := sub_nonneg.mpr h
    have heq : (b + b) - (a + a) = d + d := by
      simp only [d]
      abel
    rwa [heq] at hsub
  have h0 : (d ⊓ 0) + (d ⊓ 0) = d ⊓ 0 := by
    calc
      (d ⊓ 0) + (d ⊓ 0) = ((d + d) ⊓ d) ⊓ (d ⊓ 0) := by
        simp [add_inf, inf_add]
      _ = ((d + d) ⊓ (d ⊓ d)) ⊓ 0 := by
        rw [inf_idem, ← inf_assoc]
        simp
      _ = ((d + d) ⊓ 0) ⊓ d := by
        rw [inf_idem, inf_right_comm]
      _ = d ⊓ 0 := by
        rw [inf_of_le_right hd, inf_comm]
  have hzero : d ⊓ 0 = 0 :=
    add_left_cancel (a := d ⊓ 0) (b := d ⊓ 0) (c := 0) (by simpa using h0)
  exact sub_nonneg.mp (inf_eq_right.mp hzero)

private lemma norm_sub_localRecoveryPoint_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
    [HasSolidNorm Z] {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (Γ : BoundedFun X → Z) (hΓ : Monotone Γ)
    {f : X → ℝ} (hf : HolderWith 1 α f) (hcons : IsDataConsistent sites ε y f) :
    ‖Γ (BoundedFun.ofHolder hα0 hf) - localRecoveryPoint sites α hα0 hα1 ε Γ y‖ ≤
      localRecoveryRadius sites α hα0 hα1 ε Γ y := by
  set ℓ : BoundedFun X := lowerBoundedFun sites hα0 hα1 ε y
  set u : BoundedFun X := upperBoundedFun sites hα0 hα1 ε y
  set fb : BoundedFun X := BoundedFun.ofHolder hα0 hf
  set zhat : Z := localRecoveryPoint sites α hα0 hα1 ε Γ y
  set rvec : Z := (1 / 2 : ℝ) • (Γ u - Γ ℓ)
  have hℓ_le : Γ ℓ ≤ Γ fb := hΓ fun x ↦ lowerBoundFun_le_of_consistent hf hcons x
  have h_le_u : Γ fb ≤ Γ u := hΓ fun x ↦ le_upperBoundFun_of_consistent hf hcons x
  have hzhat_def : zhat = (1 / 2 : ℝ) • (Γ ℓ + Γ u) := rfl
  have hzhat_double : zhat + zhat = Γ ℓ + Γ u := by
    rw [hzhat_def, ← add_smul]
    norm_num
  have hrvec_double : rvec + rvec = Γ u - Γ ℓ := by
    simp only [rvec, ← add_smul]
    norm_num
  have hupper : Γ fb - zhat ≤ rvec := by
    refine add_self_le_add_self_of_lattice ?_
    have hsum : (Γ fb - zhat) + (Γ fb - zhat) = (Γ fb - Γ ℓ) + (Γ fb - Γ u) := by
      calc
        (Γ fb - zhat) + (Γ fb - zhat) = (Γ fb + Γ fb) - (zhat + zhat) := by abel
        _ = (Γ fb + Γ fb) - (Γ ℓ + Γ u) := by rw [hzhat_double]
        _ = (Γ fb - Γ ℓ) + (Γ fb - Γ u) := by abel
    rw [hsum, hrvec_double]
    have h1 : Γ fb - Γ ℓ ≤ Γ u - Γ ℓ := sub_le_sub_right h_le_u (Γ ℓ)
    have h2 : Γ fb - Γ u ≤ 0 := sub_nonpos.mpr h_le_u
    simpa using add_le_add h1 h2
  have hlower : -rvec ≤ Γ fb - zhat := by
    refine add_self_le_add_self_of_lattice ?_
    have hsum : (Γ fb - zhat) + (Γ fb - zhat) = (Γ fb - Γ ℓ) + (Γ fb - Γ u) := by
      calc
        (Γ fb - zhat) + (Γ fb - zhat) = (Γ fb + Γ fb) - (zhat + zhat) := by abel
        _ = (Γ fb + Γ fb) - (Γ ℓ + Γ u) := by rw [hzhat_double]
        _ = (Γ fb - Γ ℓ) + (Γ fb - Γ u) := by abel
    have hneg : (-rvec) + (-rvec) = Γ ℓ - Γ u := by
      calc
        (-rvec) + (-rvec) = -(rvec + rvec) := by abel
        _ = -(Γ u - Γ ℓ) := by rw [hrvec_double]
        _ = Γ ℓ - Γ u := by abel
    rw [hsum, hneg]
    have h1 : 0 ≤ Γ fb - Γ ℓ := sub_nonneg.mpr hℓ_le
    have h2 : Γ ℓ - Γ u ≤ Γ fb - Γ u := sub_le_sub_right hℓ_le (Γ u)
    simpa using add_le_add h1 h2
  have habs : |Γ fb - zhat| ≤ rvec := abs_le'.mpr ⟨hupper, neg_le.mp hlower⟩
  have hrvec_nonneg : 0 ≤ rvec := (abs_nonneg (Γ fb - zhat)).trans habs
  have hsolid : ‖Γ fb - zhat‖ ≤ ‖rvec‖ := by
    refine HasSolidNorm.solid ?_
    rwa [abs_of_nonneg hrvec_nonneg]
  have hrnorm : ‖rvec‖ = localRecoveryRadius sites α hα0 hα1 ε Γ y := by
    have hrhat_def : localRecoveryRadius sites α hα0 hα1 ε Γ y = ‖Γ u - Γ ℓ‖ / 2 := rfl
    rw [hrhat_def]
    simp only [rvec, norm_smul, Real.norm_eq_abs]
    norm_num [div_eq_inv_mul]
  exact hsolid.trans_eq hrnorm

/-- Optimality of the Chebyshev center `\hat{z}_{y,ε} = (Γ(ℓ_{y,ε}) + Γ(u_{y,ε})) / 2` and
minimal local worst-case error `\hat{r}_{y,ε} = ‖Γ(u_{y,ε}) - Γ(ℓ_{y,ε})‖ / 2` for any monotone
quantity of interest `Γ : BoundedFun X → Z` into a Banach lattice `Z` (Theorem 1). -/
theorem thmLoc {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
    [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (Γ : BoundedFun X → Z) (hΓ : Monotone Γ)
    (hfeas : ∃ f₀ : X → ℝ, HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀) :
    (∀ z : Z, localRecoveryRadius sites α hα0 hα1 ε Γ y ≤ lwce sites α hα0 ε Γ y z) ∧
      lwce sites α hα0 ε Γ y (localRecoveryPoint sites α hα0 hα1 ε Γ y) =
        localRecoveryRadius sites α hα0 hα1 ε Γ y := by
  obtain ⟨f₀, hf₀, hcons₀⟩ := hfeas
  set zhat : Z := localRecoveryPoint sites α hα0 hα1 ε Γ y
  set rhat : ℝ := localRecoveryRadius sites α hα0 hα1 ε Γ y
  set hℓ_hol : HolderWith 1 α (lowerBoundFun sites α ε y) :=
    lowerBoundFun_holderWith sites hα1 ε y
  set hu_hol : HolderWith 1 α (upperBoundFun sites α ε y) :=
    upperBoundFun_holderWith sites hα1 ε y
  set ℓ : BoundedFun X := lowerBoundedFun sites hα0 hα1 ε y
  set u : BoundedFun X := upperBoundedFun sites hα0 hα1 ε y
  have hℓ_cons : IsDataConsistent sites ε y (lowerBoundFun sites α ε y) :=
    lowerBoundFun_consistent hα0 hf₀ hcons₀
  have hu_cons : IsDataConsistent sites ε y (upperBoundFun sites α ε y) :=
    upperBoundFun_consistent hα0 hf₀ hcons₀
  have hbdd : ∀ z : Z, BddAbove { ‖Γ (BoundedFun.ofHolder hα0 hf) - z‖ |
      (f : X → ℝ) (hf : HolderWith 1 α f) (_ : IsDataConsistent sites ε y f) } := by
    intro z
    refine ⟨rhat + ‖zhat - z‖, ?_⟩
    rintro _ ⟨f, hf, hcons, rfl⟩
    calc
      ‖Γ (BoundedFun.ofHolder hα0 hf) - z‖ =
          ‖(Γ (BoundedFun.ofHolder hα0 hf) - zhat) + (zhat - z)‖ := by
        congr 1
        abel
      _ ≤ ‖Γ (BoundedFun.ofHolder hα0 hf) - zhat‖ + ‖zhat - z‖ := norm_add_le _ _
      _ ≤ rhat + ‖zhat - z‖ :=
        add_le_add_left (norm_sub_localRecoveryPoint_le sites hα0 hα1 ε y Γ hΓ hf hcons) _
  have hmin : ∀ z : Z, rhat ≤ lwce sites α hα0 ε Γ y z := by
    intro z
    have hℓ_le : ‖Γ ℓ - z‖ ≤ lwce sites α hα0 ε Γ y z :=
      le_csSup (hbdd z) ⟨lowerBoundFun sites α ε y, hℓ_hol, hℓ_cons, rfl⟩
    have hu_le : ‖Γ u - z‖ ≤ lwce sites α hα0 ε Γ y z :=
      le_csSup (hbdd z) ⟨upperBoundFun sites α ε y, hu_hol, hu_cons, rfl⟩
    have htri : ‖Γ u - Γ ℓ‖ ≤ ‖Γ u - z‖ + ‖Γ ℓ - z‖ := by
      calc
        ‖Γ u - Γ ℓ‖ = ‖(Γ u - z) + (z - Γ ℓ)‖ := by
          congr 1
          abel
        _ ≤ ‖Γ u - z‖ + ‖z - Γ ℓ‖ := norm_add_le _ _
        _ = ‖Γ u - z‖ + ‖Γ ℓ - z‖ := by rw [norm_sub_rev z (Γ ℓ)]
    have h2 : ‖Γ u - Γ ℓ‖ ≤ 2 * lwce sites α hα0 ε Γ y z := by linarith
    have hrhat_def : rhat = ‖Γ u - Γ ℓ‖ / 2 := rfl
    rw [hrhat_def]
    linarith
  refine ⟨hmin, le_antisymm ?_ (hmin zhat)⟩
  refine csSup_le ⟨‖Γ (BoundedFun.ofHolder hα0 hf₀) - zhat‖, ⟨f₀, hf₀, hcons₀, rfl⟩⟩ ?_
  rintro _ ⟨f, hf, hcons, rfl⟩
  exact norm_sub_localRecoveryPoint_le sites hα0 hα1 ε y Γ hΓ hf hcons

/-- The infimum of the local worst-case error `lwce` over all candidate outputs `z ∈ Z`
equals the Chebyshev radius `\hat{r}_{y,ε}` (Theorem 1). -/
theorem sInf_lwce_eq_localRecoveryRadius {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
    [HasSolidNorm Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) (Γ : BoundedFun X → Z) (hΓ : Monotone Γ)
    (hfeas : ∃ f₀ : X → ℝ, HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀) :
    sInf (Set.range (lwce sites α hα0 ε Γ y)) =
      localRecoveryRadius sites α hα0 hα1 ε Γ y := by
  obtain ⟨hmin, heq⟩ := thmLoc sites hα0 hα1 ε y Γ hΓ hfeas
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨localRecoveryRadius sites α hα0 hα1 ε Γ y, ?_⟩
      ⟨localRecoveryPoint sites α hα0 hα1 ε Γ y, heq⟩
    rintro _ ⟨z, rfl⟩
    exact hmin z
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    exact hmin z

/-- Specialization of `thmLoc` to full function recovery `Γ = id` into
`BoundedFun X = ℓ^∞(X, ℝ)` (`OR_Max_final.tex`, lines 660–661). -/
theorem thmLoc_id {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : X → ℝ, HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀) :
    (∀ z : BoundedFun X, localRecoveryRadius sites α hα0 hα1 ε id y ≤
        lwce sites α hα0 ε id y z) ∧
      lwce sites α hα0 ε id y (localRecoveryPoint sites α hα0 hα1 ε id y) =
        localRecoveryRadius sites α hα0 hα1 ε id y :=
  thmLoc sites hα0 hα1 ε y id monotone_id hfeas

/-- For any linear quantity of interest `Γ : BoundedFun X →ₗ[ℝ] Z`, the locally optimal
recovery point equals `Γ` applied to the full-recovery Chebyshev center
`\hat{f}_{y,ε} = (ℓ_{y,ε} + u_{y,ε}) / 2` (`OR_Max_final.tex`, lines 663–665). -/
theorem localRecoveryPoint_linear_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (Γ : BoundedFun X →ₗ[ℝ] Z) (y : Fin M → ℝ) :
    localRecoveryPoint sites α hα0 hα1 ε Γ y =
      Γ (localRecoveryPoint sites α hα0 hα1 ε id y) := by
  change (1 / 2 : ℝ) •
      (Γ (lowerBoundedFun sites hα0 hα1 ε y) + Γ (upperBoundedFun sites hα0 hα1 ε y)) =
    Γ ((1 / 2 : ℝ) •
      (lowerBoundedFun sites hα0 hα1 ε y + upperBoundedFun sites hα0 hα1 ε y))
  rw [map_smul, map_add]

/-- Specialization of `thmLoc` to the function maximum `Γ = BoundedFun.maxVal` (`Z = ℝ`). -/
theorem thmLoc_max {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ)
    (hfeas : ∃ f₀ : X → ℝ, HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀) :
    (∀ z : ℝ, localRecoveryRadius sites α hα0 hα1 ε BoundedFun.maxVal y ≤
        lwce sites α hα0 ε BoundedFun.maxVal y z) ∧
      lwce sites α hα0 ε BoundedFun.maxVal y
          (localRecoveryPoint sites α hα0 hα1 ε BoundedFun.maxVal y) =
        localRecoveryRadius sites α hα0 hα1 ε BoundedFun.maxVal y := by
  have hne : Nonempty X := ⟨sites 0⟩
  exact @thmLoc X _ _ ℝ _ _ _ _ _ M _ sites α hα0 hα1 ε y BoundedFun.maxVal
    (@BoundedFun.monotone_maxVal X hne) hfeas

/-- Plugging the full-recovery Chebyshev center `\hat{f}_{y,ε} = (ℓ_{y,ε} + u_{y,ε}) / 2` into
`max` never exceeds the locally optimal maximum recovery `\hat{z}_{y,ε}`
(`OR_Max_final.tex`, lines 666–668). -/
theorem maxVal_plugin_le_localRecoveryPoint {X : Type*} [MetricSpace X] [CompactSpace X]
    {M : ℕ} [NeZero M] (sites : Fin M → X) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (ε : Fin M → ℝ≥0) (y : Fin M → ℝ) :
    BoundedFun.maxVal (localRecoveryPoint sites α hα0 hα1 ε id y) ≤
      localRecoveryPoint sites α hα0 hα1 ε BoundedFun.maxVal y := by
  have hne : Nonempty X := ⟨sites 0⟩
  set ℓ : BoundedFun X := lowerBoundedFun sites hα0 hα1 ε y
  set u : BoundedFun X := upperBoundedFun sites hα0 hα1 ε y
  have h1 : BoundedFun.maxVal ((1 / 2 : ℝ) • (ℓ + u)) =
      (1 / 2 : ℝ) * BoundedFun.maxVal (ℓ + u) :=
    @BoundedFun.maxVal_smul_of_nonneg X hne (ℓ + u) (1 / 2 : ℝ) (by norm_num)
  have h2 : BoundedFun.maxVal (ℓ + u) ≤ BoundedFun.maxVal ℓ + BoundedFun.maxVal u :=
    @BoundedFun.maxVal_add_le X hne ℓ u
  change BoundedFun.maxVal ((1 / 2 : ℝ) • (ℓ + u)) ≤
    (1 / 2 : ℝ) * (BoundedFun.maxVal ℓ + BoundedFun.maxVal u)
  linarith

/-- Concrete example on `[-1, 1]` (`M = 2`, `x^{(1)} = -1/2`, `x^{(2)} = 1/2`, `α = 1`, `ε = 0`,
`y = ![0, 0]`) showing that the plug-in estimate `max[\hat{f}_{y,ε}] = 0` can be strictly
smaller than the locally optimal recovery `\hat{z}_{y,ε} = 1/4`
(`OR_Max_final.tex`, lines 666–669, Figure 1). -/
theorem maxVal_plugin_lt_localRecoveryPoint_example :
    let sites : Fin 2 → Set.Icc (-1 : ℝ) 1 :=
      ![⟨-1 / 2, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩]
    let y : Fin 2 → ℝ := ![0, 0]
    BoundedFun.maxVal (localRecoveryPoint sites 1 zero_lt_one le_rfl 0 id y) <
      localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y := by
  intro sites y
  have hne : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  set ℓ : BoundedFun (Set.Icc (-1 : ℝ) 1) :=
    lowerBoundedFun sites zero_lt_one le_rfl 0 y
  set u : BoundedFun (Set.Icc (-1 : ℝ) 1) :=
    upperBoundedFun sites zero_lt_one le_rfl 0 y
  have hplug_zero : ∀ x : Set.Icc (-1 : ℝ) 1,
      localRecoveryPoint sites 1 zero_lt_one le_rfl 0 id y x = 0 := by
    intro x
    have hpt : localRecoveryPoint sites 1 zero_lt_one le_rfl 0 id y x =
        (1 / 2 : ℝ) * (lowerBoundFun sites 1 0 y x + upperBoundFun sites 1 0 y x) := by
      change ((1 / 2 : ℝ) • (ℓ + u)) x = _
      rw [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rfl
    rw [hpt]
    have hℓ_pair : lowerBoundFun sites 1 0 y x =
        max (-|(x : ℝ) + 1 / 2|) (-|(x : ℝ) - 1 / 2|) := by
      refine le_antisymm ?_ ?_
      · refine lowerBoundFun_le sites 1 0 y x fun m ↦ ?_
        fin_cases m
        · refine le_max_of_le_left ?_
          simp only [sites, y, Pi.zero_apply, NNReal.coe_zero, sub_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq]
          norm_num
        · refine le_max_of_le_right ?_
          simp only [sites, y, Pi.zero_apply, NNReal.coe_zero, sub_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq]
          norm_num
      · refine max_le ?_ ?_
        · have h0 := le_lowerBoundFun sites 1 0 y x 0
          have hs0 : (sites 0 : ℝ) = -1 / 2 := rfl
          have hy0 : y 0 = 0 := rfl
          simp only [hy0, Pi.zero_apply, NNReal.coe_zero, sub_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, hs0] at h0
          simpa [show (x : ℝ) - -1 / 2 = (x : ℝ) + 1 / 2 by ring] using h0
        · have h1 := le_lowerBoundFun sites 1 0 y x 1
          have hs1 : (sites 1 : ℝ) = 1 / 2 := rfl
          have hy1 : y 1 = 0 := rfl
          simp only [hy1, Pi.zero_apply, NNReal.coe_zero, sub_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, hs1] at h1
          simpa using h1
    have hu_pair : upperBoundFun sites 1 0 y x =
        min |(x : ℝ) + 1 / 2| |(x : ℝ) - 1 / 2| := by
      refine le_antisymm ?_ ?_
      · refine le_min ?_ ?_
        · have h0 := upperBoundFun_le sites 1 0 y x 0
          have hs0 : (sites 0 : ℝ) = -1 / 2 := rfl
          have hy0 : y 0 = 0 := rfl
          simp only [hy0, Pi.zero_apply, NNReal.coe_zero, add_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, hs0] at h0
          simpa [show (x : ℝ) - -1 / 2 = (x : ℝ) + 1 / 2 by ring] using h0
        · have h1 := upperBoundFun_le sites 1 0 y x 1
          have hs1 : (sites 1 : ℝ) = 1 / 2 := rfl
          have hy1 : y 1 = 0 := rfl
          simp only [hy1, Pi.zero_apply, NNReal.coe_zero, add_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, hs1] at h1
          simpa using h1
      · refine le_upperBoundFun sites 1 0 y x fun m ↦ ?_
        fin_cases m
        · refine min_le_of_left_le ?_
          simp only [sites, y, Pi.zero_apply, NNReal.coe_zero, add_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq]
          norm_num
        · refine min_le_of_right_le ?_
          simp only [sites, y, Pi.zero_apply, NNReal.coe_zero, add_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq]
          norm_num
    rw [hℓ_pair, hu_pair]
    rcases le_total (x : ℝ) 0 with hx0 | hx0
    · have hle : |(x : ℝ) + 1 / 2| ≤ |(x : ℝ) - 1 / 2| := by
        have hr : |(x : ℝ) - 1 / 2| = 1 / 2 - (x : ℝ) := by
          rw [abs_of_nonpos (by linarith)]
          ring
        rw [hr]
        exact abs_le.mpr ⟨by linarith [x.2.1], by linarith⟩
      rw [max_eq_left (neg_le_neg hle), min_eq_left hle]
      ring
    · have hle : |(x : ℝ) - 1 / 2| ≤ |(x : ℝ) + 1 / 2| := by
        have hr : |(x : ℝ) + 1 / 2| = (x : ℝ) + 1 / 2 := abs_of_nonneg (by linarith)
        rw [hr]
        exact abs_le.mpr ⟨by linarith, by linarith [x.2.2]⟩
      rw [max_eq_right (neg_le_neg hle), min_eq_right hle]
      ring
  have hplug_max :
      BoundedFun.maxVal (localRecoveryPoint sites 1 zero_lt_one le_rfl 0 id y) = 0 := by
    refine le_antisymm ?_ ?_
    · refine @BoundedFun.maxVal_le _ hne _ 0 fun x ↦ (hplug_zero x).le
    · have x0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
      exact (hplug_zero x0).symm.le.trans (BoundedFun.le_maxVal _ x0)
  have hu_ge : (1 / 2 : ℝ) ≤ BoundedFun.maxVal u := by
    let x0 : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    have hu0 : upperBoundFun sites 1 0 y x0 = 1 / 2 := by
      refine le_antisymm ?_ ?_
      · have h := upperBoundFun_le sites 1 0 y x0 0
        have hs0 : (sites 0 : ℝ) = -1 / 2 := rfl
        have hy0 : y 0 = 0 := rfl
        have hx0v : (x0 : ℝ) = 0 := rfl
        simp only [hy0, Pi.zero_apply, NNReal.coe_zero, add_zero,
          NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq, hs0, hx0v] at h
        norm_num at h
        exact h
      · refine le_upperBoundFun sites 1 0 y x0 fun m ↦ ?_
        fin_cases m <;>
          (simp only [sites, y, x0, Pi.zero_apply, NNReal.coe_zero, add_zero,
            NNReal.coe_one, Real.rpow_one, Subtype.dist_eq, Real.dist_eq]; norm_num)
    exact hu0.symm.le.trans (BoundedFun.le_maxVal u x0)
  have hℓ_ge : (0 : ℝ) ≤ BoundedFun.maxVal ℓ := by
    have hℓ0 : lowerBoundFun sites 1 0 y (sites 0) = 0 := by
      refine le_antisymm ?_ ?_
      · refine lowerBoundFun_le sites 1 0 y (sites 0) fun m ↦ ?_
        fin_cases m
        · have h0 : 0 ≤ dist (sites 0) (sites 0) ^ (1 : ℝ) := Real.rpow_nonneg dist_nonneg _
          simp only [y, Pi.zero_apply, NNReal.coe_zero, sub_zero]
          norm_num
        · have h0 : 0 ≤ dist (sites 0) (sites 1) ^ (1 : ℝ) := Real.rpow_nonneg dist_nonneg _
          simp only [y, Pi.zero_apply, NNReal.coe_zero, sub_zero]
          norm_num
      · have h := le_lowerBoundFun sites 1 0 y (sites 0) 0
        simp only [y, Matrix.cons_val_zero, Pi.zero_apply, NNReal.coe_zero, sub_zero,
          dist_self, NNReal.coe_one, Real.rpow_one] at h
        exact h
    exact hℓ0.symm.le.trans (BoundedFun.le_maxVal ℓ (sites 0))
  have hloc_ge : (1 / 4 : ℝ) ≤
      localRecoveryPoint sites 1 zero_lt_one le_rfl 0 BoundedFun.maxVal y := by
    change (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (BoundedFun.maxVal ℓ + BoundedFun.maxVal u)
    linarith
  linarith

end GeneralLocalOptimality

section JointNonDegeneracyWitnesses

private lemma half_coe_holderWith_half :
    HolderWith 1 (⟨1 / 2, by norm_num⟩ : ℝ≥0)
      (fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) / 2) := by
  intro x x'
  have hd0 : 0 ≤ dist x x' := dist_nonneg
  have hd2 : dist x x' ≤ 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    refine ⟨?_, ?_⟩ <;> linarith [x.2.1, x.2.2, x'.2.1, x'.2.2]
  have hsq : (dist x x' / 2) ^ 2 ≤ dist x x' := by
    nlinarith
  have hle_sqrt : dist x x' / 2 ≤ Real.sqrt (dist x x') := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_eq_rpow] at hle_sqrt
  simp only [ENNReal.coe_one, one_mul, edist_dist, Real.dist_eq]
  change ENNReal.ofReal |(x : ℝ) / 2 - (x' : ℝ) / 2| ≤ ENNReal.ofReal (dist x x') ^ (1 / 2 : ℝ)
  rw [ENNReal.ofReal_rpow_of_nonneg hd0 (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have habs : |(x : ℝ) / 2 - (x' : ℝ) / 2| = dist x x' / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habs]
  exact hle_sqrt

/-- Non-degenerate joint-hypothesis witness inhabiting `thmLoc` on `X = Set.Icc (-1 : ℝ) 1` with
`M = 2` distinct sites `![-1/2, 1/3]`, `α = 1/2`, `ε = ![1/4, 1/8]`, `Z = BoundedFun X`,
`Γ = id`, and `f₀(x) = x / 2`. -/
theorem thmLoc_witness :
    let sites : Fin 2 → Set.Icc (-1 : ℝ) 1 :=
      ![⟨-1 / 2, by norm_num, by norm_num⟩, ⟨1 / 3, by norm_num, by norm_num⟩]
    let α : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let ε : Fin 2 → ℝ≥0 := ![⟨1 / 4, by norm_num⟩, ⟨1 / 8, by norm_num⟩]
    let y : Fin 2 → ℝ := ![-1 / 4, 1 / 6]
    ∃ (hα0 : 0 < α) (hα1 : α ≤ 1),
      sites 0 ≠ sites 1 ∧
      Monotone (id : BoundedFun (Set.Icc (-1 : ℝ) 1) → BoundedFun (Set.Icc (-1 : ℝ) 1)) ∧
      (∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ, HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀) ∧
      (∀ z : BoundedFun (Set.Icc (-1 : ℝ) 1),
        localRecoveryRadius sites α hα0 hα1 ε id y ≤ lwce sites α hα0 ε id y z) ∧
      lwce sites α hα0 ε id y (localRecoveryPoint sites α hα0 hα1 ε id y) =
        localRecoveryRadius sites α hα0 hα1 ε id y := by
  intro sites α ε y
  have hα0 : 0 < α := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have hα1 : α ≤ 1 := by
    change (1 / 2 : ℝ) ≤ 1
    norm_num
  have hdistinct : sites 0 ≠ sites 1 := by
    intro h
    have hval := congrArg Subtype.val h
    simp only [sites, Matrix.cons_val_zero, Matrix.cons_val_one] at hval
    norm_num at hval
  have hfeas : ∃ f₀ : Set.Icc (-1 : ℝ) 1 → ℝ,
      HolderWith 1 α f₀ ∧ IsDataConsistent sites ε y f₀ := by
    refine ⟨fun x ↦ (x : ℝ) / 2, half_coe_holderWith_half, fun m ↦ ?_⟩
    fin_cases m
    · simp only [sites, ε, y]
      change |-1 / 4 - -1 / 2 / 2| ≤ (1 / 4 : ℝ)
      norm_num
    · simp only [sites, ε, y]
      change |1 / 6 - 1 / 3 / 2| ≤ (1 / 8 : ℝ)
      norm_num
  obtain ⟨hmin, heq⟩ := thmLoc sites hα0 hα1 ε y id monotone_id hfeas
  exact ⟨hα0, hα1, hdistinct, monotone_id, hfeas, hmin, heq⟩

end JointNonDegeneracyWitnesses

end Papers.arxiv_2509_25209
