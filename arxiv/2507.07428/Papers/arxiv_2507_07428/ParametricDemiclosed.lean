module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Heinz H. Bauschke, Minh N.
   Dao, Matthew K. Tam, "Relocated Fixed-Point Iterations with Applications to Variable Stepsize
   Resolvent Splitting", arXiv:2507.07428v3, https://arxiv.org/abs/2507.07428v3. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_07428.Preliminaries

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Parametric Demiclosedness Principle

Formalization of Section 3.3 of Atenas, Bauschke, Dao, and Tam (`arXiv:2507.07428v3`):

## Source correspondence

- `Fact 3.7` (Browder's demiclosedness principle on `D`): `isDemiclosed_sub_of_lipschitzOnWith`
  and `isSetDemiclosed_sub_of_lipschitzOnWith` (under the weak sequential closedness hypothesis
  `IsWeaklySeqClosed D`; see `README.md` for details).
- `Definition 3.8`: `IsParametricallyDemiclosed`.
- `Theorem 3.9` (parametric demiclosedness principle): `isParametricallyDemiclosed_sub` and
  `isParametricallyDemiclosed_sub_univ` (via the core convergence lemmas
  `sub_apply_eq_of_tendsto_toWeakSpace_of_tendsto` and
  `isFixedPt_of_tendsto_toWeakSpace_of_tendsto`, which do not require `Γ` to be closed when
  `γbar ∈ Γ`).
- `Remark 3.10` (singleton parameter specialization under `IsWeaklySeqClosed D`):
  `isParametricallyDemiclosed_singleton_iff`.
- Concrete checks on `ℝ` for `(x, γ) ↦ x - (1 + γ)⁻¹ * x` on `Set.Ici 0` vs `Set.Ioo 0 1`:
  `isParametricallyDemiclosed_real_inv_one_add`, `not_isParametricallyDemiclosed_Ioo`.
-/

@[expose] public section

namespace Papers.arxiv_2507_07428

open Bornology Filter Set Topology
open scoped NNReal

section ParametricDemiclosedDefs

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Given subsets `D ⊆ X` and `Γ ⊆ ℝ`, `G : X → ℝ → X` is parametrically demiclosed on `D × Γ`
if `D` is nonempty and strongly sequentially closed, `Γ` is nonempty, and the graph of `G` on
`D × Γ` is sequentially closed in `(X^weak × ℝ) × X^strong`. -/
def IsParametricallyDemiclosed (D : Set X) (Γ : Set ℝ) (G : X → ℝ → X) : Prop :=
  D.Nonempty ∧ IsSeqClosed D ∧ Γ.Nonempty ∧
    ∀ (x : ℕ → X) (γ : ℕ → ℝ) (x₀ u₀ : X) (γbar : ℝ),
      (∀ n, x n ∈ D) → (∀ n, γ n ∈ Γ) →
      Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) →
      Tendsto γ atTop (𝓝 γbar) →
      Tendsto (fun n ↦ G (x n) (γ n)) atTop (𝓝 u₀) →
      x₀ ∈ D ∧ γbar ∈ Γ ∧ G x₀ γbar = u₀

/-- Definitional equality for `IsParametricallyDemiclosed`. -/
theorem isParametricallyDemiclosed_def (D : Set X) (Γ : Set ℝ) (G : X → ℝ → X) :
    IsParametricallyDemiclosed D Γ G =
      (D.Nonempty ∧ IsSeqClosed D ∧ Γ.Nonempty ∧
        ∀ (x : ℕ → X) (γ : ℕ → ℝ) (x₀ u₀ : X) (γbar : ℝ),
          (∀ n, x n ∈ D) → (∀ n, γ n ∈ Γ) →
          Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) →
          Tendsto γ atTop (𝓝 γbar) →
          Tendsto (fun n ↦ G (x n) (γ n)) atTop (𝓝 u₀) →
          x₀ ∈ D ∧ γbar ∈ Γ ∧ G x₀ γbar = u₀) :=
  rfl

/-- Characterization of `IsParametricallyDemiclosed`. -/
@[simp, grind =]
theorem isParametricallyDemiclosed_iff {D : Set X} {Γ : Set ℝ} {G : X → ℝ → X} :
    IsParametricallyDemiclosed D Γ G ↔
      D.Nonempty ∧ IsSeqClosed D ∧ Γ.Nonempty ∧
        ∀ (x : ℕ → X) (γ : ℕ → ℝ) (x₀ u₀ : X) (γbar : ℝ),
          (∀ n, x n ∈ D) → (∀ n, γ n ∈ Γ) →
          Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)) →
          Tendsto γ atTop (𝓝 γbar) →
          Tendsto (fun n ↦ G (x n) (γ n)) atTop (𝓝 u₀) →
          x₀ ∈ D ∧ γbar ∈ Γ ∧ G x₀ γbar = u₀ :=
  Iff.rfl

/-- A parametrically demiclosed operator has a nonempty spatial domain `D`. -/
theorem IsParametricallyDemiclosed.nonempty_dom {D : Set X} {Γ : Set ℝ} {G : X → ℝ → X}
    (hG : IsParametricallyDemiclosed D Γ G) : D.Nonempty :=
  hG.1

/-- The spatial domain `D` of a parametrically demiclosed operator is strongly sequentially
closed. -/
theorem IsParametricallyDemiclosed.isSeqClosed {D : Set X} {Γ : Set ℝ} {G : X → ℝ → X}
    (hG : IsParametricallyDemiclosed D Γ G) : IsSeqClosed D :=
  hG.2.1

/-- A parametrically demiclosed operator has a nonempty parameter domain `Γ`. -/
theorem IsParametricallyDemiclosed.nonempty_param {D : Set X} {Γ : Set ℝ} {G : X → ℝ → X}
    (hG : IsParametricallyDemiclosed D Γ G) : Γ.Nonempty :=
  hG.2.2.1

/-- Sequential weak-strong graph closure property for a parametrically demiclosed operator. -/
theorem IsParametricallyDemiclosed.mem_and_apply_eq_of_tendsto
    {D : Set X} {Γ : Set ℝ} {G : X → ℝ → X} (hG : IsParametricallyDemiclosed D Γ G)
    {x : ℕ → X} {γ : ℕ → ℝ} {x₀ u₀ : X} {γbar : ℝ}
    (hx_mem : ∀ n, x n ∈ D) (hγ_mem : ∀ n, γ n ∈ Γ)
    (hx_lim : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)))
    (hγ_lim : Tendsto γ atTop (𝓝 γbar))
    (hu_lim : Tendsto (fun n ↦ G (x n) (γ n)) atTop (𝓝 u₀)) :
    x₀ ∈ D ∧ γbar ∈ Γ ∧ G x₀ γbar = u₀ :=
  hG.2.2.2 x γ x₀ u₀ γbar hx_mem hγ_mem hx_lim hγ_lim hu_lim

end ParametricDemiclosedDefs

section ParametricDemiclosedPrinciple

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Core weak-strong convergence lemma for `Id - T γ` without requiring `IsClosed Γ`: if `D` is
weakly sequentially closed, each `T γ` (`γ ∈ Γ`) is `1`-Lipschitz on `D`, `γ ↦ T γ x` is
continuous on `Γ` for each `x ∈ D`, `x n ∈ D` converges weakly to `x₀`, `γ n ∈ Γ` converges to
`γbar ∈ Γ`, and `x n - T (γ n) (x n) → u₀` strongly, then `x₀ ∈ D` and `x₀ - T γbar x₀ = u₀`. -/
theorem sub_apply_eq_of_tendsto_toWeakSpace_of_tendsto
    {D : Set X} (hD : IsWeaklySeqClosed D) {Γ : Set ℝ} {T : ℝ → X → X}
    (hT_lip : ∀ γ ∈ Γ, LipschitzOnWith 1 (T γ) D)
    (hT_cont : ∀ x ∈ D, ContinuousOn (fun γ ↦ T γ x) Γ)
    {x : ℕ → X} {γ : ℕ → ℝ} {x₀ u₀ : X} {γbar : ℝ}
    (hx_mem : ∀ n, x n ∈ D) (hγ_mem : ∀ n, γ n ∈ Γ)
    (hx_lim : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)))
    (hγ_lim : Tendsto γ atTop (𝓝 γbar)) (hγbar : γbar ∈ Γ)
    (hu_lim : Tendsto (fun n ↦ x n - T (γ n) (x n)) atTop (𝓝 u₀)) :
    x₀ ∈ D ∧ x₀ - T γbar x₀ = u₀ := by
  have hx₀ : x₀ ∈ D := hD x x₀ hx_mem hx_lim
  refine ⟨hx₀, ?_⟩
  by_contra hneq
  set y : X := T γbar x₀ + u₀
  have hy : y ≠ x₀ := fun h ↦ hneq (sub_eq_iff_eq_add'.mpr h.symm)
  have hlt : liminf (fun n ↦ ‖x n - x₀‖) atTop < liminf (fun n ↦ ‖x n - y‖) atTop :=
    liminf_norm_sub_lt_of_tendsto_toWeakSpace hx_lim hy
  obtain ⟨r₂, hr₂_gt, hr₂_lt⟩ := exists_between hlt
  obtain ⟨r₁, hr₁_gt, hr₁_lt⟩ := exists_between hr₂_gt
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_lim.isBounded_range_of_toWeakSpace
  have hbound_x₀ : ∀ n, ‖x n - x₀‖ ≤ C + ‖x₀‖ := fun n ↦
    (norm_sub_le (x n) x₀).trans (add_le_add_left (hC (x n) (Set.mem_range_self n)) _)
  have hcobdd_x₀ : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n - x₀‖) :=
    isCoboundedUnder_ge_of_le atTop hbound_x₀
  have hbdd_y : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖x n - y‖) :=
    isBoundedUnder_of ⟨0, fun _ ↦ norm_nonneg _⟩
  have hfreq_x₀ : ∃ᶠ n in atTop, ‖x n - x₀‖ < r₁ :=
    frequently_lt_of_liminf_lt hcobdd_x₀ hr₁_gt
  have hev_y : ∀ᶠ n in atTop, r₂ < ‖x n - y‖ :=
    eventually_lt_of_lt_liminf hr₂_lt hbdd_y
  have he₁ : Tendsto (fun n ↦ ‖(x n - T (γ n) (x n)) - u₀‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu_lim.sub_const u₀).norm
  have hγ_within : Tendsto γ atTop (𝓝[Γ] γbar) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ_lim (Eventually.of_forall hγ_mem)
  have hT_tend : Tendsto (fun n ↦ T (γ n) x₀) atTop (𝓝 (T γbar x₀)) :=
    ((hT_cont x₀ hx₀).continuousWithinAt hγbar).tendsto.comp hγ_within
  have he₂ : Tendsto (fun n ↦ ‖T (γ n) x₀ - T γbar x₀‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hT_tend.sub_const (T γbar x₀)).norm
  have herr :
      Tendsto (fun n ↦ ‖(x n - T (γ n) (x n)) - u₀‖ + ‖T (γ n) x₀ - T γbar x₀‖)
        atTop (𝓝 0) := by
    simpa only [add_zero] using he₁.add he₂
  have hev_err : ∀ᶠ n in atTop,
      ‖(x n - T (γ n) (x n)) - u₀‖ + ‖T (γ n) x₀ - T γbar x₀‖ < r₂ - r₁ :=
    (tendsto_order.mp herr).2 (r₂ - r₁) (sub_pos.mpr hr₁_lt)
  obtain ⟨n, hn_x₀, hn_y, hn_err⟩ := (hfreq_x₀.and_eventually (hev_y.and hev_err)).exists
  have hT_dist : ‖T (γ n) (x n) - T (γ n) x₀‖ ≤ ‖x n - x₀‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul] using
      (hT_lip (γ n) (hγ_mem n)).dist_le_mul (x n) (hx_mem n) x₀ hx₀
  have hid : x n - y =
      (T (γ n) (x n) - T (γ n) x₀) +
        (((x n - T (γ n) (x n)) - u₀) + (T (γ n) x₀ - T γbar x₀)) := by
    dsimp only [y]
    abel
  have htri : ‖x n - y‖ ≤
      ‖T (γ n) (x n) - T (γ n) x₀‖ +
        (‖(x n - T (γ n) (x n)) - u₀‖ + ‖T (γ n) x₀ - T γbar x₀‖) := by
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  linarith

/-- Fixed-point specialization of `sub_apply_eq_of_tendsto_toWeakSpace_of_tendsto`: when the
residual `x n - T (γ n) (x n)` converges strongly to `0` and `γ n → γbar ∈ Γ`, the weak limit
`x₀` satisfies `x₀ ∈ D` and `Function.IsFixedPt (T γbar) x₀`. -/
theorem isFixedPt_of_tendsto_toWeakSpace_of_tendsto
    {D : Set X} (hD : IsWeaklySeqClosed D) {Γ : Set ℝ} {T : ℝ → X → X}
    (hT_lip : ∀ γ ∈ Γ, LipschitzOnWith 1 (T γ) D)
    (hT_cont : ∀ x ∈ D, ContinuousOn (fun γ ↦ T γ x) Γ)
    {x : ℕ → X} {γ : ℕ → ℝ} {x₀ : X} {γbar : ℝ}
    (hx_mem : ∀ n, x n ∈ D) (hγ_mem : ∀ n, γ n ∈ Γ)
    (hx_lim : Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 (toWeakSpace ℝ X x₀)))
    (hγ_lim : Tendsto γ atTop (𝓝 γbar)) (hγbar : γbar ∈ Γ)
    (hu_lim : Tendsto (fun n ↦ x n - T (γ n) (x n)) atTop (𝓝 0)) :
    x₀ ∈ D ∧ Function.IsFixedPt (T γbar) x₀ := by
  obtain ⟨hx₀, heq⟩ := sub_apply_eq_of_tendsto_toWeakSpace_of_tendsto hD hT_lip hT_cont
    hx_mem hγ_mem hx_lim hγ_lim hγbar hu_lim
  exact ⟨hx₀, (sub_eq_zero.mp heq).symm⟩

/-- Parametric demiclosedness principle: if `D ⊆ X` is nonempty and weakly sequentially closed,
`Γ ⊆ ℝ` is nonempty and closed, each `T γ` (`γ ∈ Γ`) is `1`-Lipschitz on `D`, and `γ ↦ T γ x`
is strongly continuous on `Γ` for each `x ∈ D`, then `(x, γ) ↦ x - T γ x` is parametrically
demiclosed on `D × Γ`. -/
theorem isParametricallyDemiclosed_sub
    {D : Set X} (hD_ne : D.Nonempty) (hD_cl : IsWeaklySeqClosed D)
    {Γ : Set ℝ} (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    {T : ℝ → X → X} (hT_lip : ∀ γ ∈ Γ, LipschitzOnWith 1 (T γ) D)
    (hT_cont : ∀ x ∈ D, ContinuousOn (fun γ ↦ T γ x) Γ) :
    IsParametricallyDemiclosed D Γ (fun x γ ↦ x - T γ x) := by
  refine ⟨hD_ne, hD_cl.isSeqClosed, hΓ_ne, fun x γ x₀ u₀ γbar hx hγ hx_lim hγ_lim hu_lim ↦ ?_⟩
  have hγbar : γbar ∈ Γ := hΓ_cl.mem_of_tendsto hγ_lim (Eventually.of_forall hγ)
  obtain ⟨hx₀, heq⟩ := sub_apply_eq_of_tendsto_toWeakSpace_of_tendsto hD_cl hT_lip hT_cont
    hx hγ hx_lim hγ_lim hγbar hu_lim
  exact ⟨hx₀, hγbar, heq⟩

/-- Full-space specialization of the parametric demiclosedness principle for a family of globally
`1`-Lipschitz operators on a nonempty real inner product space. -/
theorem isParametricallyDemiclosed_sub_univ [Nonempty X]
    {Γ : Set ℝ} (hΓ_ne : Γ.Nonempty) (hΓ_cl : IsClosed Γ)
    {T : ℝ → X → X} (hT_lip : ∀ γ ∈ Γ, LipschitzWith 1 (T γ))
    (hT_cont : ∀ x : X, ContinuousOn (fun γ ↦ T γ x) Γ) :
    IsParametricallyDemiclosed Set.univ Γ (fun x γ ↦ x - T γ x) :=
  isParametricallyDemiclosed_sub Set.univ_nonempty isWeaklySeqClosed_univ hΓ_ne hΓ_cl
    (fun γ hγ ↦ (hT_lip γ hγ).lipschitzOnWith) (fun x _ ↦ hT_cont x)

/-- When `D ⊆ X` is weakly sequentially closed and `Γ = {γ₀}` is a singleton, parametric
demiclosedness of `G` on `D × {γ₀}` coincides with standard demiclosedness of `x ↦ G x γ₀` on `D`.
-/
theorem isParametricallyDemiclosed_singleton_iff
    {D : Set X} (hD_cl : IsWeaklySeqClosed D) {γ₀ : ℝ} {G : X → ℝ → X} :
    IsParametricallyDemiclosed D {γ₀} G ↔ IsDemiclosed D (fun x ↦ G x γ₀) := by
  constructor
  · rintro ⟨hD_ne, -, -, h⟩
    refine ⟨hD_ne, hD_cl, fun x x₀ u₀ hx hx_lim hu_lim ↦ ?_⟩
    exact (h x (fun _ ↦ γ₀) x₀ u₀ γ₀ hx (fun _ ↦ Set.mem_singleton γ₀) hx_lim
      tendsto_const_nhds hu_lim).2.2
  · rintro ⟨hD_ne, hD_wcl, h⟩
    refine ⟨hD_ne, hD_wcl.isSeqClosed, Set.singleton_nonempty γ₀,
      fun x γ x₀ u₀ γbar hx hγ hx_lim hγ_lim hu_lim ↦ ?_⟩
    have hγ_eq : ∀ n, γ n = γ₀ := fun n ↦ Set.mem_singleton_iff.mp (hγ n)
    have hγbar : γbar = γ₀ :=
      tendsto_nhds_unique hγ_lim (tendsto_const_nhds.congr fun n ↦ (hγ_eq n).symm)
    have hu_lim' : Tendsto (fun n ↦ G (x n) γ₀) atTop (𝓝 u₀) :=
      hu_lim.congr fun n ↦ by rw [hγ_eq n]
    refine ⟨hD_wcl x x₀ hx hx_lim, hγbar ▸ Set.mem_singleton γ₀, ?_⟩
    rw [hγbar]
    exact h x x₀ u₀ hx hx_lim hu_lim'

/-- Browder's demiclosedness principle on a nonempty weakly sequentially closed subset `D ⊆ X`: if
`T : X → X` is `1`-Lipschitz on `D`, then `Id - T` is demiclosed on `D`. -/
theorem isDemiclosed_sub_of_lipschitzOnWith
    {D : Set X} (hD_ne : D.Nonempty) (hD_cl : IsWeaklySeqClosed D)
    {T : X → X} (hT : LipschitzOnWith 1 T D) :
    IsDemiclosed D (fun x ↦ x - T x) := by
  refine (isParametricallyDemiclosed_singleton_iff hD_cl (γ₀ := (0 : ℝ))
    (G := fun x _ ↦ x - T x)).mp ?_
  exact isParametricallyDemiclosed_sub hD_ne hD_cl (Set.singleton_nonempty 0)
    isClosed_singleton (fun _ _ ↦ hT) fun x _ ↦ continuousOn_const

/-- Set-valued graph version of Browder's demiclosedness principle in terms of `IsSetDemiclosed`.
-/
theorem isSetDemiclosed_sub_of_lipschitzOnWith
    {D : Set X} (hD_ne : D.Nonempty) (hD_cl : IsWeaklySeqClosed D)
    {T : X → X} (hT : LipschitzOnWith 1 T D) :
    IsSetDemiclosed D (MonotoneOperator.ofFun (fun x ↦ x - T x)) :=
  isDemiclosed_iff_isSetDemiclosed_ofFun.mp
    (isDemiclosed_sub_of_lipschitzOnWith hD_ne hD_cl hT)

end ParametricDemiclosedPrinciple

section Witnesses

private lemma lipschitzOnWith_real_inv_one_add {γ : ℝ} (hγ : γ ∈ Set.Ici (0 : ℝ)) :
    LipschitzOnWith 1 (fun x : ℝ ↦ (1 + γ)⁻¹ * x) Set.univ := by
  have h1γ : (1 : ℝ) ≤ 1 + γ := le_add_of_nonneg_right (Set.mem_Ici.mp hγ)
  have hpos : 0 < 1 + γ := lt_of_lt_of_le zero_lt_one h1γ
  have hle : (1 + γ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1γ
  refine (LipschitzWith.mk_one fun x y ↦ ?_).lipschitzOnWith
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
  exact mul_le_of_le_one_left (abs_nonneg _) hle

private lemma continuousOn_real_inv_one_add (x : ℝ) :
    ContinuousOn (fun γ : ℝ ↦ (1 + γ)⁻¹ * x) (Set.Ici 0) := by
  have hinv : ContinuousOn (fun γ : ℝ ↦ (1 + γ)⁻¹) (Set.Ici 0) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun γ hγ ↦ by
      change (1 : ℝ) + γ ≠ 0
      linarith [Set.mem_Ici.mp hγ]
  exact hinv.mul continuousOn_const

/-- Non-vacuity check on `X = ℝ`: for `D = Set.univ`, `Γ = Set.Ici 0`, and the resolvent family
`T γ x = (1 + γ)⁻¹ * x` of `Id`, all hypotheses of `isParametricallyDemiclosed_sub` are jointly
satisfied and yield parametric demiclosedness. -/
theorem isParametricallyDemiclosed_real_inv_one_add :
    IsParametricallyDemiclosed (Set.univ : Set ℝ) (Set.Ici (0 : ℝ))
      (fun x γ ↦ x - (1 + γ)⁻¹ * x) :=
  isParametricallyDemiclosed_sub Set.univ_nonempty isWeaklySeqClosed_univ
    ⟨0, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici
    (fun _ hγ ↦ lipschitzOnWith_real_inv_one_add hγ)
    (fun x _ ↦ continuousOn_real_inv_one_add x)

/-- Sharpness check for `IsClosed Γ` in `isParametricallyDemiclosed_sub`: on the non-closed
parameter domain `Γ = Set.Ioo 0 1`, the same nonexpansive continuous family
`T γ x = (1 + γ)⁻¹ * x` fails `IsParametricallyDemiclosed` along `x n = 1`, `γ n = (n + 2)⁻¹ → 0`.
-/
theorem not_isParametricallyDemiclosed_Ioo :
    ¬ IsParametricallyDemiclosed (Set.univ : Set ℝ) (Set.Ioo (0 : ℝ) 1)
      (fun x γ ↦ x - (1 + γ)⁻¹ * x) := by
  intro h
  let γ : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 2)
  have hγ_mem : ∀ n, γ n ∈ Set.Ioo (0 : ℝ) 1 := fun n ↦ by
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    exact ⟨one_div_pos.mpr hpos, (div_lt_one hpos).mpr hn2⟩
  have hγ_lim : Tendsto γ atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hadd
  have hu_lim : Tendsto (fun n ↦ (1 : ℝ) - (1 + γ n)⁻¹ * 1) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (1 : ℝ) - (1 + γ n)⁻¹ * 1) atTop (𝓝 (1 - (1 + 0)⁻¹ * 1)) :=
      tendsto_const_nhds.sub (((tendsto_const_nhds.add hγ_lim).inv₀ (by norm_num)).mul
        tendsto_const_nhds)
    simpa only [add_zero, inv_one, mul_one, sub_self] using h1
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    (h.mem_and_apply_eq_of_tendsto (fun _ ↦ Set.mem_univ (1 : ℝ)) hγ_mem
      tendsto_const_nhds hγ_lim hu_lim).2.1
  exact lt_irrefl (0 : ℝ) h0_mem.1

end Witnesses

end Papers.arxiv_2507_07428
