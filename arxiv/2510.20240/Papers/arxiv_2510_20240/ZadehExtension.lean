module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.UnitInterval
public import Papers.arxiv_2510_20240.Hyperspace

/-!
# Zadeh Extension, Time-Change Action, Endographs, Sendographs, and Fuzzy Metrics

This module develops the Zadeh extension $\widehat{f} : \mathcal{F}(X) \to \mathcal{F}(Y)$, the
strictly increasing unit-interval time-change action, endographs and sendographs, and the four
fuzzy hyperspace distance functions ($d_\infty$, $d_0$, $d_S$, $d_E$) from Section 2.2 of
*Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni López-Martínez
(`arXiv:2510.20240v2`).

## Main declarations

- `zadehRaw`, `le_zadehRaw_apply`, `zadehMap`, `levelSet_zadehMap`, `iterate_zadehMap`,
  `iterate_zadehMap_apply_of_injective`, `zadehMap_charFuzzy`, `zadehMap_stepFuzzy`
- `exists_strictMono_homeomorph_unitInterval_iff`, `NormalFuzzySet.compTimeChange`,
  `levelSet_compTimeChange`, `zadehMap_compTimeChange`, `sSup_range_abs_sub_eq_timeChangeDist`
- `NormalFuzzySet.endograph`, `NormalFuzzySet.sendograph`, `mem_endograph_iff_of_pos`,
  `mem_sendograph_iff_of_pos`, `distSup`, `distSkorokhod`, `distSendograph`, `distEndograph`,
  `distSendograph_le_iff`, `distEndograph_le_iff`

## Source correspondence

`arXiv:2510.20240v2` (`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`),
Section 2, Subsection 2.2 (lines 386–422), and Section 3 line 908:
- `\label{Pro:fuz{f}}`: `zadehRaw`, `zadehMap`, `levelSet_zadehMap`, `zadehMap_id`,
  `zadehMap_comp`, `iterate_zadehMap`, `levelSet_iterate_zadehMap`, `zadehMap_charFuzzy`,
  `iterate_zadehMap_charFuzzy`, `zadehMap_stepFuzzy`, `iterate_zadehMap_stepFuzzy`
- `\label{eq:1-to-1}`: `zadehMap_apply_of_injective`, `iterate_zadehMap_apply_of_injective`
- Section 2.2 lines 403–422: `NormalFuzzySet.compTimeChange`, `NormalFuzzySet.endograph`,
  `NormalFuzzySet.sendograph`, `distSup`, `distSkorokhod`, `distSendograph`, `distEndograph`,
  `distSendograph_le_iff`, `distEndograph_le_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

section ZadehExtension

section RawZadeh

/-- Pointwise Zadeh extension of a real-valued membership function `u : X → ℝ` along `f : X → Y`,
equal to `sSup (u '' (f ⁻¹' {y}))` when the fiber `f ⁻¹' {y}` is nonempty and `0` otherwise. -/
noncomputable def zadehRaw {X Y : Type*} (f : X → Y) (u : X → ℝ) (y : Y) : ℝ :=
  by classical exact if (f ⁻¹' {y}).Nonempty then sSup (u '' (f ⁻¹' {y})) else 0

/-- Definitional unfolding of `zadehRaw`. -/
lemma zadehRaw_def {X Y : Type*} (f : X → Y) (u : X → ℝ) (y : Y) :
    zadehRaw f u y =
      by classical exact if (f ⁻¹' {y}).Nonempty then sSup (u '' (f ⁻¹' {y})) else 0 := rfl

/-- Evaluation of `zadehRaw` on a nonempty fiber `f ⁻¹' {y}`. -/
lemma zadehRaw_of_nonempty {X Y : Type*} {f : X → Y} {u : X → ℝ} {y : Y}
    (h : (f ⁻¹' {y}).Nonempty) : zadehRaw f u y = sSup (u '' (f ⁻¹' {y})) := by simp [zadehRaw, h]

/-- Evaluation of `zadehRaw` when the fiber `f ⁻¹' {y}` is empty. -/
lemma zadehRaw_of_eq_empty {X Y : Type*} {f : X → Y} {u : X → ℝ} {y : Y} (h : f ⁻¹' {y} = ∅) :
    zadehRaw f u y = 0 := by simp [zadehRaw, h]

private lemma zadehRaw_of_not_nonempty {X Y : Type*} {f : X → Y} {u : X → ℝ} {y : Y}
    (h : ¬ (f ⁻¹' {y}).Nonempty) : zadehRaw f u y = 0 := by simp [zadehRaw, h]

private lemma zadehRaw_apply_of_injective {X Y : Type*} {f : X → Y} (hf : Function.Injective f)
    (u : X → ℝ) (x : X) : zadehRaw f u (f x) = u x := by
  have hpre : f ⁻¹' {f x} = {x} := by ext z; simp [hf.eq_iff]
  rw [zadehRaw_of_nonempty ⟨x, rfl⟩, hpre, Set.image_singleton, csSup_singleton]

end RawZadeh

section ZadehRawBounds
variable {X Y : Type*} [TopologicalSpace X]

private lemma bddAbove_image_preimage (f : X → Y) (u : NormalFuzzySet X) (y : Y) :
    BddAbove (u '' (f ⁻¹' {y})) := ⟨1, by rintro _ ⟨x, -, rfl⟩; exact u.le_one x⟩

/-- Lower bound `u x ≤ zadehRaw f u (f x)` on fiber values of a normal fuzzy set. -/
lemma le_zadehRaw_apply (f : X → Y) (u : NormalFuzzySet X) (x : X) :
    u x ≤ zadehRaw f u (f x) :=
  (zadehRaw_of_nonempty ⟨x, rfl⟩).symm ▸ le_csSup (bddAbove_image_preimage f u (f x)) ⟨x, rfl, rfl⟩

/-- Nonnegativity of `zadehRaw f u` for `u : NormalFuzzySet X`. -/
lemma zadehRaw_nonneg (f : X → Y) (u : NormalFuzzySet X) (y : Y) : 0 ≤ zadehRaw f u y := by
  by_cases hne : (f ⁻¹' {y}).Nonempty
  · rcases hne with ⟨x, hx⟩
    exact (u.nonneg x).trans ((zadehRaw_of_nonempty ⟨x, hx⟩).symm ▸
      le_csSup (bddAbove_image_preimage f u y) ⟨x, hx, rfl⟩)
  · rw [zadehRaw_of_not_nonempty hne]

/-- Upper bound `zadehRaw f u y ≤ 1` for `u : NormalFuzzySet X`. -/
lemma zadehRaw_le_one (f : X → Y) (u : NormalFuzzySet X) (y : Y) : zadehRaw f u y ≤ 1 := by
  by_cases hne : (f ⁻¹' {y}).Nonempty
  · rw [zadehRaw_of_nonempty hne]
    exact csSup_le (hne.image u) (by rintro _ ⟨x, -, rfl⟩; exact u.le_one x)
  · rw [zadehRaw_of_not_nonempty hne]; exact zero_le_one

private lemma support_zadehRaw_eq_image (f : X → Y) (u : NormalFuzzySet X) :
    {y : Y | 0 < zadehRaw f u y} = f '' {x : X | 0 < u x} := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hfx⟩ ↦ hfx ▸ hx.trans_le (le_zadehRaw_apply f u x)⟩
  by_cases hne : (f ⁻¹' {y}).Nonempty
  · rw [zadehRaw_of_nonempty hne] at hy
    obtain ⟨_, ⟨x, hfx, rfl⟩, hux⟩ := exists_lt_of_lt_csSup (hne.image u) hy
    exact ⟨x, hux, hfx⟩
  · rw [zadehRaw_of_not_nonempty hne] at hy; exact (lt_irrefl 0 hy).elim

end ZadehRawBounds

section TopologicalZadeh
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private lemma superlevel_zadehRaw_eq_image [T2Space Y] (f : C(X, Y)) (u : NormalFuzzySet X)
    {c : ℝ} (hc : 0 < c) :
    {y : Y | c ≤ zadehRaw f u y} = f '' {x : X | c ≤ u x} := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx, hfx⟩ ↦ hfx ▸ hx.trans (le_zadehRaw_apply f u x)⟩
  have hy_pos : 0 < zadehRaw f u y := hc.trans_le hy
  by_cases hne : (f ⁻¹' {y}).Nonempty
  · rw [zadehRaw_of_nonempty hne] at hy
    let K : Set X := (u.levelSet 0 : Set X) ∩ f ⁻¹' {y}
    have hK_comp : IsCompact K :=
      (u.levelSet 0).isCompact.inter_right (isClosed_singleton.preimage f.continuous)
    have hK_ne : K.Nonempty := by
      obtain ⟨_, ⟨z, hfz, rfl⟩, hcz⟩ :=
        exists_lt_of_lt_csSup (hne.image u) ((half_lt_self hc).trans_le hy)
      exact ⟨z, u.coe_levelSet_zero.symm ▸ subset_closure ((half_pos hc).trans hcz), hfz⟩
    obtain ⟨x₀, hx₀K, hx₀max⟩ :=
      (u.upperSemicontinuous.upperSemicontinuousOn K).exists_isMaxOn hK_ne hK_comp
    have hsup_le : sSup (u '' (f ⁻¹' {y})) ≤ u x₀ := csSup_le (hne.image u) (by
      rintro _ ⟨x, hfx, rfl⟩
      by_cases hux : 0 < u x
      · exact hx₀max ⟨u.coe_levelSet_zero.symm ▸ subset_closure hux, hfx⟩
      · exact (not_lt.mp hux).trans (u.nonneg x₀))
    exact ⟨x₀, hy.trans hsup_le, hx₀K.2⟩
  · rw [zadehRaw_of_not_nonempty hne] at hy_pos; exact (lt_irrefl 0 hy_pos).elim

private lemma closure_support_zadehRaw_eq_image [T2Space Y] (f : C(X, Y)) (u : NormalFuzzySet X) :
    closure {y : Y | 0 < zadehRaw f u y} = f '' (u.levelSet 0 : Set X) := by
  rw [support_zadehRaw_eq_image]
  have hcomp : IsCompact (f '' (u.levelSet 0 : Set X)) :=
    (u.levelSet 0).isCompact.image f.continuous
  exact Set.Subset.antisymm
    (hcomp.isClosed.closure_subset_iff.mpr (Set.image_mono (u.coe_levelSet_zero ▸ subset_closure)))
    (u.coe_levelSet_zero ▸ image_closure_subset_closure_image f.continuous)

/-- The Zadeh extension $\widehat{f}(u) \in \mathcal{F}(Y)$ of `u : NormalFuzzySet X` along
`f : C(X, Y)` into a Hausdorff space `Y`. -/
noncomputable def zadehMap [T2Space Y] (f : C(X, Y)) (u : NormalFuzzySet X) :
    NormalFuzzySet Y where
  toFun := zadehRaw f u
  nonneg := zadehRaw_nonneg f u
  le_one := zadehRaw_le_one f u
  upperSemicontinuous := by
    rw [upperSemicontinuous_iff_isClosed_preimage]; intro c
    by_cases hc : 0 < c
    · change IsClosed {y : Y | c ≤ zadehRaw f u y}
      rw [superlevel_zadehRaw_eq_image f u hc]
      have hsub : {x : X | c ≤ u x} ⊆ (u.levelSet 0 : Set X) :=
        u.coe_levelSet_zero ▸ fun _ hx ↦ subset_closure (hc.trans_le hx)
      exact (((u.levelSet 0).isCompact.of_isClosed_subset
        (u.isClosed_superlevel c) hsub).image f.continuous).isClosed
    · have huniv : zadehRaw f u ⁻¹' Set.Ici c = Set.univ :=
        Set.eq_univ_of_forall fun y ↦ (not_lt.mp hc).trans (zadehRaw_nonneg f u y)
      rw [huniv]; exact isClosed_univ
  isCompact_closure_support := by
    rw [closure_support_zadehRaw_eq_image f u]
    exact (u.levelSet 0).isCompact.image f.continuous
  exists_eq_one := by
    rcases u.exists_eq_one with ⟨x₁, hx₁⟩
    exact ⟨f x₁, le_antisymm (zadehRaw_le_one f u (f x₁)) (hx₁ ▸ le_zadehRaw_apply f u x₁)⟩

@[simp, grind =] lemma zadehMap_apply [T2Space Y] (f : C(X, Y)) (u : NormalFuzzySet X) (y : Y) :
    zadehMap f u y = zadehRaw f u y := rfl

/-- When `f : C(X, Y)` is injective, `zadehMap f u (f x) = u x` for all `x : X`. -/
theorem zadehMap_apply_of_injective [T2Space Y] {f : C(X, Y)} (hf : Function.Injective f)
    (u : NormalFuzzySet X) (x : X) : zadehMap f u (f x) = u x :=
  zadehRaw_apply_of_injective hf u x

/-- Commutation of the Zadeh extension with all $\alpha$-level sets (including $\alpha = 0$). -/
@[simp, grind =] theorem levelSet_zadehMap [T2Space Y] (f : C(X, Y)) (u : NormalFuzzySet X)
    (α : unitInterval) : (zadehMap f u).levelSet α = hyperMap f (u.levelSet α) := by
  ext y; rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with h0 | hpos
  · subst h0; rw [(zadehMap f u).coe_levelSet_zero, coe_hyperMap_apply]
    exact Set.ext_iff.mp (closure_support_zadehRaw_eq_image f u) y
  · rw [(zadehMap f u).coe_levelSet_of_pos hpos, coe_hyperMap_apply, u.coe_levelSet_of_pos hpos]
    exact Set.ext_iff.mp (superlevel_zadehRaw_eq_image f u (show (0 : ℝ) < α from hpos)) y

/-- Identity law for `zadehMap` on a Hausdorff space `X`. -/
@[simp, grind =] theorem zadehMap_id [T2Space X] (u : NormalFuzzySet X) :
    zadehMap (ContinuousMap.id X) u = u := by
  rw [NormalFuzzySet.ext_levelSet_iff]; intro α; simp

/-- Composition functoriality of `zadehMap` along continuous maps between Hausdorff spaces. -/
theorem zadehMap_comp [T2Space Y] [T2Space Z] (g : C(Y, Z)) (f : C(X, Y)) (u : NormalFuzzySet X) :
    zadehMap (g.comp f) u = zadehMap g (zadehMap f u) := by
  rw [NormalFuzzySet.ext_levelSet_iff]; intro α; simp [hyperMap_comp]

/-- The `n`-th iterate of `zadehMap f` coincides with the Zadeh extension of `f^[n]`. -/
theorem iterate_zadehMap [T2Space X] (f : C(X, X)) (n : ℕ) (u : NormalFuzzySet X) :
    (zadehMap f)^[n] u = zadehMap ⟨(⇑f)^[n], f.continuous.iterate n⟩ u := by
  induction n with
  | zero => exact (zadehMap_id u).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, ← zadehMap_comp]
    congr 1; ext x; exact (Function.iterate_succ_apply' (⇑f) n x).symm

/-- When `f : C(X, X)` is injective on a Hausdorff space `X`, iterating `zadehMap f` preserves
membership along forward iterates: `((zadehMap f)^[n] u) (f^[n] x) = u x`. -/
theorem iterate_zadehMap_apply_of_injective [T2Space X] {f : C(X, X)} (hf : Function.Injective f)
    (n : ℕ) (u : NormalFuzzySet X) (x : X) :
    ((zadehMap f)^[n] u) ((⇑f)^[n] x) = u x := by
  rw [iterate_zadehMap]; exact zadehMap_apply_of_injective (hf.iterate n) u x

/-- Commutation of iterated Zadeh extensions with $\alpha$-level sets. -/
@[simp, grind =] theorem levelSet_iterate_zadehMap [T2Space X] (f : C(X, X)) (n : ℕ)
    (u : NormalFuzzySet X) (α : unitInterval) :
    ((zadehMap f)^[n] u).levelSet α = (⇑(hyperMap f))^[n] (u.levelSet α) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', levelSet_zadehMap, ih]

end TopologicalZadeh

section CrispZadeh
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The Zadeh extension maps `charFuzzy K` to `charFuzzy (hyperMap f K)`. -/
@[simp, grind =] theorem zadehMap_charFuzzy (f : C(X, Y)) (K : NonemptyCompacts X) :
    zadehMap f (charFuzzy K) = charFuzzy (hyperMap f K) := by
  rw [NormalFuzzySet.ext_levelSet_iff]; intro α; simp

/-- Iterating `zadehMap f` on `charFuzzy K` gives `charFuzzy ((hyperMap f)^[n] K)`. -/
@[simp, grind =] theorem iterate_zadehMap_charFuzzy (f : C(X, X)) (n : ℕ)
    (K : NonemptyCompacts X) :
    (zadehMap f)^[n] (charFuzzy K) = charFuzzy ((⇑(hyperMap f))^[n] K) := by
  rw [NormalFuzzySet.ext_levelSet_iff]; intro α; simp

/-- Action of `zadehMap f` on a piecewise-constant normal fuzzy set `stepFuzzy K α hα`. -/
theorem zadehMap_stepFuzzy {N : ℕ} (f : C(X, Y)) (K : Fin (N + 1) → NonemptyCompacts X)
    (α : Fin (N + 1) → unitInterval) (hα : α (Fin.last N) = 1) :
    zadehMap f (stepFuzzy K α hα) = stepFuzzy (fun l ↦ hyperMap f (K l)) α hα := by
  rw [NormalFuzzySet.ext_levelSet_iff]; intro β
  ext y; rcases eq_or_lt_of_le (unitInterval.nonneg' (t := β)) with h0 | hpos
  · subst h0; rw [levelSet_zadehMap, coe_hyperMap_apply, coe_levelSet_stepFuzzy_zero,
      coe_levelSet_stepFuzzy_zero, Set.image_iUnion₂]; rfl
  · rw [levelSet_zadehMap, coe_hyperMap_apply, coe_levelSet_stepFuzzy_of_pos _ _ _ hpos,
      coe_levelSet_stepFuzzy_of_pos _ _ _ hpos, Set.image_iUnion₂]; rfl

/-- Iterated action of `zadehMap f` on `stepFuzzy K α hα`. -/
theorem iterate_zadehMap_stepFuzzy {N : ℕ} (f : C(X, X)) (n : ℕ)
    (K : Fin (N + 1) → NonemptyCompacts X) (α : Fin (N + 1) → unitInterval)
    (hα : α (Fin.last N) = 1) :
    (zadehMap f)^[n] (stepFuzzy K α hα) =
      stepFuzzy (fun l ↦ (⇑(hyperMap f))^[n] (K l)) α hα := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, zadehMap_stepFuzzy]
    simp only [Function.iterate_succ_apply']

end CrispZadeh

end ZadehExtension

section TimeChangeAction

/-- Equivalence between existentials over strictly increasing homeomorphisms of `unitInterval` and
existentials over `ProbabilityTheory.TimeChange01`. -/
theorem exists_strictMono_homeomorph_unitInterval_iff {P : (unitInterval → unitInterval) → Prop} :
    (∃ ξ : unitInterval ≃ₜ unitInterval, StrictMono ξ ∧ P ξ) ↔
      ∃ ξ : ProbabilityTheory.TimeChange01, P ξ :=
  ⟨fun ⟨ξ, hmono, hP⟩ ↦ ⟨⟨ξ, hmono⟩, hP⟩, fun ⟨ξ, hP⟩ ↦ ⟨ξ.toHomeomorph, ξ.strictMono, hP⟩⟩

section TopologicalTimeChange
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma inv_le_iff_le_timeChange01 (ξ : ProbabilityTheory.TimeChange01)
    {α β : unitInterval} : ξ⁻¹ α ≤ β ↔ α ≤ ξ β :=
  ⟨fun h ↦ (ξ.apply_inv_apply α).symm.trans_le (ξ.monotone h),
   fun h ↦ (ξ⁻¹.monotone h).trans_eq (ξ.inv_apply_apply β)⟩

private lemma pos_timeChange01_iff (ξ : ProbabilityTheory.TimeChange01) {α : unitInterval} :
    0 < ξ α ↔ 0 < α :=
  ⟨fun h ↦ by simpa using ξ⁻¹.strictMono h, fun h ↦ (ξ.map_zero).symm.trans_lt (ξ.strictMono h)⟩

/-- Post-composition $\xi \circ v \in \mathcal{F}(X)$ of `v` with `ξ : TimeChange01`. -/
noncomputable def NormalFuzzySet.compTimeChange (ξ : ProbabilityTheory.TimeChange01)
    (v : NormalFuzzySet X) : NormalFuzzySet X where
  toFun x := (ξ (v.toUnitInterval x) : ℝ)
  nonneg x := (ξ (v.toUnitInterval x)).2.1
  le_one x := (ξ (v.toUnitInterval x)).2.2
  upperSemicontinuous := by
    rw [upperSemicontinuous_iff_isClosed_preimage]; intro c
    by_cases hc0 : 0 < c
    · by_cases hc1 : c ≤ 1
      · let α : unitInterval := ⟨c, hc0.le, hc1⟩
        have heq : (fun x : X ↦ (ξ (v.toUnitInterval x) : ℝ)) ⁻¹' Set.Ici c =
            {x : X | (ξ⁻¹ α : ℝ) ≤ v x} := by
          ext x; change α ≤ ξ (v.toUnitInterval x) ↔ ξ⁻¹ α ≤ v.toUnitInterval x
          exact (inv_le_iff_le_timeChange01 ξ).symm
        rw [heq]; exact v.isClosed_superlevel (ξ⁻¹ α : ℝ)
      · have hempty : (fun x : X ↦ (ξ (v.toUnitInterval x) : ℝ)) ⁻¹' Set.Ici c = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx ↦
            (not_le.mp hc1).not_ge ((Set.mem_Ici.mp hx).trans (ξ (v.toUnitInterval x)).2.2)
        rw [hempty]; exact isClosed_empty
    · have huniv : (fun x : X ↦ (ξ (v.toUnitInterval x) : ℝ)) ⁻¹' Set.Ici c = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ (not_lt.mp hc0).trans (ξ (v.toUnitInterval x)).2.1
      rw [huniv]; exact isClosed_univ
  isCompact_closure_support := by
    have hsupp : {x : X | 0 < (ξ (v.toUnitInterval x) : ℝ)} = {x : X | 0 < v x} := by
      ext x; change (0 : unitInterval) < ξ (v.toUnitInterval x) ↔ 0 < v x
      rw [pos_timeChange01_iff]; rfl
    rw [hsupp]; exact v.isCompact_closure_support
  exists_eq_one := by
    rcases v.exists_eq_one with ⟨x₁, hx₁⟩
    exact ⟨x₁, by rw [show v.toUnitInterval x₁ = 1 from Subtype.ext hx₁, ξ.map_one]; rfl⟩

@[simp, grind =] lemma compTimeChange_apply (ξ : ProbabilityTheory.TimeChange01)
    (v : NormalFuzzySet X) (x : X) : v.compTimeChange ξ x = (ξ (v.toUnitInterval x) : ℝ) := rfl

@[simp, grind =] lemma toUnitInterval_compTimeChange (ξ : ProbabilityTheory.TimeChange01)
    (v : NormalFuzzySet X) (x : X) :
    (v.compTimeChange ξ).toUnitInterval x = ξ (v.toUnitInterval x) := rfl

/-- Level sets of a time-changed normal fuzzy set:
`(v.compTimeChange ξ).levelSet α = v.levelSet (ξ⁻¹ α)` for every `α : unitInterval`. -/
@[simp, grind =] theorem levelSet_compTimeChange (ξ : ProbabilityTheory.TimeChange01)
    (v : NormalFuzzySet X) (α : unitInterval) :
    (v.compTimeChange ξ).levelSet α = v.levelSet (ξ⁻¹ α) := by
  ext x; rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with h0 | hpos
  · subst h0; rw [ξ⁻¹.map_zero, (v.compTimeChange ξ).coe_levelSet_zero, v.coe_levelSet_zero]
    have hsupp : {z : X | 0 < v.compTimeChange ξ z} = {z : X | 0 < v z} := by
      ext z; change (0 : unitInterval) < ξ (v.toUnitInterval z) ↔ 0 < v z
      rw [pos_timeChange01_iff]; rfl
    rw [hsupp]
  · have hpos' : 0 < ξ⁻¹ α := (pos_timeChange01_iff ξ⁻¹).mpr hpos
    change x ∈ (v.compTimeChange ξ).levelSet α ↔ x ∈ v.levelSet (ξ⁻¹ α)
    rw [(v.compTimeChange ξ).mem_levelSet_iff_of_pos hpos, v.mem_levelSet_iff_of_pos hpos',
      compTimeChange_apply]
    exact (inv_le_iff_le_timeChange01 ξ).symm

/-- Identity action of `1 : ProbabilityTheory.TimeChange01` on `NormalFuzzySet X`. -/
@[simp, grind =] theorem compTimeChange_one (v : NormalFuzzySet X) : v.compTimeChange 1 = v := by
  ext x; simp

/-- Associativity of `NormalFuzzySet.compTimeChange` with multiplication in `TimeChange01`. -/
theorem compTimeChange_mul (ξ₁ ξ₂ : ProbabilityTheory.TimeChange01) (v : NormalFuzzySet X) :
    v.compTimeChange (ξ₁ * ξ₂) = (v.compTimeChange ξ₂).compTimeChange ξ₁ := by ext x; simp

/-- Commutation of `zadehMap f` with time changes `ξ : ProbabilityTheory.TimeChange01`. -/
theorem zadehMap_compTimeChange [T2Space Y] (f : C(X, Y))
    (ξ : ProbabilityTheory.TimeChange01) (v : NormalFuzzySet X) :
    zadehMap f (v.compTimeChange ξ) = (zadehMap f v).compTimeChange ξ := by
  rw [NormalFuzzySet.ext_levelSet_iff]; intro α; simp

end TopologicalTimeChange

end TimeChangeAction

section EndographSendographAndMetrics

section EndographAndSendograph
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The endograph $\mathrm{end}(u) = \{(x, \alpha) \in X \times [0, 1] : \alpha \le u(x)\}$ of a
normal fuzzy set `u` as an element of `NonemptyCloseds (X × unitInterval)`. -/
def NormalFuzzySet.endograph (u : NormalFuzzySet X) : NonemptyCloseds (X × unitInterval) :=
  ⟨⟨{p : X × unitInterval | (p.2 : ℝ) ≤ u p.1}, by
      rw [← isOpen_compl_iff]
      have hcompl : {p : X × unitInterval | (p.2 : ℝ) ≤ u p.1}ᶜ =
          ⋃ r : ℝ, {x : X | u x < r} ×ˢ {α : unitInterval | r < (α : ℝ)} := by
        ext ⟨x, α⟩
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, Set.mem_prod]
        exact ⟨fun h ↦ exists_between h, fun ⟨_, h1, h2⟩ ↦ h1.trans h2⟩
      rw [hcompl]
      exact isOpen_iUnion fun r ↦ (u.upperSemicontinuous.isOpen_preimage r).prod
        (isOpen_lt continuous_const continuous_subtype_val)⟩,
    by rcases u.exists_eq_one with ⟨x₁, -⟩; exact ⟨(x₁, 0), u.nonneg x₁⟩⟩

@[simp, grind =] lemma coe_endograph (u : NormalFuzzySet X) :
    (u.endograph.1 : Set (X × unitInterval)) = {p : X × unitInterval | (p.2 : ℝ) ≤ u p.1} := rfl
@[simp, grind =] lemma mem_endograph_iff {u : NormalFuzzySet X} {p : X × unitInterval} :
    p ∈ u.endograph.1 ↔ (p.2 : ℝ) ≤ u p.1 := Iff.rfl

/-- The sendograph $\mathrm{send}(u) = \mathrm{end}(u) \cap (u_0 \times [0, 1])$ of `u` as an
element of `NonemptyCompacts (X × unitInterval)`. -/
def NormalFuzzySet.sendograph (u : NormalFuzzySet X) : NonemptyCompacts (X × unitInterval) where
  carrier := {p : X × unitInterval | p.1 ∈ u.levelSet 0 ∧ (p.2 : ℝ) ≤ u p.1}
  isCompact' := by
    have hclosed_lvl : IsClosed (u.levelSet 0 : Set X) := u.coe_levelSet_zero ▸ isClosed_closure
    have hclosed : IsClosed {p : X × unitInterval | p.1 ∈ u.levelSet 0 ∧ (p.2 : ℝ) ≤ u p.1} :=
      (hclosed_lvl.preimage continuous_fst).inter u.endograph.1.isClosed
    exact ((u.levelSet 0).isCompact.prod isCompact_univ).of_isClosed_subset hclosed
      fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩
  nonempty' := by
    rcases u.exists_eq_one with ⟨x₁, hx₁⟩
    rw [u.toFun_eq_coe] at hx₁
    refine ⟨(x₁, 1), ?_, hx₁.ge⟩
    change x₁ ∈ (u.levelSet 0 : Set X); rw [u.coe_levelSet_zero]
    exact subset_closure (by change 0 < u x₁; linarith)

@[simp, grind =] lemma coe_sendograph (u : NormalFuzzySet X) :
    (u.sendograph : Set (X × unitInterval)) =
      {p : X × unitInterval | p.1 ∈ u.levelSet 0 ∧ (p.2 : ℝ) ≤ u p.1} := rfl
@[simp, grind =] lemma mem_sendograph_iff {u : NormalFuzzySet X} {p : X × unitInterval} :
    p ∈ u.sendograph ↔ p.1 ∈ u.levelSet 0 ∧ (p.2 : ℝ) ≤ u p.1 := Iff.rfl

/-- Intersection formula $\mathrm{send}(u) = \mathrm{end}(u) \cap (u_0 \times [0, 1])$. -/
lemma coe_sendograph_eq_inter (u : NormalFuzzySet X) :
    (u.sendograph : Set (X × unitInterval)) =
      (u.endograph.1 : Set (X × unitInterval)) ∩ ((u.levelSet 0 : Set X) ×ˢ Set.univ) := by
  ext ⟨x, α⟩; exact ⟨fun h ↦ ⟨h.2, h.1, trivial⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩

/-- At positive levels `0 < α`, `(x, α)` lies in `u.endograph` iff `x ∈ u.levelSet α`. -/
lemma mem_endograph_iff_of_pos {u : NormalFuzzySet X} {x : X} {α : unitInterval}
    (hα : 0 < α) : (x, α) ∈ u.endograph.1 ↔ x ∈ u.levelSet α := by
  rw [mem_endograph_iff, u.mem_levelSet_iff_of_pos hα]

/-- At positive levels `0 < α`, `(x, α)` lies in `u.sendograph` iff `x ∈ u.levelSet α`. -/
lemma mem_sendograph_iff_of_pos {u : NormalFuzzySet X} {x : X} {α : unitInterval}
    (hα : 0 < α) : (x, α) ∈ u.sendograph ↔ x ∈ u.levelSet α := by
  rw [mem_sendograph_iff, u.mem_levelSet_iff_of_pos hα]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨u.levelSet_subset_levelSet_zero α
    ((u.mem_levelSet_iff_of_pos hα).mpr h), h⟩⟩

/-- `NormalFuzzySet.endograph` is injective on `NormalFuzzySet X`. -/
theorem endograph_injective : Function.Injective (NormalFuzzySet.endograph (X := X)) := by
  intro u v h; ext x
  have hmem : ∀ w₁ w₂ : NormalFuzzySet X, w₁.endograph = w₂.endograph → w₁ x ≤ w₂ x :=
    fun w₁ w₂ hw ↦ by
      have hx : (x, w₁.toUnitInterval x) ∈ w₁.endograph.1 := mem_endograph_iff.mpr le_rfl
      rw [hw] at hx; exact mem_endograph_iff.mp hx
  exact le_antisymm (hmem u v h) (hmem v u h.symm)

/-- `NormalFuzzySet.sendograph` is injective on `NormalFuzzySet X`. -/
theorem sendograph_injective : Function.Injective (NormalFuzzySet.sendograph (X := X)) := by
  intro u v h; ext x
  have hmem : ∀ w₁ w₂ : NormalFuzzySet X, w₁.sendograph = w₂.sendograph → w₁ x ≤ w₂ x :=
    fun w₁ w₂ hw ↦ by
      by_cases hx : 0 < w₁ x
      · have hx0 : x ∈ w₁.levelSet 0 := by
          change x ∈ (w₁.levelSet 0 : Set X); rw [w₁.coe_levelSet_zero]; exact subset_closure hx
        have hs : (x, w₁.toUnitInterval x) ∈ w₁.sendograph := mem_sendograph_iff.mpr ⟨hx0, le_rfl⟩
        rw [hw] at hs; exact (mem_sendograph_iff.mp hs).2
      · exact (not_lt.mp hx).trans (w₂.nonneg x)
  exact le_antisymm (hmem u v h) (hmem v u h.symm)

/-- The sendograph of `zadehMap f u` equals the image of `u.sendograph` under `f × id`. -/
theorem sendograph_zadehMap [T2Space Y] (f : C(X, Y)) (u : NormalFuzzySet X) :
    (zadehMap f u).sendograph =
      hyperMap (f.prodMap (ContinuousMap.id unitInterval)) u.sendograph := by
  ext ⟨y, α⟩; rw [coe_hyperMap_apply]
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with h0 | hpos
  · subst h0; refine ⟨fun hy ↦ ?_, ?_⟩
    · have hy0 : y ∈ (hyperMap f (u.levelSet 0) : Set Y) := by
        rw [← levelSet_zadehMap]; exact (mem_sendograph_iff.mp hy).1
      rcases hy0 with ⟨x, hx, rfl⟩
      exact ⟨(x, 0), mem_sendograph_iff.mpr ⟨hx, u.nonneg x⟩, rfl⟩
    · rintro ⟨⟨x, β⟩, hxβ, hprod⟩
      have hfx : f x = y := congrArg Prod.fst hprod
      subst hfx
      refine mem_sendograph_iff.mpr ⟨?_, (zadehMap f u).nonneg (f x)⟩
      rw [levelSet_zadehMap]; exact ⟨x, (mem_sendograph_iff.mp hxβ).1, rfl⟩
  · refine ⟨fun hy ↦ ?_, ?_⟩
    · have hyα : y ∈ (hyperMap f (u.levelSet α) : Set Y) := by
        rw [← levelSet_zadehMap]; exact (mem_sendograph_iff_of_pos hpos).mp hy
      rcases hyα with ⟨x, hx, rfl⟩
      exact ⟨(x, α), (mem_sendograph_iff_of_pos hpos).mpr hx, rfl⟩
    · rintro ⟨⟨x, β⟩, hxβ, hprod⟩
      have hfx : f x = y := congrArg Prod.fst hprod
      have hβα : β = α := congrArg Prod.snd hprod
      subst hfx; subst hβα
      change (f x, β) ∈ (zadehMap f u).sendograph
      rw [mem_sendograph_iff_of_pos hpos, levelSet_zadehMap]
      exact ⟨x, (mem_sendograph_iff_of_pos hpos).mp hxβ, rfl⟩

end EndographAndSendograph

section FourFuzzyMetrics
variable {X : Type*} [MetricSpace X]

/-- Uniform boundedness of Hausdorff level-set distances `dist (u.levelSet α) (v.levelSet α)`
over `α : unitInterval`. -/
theorem bddAbove_range_dist_levelSet (u v : NormalFuzzySet X) :
    BddAbove (Set.range fun α : unitInterval ↦ dist (u.levelSet α) (v.levelSet α)) := by
  let K₀ : NonemptyCompacts X := u.levelSet 0 ⊔ v.levelSet 0
  have hbdd : Bornology.IsBounded (K₀ : Set X) := K₀.isCompact.isBounded
  refine ⟨Metric.diam (K₀ : Set X), ?_⟩; rintro _ ⟨α, rfl⟩
  refine (dist_nonemptyCompacts_le_iff (u.levelSet α) (v.levelSet α) Metric.diam_nonneg).mpr
    ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rcases (v.levelSet α).nonempty with ⟨y₀, hy₀⟩
    exact ⟨y₀, hy₀, Metric.dist_le_diam_of_mem hbdd
      (Set.mem_union_left _ (u.levelSet_subset_levelSet_zero α hx))
      (Set.mem_union_right _ (v.levelSet_subset_levelSet_zero α hy₀))⟩
  · rcases (u.levelSet α).nonempty with ⟨x₀, hx₀⟩
    exact ⟨x₀, hx₀, Metric.dist_le_diam_of_mem hbdd
      (Set.mem_union_right _ (v.levelSet_subset_levelSet_zero α hy))
      (Set.mem_union_left _ (u.levelSet_subset_levelSet_zero α hx₀))⟩

/-- The supremum metric $d_\infty(u, v) = \sup_{\alpha \in [0, 1]} d_H(u_\alpha, v_\alpha)$ on
`NormalFuzzySet X`. -/
noncomputable def distSup (u v : NormalFuzzySet X) : ℝ :=
  sSup (Set.range fun α : unitInterval ↦ dist (u.levelSet α) (v.levelSet α))

/-- Definitional unfolding of `distSup`. -/
lemma distSup_def (u v : NormalFuzzySet X) :
    distSup u v = sSup (Set.range fun α : unitInterval ↦ dist (u.levelSet α) (v.levelSet α)) := rfl

/-- Pointwise level-set bound `dist (u.levelSet α) (v.levelSet α) ≤ distSup u v`. -/
theorem dist_levelSet_le_distSup (u v : NormalFuzzySet X) (α : unitInterval) :
    dist (u.levelSet α) (v.levelSet α) ≤ distSup u v :=
  le_csSup (bddAbove_range_dist_levelSet u v) ⟨α, rfl⟩

/-- Upper-bound characterization of `distSup u v`. -/
theorem distSup_le_iff {u v : NormalFuzzySet X} {c : ℝ} :
    distSup u v ≤ c ↔ ∀ α : unitInterval, dist (u.levelSet α) (v.levelSet α) ≤ c :=
  (csSup_le_iff (bddAbove_range_dist_levelSet u v) (Set.range_nonempty _)).trans
    Set.forall_mem_range

lemma distSup_nonneg (u v : NormalFuzzySet X) : 0 ≤ distSup u v :=
  dist_nonneg.trans (dist_levelSet_le_distSup u v 0)
@[simp] lemma distSup_self (u : NormalFuzzySet X) : distSup u u = 0 :=
  le_antisymm (distSup_le_iff.mpr fun _ ↦ by simp) (distSup_nonneg u u)
lemma distSup_comm (u v : NormalFuzzySet X) : distSup u v = distSup v u := by
  simp only [distSup_def, dist_comm]
lemma distSup_triangle (u v w : NormalFuzzySet X) :
    distSup u w ≤ distSup u v + distSup v w :=
  distSup_le_iff.mpr fun α ↦ (dist_triangle _ (v.levelSet α) _).trans
    (add_le_add (dist_levelSet_le_distSup u v α) (dist_levelSet_le_distSup v w α))

@[simp] lemma distSup_eq_zero_iff {u v : NormalFuzzySet X} : distSup u v = 0 ↔ u = v :=
  ⟨fun h ↦ NormalFuzzySet.ext_levelSet_iff.mpr fun α ↦ dist_eq_zero.mp
    (le_antisymm ((dist_levelSet_le_distSup u v α).trans_eq h) dist_nonneg),
   fun h ↦ h ▸ distSup_self u⟩

/-- Invariance of `distSup` under simultaneous post-composition with `ξ : TimeChange01`. -/
theorem distSup_compTimeChange_both (ξ : ProbabilityTheory.TimeChange01)
    (u v : NormalFuzzySet X) :
    distSup (u.compTimeChange ξ) (v.compTimeChange ξ) = distSup u v := by
  rw [distSup_def, distSup_def]; congr 1
  have hcomp : (fun α : unitInterval ↦
      dist ((u.compTimeChange ξ).levelSet α) ((v.compTimeChange ξ).levelSet α)) =
      (fun β : unitInterval ↦ dist (u.levelSet β) (v.levelSet β)) ∘ ⇑(ξ⁻¹) := by ext α; simp
  rw [hcomp, ξ⁻¹.surjective.range_comp]

/-- Agreement of `sSup` of pointwise displacement on `unitInterval` with `timeChangeDist`. -/
lemma sSup_range_abs_sub_eq_timeChangeDist (ξ : ProbabilityTheory.TimeChange01) :
    sSup (Set.range fun α : unitInterval ↦ |(ξ α : ℝ) - (α : ℝ)|) =
      ProbabilityTheory.timeChangeDist ξ := by rw [ProbabilityTheory.timeChangeDist_def, iSup]

/-- Nonemptiness of the admissible modulus set defining `distSkorokhod u v`. -/
theorem nonempty_skorokhodSet (u v : NormalFuzzySet X) :
    {ε : ℝ | 0 < ε ∧ ∃ ξ : ProbabilityTheory.TimeChange01,
      sSup (Set.range fun α : unitInterval ↦ |(ξ α : ℝ) - (α : ℝ)|) ≤ ε ∧
      distSup u (v.compTimeChange ξ) ≤ ε}.Nonempty := by
  refine ⟨distSup u v + 1, by linarith [distSup_nonneg u v], 1, ?_, ?_⟩
  · rw [sSup_range_abs_sub_eq_timeChangeDist, ProbabilityTheory.timeChangeDist_one]
    linarith [distSup_nonneg u v]
  · rw [compTimeChange_one]; linarith

/-- Lower boundedness (by `0`) of the admissible modulus set defining `distSkorokhod u v`. -/
theorem bddBelow_skorokhodSet (u v : NormalFuzzySet X) :
    BddBelow {ε : ℝ | 0 < ε ∧ ∃ ξ : ProbabilityTheory.TimeChange01,
      sSup (Set.range fun α : unitInterval ↦ |(ξ α : ℝ) - (α : ℝ)|) ≤ ε ∧
      distSup u (v.compTimeChange ξ) ≤ ε} := ⟨0, fun _ hε ↦ hε.1.le⟩

/-- The Skorokhod metric $d_0(u, v)$ on `NormalFuzzySet X`. -/
noncomputable def distSkorokhod (u v : NormalFuzzySet X) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∃ ξ : ProbabilityTheory.TimeChange01,
    sSup (Set.range fun α : unitInterval ↦ |(ξ α : ℝ) - (α : ℝ)|) ≤ ε ∧
    distSup u (v.compTimeChange ξ) ≤ ε}

/-- Definitional unfolding of `distSkorokhod`. -/
lemma distSkorokhod_def (u v : NormalFuzzySet X) :
    distSkorokhod u v = sInf {ε : ℝ | 0 < ε ∧ ∃ ξ : ProbabilityTheory.TimeChange01,
      sSup (Set.range fun α : unitInterval ↦ |(ξ α : ℝ) - (α : ℝ)|) ≤ ε ∧
      distSup u (v.compTimeChange ξ) ≤ ε} := rfl

/-- Any time change `ξ` with uniform distortion `≤ ε` and `distSup u (v.compTimeChange ξ) ≤ ε`
bounds `distSkorokhod u v` above by `ε`. -/
theorem distSkorokhod_le_of_witness {u v : NormalFuzzySet X} {ε : ℝ}
    (ξ : ProbabilityTheory.TimeChange01)
    (hξ : sSup (Set.range fun α : unitInterval ↦ |(ξ α : ℝ) - (α : ℝ)|) ≤ ε)
    (hd : distSup u (v.compTimeChange ξ) ≤ ε) : distSkorokhod u v ≤ ε := by
  have hε0 : 0 ≤ ε :=
    (ProbabilityTheory.timeChangeDist_nonneg ξ).trans (sSup_range_abs_sub_eq_timeChangeDist ξ ▸ hξ)
  refine le_of_forall_pos_le_add fun δ hδ ↦ csInf_le (bddBelow_skorokhodSet u v) ?_
  exact ⟨by linarith, ξ, hξ.trans (by linarith), hd.trans (by linarith)⟩

/-- Whenever `distSkorokhod u v < r`, there exists `ξ : ProbabilityTheory.TimeChange01` with both
uniform distortion `< r` and `distSup u (v.compTimeChange ξ) < r`. -/
theorem exists_timeChange01_of_distSkorokhod_lt {u v : NormalFuzzySet X} {r : ℝ}
    (h : distSkorokhod u v < r) :
    ∃ ξ : ProbabilityTheory.TimeChange01,
      sSup (Set.range fun α : unitInterval ↦ |(ξ α : ℝ) - (α : ℝ)|) < r ∧
      distSup u (v.compTimeChange ξ) < r := by
  obtain ⟨ε, ⟨-, ξ, hξ, hd⟩, hεr⟩ := exists_lt_of_csInf_lt (nonempty_skorokhodSet u v) h
  exact ⟨ξ, hξ.trans_lt hεr, hd.trans_lt hεr⟩

lemma distSkorokhod_nonneg (u v : NormalFuzzySet X) : 0 ≤ distSkorokhod u v :=
  le_csInf (nonempty_skorokhodSet u v) fun _ hε ↦ hε.1.le
@[simp] lemma distSkorokhod_self (u : NormalFuzzySet X) : distSkorokhod u u = 0 :=
  le_antisymm (distSkorokhod_le_of_witness 1
    (by rw [sSup_range_abs_sub_eq_timeChangeDist, ProbabilityTheory.timeChangeDist_one])
    (by simp)) (distSkorokhod_nonneg u u)

lemma distSkorokhod_comm (u v : NormalFuzzySet X) : distSkorokhod u v = distSkorokhod v u := by
  have hle : ∀ w₁ w₂ : NormalFuzzySet X, distSkorokhod w₁ w₂ ≤ distSkorokhod w₂ w₁ :=
    fun w₁ w₂ ↦ le_csInf (nonempty_skorokhodSet w₂ w₁) fun ε ⟨_, ξ, hξ, hd⟩ ↦ by
      refine distSkorokhod_le_of_witness ξ⁻¹ ?_ ?_
      · rwa [sSup_range_abs_sub_eq_timeChangeDist, ProbabilityTheory.timeChangeDist_inv,
          ← sSup_range_abs_sub_eq_timeChangeDist]
      · rw [← distSup_compTimeChange_both ξ w₁ (w₂.compTimeChange ξ⁻¹),
          ← compTimeChange_mul, mul_inv_cancel, compTimeChange_one, distSup_comm]
        exact hd
  exact le_antisymm (hle u v) (hle v u)

lemma distSkorokhod_triangle (u v w : NormalFuzzySet X) :
    distSkorokhod u w ≤ distSkorokhod u v + distSkorokhod v w := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨ξ₁, hξ₁, hd₁⟩ := exists_timeChange01_of_distSkorokhod_lt
    (lt_add_of_pos_right (distSkorokhod u v) (half_pos hη))
  obtain ⟨ξ₂, hξ₂, hd₂⟩ := exists_timeChange01_of_distSkorokhod_lt
    (lt_add_of_pos_right (distSkorokhod v w) (half_pos hη))
  refine distSkorokhod_le_of_witness (ξ₁ * ξ₂) ?_ ?_
  · rw [sSup_range_abs_sub_eq_timeChangeDist] at hξ₁ hξ₂ ⊢
    linarith [ProbabilityTheory.timeChangeDist_mul_le ξ₁ ξ₂]
  · rw [compTimeChange_mul]
    have hd₂' : distSup (v.compTimeChange ξ₁) ((w.compTimeChange ξ₂).compTimeChange ξ₁) <
        distSkorokhod v w + η / 2 := by rwa [distSup_compTimeChange_both]
    linarith [distSup_triangle u (v.compTimeChange ξ₁) ((w.compTimeChange ξ₂).compTimeChange ξ₁)]

/-- The sendograph metric $d_S(u, v) = d_H(\mathrm{send}(u), \mathrm{send}(v))$ on
`NormalFuzzySet X`. -/
noncomputable def distSendograph (u v : NormalFuzzySet X) : ℝ := dist u.sendograph v.sendograph

/-- Definitional unfolding of `distSendograph`. -/
lemma distSendograph_def (u v : NormalFuzzySet X) :
    distSendograph u v = dist u.sendograph v.sendograph := rfl

/-- Closed-thickening characterization of `distSendograph u v ≤ ε` for `0 ≤ ε`. -/
theorem distSendograph_le_iff {u v : NormalFuzzySet X} {ε : ℝ} (hε : 0 ≤ ε) :
    distSendograph u v ≤ ε ↔
      (u.sendograph : Set (X × unitInterval)) ⊆ closedThickening v.sendograph ε ∧
      (v.sendograph : Set (X × unitInterval)) ⊆ closedThickening u.sendograph ε :=
  dist_nonemptyCompacts_le_iff u.sendograph v.sendograph hε

lemma distSendograph_nonneg (u v : NormalFuzzySet X) : 0 ≤ distSendograph u v := dist_nonneg
@[simp] lemma distSendograph_self (u : NormalFuzzySet X) : distSendograph u u = 0 := dist_self _
lemma distSendograph_comm (u v : NormalFuzzySet X) : distSendograph u v = distSendograph v u :=
  dist_comm _ _
lemma distSendograph_triangle (u v w : NormalFuzzySet X) :
    distSendograph u w ≤ distSendograph u v + distSendograph v w := dist_triangle _ _ _
@[simp] lemma distSendograph_eq_zero_iff {u v : NormalFuzzySet X} :
    distSendograph u v = 0 ↔ u = v := dist_eq_zero.trans sendograph_injective.eq_iff

private lemma dist_prod_eq_max {Y : Type*} [MetricSpace Y] (x y : Y) (α β : unitInterval) :
    dist (x, α) (y, β) = max (dist x y) |(α : ℝ) - (β : ℝ)| := by
  rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq]

private lemma coe_one_unitInterval : ((1 : unitInterval) : ℝ) = 1 := rfl

private lemma dist_prod_zero_right (x : X) (α : unitInterval) :
    dist (x, α) (x, (0 : unitInterval)) = (α : ℝ) := by
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  rw [dist_prod_eq_max, dist_self, h0, sub_zero, abs_of_nonneg α.2.1, max_eq_right α.2.1]

/-- Extended Hausdorff distance between any two normal fuzzy set endographs is at most `1`. -/
theorem edist_endograph_le_one (u v : NormalFuzzySet X) :
    edist u.endograph.1 v.endograph.1 ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine edist_le_ofReal_of_subset_closedThickening
    (fun ⟨x, α⟩ _ ↦ ⟨(x, 0), mem_endograph_iff.mpr (v.nonneg x),
      (dist_prod_zero_right x α).trans_le α.2.2⟩)
    (fun ⟨x, α⟩ _ ↦ ⟨(x, 0), mem_endograph_iff.mpr (u.nonneg x),
      (dist_prod_zero_right x α).trans_le α.2.2⟩)

/-- The endograph metric $d_E(u, v) = d_H(\mathrm{end}(u), \mathrm{end}(v))$ on
`NormalFuzzySet X`. -/
noncomputable def distEndograph (u v : NormalFuzzySet X) : ℝ :=
  Metric.hausdorffDist (u.endograph.1 : Set (X × unitInterval))
    (v.endograph.1 : Set (X × unitInterval))

/-- Definitional unfolding of `distEndograph`. -/
lemma distEndograph_def (u v : NormalFuzzySet X) :
    distEndograph u v = Metric.hausdorffDist (u.endograph.1 : Set (X × unitInterval))
      (v.endograph.1 : Set (X × unitInterval)) := rfl

lemma distEndograph_nonneg (u v : NormalFuzzySet X) : 0 ≤ distEndograph u v :=
  Metric.hausdorffDist_nonneg
@[simp] lemma distEndograph_self (u : NormalFuzzySet X) : distEndograph u u = 0 :=
  Metric.hausdorffDist_self_zero
lemma distEndograph_comm (u v : NormalFuzzySet X) : distEndograph u v = distEndograph v u :=
  Metric.hausdorffDist_comm
lemma distEndograph_triangle (u v w : NormalFuzzySet X) :
    distEndograph u w ≤ distEndograph u v + distEndograph v w :=
  Metric.hausdorffDist_triangle
    (ne_top_of_le_ne_top ENNReal.one_ne_top (edist_endograph_le_one u v))

private lemma subset_closedThickening_endograph_of_le {u v : NormalFuzzySet X} {ε : ℝ}
    (hε : 0 ≤ ε) (hd : distEndograph u v ≤ ε) :
    (u.endograph.1 : Set (X × unitInterval)) ⊆ closedThickening v.endograph.1 ε := by
  have hfin : edist u.endograph.1 v.endograph.1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (edist_endograph_le_one u v)
  have hed : edist u.endograph.1 v.endograph.1 ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hfin, Closeds.edist_eq]; exact ENNReal.ofReal_le_ofReal hd
  rintro ⟨x, α⟩ hxα
  by_cases hα : (α : ℝ) ≤ ε
  · exact ⟨(x, 0), mem_endograph_iff.mpr (v.nonneg x), (dist_prod_zero_right x α).trans_le hα⟩
  · push Not at hα
    obtain ⟨q₀, hq₀_mem, hq₀_eq⟩ :=
      v.sendograph.isCompact.exists_infDist_eq_dist v.sendograph.nonempty (x, α)
    refine ⟨q₀, hq₀_mem.2, hq₀_eq ▸ le_of_forall_pos_le_add fun η hη ↦ ?_⟩
    let δ : ℝ := min (ε + η) (((α : ℝ) + ε) / 2)
    have hεδ : ε < δ := lt_min (lt_add_of_pos_right ε hη) (by linarith)
    rcases ((edist_le_ofReal_iff_forall_gt_subset_closedThickening u.endograph v.endograph
      hε).mp hed δ hεδ).1 hxα with ⟨⟨y, β⟩, hyβ, hdq⟩
    rw [dist_prod_eq_max] at hdq
    have hβ_pos : 0 < (β : ℝ) := by
      linarith [(abs_le.mp ((le_max_right _ _).trans hdq)).2,
        min_le_right (ε + η) (((α : ℝ) + ε) / 2)]
    have hq_sendo : (y, β) ∈ v.sendograph :=
      ⟨by change y ∈ (v.levelSet 0 : Set X)
          rw [v.coe_levelSet_zero]; exact subset_closure (hβ_pos.trans_le hyβ), hyβ⟩
    rw [← dist_prod_eq_max] at hdq
    exact (Metric.infDist_le_dist_of_mem hq_sendo).trans (hdq.trans (min_le_left _ _))

/-- Exact closed-thickening characterization of `distEndograph u v ≤ ε` for `0 ≤ ε`. -/
theorem distEndograph_le_iff {u v : NormalFuzzySet X} {ε : ℝ} (hε : 0 ≤ ε) :
    distEndograph u v ≤ ε ↔
      (u.endograph.1 : Set (X × unitInterval)) ⊆ closedThickening v.endograph.1 ε ∧
      (v.endograph.1 : Set (X × unitInterval)) ⊆ closedThickening u.endograph.1 ε :=
  ⟨fun hd ↦ ⟨subset_closedThickening_endograph_of_le hε hd,
      subset_closedThickening_endograph_of_le hε (distEndograph_comm u v ▸ hd)⟩,
   fun ⟨h₁₂, h₂₁⟩ ↦ Metric.hausdorffDist_le_of_mem_dist hε h₁₂ h₂₁⟩

@[simp] lemma distEndograph_eq_zero_iff {u v : NormalFuzzySet X} :
    distEndograph u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ endograph_injective (Subtype.ext (Closeds.ext (Set.Subset.antisymm ?_ ?_))),
    fun h ↦ h ▸ distEndograph_self u⟩
  · rintro p hp; rcases ((distEndograph_le_iff le_rfl).mp h.le).1 hp with ⟨q, hq, hpq⟩
    rwa [dist_le_zero.mp hpq]
  · rintro q hq; rcases ((distEndograph_le_iff le_rfl).mp h.le).2 hq with ⟨p, hp, hqp⟩
    rwa [dist_le_zero.mp hqp]

end FourFuzzyMetrics

end EndographSendographAndMetrics

end Papers.arxiv_2510_20240
