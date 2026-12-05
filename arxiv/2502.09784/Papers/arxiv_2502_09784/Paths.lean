module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.BishopCalculus
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.Polygonal

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Parameterized Paths, Smoothness Classes, Polygonal Chains, and Carriers (`arXiv:2502.09784v1`)

Parameterized paths in `ℂ`, closed paths, piecewise differentiable and piecewise smooth paths,
smooth parameters and smooth points, path concatenation (`pathSum`), linear and polygonal paths,
iterated polygonal chains, and path carriers from Douglas S. Bridges, *On the Constructive Theory
of Jordan Curves* (`arXiv:2502.09784v1`), proved under standard Lean axioms on canonical `Mathlib`
and `TauCeti` carriers.

## Main declarations

* `Papers.«arxiv-2502.09784».IsParamPath`, `Papers.«arxiv-2502.09784».IsClosedParamPath`,
  `Papers.«arxiv-2502.09784».IsPiecewiseDiffPath`,
  `Papers.«arxiv-2502.09784».isPiecewiseDiffPath_iff_isPiecewiseC1On`,
  `Papers.«arxiv-2502.09784».IsSmoothParamAt`, `Papers.«arxiv-2502.09784».IsSmoothPointOf`,
  `Papers.«arxiv-2502.09784».IsPiecewiseSmoothPath`, `Papers.«arxiv-2502.09784».IsDiffPath`,
  `Papers.«arxiv-2502.09784».IsSmoothPath`.
* `Papers.«arxiv-2502.09784».pathSum`, `Papers.«arxiv-2502.09784».linPath`,
  `Papers.«arxiv-2502.09784».IsPolygonalPath`, `Papers.«arxiv-2502.09784».polygonalChain`,
  `Papers.«arxiv-2502.09784».pathCarrier`.

## Source correspondence

* `main.tex` (`arXiv:2502.09784v1`):
  * Section 2, paths and regularity classes (lines 313–344): `IsParamPath`, `IsClosedParamPath`,
    `IsPiecewiseDiffPath`, `IsSmoothParamAt`, `IsSmoothPointOf`, `IsPiecewiseSmoothPath`,
    `IsDiffPath`, `IsSmoothPath`.
  * Section 2, path sums, polygonal paths, and carriers (lines 345–390): `pathSum`, `linPath`,
    `IsPolygonalPath`, `polygonalChain`, `pathCarrier`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology
open scoped ContDiff

/-! ### 1. Parameterized paths, piecewise differentiable paths, and smooth points -/

section Paths

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- A parameterized path `γ` on a proper compact interval `[a, b]`: `a < b` and `γ` is uniformly
continuous on `[a, b]`. -/
def IsParamPath (γ : ℝ → ℂ) (a b : ℝ) : Prop := a < b ∧ UniformContinuousOn γ (Icc a b)

/-- Definitional equation for `IsParamPath`. -/
theorem isParamPath_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsParamPath γ a b = (a < b ∧ UniformContinuousOn γ (Icc a b)) := by rfl

/-- Characterization of `IsParamPath` as `a < b` and uniform continuity on `[a, b]`. -/
@[simp, grind =]
theorem isParamPath_iff : IsParamPath γ a b ↔ a < b ∧ UniformContinuousOn γ (Icc a b) := Iff.rfl

/-- By compactness of `[a, b]`, `IsParamPath γ a b` is equivalent to `a < b` and continuity on
`[a, b]`. -/
theorem isParamPath_iff_continuousOn : IsParamPath γ a b ↔ a < b ∧ ContinuousOn γ (Icc a b) :=
  ⟨fun ⟨hab, huc⟩ ↦ ⟨hab, huc.continuousOn⟩,
    fun ⟨hab, hc⟩ ↦ ⟨hab, isCompact_Icc.uniformContinuousOn_of_continuous hc⟩⟩

/-- Strict inequality `a < b` of the parameter endpoints of a path. -/
theorem IsParamPath.lt (h : IsParamPath γ a b) : a < b := h.1

/-- Uniform continuity of a path on `[a, b]`. -/
theorem IsParamPath.uniformContinuousOn (h : IsParamPath γ a b) :
    UniformContinuousOn γ (Icc a b) := h.2

/-- Continuity of a path on `[a, b]`. -/
theorem IsParamPath.continuousOn (h : IsParamPath γ a b) : ContinuousOn γ (Icc a b) :=
  h.2.continuousOn

/-- Restriction of a parameterized path on `[a, b]` to `[c, d] ⊆ [a, b]` (`c < d`). -/
theorem IsParamPath.mono {c d : ℝ} (h : IsParamPath γ a b) (hac : a ≤ c) (hcd : c < d)
    (hdb : d ≤ b) : IsParamPath γ c d := ⟨hcd, h.2.mono (Icc_subset_Icc hac hdb)⟩

/-- A closed parameterized path on `[a, b]`: a path whose initial and terminal values coincide. -/
def IsClosedParamPath (γ : ℝ → ℂ) (a b : ℝ) : Prop := IsParamPath γ a b ∧ γ a = γ b

/-- Definitional equation for `IsClosedParamPath`. -/
theorem isClosedParamPath_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsClosedParamPath γ a b = (IsParamPath γ a b ∧ γ a = γ b) := by rfl

/-- Characterization of `IsClosedParamPath` as a path with equal endpoints. -/
@[simp, grind =]
theorem isClosedParamPath_iff : IsClosedParamPath γ a b ↔ IsParamPath γ a b ∧ γ a = γ b := Iff.rfl

/-- Underlying path predicate of a closed parameterized path. -/
theorem IsClosedParamPath.isParamPath (h : IsClosedParamPath γ a b) : IsParamPath γ a b := h.1

/-- Endpoint equality `γ a = γ b` of a closed parameterized path. -/
theorem IsClosedParamPath.eq_endpoints (h : IsClosedParamPath γ a b) : γ a = γ b := h.2

/-- A piecewise differentiable path on `[a, b]`: `a < b`, `γ` is continuous on `[a, b]`, and there
is a strictly increasing partition `a = t 0 < t 1 < ... < t n = b` such that `γ` is
Bishop-differentiable on each subinterval `[t k, t (k + 1)]`. -/
def IsPiecewiseDiffPath (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
      ∀ k : Fin n, IsBishopDifferentiableOnCompact γ (Icc (t k.castSucc) (t k.succ))

/-- Definitional equation for `IsPiecewiseDiffPath`. -/
theorem isPiecewiseDiffPath_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsPiecewiseDiffPath γ a b =
      (a < b ∧ ContinuousOn γ (Icc a b) ∧
        ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
          ∀ k : Fin n, IsBishopDifferentiableOnCompact γ (Icc (t k.castSucc) (t k.succ))) := by
  rfl

/-- Unfolded characterization of `IsPiecewiseDiffPath`. -/
theorem isPiecewiseDiffPath_iff :
    IsPiecewiseDiffPath γ a b ↔
      a < b ∧ ContinuousOn γ (Icc a b) ∧
        ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ, StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
          ∀ k : Fin n, IsBishopDifferentiableOnCompact γ (Icc (t k.castSucc) (t k.succ)) :=
  Iff.rfl

/-- Every piecewise differentiable path is a parameterized path. -/
theorem IsPiecewiseDiffPath.isParamPath (h : IsPiecewiseDiffPath γ a b) : IsParamPath γ a b :=
  isParamPath_iff_continuousOn.mpr ⟨h.1, h.2.1⟩

/-- Equivalence between Bishop-style piecewise differentiable paths on `[a, b]` and
`a < b ∧ TauCeti.IsPiecewiseC1On γ a b`. -/
theorem isPiecewiseDiffPath_iff_isPiecewiseC1On :
    IsPiecewiseDiffPath γ a b ↔ a < b ∧ TauCeti.IsPiecewiseC1On γ a b := by
  constructor
  · rintro ⟨hab, hcont, n, -, t, ht, ha, hb, hpieces⟩
    refine ⟨hab, TauCeti.IsPiecewiseC1On.of_breakpoints (by rwa [uIcc_of_le hab.le])
      ((Finset.univ.image t).filter (· ∈ Ioo a b)) ?_ fun c d hcd hdisj ↦ ?_⟩
    · intro x hx
      rw [min_eq_left hab.le, max_eq_right hab.le]
      exact (Finset.mem_filter.mp hx).2
    · rcases le_or_gt d c with hdc | hlt
      · intro x hx
        rw [(subsingleton_Icc_of_ge hdc).eq_singleton_of_mem hx]
        exact contDiffWithinAt_singleton
      · rw [uIcc_of_le hab.le] at hcd
        have hac : a ≤ c := (hcd ⟨le_rfl, hlt.le⟩).1
        have hdb : d ≤ b := (hcd ⟨hlt.le, le_rfl⟩).2
        obtain ⟨k, hk⟩ := TauCeti.exists_Icc_subset_Icc_castSucc_succ (ha ▸ hac) hlt (hb ▸ hdb)
          fun j hjcd ↦ disjoint_left.mp hdisj
            (Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_image_of_mem t (Finset.mem_univ j),
                hac.trans_lt hjcd.1, hjcd.2.trans_le hdb⟩)) hjcd
        exact ((isBishopDifferentiableOnCompact_Icc_iff_contDiffOn
          (ht k.castSucc_lt_succ)).mp (hpieces k)).mono hk
  · rintro ⟨hab, hpw⟩
    classical
    obtain ⟨p, hp, hC1⟩ := hpw.exists_breakpoints
    rw [min_eq_left hab.le, max_eq_right hab.le] at hp
    let S : Finset ℝ := insert a (insert b p)
    have haS : a ∈ S := Finset.mem_insert_self a _
    have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self b p)
    have hcard_ge : 2 ≤ S.card := by
      have hpair : ({a, b} : Finset ℝ) ⊆ S := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact haS
        · exact Finset.mem_singleton.mp hx' ▸ hbS
      exact (Finset.card_pair hab.ne).symm.trans_le (Finset.card_le_card hpair)
    set n := S.card - 1
    have hn_pos : 0 < n := by omega
    have hcard : S.card = n + 1 := by omega
    let e := S.orderEmbOfFin hcard
    have hS_bounds : ∀ x ∈ S, a ≤ x ∧ x ≤ b := fun x hx ↦ by
      simp only [S, Finset.mem_insert] at hx
      rcases hx with rfl | rfl | hxp
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
      · exact ⟨(hp hxp).1.le, (hp hxp).2.le⟩
    have he0 : e 0 = a := by
      have ha_mem : a ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact haS
      obtain ⟨i, hi⟩ := ha_mem
      have hle : e i ≤ e 0 := hi.symm ▸ (hS_bounds _ (Finset.orderEmbOfFin_mem S hcard 0)).1
      exact (congrArg e (Fin.le_zero_iff.mp (e.strictMono.le_iff_le.mp hle))).symm.trans hi
    have helast : e (Fin.last n) = b := by
      have hb_mem : b ∈ range e := by rw [Finset.range_orderEmbOfFin]; exact hbS
      obtain ⟨i, hi⟩ := hb_mem
      have hle : e (Fin.last n) ≤ e i :=
        hi.symm ▸ (hS_bounds _ (Finset.orderEmbOfFin_mem S hcard (Fin.last n))).2
      exact (congrArg e (le_antisymm (e.strictMono.le_iff_le.mp hle) (Fin.le_last i))).trans hi
    refine ⟨hab, by simpa only [uIcc_of_le hab.le] using hpw.continuousOn, n, hn_pos, e,
      e.strictMono, he0, helast, fun k ↦ ?_⟩
    rw [isBishopDifferentiableOnCompact_Icc_iff_contDiffOn (e.strictMono k.castSucc_lt_succ)]
    refine hC1 (e k.castSucc) (e k.succ) ?_ ?_
    · rw [uIcc_of_le hab.le]
      exact Icc_subset_Icc (he0 ▸ e.monotone (Fin.zero_le _))
        (helast ▸ e.monotone (Fin.le_last _))
    · rw [Set.disjoint_left]
      intro x hxp hxIoo
      have hxS : x ∈ (S : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxp))
      rw [← Finset.range_orderEmbOfFin S hcard] at hxS
      obtain ⟨j, rfl⟩ := hxS
      have hj₁ : k.val < j.val := e.strictMono.lt_iff_lt.mp hxIoo.1
      have hj₂ : j.val < k.val + 1 := e.strictMono.lt_iff_lt.mp hxIoo.2
      omega

/-- `t` is a smooth parameter of `γ` on `[a, b]` if there exists a subinterval `[c, d] ⊆ [a, b]`
with `c < t < d` on which `γ` is Bishop-differentiable and `deriv γ t ≠ 0`. -/
def IsSmoothParamAt (γ : ℝ → ℂ) (a b t : ℝ) : Prop :=
  ∃ c d : ℝ, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧
    IsBishopDifferentiableOnCompact γ (Icc c d) ∧ deriv γ t ≠ 0

/-- Definitional equation for `IsSmoothParamAt`. -/
theorem isSmoothParamAt_def (γ : ℝ → ℂ) (a b t : ℝ) :
    IsSmoothParamAt γ a b t =
      (∃ c d : ℝ, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧
        IsBishopDifferentiableOnCompact γ (Icc c d) ∧ deriv γ t ≠ 0) := by rfl

/-- Unfolded characterization of `IsSmoothParamAt`. -/
theorem isSmoothParamAt_iff {t : ℝ} :
    IsSmoothParamAt γ a b t ↔
      ∃ c d : ℝ, a ≤ c ∧ c < t ∧ t < d ∧ d ≤ b ∧
        IsBishopDifferentiableOnCompact γ (Icc c d) ∧ deriv γ t ≠ 0 := Iff.rfl

/-- Every smooth parameter `t` of `γ` on `[a, b]` lies strictly inside `(a, b)`. -/
theorem IsSmoothParamAt.mem_Ioo {t : ℝ} (h : IsSmoothParamAt γ a b t) : t ∈ Ioo a b := by
  obtain ⟨_, _, hac, hct, htd, hdb, -, -⟩ := h
  exact ⟨hac.trans_lt hct, htd.trans_le hdb⟩

/-- The derivative `deriv γ t` at a smooth parameter `t` is nonzero. -/
theorem IsSmoothParamAt.deriv_ne_zero {t : ℝ} (h : IsSmoothParamAt γ a b t) : deriv γ t ≠ 0 := by
  obtain ⟨_, _, -, -, -, -, -, hne⟩ := h; exact hne

/-- A curve `γ` is `C¹` in a neighborhood of any smooth parameter `t`. -/
theorem IsSmoothParamAt.contDiffAt {t : ℝ} (h : IsSmoothParamAt γ a b t) :
    ContDiffAt ℝ 1 γ t := by
  obtain ⟨c, d, -, hct, htd, -, hdiff, -⟩ := h
  exact ((isBishopDifferentiableOnCompact_Icc_iff_contDiffOn (hct.trans htd)).mp
    hdiff).contDiffAt (Icc_mem_nhds hct htd)

/-- Pointwise differentiability `HasDerivAt γ (deriv γ t) t` at a smooth parameter `t`. -/
theorem IsSmoothParamAt.hasDerivAt {t : ℝ} (h : IsSmoothParamAt γ a b t) :
    HasDerivAt γ (deriv γ t) t := (h.contDiffAt.differentiableAt one_ne_zero).hasDerivAt

/-- If `t` is a smooth parameter of `γ` on `[a, b]`, then every parameter `s` sufficiently close
to `t` is also a smooth parameter of `γ` on `[a, b]` (in particular `deriv γ s ≠ 0`). -/
theorem IsSmoothParamAt.eventually_isSmoothParamAt {t : ℝ} (h : IsSmoothParamAt γ a b t) :
    ∀ᶠ s in 𝓝 t, IsSmoothParamAt γ a b s := by
  obtain ⟨c, d, hac, hct, htd, hdb, hdiff, hne⟩ := h
  obtain ⟨g, hg⟩ := isBishopDifferentiableOnCompact_iff.mp hdiff
  have hg_cont : ContinuousAt g t :=
    (hg.continuousOn_deriv t ⟨hct.le, htd.le⟩).continuousAt (Icc_mem_nhds hct htd)
  have hgt_ne : g t ≠ 0 := by rwa [hg.eq_deriv_of_mem_Ioo ⟨hct, htd⟩]
  filter_upwards [Ioo_mem_nhds hct htd, hg_cont.eventually_ne hgt_ne] with s hs hgs
  refine ⟨c, d, hac, hs.1, hs.2, hdb, isBishopDifferentiableOnCompact_iff.mpr ⟨g, hg⟩, ?_⟩
  rwa [← hg.eq_deriv_of_mem_Ioo hs]

/-- A point `ζ ∈ ℂ` is a smooth point of `γ` on `[a, b]` if `ζ = γ t` for some smooth parameter
`t` of `γ` on `[a, b]`. -/
def IsSmoothPointOf (γ : ℝ → ℂ) (a b : ℝ) (ζ : ℂ) : Prop :=
  ∃ t : ℝ, IsSmoothParamAt γ a b t ∧ γ t = ζ

/-- Definitional equation for `IsSmoothPointOf`. -/
theorem isSmoothPointOf_def (γ : ℝ → ℂ) (a b : ℝ) (ζ : ℂ) :
    IsSmoothPointOf γ a b ζ = (∃ t : ℝ, IsSmoothParamAt γ a b t ∧ γ t = ζ) := by rfl

/-- Characterization of `IsSmoothPointOf` as the image of a smooth parameter. -/
@[simp, grind =]
theorem isSmoothPointOf_iff {ζ : ℂ} :
    IsSmoothPointOf γ a b ζ ↔ ∃ t : ℝ, IsSmoothParamAt γ a b t ∧ γ t = ζ := Iff.rfl

/-- A piecewise smooth path on `[a, b]`: a piecewise differentiable path admitting a partition
`a = t 0 < t 1 < ... < t n = b` on whose open cells `(t k, t (k + 1))` the derivative `deriv γ` is
everywhere nonzero. -/
def IsPiecewiseSmoothPath (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ,
      StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
        ∀ k : Fin n, IsBishopDifferentiableOnCompact γ (Icc (t k.castSucc) (t k.succ)) ∧
          ∀ s ∈ Ioo (t k.castSucc) (t k.succ), deriv γ s ≠ 0

/-- Definitional equation for `IsPiecewiseSmoothPath`. -/
theorem isPiecewiseSmoothPath_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsPiecewiseSmoothPath γ a b =
      (a < b ∧ ContinuousOn γ (Icc a b) ∧
        ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ,
          StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
            ∀ k : Fin n, IsBishopDifferentiableOnCompact γ (Icc (t k.castSucc) (t k.succ)) ∧
              ∀ s ∈ Ioo (t k.castSucc) (t k.succ), deriv γ s ≠ 0) := by rfl

/-- Unfolded characterization of `IsPiecewiseSmoothPath`. -/
theorem isPiecewiseSmoothPath_iff :
    IsPiecewiseSmoothPath γ a b ↔
      a < b ∧ ContinuousOn γ (Icc a b) ∧
        ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ,
          StrictMono t ∧ t 0 = a ∧ t (Fin.last n) = b ∧
            ∀ k : Fin n, IsBishopDifferentiableOnCompact γ (Icc (t k.castSucc) (t k.succ)) ∧
              ∀ s ∈ Ioo (t k.castSucc) (t k.succ), deriv γ s ≠ 0 := Iff.rfl

/-- Every piecewise smooth path is piecewise differentiable. -/
theorem IsPiecewiseSmoothPath.isPiecewiseDiffPath (h : IsPiecewiseSmoothPath γ a b) :
    IsPiecewiseDiffPath γ a b :=
  let ⟨hab, hcont, n, hn, t, ht, ha, hb, hp⟩ := h
  ⟨hab, hcont, n, hn, t, ht, ha, hb, fun k ↦ (hp k).1⟩

/-- Every piecewise smooth path possesses at least one smooth parameter. -/
theorem IsPiecewiseSmoothPath.exists_isSmoothParamAt (h : IsPiecewiseSmoothPath γ a b) :
    ∃ s : ℝ, IsSmoothParamAt γ a b s := by
  obtain ⟨-, -, n, hn, t, ht, ha, hb, hpieces⟩ := h
  let k₀ : Fin n := ⟨0, hn⟩
  have hlt : t k₀.castSucc < t k₀.succ := ht k₀.castSucc_lt_succ
  exact ⟨(t k₀.castSucc + t k₀.succ) / 2, t k₀.castSucc, t k₀.succ,
    ha ▸ ht.monotone (Fin.zero_le _), by linarith, by linarith,
    hb ▸ ht.monotone (Fin.le_last _), (hpieces k₀).1,
    (hpieces k₀).2 _ ⟨by linarith, by linarith⟩⟩

/-- Around any interior parameter `t ∈ (a, b)` of a piecewise smooth path (even a partition
corner), all punctured-neighborhood parameters `s ≠ t` sufficiently close to `t` are smooth
parameters. -/
theorem IsPiecewiseSmoothPath.eventually_isSmoothParamAt {t : ℝ}
    (h : IsPiecewiseSmoothPath γ a b) (ht : t ∈ Ioo a b) :
    ∀ᶠ s in 𝓝[≠] t, IsSmoothParamAt γ a b s := by
  classical
  obtain ⟨-, -, n, -, τ, hτ, ha, hb, hpieces⟩ := h
  let P : Set ℝ := ((Finset.univ.image τ : Finset ℝ) : Set ℝ) \ {t}
  have hPcl : IsClosed P := ((Finset.univ.image τ).finite_toSet.subset sdiff_subset).isClosed
  filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds ht.1 ht.2),
    nhdsWithin_le_nhds (hPcl.isOpen_compl.mem_nhds fun hm ↦ hm.2 rfl),
    self_mem_nhdsWithin] with s hsIoo hsP hne
  have hs_not_τ : ∀ j : Fin (n + 1), τ j ≠ s := fun j hj ↦ by
    subst hj
    exact hsP ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem τ (Finset.mem_univ j)), hne⟩
  let S := Finset.univ.filter fun j : Fin (n + 1) ↦ τ j < s
  have hS : S.Nonempty := ⟨0, by simp [S, ha, hsIoo.1]⟩
  set j := S.max' hS
  have hj_lt : τ j < s := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hj_ne_last : j ≠ Fin.last n := fun hlast ↦ by
    rw [hlast, hb] at hj_lt; exact lt_irrefl _ (hj_lt.trans hsIoo.2)
  set k : Fin n := j.castPred hj_ne_last
  have hk_low : τ k.castSucc < s := by simpa only [k, Fin.castSucc_castPred] using hj_lt
  have hk_high : s < τ k.succ := by
    by_contra! hge
    have hlt_s : τ k.succ < s := hge.lt_of_ne (hs_not_τ k.succ)
    have hle_j : k.succ ≤ j := S.le_max' k.succ (by simp [S, hlt_s])
    have hk_lt : j < k.succ := by simpa only [k, Fin.castSucc_castPred] using k.castSucc_lt_succ
    exact hk_lt.not_ge hle_j
  exact ⟨τ k.castSucc, τ k.succ, ha ▸ hτ.monotone (Fin.zero_le _), hk_low, hk_high,
    hb ▸ hτ.monotone (Fin.le_last _), (hpieces k).1, (hpieces k).2 s ⟨hk_low, hk_high⟩⟩

/-- A differentiable path on `[a, b]`: `a < b` and `γ` is Bishop-differentiable on `[a, b]`. -/
def IsDiffPath (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ IsBishopDifferentiableOnCompact γ (Icc a b)

/-- Definitional equation for `IsDiffPath`. -/
theorem isDiffPath_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsDiffPath γ a b = (a < b ∧ IsBishopDifferentiableOnCompact γ (Icc a b)) := by rfl

/-- Characterization of `IsDiffPath` via Bishop differentiability on `[a, b]`. -/
@[simp, grind =]
theorem isDiffPath_iff : IsDiffPath γ a b ↔ a < b ∧ IsBishopDifferentiableOnCompact γ (Icc a b) :=
  Iff.rfl

/-- `IsDiffPath γ a b` is equivalent to `a < b` and `ContDiffOn ℝ 1 γ (Set.Icc a b)`. -/
theorem isDiffPath_iff_contDiffOn : IsDiffPath γ a b ↔ a < b ∧ ContDiffOn ℝ 1 γ (Icc a b) :=
  ⟨fun ⟨hab, hd⟩ ↦ ⟨hab, (isBishopDifferentiableOnCompact_Icc_iff_contDiffOn hab).mp hd⟩,
    fun ⟨hab, hc⟩ ↦ ⟨hab, (isBishopDifferentiableOnCompact_Icc_iff_contDiffOn hab).mpr hc⟩⟩

/-- Every differentiable path is piecewise differentiable (with a single subinterval). -/
theorem IsDiffPath.isPiecewiseDiffPath (h : IsDiffPath γ a b) : IsPiecewiseDiffPath γ a b := by
  refine ⟨h.1, h.2.continuousOn, 1, Nat.one_pos, fun i ↦ if i = 0 then a else b, ?_, rfl, rfl,
    fun k ↦ ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases k; simpa using h.2

/-- A smooth path on `[a, b]`: a differentiable path whose derivative `deriv γ` is nonzero at
every interior parameter `t ∈ (a, b)`. -/
def IsSmoothPath (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  IsDiffPath γ a b ∧ ∀ t ∈ Ioo a b, deriv γ t ≠ 0

/-- Definitional equation for `IsSmoothPath`. -/
theorem isSmoothPath_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsSmoothPath γ a b = (IsDiffPath γ a b ∧ ∀ t ∈ Ioo a b, deriv γ t ≠ 0) := by rfl

/-- Characterization of `IsSmoothPath` via interior nonvanishing derivative. -/
@[simp, grind =]
theorem isSmoothPath_iff : IsSmoothPath γ a b ↔ IsDiffPath γ a b ∧ ∀ t ∈ Ioo a b, deriv γ t ≠ 0 :=
  Iff.rfl

/-- Underlying differentiable path of a smooth path. -/
theorem IsSmoothPath.isDiffPath (h : IsSmoothPath γ a b) : IsDiffPath γ a b := h.1

/-- Nonvanishing of `deriv γ` on `(a, b)` for a smooth path. -/
theorem IsSmoothPath.deriv_ne_zero (h : IsSmoothPath γ a b) {t : ℝ} (ht : t ∈ Ioo a b) :
    deriv γ t ≠ 0 := h.2 t ht

/-- Every smooth path is a piecewise smooth path (with a single subinterval). -/
theorem IsSmoothPath.isPiecewiseSmoothPath (h : IsSmoothPath γ a b) :
    IsPiecewiseSmoothPath γ a b := by
  refine ⟨h.1.1, h.1.2.continuousOn, 1, Nat.one_pos, fun i ↦ if i = 0 then a else b, ?_, rfl, rfl,
    fun k ↦ ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases k; exact ⟨by simpa using h.1.2, fun s hs ↦ h.2 s (by simpa using hs)⟩

end Paths

/-! ### 2. Path concatenation (`pathSum`), linear and polygonal paths, and carriers -/

section PathSum

variable {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}

/-- Sum (concatenation) of a path `γ₁` ending at parameter `b₁` with a path `γ₂` starting at
parameter `a₂`, traversed on `[a₁, b₁ + b₂ - a₂]` via the unit-speed shift `t ↦ a₂ + (t - b₁)` for
`t > b₁`. -/
def pathSum (γ₁ : ℝ → ℂ) (b₁ : ℝ) (γ₂ : ℝ → ℂ) (a₂ : ℝ) : ℝ → ℂ :=
  fun t ↦ if t ≤ b₁ then γ₁ t else γ₂ (a₂ + (t - b₁))

/-- Definitional equation for `pathSum`. -/
theorem pathSum_def (γ₁ : ℝ → ℂ) (b₁ : ℝ) (γ₂ : ℝ → ℂ) (a₂ : ℝ) :
    pathSum γ₁ b₁ γ₂ a₂ = fun t ↦ if t ≤ b₁ then γ₁ t else γ₂ (a₂ + (t - b₁)) := by rfl

/-- Pointwise evaluation formula for `pathSum`. -/
theorem pathSum_apply (γ₁ : ℝ → ℂ) (b₁ : ℝ) (γ₂ : ℝ → ℂ) (a₂ t : ℝ) :
    pathSum γ₁ b₁ γ₂ a₂ t = if t ≤ b₁ then γ₁ t else γ₂ (a₂ + (t - b₁)) := by rfl

/-- Evaluation of `pathSum` on the first piece `t ≤ b₁`. -/
theorem pathSum_apply_of_le {t : ℝ} (ht : t ≤ b₁) : pathSum γ₁ b₁ γ₂ a₂ t = γ₁ t := by
  rw [pathSum_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `pathSum` strictly past the join parameter `b₁ < t`. -/
theorem pathSum_apply_of_gt {t : ℝ} (ht : b₁ < t) :
    pathSum γ₁ b₁ γ₂ a₂ t = γ₂ (a₂ + (t - b₁)) := by
  rw [pathSum_apply]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ht.not_ge

/-- Evaluation of `pathSum` at the join parameter `b₁`. -/
@[simp, grind =]
theorem pathSum_self (γ₁ : ℝ → ℂ) (b₁ : ℝ) (γ₂ : ℝ → ℂ) (a₂ : ℝ) :
    pathSum γ₁ b₁ γ₂ a₂ b₁ = γ₁ b₁ := pathSum_apply_of_le le_rfl

/-- At the join parameter `b₁`, when `γ₁ b₁ = γ₂ a₂`, `pathSum` agrees with `γ₂ a₂`. -/
theorem pathSum_apply_join (hjoin : γ₁ b₁ = γ₂ a₂) : pathSum γ₁ b₁ γ₂ a₂ b₁ = γ₂ a₂ :=
  (pathSum_self γ₁ b₁ γ₂ a₂).trans hjoin

/-- Evaluation of `pathSum` on the entire second piece `b₁ ≤ t` when `γ₁ b₁ = γ₂ a₂`. -/
theorem pathSum_apply_of_ge {t : ℝ} (hjoin : γ₁ b₁ = γ₂ a₂) (ht : b₁ ≤ t) :
    pathSum γ₁ b₁ γ₂ a₂ t = γ₂ (a₂ + (t - b₁)) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [hjoin]
  · exact pathSum_apply_of_gt hlt

/-- Concatenating two parameterized paths `γ₁` on `[a₁, b₁]` and `γ₂` on `[a₂, b₂]` with
`γ₁ b₁ = γ₂ a₂` yields a parameterized path on `[a₁, b₁ + b₂ - a₂]`. -/
theorem IsParamPath.pathSum (h₁ : IsParamPath γ₁ a₁ b₁) (h₂ : IsParamPath γ₂ a₂ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂) : IsParamPath (pathSum γ₁ b₁ γ₂ a₂) a₁ (b₁ + b₂ - a₂) := by
  rw [isParamPath_iff_continuousOn]
  have hb : b₁ ≤ b₁ + b₂ - a₂ := by linarith [h₂.lt]
  refine ⟨by linarith [h₁.lt, h₂.lt], ?_⟩
  rw [← Icc_union_Icc_eq_Icc h₁.lt.le hb]
  refine ContinuousOn.union_of_isClosed
    (h₁.continuousOn.congr fun t ht ↦ pathSum_apply_of_le ht.2) ?_ isClosed_Icc isClosed_Icc
  exact (h₂.continuousOn.comp (by fun_prop) fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht ↦ pathSum_apply_of_ge hjoin ht.1

/-- Concatenating two piecewise differentiable paths with matching join endpoint yields a
piecewise differentiable path. -/
theorem IsPiecewiseDiffPath.pathSum (h₁ : IsPiecewiseDiffPath γ₁ a₁ b₁)
    (h₂ : IsPiecewiseDiffPath γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    IsPiecewiseDiffPath (pathSum γ₁ b₁ γ₂ a₂) a₁ (b₁ + b₂ - a₂) := by
  obtain ⟨h₁lt, hpw₁⟩ := isPiecewiseDiffPath_iff_isPiecewiseC1On.mp h₁
  obtain ⟨h₂lt, hpw₂⟩ := isPiecewiseDiffPath_iff_isPiecewiseC1On.mp h₂
  rw [isPiecewiseDiffPath_iff_isPiecewiseC1On]
  have hpw₂' : TauCeti.IsPiecewiseC1On (fun t ↦ γ₂ (a₂ + (t - b₁))) b₁ (b₁ + b₂ - a₂) := by
    have htr := hpw₂.comp_add_const (a₂ - b₁)
    rw [show a₂ - (a₂ - b₁) = b₁ by ring, show b₂ - (a₂ - b₁) = b₁ + b₂ - a₂ by ring] at htr
    exact htr.congr fun t _ ↦ congrArg γ₂ (by ring)
  exact ⟨by linarith, hpw₁.if_le hpw₂' h₁lt.le (by linarith) (by simpa using hjoin)⟩

/-- Image of `[a₁, b₁ + b₂ - a₂]` under `pathSum γ₁ b₁ γ₂ a₂` when `a₁ ≤ b₁`, `a₂ ≤ b₂`, and
`γ₁ b₁ = γ₂ a₂`. -/
theorem image_pathSum_Icc (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    pathSum γ₁ b₁ γ₂ a₂ '' Icc a₁ (b₁ + b₂ - a₂) = γ₁ '' Icc a₁ b₁ ∪ γ₂ '' Icc a₂ b₂ := by
  rw [← Icc_union_Icc_eq_Icc hab₁ (by linarith : b₁ ≤ b₁ + b₂ - a₂), image_union]
  congr 1
  · exact image_congr fun t ht ↦ pathSum_apply_of_le ht.2
  · ext z; simp only [mem_image, mem_Icc]
    exact ⟨fun ⟨t, ⟨ht₁, ht₂⟩, htz⟩ ↦
      ⟨a₂ + (t - b₁), ⟨by linarith, by linarith⟩, (pathSum_apply_of_ge hjoin ht₁).symm.trans htz⟩,
      fun ⟨u, ⟨hu₁, hu₂⟩, huz⟩ ↦ ⟨b₁ + (u - a₂), ⟨by linarith, by linarith⟩,
        (pathSum_apply_of_ge hjoin (by linarith)).trans ((congrArg γ₂ (by ring)).trans huz)⟩⟩

end PathSum

/-- The linear path `t ↦ (1 - t) • z₀ + t • z₁` joining `z₀` and `z₁` on `[0, 1]`. -/
def linPath (z₀ z₁ : ℂ) : ℝ → ℂ := fun t : ℝ ↦ (1 - t) • z₀ + t • z₁

/-- Definitional equation for `linPath`. -/
theorem linPath_def (z₀ z₁ : ℂ) : linPath z₀ z₁ = fun t : ℝ ↦ (1 - t) • z₀ + t • z₁ := by rfl

/-- Pointwise evaluation formula for `linPath`. -/
theorem linPath_apply (z₀ z₁ : ℂ) (t : ℝ) : linPath z₀ z₁ t = (1 - t) • z₀ + t • z₁ := by rfl

/-- Initial value `linPath z₀ z₁ 0 = z₀`. -/
@[simp, grind =]
theorem linPath_zero (z₀ z₁ : ℂ) : linPath z₀ z₁ 0 = z₀ := by simp [linPath_apply]

/-- Terminal value `linPath z₀ z₁ 1 = z₁`. -/
@[simp, grind =]
theorem linPath_one (z₀ z₁ : ℂ) : linPath z₀ z₁ 1 = z₁ := by simp [linPath_apply]

/-- Pointwise derivative `HasDerivAt (linPath z₀ z₁) (z₁ - z₀) t` of a linear path. -/
theorem hasDerivAt_linPath (z₀ z₁ : ℂ) (t : ℝ) : HasDerivAt (linPath z₀ z₁) (z₁ - z₀) t := by
  rw [linPath_def]
  exact ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const z₀).add
    ((hasDerivAt_id' t).smul_const z₁)).congr_deriv
    (by simp only [zero_sub, neg_smul, one_smul]; abel)

/-- Derivative `deriv (linPath z₀ z₁) t = z₁ - z₀` of a linear path. -/
@[simp, grind =]
theorem deriv_linPath (z₀ z₁ : ℂ) (t : ℝ) : deriv (linPath z₀ z₁) t = z₁ - z₀ :=
  (hasDerivAt_linPath z₀ z₁ t).deriv

/-- Every linear path `linPath z₀ z₁` is a differentiable path on `[0, 1]`. -/
theorem isDiffPath_linPath (z₀ z₁ : ℂ) : IsDiffPath (linPath z₀ z₁) 0 1 :=
  isDiffPath_iff_contDiffOn.mpr ⟨zero_lt_one, by rw [linPath_def]; fun_prop⟩

/-- When `z₀ ≠ z₁`, `linPath z₀ z₁` is a smooth path on `[0, 1]`. -/
theorem isSmoothPath_linPath {z₀ z₁ : ℂ} (hne : z₀ ≠ z₁) : IsSmoothPath (linPath z₀ z₁) 0 1 :=
  ⟨isDiffPath_linPath z₀ z₁, fun _ _ ↦ by simp [sub_ne_zero, hne.symm]⟩

/-- The image of `[0, 1]` under `linPath z₀ z₁` is the closed segment `segment ℝ z₀ z₁`. -/
theorem image_linPath_Icc (z₀ z₁ : ℂ) : linPath z₀ z₁ '' Icc 0 1 = segment ℝ z₀ z₁ := by
  rw [linPath_def]; exact (segment_eq_image ℝ z₀ z₁).symm

/-- A polygonal (piecewise linear) path on a proper compact interval `[a, b]`: `a < b` and
`TauCeti.IsPolygonalOnInterval γ a b`. -/
def IsPolygonalPath (γ : ℝ → ℂ) (a b : ℝ) : Prop := a < b ∧ TauCeti.IsPolygonalOnInterval γ a b

/-- Definitional equation for `IsPolygonalPath`. -/
theorem isPolygonalPath_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsPolygonalPath γ a b = (a < b ∧ TauCeti.IsPolygonalOnInterval γ a b) := by rfl

/-- Characterization of `IsPolygonalPath` via `TauCeti.IsPolygonalOnInterval`. -/
@[simp, grind =]
theorem isPolygonalPath_iff {γ : ℝ → ℂ} {a b : ℝ} :
    IsPolygonalPath γ a b ↔ a < b ∧ TauCeti.IsPolygonalOnInterval γ a b := Iff.rfl

/-- Every polygonal path is piecewise differentiable. -/
theorem IsPolygonalPath.isPiecewiseDiffPath {γ : ℝ → ℂ} {a b : ℝ} (h : IsPolygonalPath γ a b) :
    IsPiecewiseDiffPath γ a b :=
  isPiecewiseDiffPath_iff_isPiecewiseC1On.mpr ⟨h.1, h.2.isPiecewiseC1On⟩

/-- Every polygonal path is a parameterized path. -/
theorem IsPolygonalPath.isParamPath {γ : ℝ → ℂ} {a b : ℝ} (h : IsPolygonalPath γ a b) :
    IsParamPath γ a b := h.isPiecewiseDiffPath.isParamPath

/-- Every linear path `linPath z₀ z₁` is a polygonal path on `[0, 1]`. -/
theorem isPolygonalPath_linPath (z₀ z₁ : ℂ) : IsPolygonalPath (linPath z₀ z₁) 0 1 := by
  refine ⟨zero_lt_one, 1, Nat.one_pos, fun i : Fin 2 ↦ (i.val : ℝ),
    fun i j hij ↦ Nat.cast_lt.mpr hij, by simp, by norm_num, fun i t _ ↦ ?_⟩
  fin_cases i
  simp only [Fin.zero_eta, Fin.castSucc_zero, Fin.val_zero, CharP.cast_eq_zero, linPath_zero,
    Fin.succ_zero_eq_one, Fin.val_one, Nat.cast_one, sub_zero, div_one, linPath_one]
  rw [linPath_apply]
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- Concatenating two polygonal paths with matching join endpoint produces a polygonal path. -/
theorem IsPolygonalPath.pathSum {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsPolygonalPath γ₁ a₁ b₁) (h₂ : IsPolygonalPath γ₂ a₂ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    IsPolygonalPath (pathSum γ₁ b₁ γ₂ a₂) a₁ (b₁ + b₂ - a₂) := by
  obtain ⟨h₁lt, N₁, hN₁, s₁, hs₁, ha₁, hb₁, hseg₁⟩ := h₁
  obtain ⟨h₂lt, N₂, hN₂, s₂, hs₂, ha₂, hb₂, hseg₂⟩ := h₂
  let s : Fin (N₁ + N₂ + 1) → ℝ := fun k ↦
    if hk : k.val ≤ N₁ then s₁ ⟨k.val, Nat.lt_succ_of_le hk⟩
    else b₁ + (s₂ ⟨k.val - N₁, by omega⟩ - a₂)
  have hs_le {k : Fin (N₁ + N₂ + 1)} (hk : k.val ≤ N₁) :
      s k = s₁ ⟨k.val, Nat.lt_succ_of_le hk⟩ := by simp [s, hk]
  have hs_gt {k : Fin (N₁ + N₂ + 1)} (hk : ¬ k.val ≤ N₁) :
      s k = b₁ + (s₂ ⟨k.val - N₁, by omega⟩ - a₂) := by simp [s, hk]
  refine ⟨by linarith, N₁ + N₂, by omega, s, ?_, ?_, ?_, ?_⟩
  · intro j k hjk
    have hval : j.val < k.val := hjk
    by_cases hk : k.val ≤ N₁
    · rw [hs_le (hval.le.trans hk), hs_le hk]
      exact hs₁ (show (⟨j.val, _⟩ : Fin (N₁ + 1)) < ⟨k.val, _⟩ from hval)
    · rw [hs_gt hk]
      by_cases hj : j.val ≤ N₁
      · rw [hs_le hj]
        have hj_le : s₁ ⟨j.val, Nat.lt_succ_of_le hj⟩ ≤ b₁ := hb₁ ▸ hs₁.monotone (Fin.le_last _)
        have hk_gt : a₂ < s₂ ⟨k.val - N₁, by omega⟩ :=
          ha₂ ▸ hs₂ (show (0 : Fin (N₂ + 1)) < ⟨k.val - N₁, by omega⟩ by
            simp only [Fin.lt_def, Fin.val_zero]; omega)
        linarith
      · rw [hs_gt hj]
        have hs₂_lt : s₂ ⟨j.val - N₁, by omega⟩ < s₂ ⟨k.val - N₁, by omega⟩ :=
          hs₂ (show (⟨j.val - N₁, _⟩ : Fin (N₂ + 1)) < ⟨k.val - N₁, _⟩ by
            simp only [Fin.lt_def]; omega)
        linarith
  · rw [hs_le (by simp)]; exact ha₁
  · rw [hs_gt (by simp [Fin.val_last]; omega)]
    have hfin : (⟨(Fin.last (N₁ + N₂)).val - N₁, by simp [Fin.val_last]⟩ : Fin (N₂ + 1)) =
        Fin.last N₂ := by ext; simp [Fin.val_last]
    rw [hfin, hb₂]; ring
  · intro i t ht
    by_cases hi : i.val < N₁
    · let i₁ : Fin N₁ := ⟨i.val, hi⟩
      have hsc : s i.castSucc = s₁ i₁.castSucc := by
        rw [hs_le (by simp [Fin.val_castSucc]; omega)]; rfl
      have hss : s i.succ = s₁ i₁.succ := by rw [hs_le (by simp [Fin.val_succ]; omega)]; rfl
      rw [hsc, hss] at ht ⊢
      have hss_le : s₁ i₁.succ ≤ b₁ := hb₁ ▸ hs₁.monotone (Fin.le_last _)
      have hsc_le : s₁ i₁.castSucc ≤ b₁ := (hs₁ i₁.castSucc_lt_succ).le.trans hss_le
      rw [pathSum_apply_of_le (ht.2.trans hss_le), pathSum_apply_of_le hsc_le,
        pathSum_apply_of_le hss_le]
      exact hseg₁ i₁ t ht
    · let i₂ : Fin N₂ := ⟨i.val - N₁, by omega⟩
      have hsc : s i.castSucc = b₁ + (s₂ i₂.castSucc - a₂) := by
        by_cases hc : i.castSucc.val ≤ N₁
        · rw [hs_le hc]
          have heq : i.val = N₁ := by simp [Fin.val_castSucc] at hc; omega
          have h₁' : (⟨i.castSucc.val, Nat.lt_succ_of_le hc⟩ : Fin (N₁ + 1)) = Fin.last N₁ := by
            ext; simp [Fin.val_castSucc, heq]
          have h₂' : i₂.castSucc = 0 := by ext; simp [i₂, heq]
          rw [h₁', hb₁, h₂', ha₂]; ring
        · rw [hs_gt hc]; congr 2
      have hss : s i.succ = b₁ + (s₂ i₂.succ - a₂) := by
        rw [hs_gt (by simp [Fin.val_succ]; omega)]
        have hidx : (⟨i.succ.val - N₁, by omega⟩ : Fin (N₂ + 1)) = i₂.succ := by
          ext; simp [i₂, Fin.val_succ]; omega
        rw [hidx]
      rw [hsc, hss] at ht ⊢
      have hsc_ge : b₁ ≤ b₁ + (s₂ i₂.castSucc - a₂) := by
        linarith [ha₂ ▸ hs₂.monotone (Fin.zero_le i₂.castSucc)]
      have hss_ge : b₁ ≤ b₁ + (s₂ i₂.succ - a₂) := by
        linarith [ha₂ ▸ hs₂.monotone (Fin.zero_le i₂.succ)]
      rw [pathSum_apply_of_ge hjoin (hsc_ge.trans ht.1), pathSum_apply_of_ge hjoin hsc_ge,
        pathSum_apply_of_ge hjoin hss_ge,
        show a₂ + (b₁ + (s₂ i₂.castSucc - a₂) - b₁) = s₂ i₂.castSucc by ring,
        show a₂ + (b₁ + (s₂ i₂.succ - a₂) - b₁) = s₂ i₂.succ by ring,
        show (t - (b₁ + (s₂ i₂.castSucc - a₂))) /
          (b₁ + (s₂ i₂.succ - a₂) - (b₁ + (s₂ i₂.castSucc - a₂))) =
          (a₂ + (t - b₁) - s₂ i₂.castSucc) / (s₂ i₂.succ - s₂ i₂.castSucc) by congr 1 <;> ring]
      exact hseg₂ i₂ (a₂ + (t - b₁)) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Iterated path sum `linPath (z 0) (z 1) + ... + linPath (z m) (z (m + 1))` of `m + 1` linear
paths joining consecutive vertices `z : Fin (m + 2) → ℂ`, parameterized on `[0, m + 1]`. -/
def polygonalChain : ∀ {m : ℕ}, (Fin (m + 2) → ℂ) → ℝ → ℂ
  | 0, z => linPath (z 0) (z 1)
  | m + 1, z =>
    pathSum (polygonalChain (fun i : Fin (m + 2) ↦ z i.castSucc)) ((m : ℝ) + 1)
      (linPath (z (Fin.last (m + 1)).castSucc) (z (Fin.last (m + 2)))) 0

private theorem polygonalChain_zero (z : Fin 2 → ℂ) :
    polygonalChain z = linPath (z 0) (z 1) := by rfl

private theorem polygonalChain_succ {m : ℕ} (z : Fin (m + 3) → ℂ) :
    polygonalChain z =
      pathSum (polygonalChain (fun i : Fin (m + 2) ↦ z i.castSucc)) ((m : ℝ) + 1)
        (linPath (z (Fin.last (m + 1)).castSucc) (z (Fin.last (m + 2)))) 0 := by rfl

/-- Terminal value `polygonalChain z (m + 1) = z (Fin.last (m + 1))` of a polygonal chain. -/
@[simp, grind =]
theorem polygonalChain_apply_last :
    ∀ {m : ℕ} (z : Fin (m + 2) → ℂ), polygonalChain z ((m : ℝ) + 1) = z (Fin.last (m + 1))
  | 0, z => by rw [polygonalChain_zero]; simp
  | m + 1, z => by
    rw [polygonalChain_succ, pathSum_apply_of_gt (by push_cast; linarith),
      show (0 : ℝ) + (((m + 1 : ℕ) : ℝ) + 1 - ((m : ℝ) + 1)) = 1 by push_cast; ring, linPath_one]

/-- Every vertex chain `polygonalChain z` (`z : Fin (m + 2) → ℂ`) is a polygonal path on
`[0, m + 1]`. -/
theorem isPolygonalPath_polygonalChain :
    ∀ {m : ℕ} (z : Fin (m + 2) → ℂ), IsPolygonalPath (polygonalChain z) 0 ((m : ℝ) + 1)
  | 0, z => by rw [polygonalChain_zero]; simpa using isPolygonalPath_linPath (z 0) (z 1)
  | m + 1, z => by
    rw [polygonalChain_succ]
    have hprev := isPolygonalPath_polygonalChain (fun i : Fin (m + 2) ↦ z i.castSucc)
    have hlin := isPolygonalPath_linPath (z (Fin.last (m + 1)).castSucc) (z (Fin.last (m + 2)))
    have hsum := hprev.pathSum hlin (by rw [polygonalChain_apply_last, linPath_zero])
    rwa [show ((m : ℝ) + 1) + 1 - 0 = ((m + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at hsum

/-- The carrier `car(γ) = closure (γ '' [a, b])` of a curve `γ` on `[a, b]`. -/
def pathCarrier (γ : ℝ → ℂ) (a b : ℝ) : Set ℂ := closure (γ '' Icc a b)

/-- Definitional equation for `pathCarrier`. -/
theorem pathCarrier_def (γ : ℝ → ℂ) (a b : ℝ) : pathCarrier γ a b = closure (γ '' Icc a b) := by
  rfl

/-- For a parameterized path `γ` on `[a, b]`, `pathCarrier γ a b = γ '' [a, b]`. -/
@[grind =]
theorem IsParamPath.pathCarrier_eq_image {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamPath γ a b) :
    pathCarrier γ a b = γ '' Icc a b :=
  (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed.closure_eq

/-- The carrier of a parameterized path is compact in `ℂ`. -/
theorem IsParamPath.isCompact_pathCarrier {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamPath γ a b) :
    IsCompact (pathCarrier γ a b) :=
  hγ.pathCarrier_eq_image ▸ isCompact_Icc.image_of_continuousOn hγ.continuousOn

/-- The carrier of a parameterized path is nonempty. -/
theorem IsParamPath.nonempty_pathCarrier {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamPath γ a b) :
    (pathCarrier γ a b).Nonempty := ⟨γ a, subset_closure ⟨a, left_mem_Icc.mpr hγ.lt.le, rfl⟩⟩

/-- The carrier `pathCarrier γ a b` is closed. -/
theorem isClosed_pathCarrier (γ : ℝ → ℂ) (a b : ℝ) : IsClosed (pathCarrier γ a b) :=
  isClosed_closure

/-- Every point `γ t` for `t ∈ [a, b]` belongs to `pathCarrier γ a b`. -/
theorem mem_pathCarrier_of_mem_Icc {γ : ℝ → ℂ} {a b t : ℝ} (ht : t ∈ Icc a b) :
    γ t ∈ pathCarrier γ a b := subset_closure (mem_image_of_mem γ ht)

/-- The carrier of `linPath z₀ z₁` on `[0, 1]` is the closed segment `segment ℝ z₀ z₁`. -/
@[simp, grind =]
theorem pathCarrier_linPath (z₀ z₁ : ℂ) : pathCarrier (linPath z₀ z₁) 0 1 = segment ℝ z₀ z₁ := by
  rw [(isDiffPath_linPath z₀ z₁).isPiecewiseDiffPath.isParamPath.pathCarrier_eq_image,
    image_linPath_Icc]

/-- The carrier of a concatenated path is the union of the two component carriers. -/
theorem pathCarrier_pathSum {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hab₁ : a₁ ≤ b₁) (hab₂ : a₂ ≤ b₂) (hjoin : γ₁ b₁ = γ₂ a₂) :
    pathCarrier (pathSum γ₁ b₁ γ₂ a₂) a₁ (b₁ + b₂ - a₂) =
      pathCarrier γ₁ a₁ b₁ ∪ pathCarrier γ₂ a₂ b₂ := by
  rw [pathCarrier_def, pathCarrier_def, pathCarrier_def, image_pathSum_Icc hab₁ hab₂ hjoin,
    closure_union]

end Papers.arxiv_2502_09784

end

end
