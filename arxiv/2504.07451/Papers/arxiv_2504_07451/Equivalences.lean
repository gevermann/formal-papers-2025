module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Westerhout, Xin Guo, Hien Duy Nguyen,
   "Continuity conditions weaker than lower semi-continuity", arXiv:2504.07451,
   https://arxiv.org/abs/2504.07451v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07451.Defs
public import Mathlib.Topology.Sequences
public import Mathlib.Data.List.TFAE

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Continuity Conditions Weaker Than Lower Semi-Continuity: Equivalent Formulations and Subnets

This module formalizes the equivalent characterizations and subnet extraction lemmas from
Section 2.2 and Section 4.1 of Jacob Westerhout, Xin Guo, and Hien Duy Nguyen, *"Continuity
conditions weaker than lower semi-continuity"* (`arXiv:2504.07451v1`).

Specifically, we establish neighborhood and sequential filter characterizations for pointwise `WLC`,
`PLC`, `TWLC`, and `SLPC`; the infimum-approximating net construction; the four-way `List.TFAE`
characterization of pointwise `TWLC`; the closedness and sequential closedness equivalences for
global `LPC` and `SLPC`; the minimizing-net and minimizer-net characterizations of pointwise
`QRGI` and `RGI`; the countability of jump intervals for arbitrary `EReal`-valued functions and the
resulting characterization of global `PLC`; and the monotone/strictly antitone subnet and
first-countable subsequence extraction lemmas.

## Main declarations

- `isWLCAt_iff_forall_mem`, `isPLCAt_iff_forall_mem`, `isTWLCAt_iff_forall_mem`,
  `isSLPCAt_iff_eventually_lt`: neighborhood and sequential filter characterizations.
- `exists_minimizingNet_of_forall_nhds_iInf_le`: construction of a convergent minimizing net when
  every neighborhood has infimum bounded above by the global infimum.
- `isTWLCAt_tfae`, `isTWLCAt_iff_exists_le_liminf`,
  `isTWLCAt_iff_exists_forall_net_le_liminf`, `isTWLCAt_iff_forall_net_exists_le_liminf`:
  four-way `liminf` and net characterization of pointwise `TWLC`.
- `isLPC_tfae`, `isLPC_iff_isClosed_epigraph_range`, `isLPC_iff_forall_isClosed_sublevel`,
  `isSLPC_tfae`, `isSLPC_iff_isSeqClosed_epigraph_range`, `isSLPC_iff_forall_isSeqClosed_sublevel`:
  closedness and sequential closedness characterizations of global `LPC` and `SLPC`.
- `exists_nhds_iInf_gt_iff_not_exists_minimizingNet`,
  `forall_nhds_iInf_mem_image_iff_exists_net_argmin`, `isQRGIAt_iff_not_exists_minimizingNet`,
  `isRGIAt_iff_not_exists_minimizingNet`: minimizing-net characterizations of `QRGI` and `RGI`.
- `countable_jumps`, `isPLC_iff_countable_jumps_and`: countability of jump intervals and
  characterization of global `PLC`.
- `exists_strictAnti_subnet_of_tendsto_iInf`, `exists_strictAnti_subnet_of_tendsto_iInf_real`:
  extraction of a non-trivial strictly antitone cofinal subnet from a non-eventually-constant net
  converging to its global infimum.
- `exists_monotone_subseq_of_tendsto`, `exists_strictMono_subseq_of_tendsto`: extraction of
  monotone and strictly monotone subsequences on first-countable spaces.

## Source correspondence

- Source file: `main.tex` (Section 2.2 and Section 4.1).
- Neighborhood and filter characterizations: `isWLCAt_iff_forall_mem`, `isPLCAt_iff_forall_mem`,
  `isTWLCAt_iff_forall_mem`, `isSLPCAt_iff_eventually_lt`.
- Section 2.2 propositions: `isTWLCAt_tfae`, `isLPC_tfae`, `isSLPC_tfae`,
  `isQRGIAt_iff_not_exists_minimizingNet`, `isRGIAt_iff_not_exists_minimizingNet`,
  `countable_jumps`, `isPLC_iff_countable_jumps_and`.
- Section 4.1 subnet and subsequence lemmas: `exists_strictAnti_subnet_of_tendsto_iInf`,
  `exists_strictAnti_subnet_of_tendsto_iInf_real`, `exists_monotone_subseq_of_tendsto`,
  `exists_strictMono_subseq_of_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_07451

open Filter Function Set Topology

universe u

/-! ### 1. Neighborhood and Sequential Filter Characterizations -/

section FilterCharacterizations

/-- Pointwise `WLC` expressed via pointwise inequalities on a neighborhood. -/
theorem isWLCAt_iff_forall_mem {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X} :
    IsWLCAt f x ↔ ∀ y : X, f y < f x → ∃ U ∈ 𝓝 x, ∀ z ∈ U, f y ≤ f z := by
  rw [isWLCAt_def]
  simp only [le_iInf₂_iff]

/-- Pointwise `PLC` expressed via pointwise inequalities on a neighborhood. -/
theorem isPLCAt_iff_forall_mem {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X} :
    IsPLCAt f x ↔
      ∀ y : X, f y < f x → ¬ IsJumpPoint f x y → ∃ U ∈ 𝓝 x, ∀ z ∈ U, f y ≤ f z := by
  rw [isPLCAt_def]
  simp only [le_iInf₂_iff]

/-- Pointwise `TWLC` expressed via pointwise inequalities on a neighborhood. -/
theorem isTWLCAt_iff_forall_mem {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X} :
    IsTWLCAt f x ↔ ∃ y : X, ∃ U ∈ 𝓝 x, ∀ z ∈ U, f y ≤ f z := by
  rw [isTWLCAt_def]
  simp only [le_iInf₂_iff]

private theorem forall_lt_liminf_iff_eventually_lt {X : Type*} (f : X → EReal) (x : X)
    (F : Filter X) :
    (∀ y : X, f y < f x → f y < liminf f F) ↔
      (∀ y : X, f y < f x → ∀ᶠ z in F, f y < f z) := by
  refine ⟨fun h y hy ↦ Filter.eventually_lt_of_lt_liminf (h y hy), fun h y hy ↦ ?_⟩
  have hy_ev : ∀ᶠ z in F, f y < f z := h y hy
  have hy_le : f y ≤ liminf f F :=
    le_liminf_of_le (by isBoundedDefault) (hy_ev.mono fun _ hz ↦ hz.le)
  refine lt_of_le_of_ne hy_le fun heq ↦ ?_
  have hnot : ¬ ∀ᶠ z in F, f x ≤ f z := fun hfx ↦
    hy.not_ge ((le_liminf_of_le (by isBoundedDefault) hfx).trans_eq heq.symm)
  have hfreq : ∃ᶠ z in F, f z < f x := by
    simpa only [Filter.not_eventually, not_le] using hnot
  obtain ⟨z₀, hfz₀x, hyfz₀⟩ := (hfreq.and_eventually hy_ev).exists
  have hz₀_le : f z₀ ≤ liminf f F :=
    le_liminf_of_le (by isBoundedDefault) ((h z₀ hfz₀x).mono fun _ hz ↦ hz.le)
  exact hyfz₀.not_ge (hz₀_le.trans_eq heq.symm)

/-- Sequential neighborhood-filter strict-inequality characterization of pointwise `SLPC`. -/
theorem isSLPCAt_iff_eventually_lt {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X} :
    IsSLPCAt f x ↔
      ∀ y : X, f y < f x → ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → ∀ᶠ n in atTop, f y < f (u n) := by
  rw [isSLPCAt_def]
  refine ⟨fun h y hy u hu ↦ ?_, fun h y hy u hu ↦ ?_⟩
  · have h' := (forall_lt_liminf_iff_eventually_lt f x (map u atTop)).mp (fun z hz ↦ h z hz u hu)
    simpa only [eventually_map] using h' y hy
  · have h' := (forall_lt_liminf_iff_eventually_lt f x (map u atTop)).mpr
      (fun z hz ↦ by simpa only [eventually_map] using h z hz u hu)
    exact h' y hy

end FilterCharacterizations

/-! ### 2. Infimum-Approximating Net Construction and `TWLC` Equivalences -/

section TWLCEquivalences

private structure NhdsApproxPair {X : Type u} [TopologicalSpace X] (f : X → EReal) (x : X) where
  set : Set X
  val : EReal
  mem_nhds : set ∈ 𝓝 x
  iInf_lt : (⨅ z, f z) < val

private instance {X : Type u} [TopologicalSpace X] (f : X → EReal) (x : X) :
    Preorder (NhdsApproxPair f x) where
  le p q := q.set ⊆ p.set ∧ q.val ≤ p.val
  le_refl _ := ⟨Subset.rfl, le_rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hqr.1.trans hpq.1, hqr.2.trans hpq.2⟩

private instance {X : Type u} [TopologicalSpace X] (f : X → EReal) (x : X) :
    IsDirectedOrder (NhdsApproxPair f x) where
  directed p q :=
    ⟨⟨p.set ∩ q.set, min p.val q.val, inter_mem p.mem_nhds q.mem_nhds,
      lt_min p.iInf_lt q.iInf_lt⟩,
      ⟨inter_subset_left, min_le_left _ _⟩, ⟨inter_subset_right, min_le_right _ _⟩⟩

private def TrivialNetIdx : Type u := PUnit.{u + 1}

private instance : Preorder TrivialNetIdx.{u} where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

private instance : IsDirectedOrder TrivialNetIdx.{u} where
  directed _ _ := ⟨PUnit.unit, trivial, trivial⟩

/-- If every neighborhood of `x` has infimum bounded above by the global infimum of `f`, then
there exists a minimizing net for `f` converging to `x`. -/
theorem exists_minimizingNet_of_forall_nhds_iInf_le {X : Type u} [TopologicalSpace X]
    (f : X → EReal) (x : X) (h : ∀ U ∈ 𝓝 x, (⨅ z ∈ U, f z) ≤ ⨅ z, f z) :
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (u : I → X),
      Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u := by
  by_cases hTop : (⨅ z, f z) = ⊤
  · refine ⟨TrivialNetIdx.{u}, inferInstance, inferInstance, ⟨PUnit.unit⟩, fun _ ↦ x,
      tendsto_const_nhds, ?_⟩
    rw [isMinimizingNet_def, hTop]
    have hfx : f x = ⊤ := top_le_iff.mp (hTop ▸ iInf_le f x)
    simp only [comp_def, hfx, tendsto_const_nhds]
  · have hltTop : (⨅ z, f z) < ⊤ := lt_top_iff_ne_top.mpr hTop
    have hex : ∀ α : NhdsApproxPair f x, ∃ z ∈ α.set, f z < α.val := by
      intro α
      by_contra! hno
      exact ((h α.set α.mem_nhds).trans_lt α.iInf_lt).not_ge (le_iInf₂ hno)
    let u : NhdsApproxPair f x → X := fun α ↦ Classical.choose (hex α)
    have hu_mem : ∀ α, u α ∈ α.set := fun α ↦ (Classical.choose_spec (hex α)).1
    have hu_lt : ∀ α, f (u α) < α.val := fun α ↦ (Classical.choose_spec (hex α)).2
    have instNon : Nonempty (NhdsApproxPair f x) := ⟨⟨Set.univ, ⊤, univ_mem, hltTop⟩⟩
    refine ⟨NhdsApproxPair f x, inferInstance, inferInstance, instNon, u, ?_, ?_⟩
    · rw [Filter.tendsto_def]
      intro U hU
      rw [mem_atTop_sets]
      exact ⟨⟨U, ⊤, hU, hltTop⟩, fun β hβ ↦ hβ.1 (hu_mem β)⟩
    · rw [isMinimizingNet_def, tendsto_order]
      refine ⟨fun a ha ↦ Eventually.of_forall fun β ↦ ha.trans_le (iInf_le f (u β)),
        fun b hb ↦ eventually_atTop.mpr ⟨⟨Set.univ, b, univ_mem, hb⟩,
          fun β hβ ↦ (hu_lt β).trans_le hβ.2⟩⟩

private theorem liminf_nhds_le_liminf_comp {X I : Type*} [TopologicalSpace X] [Preorder I]
    {f : X → EReal} {u : I → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    liminf f (𝓝 x) ≤ liminf (f ∘ u) atTop := by
  rw [liminf_nhds_eq_iSup_iInf]
  refine iSup₂_le fun U hU ↦ le_liminf_of_le (by isBoundedDefault) ?_
  exact Filter.Eventually.mono (hu hU) fun α hα ↦ iInf₂_le (u α) hα

/-- Four-way equivalence (`List.TFAE`) for pointwise transfer weak lower continuity (`TWLC`). -/
theorem isTWLCAt_tfae {X : Type u} [TopologicalSpace X] (f : X → EReal) (x : X) :
    List.TFAE [
      IsTWLCAt f x,
      ∃ y : X, f y ≤ liminf f (𝓝 x),
      ∃ y : X, ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
        Tendsto u atTop (𝓝 x) → f y ≤ liminf (f ∘ u) atTop,
      ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
        Tendsto u atTop (𝓝 x) → ∃ y : X, f y ≤ liminf (f ∘ u) atTop
    ] := by
  tfae_have 1 → 2 := by
    rw [isTWLCAt_def, liminf_nhds_eq_iSup_iInf]
    rintro ⟨y, U, hU, hyU⟩
    exact ⟨y, hyU.trans (le_biSup (fun V ↦ ⨅ z ∈ V, f z) hU)⟩
  tfae_have 2 → 3 := by
    rintro ⟨y, hy⟩
    exact ⟨y, fun u hu ↦ hy.trans (liminf_nhds_le_liminf_comp hu)⟩
  tfae_have 3 → 4 := by
    rintro ⟨y, hy⟩ I _ _ _ u hu
    exact ⟨y, hy u hu⟩
  tfae_have 4 → 1 := by
    intro h4
    rw [isTWLCAt_def]
    by_cases hU : ∃ U ∈ 𝓝 x, (⨅ z, f z) < ⨅ z ∈ U, f z
    · obtain ⟨U, hU, hlt⟩ := hU
      have hy : ∃ y : X, f y < ⨅ z ∈ U, f z := by
        by_contra! hno
        exact hlt.not_ge (le_iInf hno)
      obtain ⟨y, hy⟩ := hy
      exact ⟨y, U, hU, hy.le⟩
    · push Not at hU
      obtain ⟨I, _, _, _, u, hu, hmin⟩ := exists_minimizingNet_of_forall_nhds_iInf_le f x hU
      obtain ⟨y, hy⟩ := h4 u hu
      rw [isMinimizingNet_def] at hmin
      rw [hmin.liminf_eq] at hy
      refine ⟨y, Set.univ, univ_mem, ?_⟩
      simpa only [iInf_univ] using hy
  tfae_finish

/-- Pointwise `TWLC` characterized via the neighborhood `liminf`. -/
theorem isTWLCAt_iff_exists_le_liminf {X : Type*} [TopologicalSpace X]
    {f : X → EReal} {x : X} :
    IsTWLCAt f x ↔ ∃ y : X, f y ≤ liminf f (𝓝 x) :=
  (isTWLCAt_tfae f x).out 1 2

/-- Pointwise `TWLC` characterized via a uniform witness across all convergent nets. -/
theorem isTWLCAt_iff_exists_forall_net_le_liminf {X : Type u} [TopologicalSpace X]
    {f : X → EReal} {x : X} :
    IsTWLCAt f x ↔
      ∃ y : X, ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
        Tendsto u atTop (𝓝 x) → f y ≤ liminf (f ∘ u) atTop :=
  (isTWLCAt_tfae f x).out 1 3

/-- Pointwise `TWLC` characterized via netwise witnesses across all convergent nets. -/
theorem isTWLCAt_iff_forall_net_exists_le_liminf {X : Type u} [TopologicalSpace X]
    {f : X → EReal} {x : X} :
    IsTWLCAt f x ↔
      ∀ {I : Type u} [Preorder I] [IsDirectedOrder I] [Nonempty I] (u : I → X),
        Tendsto u atTop (𝓝 x) → ∃ y : X, f y ≤ liminf (f ∘ u) atTop :=
  (isTWLCAt_tfae f x).out 1 4

end TWLCEquivalences

/-! ### 3. Closedness and Sequential Closedness Equivalences for `LPC` and `SLPC` -/

section LPCAndSLPCEquivalences

/-- Three-way equivalence (`List.TFAE`) for global lower pseudo-continuity (`LPC`). -/
theorem isLPC_tfae {X : Type*} [TopologicalSpace X] (f : X → EReal) :
    List.TFAE [
      IsLPC f,
      IsClosed {p : X × Set.range f | f p.1 ≤ (p.2 : EReal)},
      ∀ lam ∈ Set.range f, IsClosed {x : X | f x ≤ lam}
    ] := by
  tfae_have 1 → 2 := by
    intro hf
    rw [isLPC_def] at hf
    simp_rw [isLPCAt_iff_eventually_lt] at hf
    rw [← isOpen_compl_iff, isOpen_iff_eventually]
    rintro ⟨x, ⟨_, y, rfl⟩⟩ hmem
    have hxy : f y < f x := by simpa only [mem_compl_iff, mem_ofPred_eq, not_le] using hmem
    by_cases hbtwn : ∃ w : X, f y < f w ∧ f w < f x
    · obtain ⟨w, hyw, hwx⟩ := hbtwn
      have hU : {z : X | f w < f z} ∈ 𝓝 x := hf x w hwx
      have hV : (Subtype.val ⁻¹' Iio (f w) : Set (Set.range f)) ∈
          𝓝 (⟨f y, y, rfl⟩ : Set.range f) :=
        (isOpen_Iio.preimage continuous_subtype_val).mem_nhds hyw
      filter_upwards [prod_mem_nhds hU hV] with ⟨z, ⟨_, w', rfl⟩⟩ ⟨hz, hw'⟩
      simp only [mem_compl_iff, mem_ofPred_eq, not_le]
      exact lt_trans hw' hz
    · have hU : {z : X | f y < f z} ∈ 𝓝 x := hf x y hxy
      have hV : (Subtype.val ⁻¹' Iio (f x) : Set (Set.range f)) ∈
          𝓝 (⟨f y, y, rfl⟩ : Set.range f) :=
        (isOpen_Iio.preimage continuous_subtype_val).mem_nhds hxy
      filter_upwards [prod_mem_nhds hU hV] with ⟨z, ⟨_, w', rfl⟩⟩ ⟨hz, hw'⟩
      simp only [mem_compl_iff, mem_ofPred_eq, not_le]
      have hw'y : f w' ≤ f y := by
        by_contra! hyw'
        exact hbtwn ⟨w', hyw', hw'⟩
      exact hw'y.trans_lt hz
  tfae_have 2 → 3 := by
    intro hE lam hlam
    exact hE.preimage (Continuous.prodMk_left ⟨lam, hlam⟩)
  tfae_have 3 → 1 := by
    intro hsub
    rw [isLPC_def]
    intro x
    rw [isLPCAt_iff_eventually_lt]
    intro y hy
    have hopen : IsOpen {z : X | f y < f z} := by
      simpa only [← isClosed_compl_iff, compl_ofPred, not_lt] using hsub (f y) ⟨y, rfl⟩
    exact hopen.mem_nhds hy
  tfae_finish

/-- Global `LPC` is equivalent to closedness of the restricted epigraph in `X × Set.range f`. -/
theorem isLPC_iff_isClosed_epigraph_range {X : Type*} [TopologicalSpace X] {f : X → EReal} :
    IsLPC f ↔ IsClosed {p : X × Set.range f | f p.1 ≤ (p.2 : EReal)} :=
  (isLPC_tfae f).out 1 2

/-- Global `LPC` is equivalent to closedness of all sublevel sets indexed by `Set.range f`. -/
theorem isLPC_iff_forall_isClosed_sublevel {X : Type*} [TopologicalSpace X] {f : X → EReal} :
    IsLPC f ↔ ∀ lam ∈ Set.range f, IsClosed {x : X | f x ≤ lam} :=
  (isLPC_tfae f).out 1 3

/-- Three-way equivalence (`List.TFAE`) for global sequential lower pseudo-continuity
(`SLPC`). -/
theorem isSLPC_tfae {X : Type*} [TopologicalSpace X] (f : X → EReal) :
    List.TFAE [
      IsSLPC f,
      IsSeqClosed {p : X × Set.range f | f p.1 ≤ (p.2 : EReal)},
      ∀ lam ∈ Set.range f, IsSeqClosed {x : X | f x ≤ lam}
    ] := by
  tfae_have 1 → 2 := by
    intro hf p ⟨x, ⟨_, y, rfl⟩⟩ hp hlim
    rw [isSLPC_def] at hf
    simp_rw [isSLPCAt_iff_eventually_lt] at hf
    have hu : Tendsto (fun n ↦ (p n).1) atTop (𝓝 x) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hv : Tendsto (fun n ↦ ((p n).2 : EReal)) atTop (𝓝 (f y)) :=
      (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim
    by_contra hmem
    have hxy : f y < f x := by simpa only [mem_ofPred_eq, not_le] using hmem
    by_cases hbtwn : ∃ w : X, f y < f w ∧ f w < f x
    · obtain ⟨w, hyw, hwx⟩ := hbtwn
      have ev1 : ∀ᶠ n in atTop, f w < f (p n).1 := hf x w hwx _ hu
      have ev2 : ∀ᶠ n in atTop, ((p n).2 : EReal) < f w := hv (Iio_mem_nhds hyw)
      obtain ⟨n, hn1, hn2⟩ := (ev1.and ev2).exists
      exact (hn1.trans_le (hp n)).not_gt hn2
    · have ev1 : ∀ᶠ n in atTop, f y < f (p n).1 := hf x y hxy _ hu
      have ev2 : ∀ᶠ n in atTop, ((p n).2 : EReal) < f x := hv (Iio_mem_nhds hxy)
      obtain ⟨n, hn1, hn2⟩ := (ev1.and ev2).exists
      obtain ⟨w', hw'⟩ := (p n).2.2
      have hw'y : ((p n).2 : EReal) ≤ f y := by
        rw [← hw']
        by_contra! hyw'
        exact hbtwn ⟨w', hyw', hw'.symm ▸ hn2⟩
      exact (hn1.trans_le (hp n)).not_ge hw'y
  tfae_have 2 → 3 := by
    intro hE lam hlam u x hu hlim
    exact hE hu ((Continuous.prodMk_left ⟨lam, hlam⟩).continuousAt.tendsto.comp hlim)
  tfae_have 3 → 1 := by
    intro hsub
    rw [isSLPC_def]
    intro x
    rw [isSLPCAt_iff_eventually_lt]
    intro y hy u hu
    by_contra! hnot
    have hfreq : ∃ᶠ n in atTop, f (u n) ≤ f y := by
      simpa only [Filter.not_eventually, not_lt] using hnot
    obtain ⟨φ, hφ_strict, hφ_mem⟩ := extraction_of_frequently_atTop hfreq
    have hlim : Tendsto (u ∘ φ) atTop (𝓝 x) := hu.comp hφ_strict.tendsto_atTop
    exact hy.not_ge (hsub (f y) ⟨y, rfl⟩ hφ_mem hlim)
  tfae_finish

/-- Global `SLPC` is equivalent to sequential closedness of the restricted epigraph in
`X × Set.range f`. -/
theorem isSLPC_iff_isSeqClosed_epigraph_range {X : Type*} [TopologicalSpace X] {f : X → EReal} :
    IsSLPC f ↔ IsSeqClosed {p : X × Set.range f | f p.1 ≤ (p.2 : EReal)} :=
  (isSLPC_tfae f).out 1 2

/-- Global `SLPC` is equivalent to sequential closedness of all sublevel sets indexed by
`Set.range f`. -/
theorem isSLPC_iff_forall_isSeqClosed_sublevel {X : Type*} [TopologicalSpace X] {f : X → EReal} :
    IsSLPC f ↔ ∀ lam ∈ Set.range f, IsSeqClosed {x : X | f x ≤ lam} :=
  (isSLPC_tfae f).out 1 3

end LPCAndSLPCEquivalences

/-! ### 4. Minimizing-Net Characterizations of `QRGI` and `RGI` -/

section QRGIAndRGI

private structure NhdsSet {X : Type u} [TopologicalSpace X] (x : X) where
  set : Set X
  mem_nhds : set ∈ 𝓝 x

private instance {X : Type u} [TopologicalSpace X] (x : X) : Preorder (NhdsSet x) where
  le V W := W.set ⊆ V.set
  le_refl _ := Subset.rfl
  le_trans _ _ _ h1 h2 := h2.trans h1

private instance {X : Type u} [TopologicalSpace X] (x : X) : IsDirectedOrder (NhdsSet x) where
  directed V W :=
    ⟨⟨V.set ∩ W.set, inter_mem V.mem_nhds W.mem_nhds⟩, inter_subset_left, inter_subset_right⟩

private instance {X : Type u} [TopologicalSpace X] (x : X) : Nonempty (NhdsSet x) :=
  ⟨⟨Set.univ, univ_mem⟩⟩

/-- Existence of a neighborhood of `x` with strictly larger infimum is equivalent to the
non-existence of a minimizing net converging to `x`. -/
theorem exists_nhds_iInf_gt_iff_not_exists_minimizingNet {X : Type u} [TopologicalSpace X]
    {f : X → EReal} {x : X} :
    (∃ U ∈ 𝓝 x, (⨅ z, f z) < ⨅ z ∈ U, f z) ↔
      ¬ ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (u : I → X),
        Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, hlt⟩ ⟨I, _, _, _, u, hu, hmin⟩
    have hev : ∀ᶠ α in atTop, (⨅ z ∈ U, f z) ≤ f (u α) :=
      Filter.Eventually.mono (hu hU) fun α hα ↦ iInf₂_le (u α) hα
    have hle : (⨅ z ∈ U, f z) ≤ liminf (f ∘ u) atTop :=
      le_liminf_of_le (by isBoundedDefault) hev
    rw [isMinimizingNet_def] at hmin
    rw [hmin.liminf_eq] at hle
    exact hlt.not_ge hle
  · intro hnot
    by_contra! hU
    exact hnot (exists_minimizingNet_of_forall_nhds_iInf_le f x hU)

/-- Every neighborhood of `x` meeting `argmin f` is equivalent to the existence of a net in
`argmin f` converging to `x`. -/
theorem forall_nhds_iInf_mem_image_iff_exists_net_argmin {X : Type u} [TopologicalSpace X]
    {f : X → EReal} {x : X} :
    (∀ V ∈ 𝓝 x, (⨅ z, f z) ∈ f '' V) ↔
      ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (u : I → X),
        (∀ α, u α ∈ argmin f) ∧ Tendsto u atTop (𝓝 x) := by
  refine ⟨fun h ↦ ?_, fun ⟨I, _, _, _, u, harg, hu⟩ V hV ↦ ?_⟩
  · let u : NhdsSet x → X := fun V ↦ Classical.choose (h V.set V.mem_nhds)
    have hu_mem : ∀ V, u V ∈ V.set := fun V ↦ (Classical.choose_spec (h V.set V.mem_nhds)).1
    have hu_eq : ∀ V, f (u V) = ⨅ z, f z :=
      fun V ↦ (Classical.choose_spec (h V.set V.mem_nhds)).2
    refine ⟨NhdsSet x, inferInstance, inferInstance, inferInstance, u,
      fun V ↦ (mem_argmin_iff f (u V)).mpr (hu_eq V), ?_⟩
    rw [Filter.tendsto_def]
    intro W hW
    rw [mem_atTop_sets]
    exact ⟨⟨W, hW⟩, fun V hV ↦ hV (hu_mem V)⟩
  · obtain ⟨α₀, hα₀⟩ := mem_atTop_sets.mp (hu hV)
    exact ⟨u α₀, hα₀ α₀ le_rfl, (mem_argmin_iff f (u α₀)).mp (harg α₀)⟩

/-- Pointwise `QRGI` characterized via minimizing nets and minimizer nets converging to `x`. -/
theorem isQRGIAt_iff_not_exists_minimizingNet {X : Type u} [TopologicalSpace X]
    {f : X → EReal} {x : X} :
    IsQRGIAt f x ↔
      (¬ ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (u : I → X),
        Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u) ∨
      (∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (u : I → X),
        (∀ α, u α ∈ argmin f) ∧ Tendsto u atTop (𝓝 x)) := by
  rw [isQRGIAt_def, or_comm, exists_nhds_iInf_gt_iff_not_exists_minimizingNet,
    forall_nhds_iInf_mem_image_iff_exists_net_argmin]

/-- Pointwise `RGI` characterized via minimizing nets converging to `x` and global attainment. -/
theorem isRGIAt_iff_not_exists_minimizingNet {X : Type u} [TopologicalSpace X]
    {f : X → EReal} {x : X} :
    IsRGIAt f x ↔
      (¬ ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (u : I → X),
        Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u) ∨
      f x = ⨅ z, f z := by
  rw [isRGIAt_def, or_comm, exists_nhds_iInf_gt_iff_not_exists_minimizingNet]

end QRGIAndRGI

/-! ### 5. Countability of Jumps and Characterization of Global `PLC` -/

section CountableJumps

private noncomputable def erealOrderEmbedReal : EReal → ℝ
  | ⊥ => -2
  | (r : ℝ) => Real.arctan r
  | ⊤ => 2

private theorem strictMono_erealOrderEmbedReal : StrictMono erealOrderEmbedReal := by
  intro a b hab
  cases a using EReal.rec with
  | bot =>
    cases b using EReal.rec with
    | bot => exact (lt_irrefl _ hab).elim
    | coe r =>
      change -2 < Real.arctan r
      have h1 := Real.neg_pi_div_two_lt_arctan r
      have h2 : Real.pi < 4 := Real.pi_lt_four
      linarith
    | top =>
      change (-2 : ℝ) < 2
      norm_num
  | coe r₁ =>
    cases b using EReal.rec with
    | bot => exact (not_lt_bot hab).elim
    | coe r₂ =>
      change Real.arctan r₁ < Real.arctan r₂
      exact Real.arctan_strictMono (EReal.coe_lt_coe_iff.mp hab)
    | top =>
      change Real.arctan r₁ < 2
      have h1 := Real.arctan_lt_pi_div_two r₁
      have h2 : Real.pi < 4 := Real.pi_lt_four
      linarith
  | top => exact (not_top_lt hab).elim

/-- Every function `f : X → EReal` has at most countably many jump intervals. -/
theorem countable_jumps {X : Type*} (f : X → EReal) :
    Countable {p : EReal × EReal | IsJump f p.1 p.2} := by
  let J := {p : EReal × EReal // IsJump f p.1 p.2}
  have hex : ∀ j : J, ∃ q : ℚ,
      erealOrderEmbedReal j.1.1 < (q : ℝ) ∧ (q : ℝ) < erealOrderEmbedReal j.1.2 :=
    fun j ↦ exists_rat_btwn (strictMono_erealOrderEmbedReal ((isJump_def f j.1.1 j.1.2).mp j.2).1)
  let ψ : J → ℚ := fun j ↦ Classical.choose (hex j)
  have hψ : Function.Injective ψ := by
    intro j₁ j₂ heq
    have hj₁ := Classical.choose_spec (hex j₁)
    have hj₂ := Classical.choose_spec (hex j₂)
    have hq : (ψ j₁ : ℝ) = (ψ j₂ : ℝ) := congrArg Rat.cast heq
    obtain ⟨hp₁, ⟨z₁, hz₁⟩, ⟨w₁, hw₁⟩, hno₁⟩ := (isJump_def f j₁.1.1 j₁.1.2).mp j₁.2
    obtain ⟨hp₂, ⟨z₂, hz₂⟩, ⟨w₂, hw₂⟩, hno₂⟩ := (isJump_def f j₂.1.1 j₂.1.2).mp j₂.2
    have hmono := strictMono_erealOrderEmbedReal.monotone
    have h12 : j₁.1.1 = j₂.1.1 := by
      rcases lt_trichotomy j₁.1.1 j₂.1.1 with hlt | heq1 | hlt
      · have hle : j₁.1.2 ≤ j₂.1.1 := by
          by_contra! hgt
          exact hno₁ ⟨z₂, hz₂.symm ▸ hlt, hz₂.symm ▸ hgt⟩
        have hlt' : (ψ j₁ : ℝ) < (ψ j₂ : ℝ) :=
          (hj₁.2.trans_le (hmono hle)).trans hj₂.1
        linarith
      · exact heq1
      · have hle : j₂.1.2 ≤ j₁.1.1 := by
          by_contra! hgt
          exact hno₂ ⟨z₁, hz₁.symm ▸ hlt, hz₁.symm ▸ hgt⟩
        have hlt' : (ψ j₂ : ℝ) < (ψ j₁ : ℝ) :=
          (hj₂.2.trans_le (hmono hle)).trans hj₁.1
        linarith
    have h21 : j₁.1.2 = j₂.1.2 := by
      rcases lt_trichotomy j₁.1.2 j₂.1.2 with hlt | heq2 | hlt
      · exact (hno₂ ⟨w₁, hw₁.symm ▸ (h12 ▸ hp₁), hw₁.symm ▸ hlt⟩).elim
      · exact heq2
      · exact (hno₁ ⟨w₂, hw₂.symm ▸ (h12.symm ▸ hp₂), hw₂.symm ▸ hlt⟩).elim
    exact Subtype.ext (Prod.ext h12 h21)
  exact hψ.countable

/-- Global `PLC` is equivalent to having countably many jumps together with the non-jump
neighborhood lower bound condition. -/
theorem isPLC_iff_countable_jumps_and {X : Type*} [TopologicalSpace X] {f : X → EReal} :
    IsPLC f ↔
      Countable {p : EReal × EReal | IsJump f p.1 p.2} ∧
      ∀ x y : X, f y < f x → ¬ IsJumpPoint f x y → ∃ U ∈ 𝓝 x, ∀ z ∈ U, f y ≤ f z := by
  rw [isPLC_def]
  simp_rw [isPLCAt_iff_forall_mem]
  exact ⟨fun h ↦ ⟨countable_jumps f, h⟩, fun ⟨_, h⟩ ↦ h⟩

end CountableJumps

/-! ### 6. Subnet and Subsequence Extraction Lemmas -/

section SubnetExtraction

private structure DecSubIdx {I : Type u} (y : I → EReal) where
  idx : I
  iInf_lt : (⨅ α, y α) < y idx

private instance {I : Type u} [Preorder I] (y : I → EReal) : Preorder (DecSubIdx y) where
  le a b := a.idx = b.idx ∨ (a.idx < b.idx ∧ y b.idx < y a.idx)
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro a b c (hab | ⟨hab1, hab2⟩) (hbc | ⟨hbc1, hbc2⟩)
    · exact Or.inl (hab.trans hbc)
    · exact Or.inr ⟨hab ▸ hbc1, hab ▸ hbc2⟩
    · exact Or.inr ⟨hbc ▸ hab1, hbc ▸ hab2⟩
    · exact Or.inr ⟨hab1.trans hbc1, hbc2.trans hab2⟩

private theorem decSubIdx_lt_iff {I : Type u} [Preorder I] {y : I → EReal}
    {a b : DecSubIdx y} :
    a < b ↔ a.idx < b.idx ∧ y b.idx < y a.idx := by
  rw [lt_iff_le_not_ge]
  refine ⟨fun ⟨hab, hba⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, ?_⟩⟩
  · rcases hab with heq | hlt
    · exact (hba (Or.inl heq.symm)).elim
    · exact hlt
  · rintro (heq | ⟨hba1, _⟩)
    · exact h1.ne heq.symm
    · exact h1.asymm hba1

private theorem isEventuallyConst_of_not_isNonTrivialPreorder {I Y : Type*} [Preorder I]
    [IsDirectedOrder I] [TopologicalSpace Y] [T1Space Y] (hnt : ¬ IsNonTrivialPreorder I)
    {y : I → Y} {c : Y} (hy : Tendsto y atTop (𝓝 c)) :
    IsEventuallyConst y := by
  rw [isNonTrivialPreorder_def] at hnt
  push Not at hnt
  obtain ⟨β, hmax⟩ := hnt
  rw [isEventuallyConst_def]
  have heq : ∀ γ : I, β ≤ γ → y γ = c := by
    intro γ hβγ
    have : Nonempty I := ⟨γ⟩
    by_contra hne
    obtain ⟨δ₀, hδ₀⟩ := eventually_atTop.mp (hy (compl_singleton_mem_nhds (Ne.symm hne)))
    obtain ⟨δ, hγδ, hδ₀δ⟩ := directed_of (· ≤ ·) γ δ₀
    have hδβ : δ ≤ β := by
      by_contra hnot
      exact hmax δ (lt_iff_le_not_ge.mpr ⟨hβγ.trans hγδ, hnot⟩)
    exact hδ₀ γ ((hδ₀δ.trans hδβ).trans hβγ) rfl
  exact ⟨β, fun γ hβγ ↦ (heq γ hβγ).trans (heq β le_rfl).symm⟩

/-- Every net in `EReal` converging to its global infimum is either eventually constant or admits
a non-trivial, strictly antitone cofinal subnet. -/
theorem exists_strictAnti_subnet_of_tendsto_iInf {I : Type u} [Preorder I]
    [IsDirectedOrder I] [Nonempty I] (y : I → EReal)
    (hy : Tendsto y atTop (𝓝 (⨅ α, y α))) :
    IsEventuallyConst y ∨
      ∃ (J : Type u) (_ : Preorder J) (_ : IsDirectedOrder J) (_ : Nonempty J) (φ : J → I),
        IsNonTrivialPreorder J ∧ StrictMono φ ∧ (∀ α : I, ∃ j : J, α ≤ φ j) ∧
          StrictAnti (y ∘ φ) := by
  by_cases hev : IsEventuallyConst y
  · exact Or.inl hev
  · right
    have hnt : IsNonTrivialPreorder I := by
      by_contra hnot
      exact hev (isEventuallyConst_of_not_isNonTrivialPreorder hnot hy)
    let m : EReal := ⨅ α, y α
    have hm_le : ∀ α : I, m ≤ y α := fun α ↦ iInf_le y α
    have hm_lt_top : m < ⊤ := by
      by_contra! htop
      have htop' : m = ⊤ := top_le_iff.mp htop
      have hall : ∀ α : I, y α = ⊤ := fun α ↦ top_le_iff.mp (htop' ▸ hm_le α)
      let α₀ : I := Classical.arbitrary I
      exact hev ⟨α₀, fun γ _ ↦ (hall γ).trans (hall α₀).symm⟩
    have hstep : ∀ (α : I) (t : EReal), m < t → ∃ lam : I, α < lam ∧ m < y lam ∧ y lam < t := by
      intro α t hmt
      obtain ⟨γ, hγ⟩ := eventually_atTop.mp (hy (Iio_mem_nhds hmt))
      obtain ⟨β, hαβ, hγβ⟩ := directed_of (· ≤ ·) α γ
      obtain ⟨β', hββ'⟩ := hnt β
      have hex_gt : ∃ lam : I, β' ≤ lam ∧ m < y lam := by
        by_contra! hno
        have hall : ∀ lam : I, β' ≤ lam → y lam = m :=
          fun lam hlam ↦ le_antisymm (hno lam hlam) (hm_le lam)
        exact hev ⟨β', fun lam hlam ↦ (hall lam hlam).trans (hall β' le_rfl).symm⟩
      obtain ⟨lam, hβ'lam, hmlam⟩ := hex_gt
      exact ⟨lam, (hαβ.trans_lt hββ').trans_le hβ'lam, hmlam,
        hγ lam ((hγβ.trans hββ'.le).trans hβ'lam)⟩
    let instDir : IsDirectedOrder (DecSubIdx y) :=
      { directed := fun a b ↦ by
          obtain ⟨α, haα, hbα⟩ := directed_of (· ≤ ·) a.idx b.idx
          obtain ⟨lam, hαlam, hmlam, hylam⟩ :=
            hstep α (min (y a.idx) (y b.idx)) (lt_min a.iInf_lt b.iInf_lt)
          refine ⟨⟨lam, hmlam⟩, ?_, ?_⟩
          · exact (decSubIdx_lt_iff.mpr ⟨haα.trans_lt hαlam,
              hylam.trans_le (min_le_left _ _)⟩).le
          · exact (decSubIdx_lt_iff.mpr ⟨hbα.trans_lt hαlam,
              hylam.trans_le (min_le_right _ _)⟩).le }
    let instNon : Nonempty (DecSubIdx y) := by
      obtain ⟨lam, _, hmlam, _⟩ := hstep (Classical.arbitrary I) ⊤ hm_lt_top
      exact ⟨⟨lam, hmlam⟩⟩
    refine ⟨DecSubIdx y, inferInstance, instDir, instNon, DecSubIdx.idx, ?_, ?_, ?_, ?_⟩
    · intro a
      obtain ⟨lam, halam, hmlam, hylam⟩ := hstep a.idx (y a.idx) a.iInf_lt
      exact ⟨⟨lam, hmlam⟩, decSubIdx_lt_iff.mpr ⟨halam, hylam⟩⟩
    · intro a b hab
      exact (decSubIdx_lt_iff.mp hab).1
    · intro α
      obtain ⟨lam, hαlam, hmlam, _⟩ := hstep α ⊤ hm_lt_top
      exact ⟨⟨lam, hmlam⟩, hαlam.le⟩
    · intro a b hab
      exact (decSubIdx_lt_iff.mp hab).2

private theorem coe_iInf_real_eq {I : Type*} [Nonempty I] (y : I → ℝ)
    (hbdd : BddBelow (Set.range y)) :
    ((⨅ α, y α : ℝ) : EReal) = ⨅ α, (y α : EReal) := by
  refine le_antisymm (le_iInf fun α ↦ EReal.coe_le_coe_iff.mpr (ciInf_le hbdd α)) ?_
  by_contra! hgt
  cases hm : ⨅ α, (y α : EReal) using EReal.rec with
  | bot =>
    rw [hm] at hgt
    exact not_lt_bot hgt
  | coe r =>
    rw [hm] at hgt
    have hr : ∀ α : I, r ≤ y α := fun α ↦
      EReal.coe_le_coe_iff.mp (hm ▸ iInf_le (fun β ↦ (y β : EReal)) α)
    exact (EReal.coe_lt_coe_iff.mp hgt).not_ge (le_ciInf hr)
  | top =>
    have htop : (⊤ : EReal) ≤ (y (Classical.arbitrary I) : EReal) :=
      hm ▸ iInf_le (fun β ↦ (y β : EReal)) (Classical.arbitrary I)
    exact EReal.coe_ne_top _ (top_le_iff.mp htop)

/-- Real-valued version of `exists_strictAnti_subnet_of_tendsto_iInf`. -/
theorem exists_strictAnti_subnet_of_tendsto_iInf_real {I : Type u} [Preorder I]
    [IsDirectedOrder I] [Nonempty I] (y : I → ℝ)
    (hy : Tendsto y atTop (𝓝 (⨅ α, y α))) (hbdd : BddBelow (Set.range y)) :
    IsEventuallyConst y ∨
      ∃ (J : Type u) (_ : Preorder J) (_ : IsDirectedOrder J) (_ : Nonempty J) (φ : J → I),
        IsNonTrivialPreorder J ∧ StrictMono φ ∧ (∀ α : I, ∃ j : J, α ≤ φ j) ∧
          StrictAnti (y ∘ φ) := by
  have hy' : Tendsto (fun α ↦ (y α : EReal)) atTop (𝓝 (⨅ α, (y α : EReal))) := by
    rw [← coe_iInf_real_eq y hbdd]
    exact continuous_coe_real_ereal.continuousAt.tendsto.comp hy
  rcases exists_strictAnti_subnet_of_tendsto_iInf (fun α ↦ (y α : EReal)) hy' with
    ⟨β, hβ⟩ | ⟨J, instPre, instDir, instNon, φ, hJ, hmono, hcof, hanti⟩
  · refine Or.inl ⟨β, fun γ hγ ↦ EReal.coe_eq_coe_iff.mp (hβ γ hγ)⟩
  · refine Or.inr ⟨J, instPre, instDir, instNon, φ, hJ, hmono, hcof, fun a b hab ↦ ?_⟩
    exact EReal.coe_lt_coe_iff.mp (hanti hab)

private theorem exists_subseq_of_tendsto_rel {X : Type*} {I : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {R : I → I → Prop} (hstep : ∀ α γ : I, ∃ δ : I, R α δ ∧ γ ≤ δ)
    {f : X → EReal} {u : I → X} {x : X} {c : EReal}
    (hu : Tendsto u atTop (𝓝 x)) (hfu : Tendsto (f ∘ u) atTop (𝓝 c)) :
    ∃ φ : ℕ → I, (∀ n, R (φ n) (φ (n + 1))) ∧ Tendsto (u ∘ φ) atTop (𝓝 x) ∧
      Tendsto (f ∘ u ∘ φ) atTop (𝓝 c) := by
  obtain ⟨V, hV⟩ := (𝓝 (x, c)).exists_antitone_basis
  let g : I → X × EReal := fun α ↦ (u α, f (u α))
  have hg : Tendsto g atTop (𝓝 (x, c)) := hu.prodMk_nhds hfu
  have hex : ∀ n : ℕ, ∃ β : I, ∀ α : I, β ≤ α → g α ∈ V n :=
    fun n ↦ eventually_atTop.mp (hg (hV.mem n))
  let β : ℕ → I := fun n ↦ Classical.choose (hex n)
  have hβ : ∀ n : ℕ, ∀ α : I, β n ≤ α → g α ∈ V n :=
    fun n ↦ Classical.choose_spec (hex n)
  let φ : ℕ → I := Nat.rec (β 0) (fun n cur ↦ Classical.choose (hstep cur (β (n + 1))))
  have hφ_succ : ∀ n : ℕ, R (φ n) (φ (n + 1)) ∧ β (n + 1) ≤ φ (n + 1) :=
    fun n ↦ Classical.choose_spec (hstep (φ n) (β (n + 1)))
  have hβφ : ∀ n : ℕ, β n ≤ φ n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n _ => exact (hφ_succ n).2
  have hlim : Tendsto (g ∘ φ) atTop (𝓝 (x, c)) := by
    simp only [hV.tendsto_right_iff, true_implies, eventually_atTop]
    exact fun n ↦ ⟨n, fun k hk ↦ hV.antitone hk (hβ k (φ k) (hβφ k))⟩
  exact ⟨φ, fun n ↦ (hφ_succ n).1, continuous_fst.continuousAt.tendsto.comp hlim,
    continuous_snd.continuousAt.tendsto.comp hlim⟩

/-- On a first-countable space, any net `u` converging to `x` with `f ∘ u` converging to `c`
admits a monotone subsequence `u ∘ φ` converging to `x` with `f ∘ u ∘ φ` converging to `c`. -/
theorem exists_monotone_subseq_of_tendsto {X : Type*} {I : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {f : X → EReal} {u : I → X} {x : X} {c : EReal}
    (hu : Tendsto u atTop (𝓝 x)) (hfu : Tendsto (f ∘ u) atTop (𝓝 c)) :
    ∃ φ : ℕ → I, Monotone φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) ∧
      Tendsto (f ∘ u ∘ φ) atTop (𝓝 c) := by
  obtain ⟨φ, hrel, h1, h2⟩ := exists_subseq_of_tendsto_rel (directed_of (· ≤ ·)) hu hfu
  exact ⟨φ, monotone_nat_of_le_succ hrel, h1, h2⟩

/-- On a first-countable space, any net `u` over a non-trivial directed preorder converging to
`x` with `f ∘ u` converging to `c` admits a strictly monotone subsequence `u ∘ φ` converging to
`x` with `f ∘ u ∘ φ` converging to `c`. -/
theorem exists_strictMono_subseq_of_tendsto {X : Type*} {I : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (hI : IsNonTrivialPreorder I) {f : X → EReal} {u : I → X} {x : X} {c : EReal}
    (hu : Tendsto u atTop (𝓝 x)) (hfu : Tendsto (f ∘ u) atTop (𝓝 c)) :
    ∃ φ : ℕ → I, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) ∧
      Tendsto (f ∘ u ∘ φ) atTop (𝓝 c) := by
  have hstep : ∀ α γ : I, ∃ δ : I, α < δ ∧ γ ≤ δ := by
    intro α γ
    obtain ⟨η, hαη, hγη⟩ := directed_of (· ≤ ·) α γ
    obtain ⟨δ, hηδ⟩ := hI η
    exact ⟨δ, hαη.trans_lt hηδ, hγη.trans hηδ.le⟩
  obtain ⟨φ, hrel, h1, h2⟩ := exists_subseq_of_tendsto_rel hstep hu hfu
  exact ⟨φ, strictMono_nat_of_lt_succ hrel, h1, h2⟩

end SubnetExtraction

end Papers.arxiv_2504_07451
