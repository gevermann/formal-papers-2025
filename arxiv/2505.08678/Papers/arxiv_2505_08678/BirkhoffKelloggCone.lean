module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup, Andrei Stan, "Critical point
   localization and multiplicity results in Banach spaces via Nehari manifold technique",
   arXiv:2505.08678, https://arxiv.org/abs/2505.08678, DOI:
   https://doi.org/10.1007/s00030-025-01185-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiCone

import PaperLib.Dynamics.FixedPoints.ANRIndex
import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract

/-!
# Krasnosel'skii--Ladyzhenskaya Cone Birkhoff--Kellogg Theorem

Formalization of the cone version of the Birkhoff--Kellogg invariant-direction theorem due to
Krasnosel'skii and Ladyzhenskaya, proved via the Granas--Leray--Schauder local fixed-point index
`Dynamics.anrFixedPointIndex` on the closed convex cone retract `↥K`.

## Main declarations

- `Papers.«arxiv-2505.08678».cone_add_smul_norm_lower_bound`: positive separation bound
  `t * d ≤ ‖y + t • h₀‖` on a proper closed convex cone `K` for `h₀ ∈ K \ {0}`.
- `Papers.«arxiv-2505.08678».nonempty_cone_inter_frontier`: nonemptiness of `K ∩ frontier U`
  for an open bounded neighborhood `U` of `0` and a nondegenerate proper closed convex cone `K`.
- `Papers.«arxiv-2505.08678».sInf_norm_image_pos_iff_exists_pos_le`: equivalence between
  `0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U))` and a uniform positive lower norm bound on
  `K ∩ frontier U`.
- `Papers.«arxiv-2505.08678».krasnoselskii_ladyzhenskaya_rel`: relative-open cone formulation on
  bounded open neighborhoods of `0` in `↥K`.
- `Papers.«arxiv-2505.08678».krasnoselskii_ladyzhenskaya`: Krasnosel'skii--Ladyzhenskaya
  invariant-direction theorem in a proper closed convex cone of a real normed space.
- `Papers.«arxiv-2505.08678».krasnoselskii_ladyzhenskaya_of_pos_le`: equivalent formulation using
  an explicit positive lower norm bound on `K ∩ frontier U`.
- `Papers.«arxiv-2505.08678».nonvacuity_krasnoselskii_ladyzhenskaya`,
  `Papers.«arxiv-2505.08678».nonvacuity_krasnoselskii_ladyzhenskaya_prod`: concrete non-vacuity
  witnesses in `ℝ` and `ℝ × ℝ`.

## Source correspondence

- `main.tex` (`arXiv:2505.08678`, lines 267--288), `\label{tkl}`:
  `krasnoselskii_ladyzhenskaya` (generalized from real Banach spaces to real normed spaces, as
  relative compactness of `T '' (K ∩ closure U)` is supplied directly) and
  `krasnoselskii_ladyzhenskaya_of_pos_le`.

-/

public section

namespace Papers.arxiv_2505_08678

open Metric Set Topology Filter

private lemma exists_pos_norm_le_of_isBounded {X : Type*} [NormedAddCommGroup X] {S : Set X}
    (hS : Bornology.IsBounded S) : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ S, ‖x‖ ≤ R := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1),
    fun x hx ↦ (hC x hx).trans (le_max_left C 1)⟩

private lemma exists_pos_le_norm_add_cone {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsProperConvexCone K) {h₀ : X} (hh₀ : h₀ ∈ K) (hh₀_ne : h₀ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ K, d ≤ ‖y + h₀‖ := by
  by_contra hno
  push Not at hno
  choose y hy_mem hy_lt using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
  have htend : Tendsto y atTop (𝓝 (-h₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ n : ℕ, ‖y n - (-h₀)‖ ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [sub_neg_eq_add]
      exact (hy_lt n).le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n ↦ norm_nonneg _) hnorm
  have hneg : -h₀ ∈ K := hK.isClosed.mem_of_tendsto htend (Eventually.of_forall hy_mem)
  exact hh₀_ne (hK.eq_zero_of_neg_mem hh₀ hneg)

/-- Cone separation lower bound: given a proper closed convex cone `K` in a real normed space `X`
and `h₀ ∈ K` with `h₀ ≠ 0`, there exists `d > 0` such that `t * d ≤ ‖y + t • h₀‖` for all
`y ∈ K` and `0 ≤ t`, under standard Lean axioms. -/
theorem cone_add_smul_norm_lower_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsProperConvexCone K) {h₀ : X} (hh₀ : h₀ ∈ K) (hh₀_ne : h₀ ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → t * d ≤ ‖y + t • h₀‖ := by
  obtain ⟨d, hd, hle⟩ := exists_pos_le_norm_add_cone hK hh₀ hh₀_ne
  refine ⟨d, hd, fun y hy t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hscale : d ≤ ‖t⁻¹ • y + h₀‖ := hle (t⁻¹ • y) (hK.smul_mem (inv_nonneg.mpr ht) hy)
    have hpull : t⁻¹ • y + h₀ = t⁻¹ • (y + t • h₀) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [hpull, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht)] at hscale
    calc
      t * d ≤ t * (t⁻¹ * ‖y + t • h₀‖) := mul_le_mul_of_nonneg_left hscale ht
      _ = ‖y + t • h₀‖ := by rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]

/-- For a proper closed convex cone `K` with `(K \ {0}).Nonempty` and an open bounded
neighborhood `U` of `0` in a real normed space `X`, the intersection `K ∩ frontier U` is
nonempty, under standard Lean axioms. -/
theorem nonempty_cone_inter_frontier {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U K : Set X} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hU_zero : (0 : X) ∈ U)
    (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty) :
    (K ∩ frontier U).Nonempty := by
  obtain ⟨h₀, hh₀_K, hh₀_ne⟩ := hK_ne
  rw [mem_singleton_iff] at hh₀_ne
  obtain ⟨R, hR_pos, hU_sub⟩ := exists_pos_norm_le_of_isBounded hU_bdd
  have hh₀_norm : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀_ne
  let M : ℝ := (R + 1) / ‖h₀‖
  have hM_pos : 0 < M := by positivity
  let γ : ℝ → X := fun t ↦ t • h₀
  have hγ_cont : Continuous γ := continuous_id.smul continuous_const
  have hγ_M_notMem : γ M ∉ U := by
    intro hmem
    have hle := hU_sub (γ M) hmem
    have hnorm : ‖γ M‖ = R + 1 := by
      simp only [γ, norm_smul, Real.norm_of_nonneg hM_pos.le, M, div_mul_cancel₀ _ hh₀_norm.ne']
    linarith
  let S : Set ℝ := Icc (0 : ℝ) M ∩ γ ⁻¹' Uᶜ
  have hS_ne : S.Nonempty := ⟨M, ⟨hM_pos.le, le_rfl⟩, hγ_M_notMem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hU_open.isClosed_compl.preimage hγ_cont)
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ ?_
    have h0_mem : (0 : ℝ) ∈ S := h0 ▸ ht₀_mem
    exact h0_mem.2 (by simpa [γ] using hU_zero)
  have hseq_U : ∀ n : ℕ, γ ((1 - 1 / ((n : ℝ) + 2)) * t₀) ∈ U := by
    intro n
    have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    have hfac_lt : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self _ (by positivity)
    have hs_nonneg : 0 ≤ (1 - 1 / ((n : ℝ) + 2)) * t₀ := mul_nonneg hfac_pos.le ht₀_pos.le
    have hs_lt : (1 - 1 / ((n : ℝ) + 2)) * t₀ < t₀ := by nlinarith
    have hs_le : (1 - 1 / ((n : ℝ) + 2)) * t₀ ≤ M := hs_lt.le.trans ht₀_mem.1.2
    by_contra hnot
    exact absurd (csInf_le hS_bdd ⟨⟨hs_nonneg, hs_le⟩, hnot⟩) (not_le_of_gt hs_lt)
  have htend_s : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) * t₀) atTop (𝓝 t₀) := by
    have hdiv_1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiv_2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (hdiv_1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_2).mul_const t₀
  have hcl : γ t₀ ∈ closure U := mem_closure_of_tendsto
    (hγ_cont.continuousAt.tendsto.comp htend_s) (Eventually.of_forall hseq_U)
  refine ⟨γ t₀, hK.smul_mem ht₀_pos.le hh₀_K, ?_⟩
  rw [frontier, hU_open.interior_eq]
  exact ⟨hcl, ht₀_mem.2⟩

/-- Equivalence between `0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U))` and a uniform positive
lower bound `∃ δ > 0, ∀ x ∈ K ∩ frontier U, δ ≤ ‖T x‖`, when `K ∩ frontier U` is nonempty,
under standard Lean axioms. -/
theorem sInf_norm_image_pos_iff_exists_pos_le {X : Type*} [NormedAddCommGroup X]
    {K U : Set X} (hne : (K ∩ frontier U).Nonempty) (T : X → X) :
    0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U)) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K ∩ frontier U, δ ≤ ‖T x‖ := by
  constructor
  · intro hinf
    refine ⟨sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U)), hinf, fun x hx ↦ ?_⟩
    exact csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx, rfl⟩
  · rintro ⟨δ, hδ, hle⟩
    refine lt_of_lt_of_le hδ (le_csInf (hne.image _) ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact hle x hx

private lemma mem_inter_frontier_of_mem_frontier_preimage {X : Type*} [TopologicalSpace X]
    {K U : Set X} (hU_open : IsOpen U) {x : ↥K}
    (hx : x ∈ frontier (((↑) : ↥K → X) ⁻¹' U)) : x.1 ∈ K ∩ frontier U := by
  have hV_open : IsOpen (((↑) : ↥K → X) ⁻¹' U) := hU_open.preimage continuous_subtype_val
  rw [frontier, hV_open.interior_eq] at hx
  refine ⟨x.2, ?_⟩
  rw [frontier, hU_open.interior_eq]
  exact ⟨continuous_subtype_val.closure_preimage_subset U hx.1, hx.2⟩

private lemma isCompact_closure_subtype_of_image_subset {X : Type*} [TopologicalSpace X]
    [T2Space X] {K : Set X} (hK_closed : IsClosed K) {S : Set ↥K} {C : Set X}
    (hC : IsCompact C) (hSC : ((↑) : ↥K → X) '' S ⊆ C) : IsCompact (closure S) := by
  have hpre_sub : S ⊆ ((↑) : ↥K → X) ⁻¹' C := image_subset_iff.mp hSC
  have hpre_closed : IsClosed (((↑) : ↥K → X) ⁻¹' C) :=
    hC.isClosed.preimage continuous_subtype_val
  have hpre_compact : IsCompact (((↑) : ↥K → X) ⁻¹' C) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe]
    exact hC.inter_left hK_closed
  exact hpre_compact.of_isClosed_subset isClosed_closure (closure_minimal hpre_sub hpre_closed)

private lemma isCompactAdmissibleMapHomotopyOn_of_no_frontier_fix
    {A : Type*} [TopologicalSpace A] [T2Space A] {H : ℝ → A → A} {V : Set A}
    (hV_open : IsOpen V)
    (hH_cont : ContinuousOn (fun p : ℝ × A ↦ H p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ closure V))
    (hH_comp : IsCompact (closure ((fun p : ℝ × A ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ V))))
    (hH_no_front : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier V, H s x ≠ x) :
    Dynamics.IsCompactAdmissibleMapHomotopyOn H V := by
  refine ⟨hV_open, hH_cont.mono (prod_mono_right subset_closure), hH_comp, ?_⟩
  let C : Set A := closure ((fun p : ℝ × A ↦ H p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ V))
  let K_cl : Set A := C ∩ closure V
  have hK_cl_comp : IsCompact K_cl := hH_comp.inter_right isClosed_closure
  let P : Set (ℝ × A) :=
    (Icc (0 : ℝ) 1 ×ˢ K_cl) ∩ (fun p : ℝ × A ↦ (H p.1 p.2, p.2)) ⁻¹' diagonal A
  have hP_cont : ContinuousOn (fun p : ℝ × A ↦ (H p.1 p.2, p.2)) (Icc (0 : ℝ) 1 ×ˢ K_cl) :=
    (hH_cont.mono (prod_mono_right inter_subset_right)).prodMk continuousOn_snd
  have hP_closed : IsClosed P := hP_cont.preimage_isClosed_of_isClosed
    (isClosed_Icc.prod hK_cl_comp.isClosed) isClosed_diagonal
  have hP_comp : IsCompact P :=
    (isCompact_Icc.prod hK_cl_comp).of_isClosed_subset hP_closed inter_subset_left
  have hfix_eq : {x ∈ V | ∃ t ∈ Icc (0 : ℝ) 1, H t x = x} = Prod.snd '' P := by
    ext x
    constructor
    · rintro ⟨hxV, t, ht, htx⟩
      have hxC : x ∈ C := subset_closure ⟨(t, x), ⟨ht, hxV⟩, htx⟩
      exact ⟨(t, x), ⟨⟨ht, hxC, subset_closure hxV⟩, htx⟩, rfl⟩
    · rintro ⟨⟨t, x'⟩, ⟨⟨ht, _, hx'_cl⟩, htx⟩, rfl⟩
      change H t x' = x' at htx
      have hx'_V : x' ∈ V := by
        by_contra hx'_notV
        have hx'_front : x' ∈ frontier V := ⟨hx'_cl, by rwa [hV_open.interior_eq]⟩
        exact hH_no_front t ht x' hx'_front htx
      exact ⟨hx'_V, t, ht, htx⟩
  exact hfix_eq ▸ hP_comp.image continuous_snd

private lemma continuousOn_subtype_mk_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Y → Prop} {f : X → ↥{y : Y | P y}} {s : Set X} :
    ContinuousOn f s ↔ ContinuousOn (fun x ↦ (f x).1) s := by
  rw [continuousOn_iff_continuous_domRestrict, continuousOn_iff_continuous_domRestrict]
  exact ⟨fun h ↦ continuous_subtype_val.comp h, fun h ↦ h.subtype_mk _⟩

private lemma exists_pos_no_cone_ray_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsProperConvexCone K) {V : Set ↥K}
    (hV_bdd : Bornology.IsBounded (((↑) : ↥K → X) '' V)) {T : X → X}
    (hT_maps : Set.MapsTo T (((↑) : ↥K → X) '' closure V) K)
    (hT_compact : IsCompact (closure (T '' (((↑) : ↥K → X) '' closure V))))
    {δ : ℝ} (hδ : 0 < δ) (hT_ge : ∀ x ∈ frontier V, δ ≤ ‖T x.1‖)
    {h₀ : X} (hh₀ : h₀ ∈ K) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ frontier V, x.1 ≠ μ • T x.1 + t • h₀ := by
  by_contra hno
  push Not at hno
  have hno' : ∀ n : ℕ, ∃ p : ℝ × ↥K,
      0 ≤ p.1 ∧ p.2 ∈ frontier V ∧ p.2.1 = ((n : ℝ) + 1) • T p.2.1 + p.1 • h₀ := fun n ↦ by
    obtain ⟨t, ht, x, hxf, hxe⟩ := hno ((n : ℝ) + 1) (by positivity)
    exact ⟨(t, x), ht, hxf, hxe⟩
  choose p hp_nonneg hp_front hp_eq using hno'
  let t : ℕ → ℝ := fun n ↦ (p n).1
  let x : ℕ → ↥K := fun n ↦ (p n).2
  have hx_mem_cl : ∀ n : ℕ, (x n).1 ∈ ((↑) : ↥K → X) '' closure V := fun n ↦
    ⟨x n, frontier_subset_closure (hp_front n), rfl⟩
  have hTx_mem : ∀ n : ℕ, T (x n).1 ∈ closure (T '' (((↑) : ↥K → X) '' closure V)) := fun n ↦
    subset_closure ⟨(x n).1, hx_mem_cl n, rfl⟩
  obtain ⟨y, hy_cl, φ, hφ_mono, hφ_tend⟩ := hT_compact.tendsto_subseq hTx_mem
  have hy_K : y ∈ K := by
    have hcl_sub : closure (T '' (((↑) : ↥K → X) '' closure V)) ⊆ K :=
      closure_minimal (image_subset_iff.mpr hT_maps) hK.isClosed
    exact hcl_sub hy_cl
  have hy_norm : δ ≤ ‖y‖ :=
    ge_of_tendsto hφ_tend.norm
      (Eventually.of_forall fun k ↦ hT_ge (x (φ k)) (hp_front (φ k)))
  have hy_ne : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_norm; linarith
  obtain ⟨R, hR_pos, hcl_le⟩ := exists_pos_norm_le_of_isBounded hV_bdd.closure
  have hx_norm : ∀ n : ℕ, ‖(x n).1‖ ≤ R := fun n ↦
    hcl_le (x n).1 (image_closure_subset_closure_image continuous_subtype_val (hx_mem_cl n))
  have hscaled_tend :
      Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹ • (x (φ k)).1) atTop (𝓝 (0 : X)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ k : ℕ, ‖((φ k : ℝ) + 1)⁻¹ • (x (φ k)).1‖ ≤ ((φ k : ℝ) + 1)⁻¹ * R := by
      intro k
      have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact mul_le_mul_of_nonneg_left (hx_norm (φ k)) (inv_nonneg.mpr hpos.le)
    have hrhs : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹ * R) atTop (𝓝 (0 * R)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        hdiv.congr fun n ↦ one_div _
      exact (h1.comp hφ_mono.tendsto_atTop).mul_const R
    rw [zero_mul] at hrhs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) hbound
  have hray_eq : ∀ k : ℕ, (t (φ k) / ((φ k : ℝ) + 1)) • h₀ =
      ((φ k : ℝ) + 1)⁻¹ • (x (φ k)).1 - T (x (φ k)).1 := by
    intro k
    have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
    have h1 := congrArg (((φ k : ℝ) + 1)⁻¹ • ·) (hp_eq (φ k))
    rw [smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, smul_smul,
      ← div_eq_inv_mul] at h1
    exact eq_sub_of_add_eq' h1.symm
  have hray_tend :
      Tendsto (fun k : ℕ ↦ (t (φ k) / ((φ k : ℝ) + 1)) • h₀) atTop (𝓝 (-y)) := by
    have hsub := hscaled_tend.sub hφ_tend
    rw [zero_sub] at hsub
    exact hsub.congr fun k ↦ (hray_eq k).symm
  have hneg_y : -y ∈ K := hK.isClosed.mem_of_tendsto hray_tend (Eventually.of_forall fun k ↦
    hK.smul_mem (div_nonneg (hp_nonneg (φ k)) (by positivity)) hh₀)
  exact hy_ne (hK.eq_zero_of_neg_mem hy_K hneg_y)

/-- **Krasnosel'skii--Ladyzhenskaya theorem (relative-open cone form)**: if `K` is a proper closed
convex cone with `(K \ {0}).Nonempty` in a real normed space `X`, `V ⊆ ↥K` is a bounded open
neighborhood of `0` in `↥K`, and `T` maps `(↑) '' closure V` continuously into a relatively
compact subset of `K` with `‖T x.1‖ ≥ δ > 0` on `frontier V`, then there exist `lam > 0` and
`x₀ ∈ frontier V` such that `x₀.1 = lam • T x₀.1`, proved via `Dynamics.anrFixedPointIndex`
under standard Lean axioms. -/
theorem krasnoselskii_ladyzhenskaya_rel
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Set X} (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    {V : Set ↥K} (hV_open : IsOpen V)
    (hV_bdd : Bornology.IsBounded (((↑) : ↥K → X) '' V))
    (hV_zero : (⟨0, hK.zero_mem⟩ : ↥K) ∈ V)
    {T : X → X}
    (hT_maps : Set.MapsTo T (((↑) : ↥K → X) '' closure V) K)
    (hT_cont : ContinuousOn T (((↑) : ↥K → X) '' closure V))
    (hT_compact : IsCompact (closure (T '' (((↑) : ↥K → X) '' closure V))))
    {δ : ℝ} (hδ : 0 < δ) (hT_ge : ∀ x ∈ frontier V, δ ≤ ‖T x.1‖) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ x₀ ∈ frontier V, x₀.1 = lam • T x₀.1 := by
  classical
  by_contra hno_eig
  push Not at hno_eig
  obtain ⟨h₀, hh₀_K, hh₀_ne⟩ := hK_ne
  rw [mem_singleton_iff] at hh₀_ne
  obtain ⟨d, hd_pos, hd_le⟩ := cone_add_smul_norm_lower_bound hK hh₀_K hh₀_ne
  obtain ⟨R, hR_pos, hcl_le⟩ := exists_pos_norm_le_of_isBounded hV_bdd.closure
  have hcl_norm : ∀ x ∈ closure V, ‖x.1‖ ≤ R := fun x hx ↦
    hcl_le x.1 (image_closure_subset_closure_image continuous_subtype_val ⟨x, hx, rfl⟩)
  obtain ⟨μ, hμ_pos, hno_ray⟩ :=
    exists_pos_no_cone_ray_eq hK hV_bdd hT_maps hT_compact hδ hT_ge hh₀_K
  let T₀ : ℝ := (R + 1) / d
  have hT₀_pos : 0 < T₀ := by positivity
  have hT₀_mul : T₀ * d = R + 1 := div_mul_cancel₀ _ hd_pos.ne'
  let T_K : ↥K → ↥K := fun x ↦
    if hx : x ∈ closure V then ⟨T x.1, hT_maps ⟨x, hx, rfl⟩⟩ else ⟨0, hK.zero_mem⟩
  have hTK_eq : ∀ x ∈ closure V, (T_K x).1 = T x.1 := fun x hx ↦ by simp [T_K, hx]
  have hTK_cont : ContinuousOn T_K (closure V) := by
    rw [continuousOn_subtype_mk_iff]
    exact (hT_cont.comp continuous_subtype_val.continuousOn (mapsTo_image _ _)).congr
      fun x hx ↦ hTK_eq x hx
  let K₀ : Set X := closure (T '' (((↑) : ↥K → X) '' closure V))
  let H₁ : ℝ → ↥K → ↥K := fun s x ↦
    ⟨((max 0 s) * μ) • (T_K x).1,
      hK.smul_mem (mul_nonneg (le_max_left 0 s) hμ_pos.le) (T_K x).2⟩
  let H₂ : ℝ → ↥K → ↥K := fun s x ↦
    ⟨μ • (T_K x).1 + ((max 0 s) * T₀) • h₀,
      hK.add_mem (hK.smul_mem hμ_pos.le (T_K x).2)
        (hK.smul_mem (mul_nonneg (le_max_left 0 s) hT₀_pos.le) hh₀_K)⟩
  have hAR : TopologicalSpace.IsAbsoluteRetractForMetrizable ↥K :=
    TopologicalSpace.isAbsoluteRetractForMetrizable_of_convex (E := X) ⟨0, hK.zero_mem⟩ hK.convex
  have hANR : TopologicalSpace.IsAbsoluteNeighborhoodRetractForMetrizable ↥K :=
    hAR.isAbsoluteNeighborhoodRetractForMetrizable
  have hH₁_cont : ContinuousOn (fun p : ℝ × ↥K ↦ H₁ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ closure V) := by
    rw [continuousOn_subtype_mk_iff]
    have hsmul : ContinuousOn (fun p : ℝ × ↥K ↦ (max 0 p.1) * μ) (Icc (0 : ℝ) 1 ×ˢ closure V) :=
      ((continuous_const.max continuous_id).mul continuous_const).continuousOn.comp
        continuousOn_fst mapsTo_fst_prod
    exact hsmul.smul ((continuous_subtype_val.comp_continuousOn hTK_cont).comp
      continuousOn_snd mapsTo_snd_prod)
  have hH₁_comp :
      IsCompact (closure ((fun p : ℝ × ↥K ↦ H₁ p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ V))) := by
    let C₁ : Set X := (fun p : ℝ × X ↦ (p.1 * μ) • p.2) '' (Icc (0 : ℝ) 1 ×ˢ K₀)
    have hC₁_comp : IsCompact C₁ :=
      (isCompact_Icc.prod hT_compact).image
        (((continuous_fst.mul continuous_const)).smul continuous_snd)
    refine isCompact_closure_subtype_of_image_subset hK.isClosed hC₁_comp ?_
    rintro _ ⟨_, ⟨⟨s, x⟩, ⟨hs, hxV⟩, rfl⟩, rfl⟩
    refine ⟨(s, T x.1), ⟨hs, subset_closure ⟨x.1, ⟨x, subset_closure hxV, rfl⟩, rfl⟩⟩, ?_⟩
    simp [H₁, max_eq_right hs.1, hTK_eq x (subset_closure hxV)]
  have hH₁_no_front : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier V, H₁ s x ≠ x := by
    intro s hs x hx_front hfix
    have hfix_val := congrArg Subtype.val hfix
    have hTK_x : (T_K x).1 = T x.1 := hTK_eq x (frontier_subset_closure hx_front)
    simp only [H₁, max_eq_right hs.1, hTK_x] at hfix_val
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [zero_mul, zero_smul] at hfix_val
      have hx0 : x = ⟨0, hK.zero_mem⟩ := Subtype.ext hfix_val.symm
      exact hx_front.2 (by rw [hV_open.interior_eq, hx0]; exact hV_zero)
    · exact hno_eig (s * μ) (mul_pos hs_pos hμ_pos) x hx_front hfix_val.symm
  have hH₁_adm : Dynamics.IsCompactAdmissibleMapHomotopyOn H₁ V :=
    isCompactAdmissibleMapHomotopyOn_of_no_frontier_fix hV_open hH₁_cont hH₁_comp hH₁_no_front
  have hH₂_cont : ContinuousOn (fun p : ℝ × ↥K ↦ H₂ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ closure V) := by
    rw [continuousOn_subtype_mk_iff]
    have hleft : ContinuousOn (fun p : ℝ × ↥K ↦ μ • (T_K p.2).1) (Icc (0 : ℝ) 1 ×ˢ closure V) :=
      continuousOn_const.smul ((continuous_subtype_val.comp_continuousOn hTK_cont).comp
        continuousOn_snd mapsTo_snd_prod)
    have hright : ContinuousOn (fun p : ℝ × ↥K ↦ ((max 0 p.1) * T₀) • h₀)
        (Icc (0 : ℝ) 1 ×ˢ closure V) :=
      (((continuous_const.max continuous_id).mul continuous_const).continuousOn.comp
        continuousOn_fst mapsTo_fst_prod).smul continuousOn_const
    exact hleft.add hright
  have hH₂_comp :
      IsCompact (closure ((fun p : ℝ × ↥K ↦ H₂ p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ V))) := by
    let C₂ : Set X := (fun p : ℝ × X ↦ μ • p.2 + (p.1 * T₀) • h₀) '' (Icc (0 : ℝ) 1 ×ˢ K₀)
    have hC₂_comp : IsCompact C₂ :=
      (isCompact_Icc.prod hT_compact).image
        ((continuous_const.smul continuous_snd).add
          ((continuous_fst.mul continuous_const).smul continuous_const))
    refine isCompact_closure_subtype_of_image_subset hK.isClosed hC₂_comp ?_
    rintro _ ⟨_, ⟨⟨s, x⟩, ⟨hs, hxV⟩, rfl⟩, rfl⟩
    refine ⟨(s, T x.1), ⟨hs, subset_closure ⟨x.1, ⟨x, subset_closure hxV, rfl⟩, rfl⟩⟩, ?_⟩
    simp [H₂, max_eq_right hs.1, hTK_eq x (subset_closure hxV)]
  have hH₂_no_front : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier V, H₂ s x ≠ x := by
    intro s hs x hx_front hfix
    have hfix_val := congrArg Subtype.val hfix
    have hTK_x : (T_K x).1 = T x.1 := hTK_eq x (frontier_subset_closure hx_front)
    simp only [H₂, max_eq_right hs.1, hTK_x] at hfix_val
    exact hno_ray (s * T₀) (mul_nonneg hs.1 hT₀_pos.le) x hx_front hfix_val.symm
  have hH₂_adm : Dynamics.IsCompactAdmissibleMapHomotopyOn H₂ V :=
    isCompactAdmissibleMapHomotopyOn_of_no_frontier_fix hV_open hH₂_cont hH₂_comp hH₂_no_front
  have hH₂_no_V : ∀ x ∈ V, H₂ 1 x ≠ x := by
    intro x hxV hfix
    have hfix_val := congrArg Subtype.val hfix
    have hTK_x : (T_K x).1 = T x.1 := hTK_eq x (subset_closure hxV)
    simp only [H₂, max_eq_right zero_le_one, one_mul, hTK_x] at hfix_val
    have hTx_K : T x.1 ∈ K := hT_maps ⟨x, subset_closure hxV, rfl⟩
    have hlow := hd_le (μ • T x.1) (hK.smul_mem hμ_pos.le hTx_K) T₀ hT₀_pos.le
    rw [hfix_val] at hlow
    linarith [hcl_norm x (subset_closure hxV)]
  have hidx_zero : Dynamics.anrFixedPointIndex (H₁ 0) V = 1 := by
    have heq : EqOn (H₁ 0) (fun _ ↦ (⟨0, hK.zero_mem⟩ : ↥K)) V := fun x _ ↦
      Subtype.ext (by simp [H₁])
    rw [Dynamics.anrFixedPointIndex_congr_eqOn heq]
    exact Dynamics.anrFixedPointIndex_const_of_mem hANR hV_open hV_zero
  have hidx_link : Dynamics.anrFixedPointIndex (H₁ 1) V = Dynamics.anrFixedPointIndex (H₂ 0) V :=
    Dynamics.anrFixedPointIndex_congr_eqOn fun x _ ↦ Subtype.ext (by simp [H₁, H₂])
  have hidx_one : Dynamics.anrFixedPointIndex (H₂ 1) V = 0 :=
    Dynamics.anrFixedPointIndex_eq_zero_of_no_fixedPoint hH₂_no_V
  exact one_ne_zero
    (hidx_zero.symm.trans ((Dynamics.anrFixedPointIndex_homotopy hANR hH₁_adm).trans
      (hidx_link.trans ((Dynamics.anrFixedPointIndex_homotopy hANR hH₂_adm).trans hidx_one))))

/-- **Krasnosel'skii--Ladyzhenskaya cone Birkhoff--Kellogg theorem (positive-lower-bound form)**:
if `K` is a proper closed convex cone with `(K \ {0}).Nonempty` in a real normed space `X`,
`U ⊆ X` is an open bounded neighborhood of `0`, and `T` maps `K ∩ closure U` continuously into a
relatively compact subset of `K` with uniform positive lower bound `‖T x‖ ≥ δ > 0` on
`K ∩ frontier U`, then there exist `lam > 0` and `x₀ ∈ K ∩ frontier U` such that
`x₀ = lam • T x₀`, under standard Lean axioms. -/
theorem krasnoselskii_ladyzhenskaya_of_pos_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U K : Set X} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hU_zero : (0 : X) ∈ U)
    (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    {T : X → X} (hT_maps : Set.MapsTo T (K ∩ closure U) K)
    (hT_cont : ContinuousOn T (K ∩ closure U))
    (hT_compact : IsCompact (closure (T '' (K ∩ closure U))))
    (hT_pos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K ∩ frontier U, δ ≤ ‖T x‖) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ x₀ ∈ K ∩ frontier U, x₀ = lam • T x₀ := by
  obtain ⟨δ, hδ, hT_ge⟩ := hT_pos
  let V : Set ↥K := ((↑) : ↥K → X) ⁻¹' U
  have hV_open : IsOpen V := hU_open.preimage continuous_subtype_val
  have hV_bdd : Bornology.IsBounded (((↑) : ↥K → X) '' V) :=
    hU_bdd.subset (image_preimage_subset _ _)
  have hV_zero : (⟨0, hK.zero_mem⟩ : ↥K) ∈ V := hU_zero
  have hcl_sub : ((↑) : ↥K → X) '' closure V ⊆ K ∩ closure U := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, continuous_subtype_val.closure_preimage_subset U hx⟩
  have hT_maps' : Set.MapsTo T (((↑) : ↥K → X) '' closure V) K := hT_maps.mono_left hcl_sub
  have hT_cont' : ContinuousOn T (((↑) : ↥K → X) '' closure V) := hT_cont.mono hcl_sub
  have hT_compact' : IsCompact (closure (T '' (((↑) : ↥K → X) '' closure V))) :=
    hT_compact.of_isClosed_subset isClosed_closure (closure_mono (image_mono hcl_sub))
  have hT_ge' : ∀ x ∈ frontier V, δ ≤ ‖T x.1‖ := fun x hx ↦
    hT_ge x.1 (mem_inter_frontier_of_mem_frontier_preimage hU_open hx)
  obtain ⟨lam, hlam, x₀, hx₀_front, hx₀_eq⟩ := krasnoselskii_ladyzhenskaya_rel hK hK_ne hV_open
    hV_bdd hV_zero hT_maps' hT_cont' hT_compact' hδ hT_ge'
  exact ⟨lam, hlam, x₀.1, mem_inter_frontier_of_mem_frontier_preimage hU_open hx₀_front, hx₀_eq⟩

/-- **Krasnosel'skii--Ladyzhenskaya cone Birkhoff--Kellogg theorem**: if `K` is a proper closed
convex cone with `(K \ {0}).Nonempty` in a real normed space `X`, `U ⊆ X` is an open bounded
neighborhood of `0`, and `T` maps `K ∩ closure U` continuously into a relatively compact subset of
`K` with `0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U))`, then there exist `lam > 0` and
`x₀ ∈ K ∩ frontier U` such that `x₀ = lam • T x₀`, under standard Lean axioms. -/
theorem krasnoselskii_ladyzhenskaya
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U K : Set X} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hU_zero : (0 : X) ∈ U)
    (hK : IsProperConvexCone K) (hK_ne : (K \ {(0 : X)}).Nonempty)
    {T : X → X} (hT_maps : Set.MapsTo T (K ∩ closure U) K)
    (hT_cont : ContinuousOn T (K ∩ closure U))
    (hT_compact : IsCompact (closure (T '' (K ∩ closure U))))
    (hT_inf : 0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U))) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ x₀ ∈ K ∩ frontier U, x₀ = lam • T x₀ := by
  have hne := nonempty_cone_inter_frontier hU_open hU_bdd hU_zero hK hK_ne
  have hpos := (sInf_norm_image_pos_iff_exists_pos_le hne T).mp hT_inf
  exact krasnoselskii_ladyzhenskaya_of_pos_le hU_open hU_bdd hU_zero hK hK_ne
    hT_maps hT_cont hT_compact hpos

private lemma isCompact_closure_image_const {X : Type*} [TopologicalSpace X] [T2Space X]
    (S : Set X) (c : X) : IsCompact (closure ((fun _ ↦ c) '' S)) :=
  isCompact_singleton.of_isClosed_subset isClosed_closure
    (closure_minimal (fun _ ⟨_, _, h⟩ ↦ h.symm) isClosed_singleton)

private lemma sInf_norm_const_pos {X : Type*} [NormedAddCommGroup X] {K U : Set X} {c x : X}
    (hx : x ∈ K ∩ frontier U) (hc : c ≠ 0) :
    0 < sInf ((fun y ↦ ‖(fun _ : X ↦ c) y‖) '' (K ∩ frontier U)) := by
  rw [sInf_norm_image_pos_iff_exists_pos_le ⟨x, hx⟩]
  exact ⟨‖c‖, norm_pos_iff.mpr hc, fun _ _ ↦ le_rfl⟩

/-- Non-vacuity witness for `krasnoselskii_ladyzhenskaya` on `ℝ` with `K = [0, ∞)`,
`U = (-1, 1)`, and `T = fun _ ↦ 1` (`lam = 1`, `x₀ = 1`), under standard Lean axioms. -/
theorem nonvacuity_krasnoselskii_ladyzhenskaya :
    ∃ (U K : Set ℝ) (T : ℝ → ℝ),
      IsOpen U ∧ Bornology.IsBounded U ∧ (0 : ℝ) ∈ U ∧
        IsProperConvexCone K ∧ (K \ {(0 : ℝ)}).Nonempty ∧
        Set.MapsTo T (K ∩ closure U) K ∧ ContinuousOn T (K ∩ closure U) ∧
        IsCompact (closure (T '' (K ∩ closure U))) ∧
        0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U)) ∧
        (∃ lam : ℝ, 0 < lam ∧ ∃ x₀ ∈ K ∩ frontier U, x₀ = lam • T x₀) := by
  let U : Set ℝ := ball (0 : ℝ) 1
  let K : Set ℝ := Set.Ici (0 : ℝ)
  let T : ℝ → ℝ := fun _ ↦ 1
  have hK_ne : (K \ {(0 : ℝ)}).Nonempty := ⟨1, zero_le_one, one_ne_zero⟩
  have hT_maps : Set.MapsTo T (K ∩ closure U) K := fun _ _ ↦ zero_le_one
  have hT_compact := isCompact_closure_image_const (K ∩ closure U) (1 : ℝ)
  have h1_front : (1 : ℝ) ∈ K ∩ frontier U :=
    ⟨zero_le_one, by rw [frontier_ball (0 : ℝ) one_ne_zero, mem_sphere_zero_iff_norm, norm_one]⟩
  have hT_inf : 0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U)) :=
    sInf_norm_const_pos h1_front one_ne_zero
  exact ⟨U, K, T, isOpen_ball, isBounded_ball, mem_ball_self zero_lt_one, isProperConvexCone_Ici,
    hK_ne, hT_maps, continuousOn_const, hT_compact, hT_inf,
    krasnoselskii_ladyzhenskaya isOpen_ball isBounded_ball (mem_ball_self zero_lt_one)
      isProperConvexCone_Ici hK_ne hT_maps continuousOn_const hT_compact hT_inf⟩

/-- Multi-dimensional non-vacuity witness for `krasnoselskii_ladyzhenskaya` on `ℝ × ℝ` with
`K = [0, ∞) × [0, ∞)`, `U = ball 0 1`, and `T = fun _ ↦ (1, 1)`, under standard Lean axioms. -/
theorem nonvacuity_krasnoselskii_ladyzhenskaya_prod :
    ∃ (U K : Set (ℝ × ℝ)) (T : (ℝ × ℝ) → (ℝ × ℝ)),
      IsOpen U ∧ Bornology.IsBounded U ∧ (0 : ℝ × ℝ) ∈ U ∧
        IsProperConvexCone K ∧ (K \ {(0 : ℝ × ℝ)}).Nonempty ∧
        Set.MapsTo T (K ∩ closure U) K ∧ ContinuousOn T (K ∩ closure U) ∧
        IsCompact (closure (T '' (K ∩ closure U))) ∧
        0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U)) ∧
        (∃ lam : ℝ, 0 < lam ∧ ∃ x₀ ∈ K ∩ frontier U, x₀ = lam • T x₀) := by
  let U : Set (ℝ × ℝ) := ball (0 : ℝ × ℝ) 1
  let K : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
  let T : (ℝ × ℝ) → (ℝ × ℝ) := fun _ ↦ (1, 1)
  have hK_ne : (K \ {(0 : ℝ × ℝ)}).Nonempty := ⟨(1, 1), ⟨zero_le_one, zero_le_one⟩, by simp⟩
  have hT_maps : Set.MapsTo T (K ∩ closure U) K := fun _ _ ↦ ⟨zero_le_one, zero_le_one⟩
  have hT_compact := isCompact_closure_image_const (K ∩ closure U) (1 : ℝ × ℝ)
  have h1_front : ((1 : ℝ), (1 : ℝ)) ∈ K ∩ frontier U := by
    refine ⟨⟨zero_le_one, zero_le_one⟩, ?_⟩
    rw [frontier_ball (0 : ℝ × ℝ) one_ne_zero, mem_sphere_zero_iff_norm, Prod.norm_def]
    simp
  have hT_inf : 0 < sInf ((fun x ↦ ‖T x‖) '' (K ∩ frontier U)) :=
    sInf_norm_const_pos h1_front (by simp)
  exact ⟨U, K, T, isOpen_ball, isBounded_ball, mem_ball_self zero_lt_one,
    isProperConvexCone_prod_Ici, hK_ne, hT_maps, continuousOn_const, hT_compact, hT_inf,
    krasnoselskii_ladyzhenskaya isOpen_ball isBounded_ball (mem_ball_self zero_lt_one)
      isProperConvexCone_prod_Ici hK_ne hT_maps continuousOn_const hT_compact hT_inf⟩

end Papers.arxiv_2505_08678
