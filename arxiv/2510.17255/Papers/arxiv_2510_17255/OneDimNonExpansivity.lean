module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. Bautista, W. Jung, C. A. Morales,
"Characterizing expansivity through C*-algebras", arXiv:2510.17255 (v1),
https://arxiv.org/abs/2510.17255. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Papers.arxiv_2510_17255.PreliminaryLemmas
public import Papers.arxiv_2510_17255.SubalgebraAndConjugacy

import PaperLib.Dynamics.Circle.PoincareSemiconjugacy
import Papers.arxiv_2510_17255.WanderingConstancy

/-!
# Nonexistence of Pseudoexpansive and Expansive Homeomorphisms in Dimension One

This module formalizes Section 3 (`\label{furia}` and its corollaries) of S. Bautista, W. Jung,
and C. A. Morales, *Characterizing expansivity through $C^*$-algebras* (`arXiv:2510.17255v1`),
showing that no self-homeomorphism of the compact unit interval $[0, 1]$, the additive unit circle
$\mathbb{R}/\mathbb{Z}$, or the complex unit circle $S^1$ is pseudoexpansive or two-sided
expansive, proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_17255`:

- `Papers.arxiv_2510_17255.not_isPseudoexpansive_unitInterval`,
  `Papers.arxiv_2510_17255.not_isPseudoexpansive_unitAddCircle`,
  `Papers.arxiv_2510_17255.not_isPseudoexpansive_circle`: nonexistence of pseudoexpansive
  self-homeomorphisms on $[0, 1]$, $\mathbb{R}/\mathbb{Z}$, and $S^1$.
- `Papers.arxiv_2510_17255.expansiveObservables_ne_univ_unitInterval`,
  `Papers.arxiv_2510_17255.expansiveObservables_ne_univ_unitAddCircle`,
  `Papers.arxiv_2510_17255.expansiveObservables_ne_univ_circle`: properness
  $\mathrm{Exp}(f) \ne C(X, \mathbb{C})$ for every self-homeomorphism $f$ on $[0, 1]$,
  $\mathbb{R}/\mathbb{Z}$, and $S^1$.
- `Papers.arxiv_2510_17255.not_isTwoSidedExpansive_unitInterval`,
  `Papers.arxiv_2510_17255.not_isTwoSidedExpansive_unitAddCircle`,
  `Papers.arxiv_2510_17255.not_isTwoSidedExpansive_circle`: nonexistence of two-sided expansive
  self-homeomorphisms on $[0, 1]$, $\mathbb{R}/\mathbb{Z}$, and $S^1$.

## Source correspondence

Corresponds to `arXiv:2510.17255v1`:
- Section 1, Theorem 3 (`\label{furia}`, lines 404–407) and Corollary 3 (lines 412–414).
- Section 3, Proof of Theorem 3 (lines 804–816).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_17255

open Dynamics

/-! ### Nonexistence of pseudoexpansive and expansive homeomorphisms in dimension one -/

section OneDimensionalNonPseudoexpansive

private lemma not_isPseudoexpansive_of_nonempty_compl_nonwanderingSet {X : Type*} [MetricSpace X]
    [LocallyConnectedSpace X] {h : X ≃ₜ X}
    (hno_iso : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ y ∈ U, y ≠ x)
    (hwand : (nonwanderingSet ⇑h)ᶜ.Nonempty)
    (hlc : ∀ φ ∈ expansiveObservables h, IsLocallyConstantOnSubspace (nonwanderingSet ⇑h)ᶜ φ) :
    ¬ IsPseudoexpansive h := by
  intro hpseudo
  obtain ⟨x₀, hx₀⟩ := hwand
  have hW_open : IsOpen (nonwanderingSet ⇑h)ᶜ := (isClosed_nonwanderingSet ⇑h).isOpen_compl
  obtain ⟨J, hJW, hJ_open, hx₀J, hJ_conn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance)
      x₀ (nonwanderingSet ⇑h)ᶜ (hW_open.mem_nhds hx₀)
  obtain ⟨y₀, hy₀J, hyx⟩ := hno_iso J hJ_open x₀ hx₀J
  obtain ⟨φ, hφ_exp, hφ_ne⟩ := hpseudo.exists_expansiveObservable_ne hyx.symm
  let W : Set X := (nonwanderingSet ⇑h)ᶜ
  have hφ_lc : IsLocallyConstant (φ.restrict W) :=
    isLocallyConstantOnSubspace_iff_restrict.mp (hlc φ hφ_exp)
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp hJ_conn.isPreconnected
  let incl : J → W := fun z ↦ ⟨z.1, hJW z.2⟩
  have hincl_cont : Continuous incl := continuous_subtype_val.subtype_mk fun z : J ↦ hJW z.2
  have heq : (φ.restrict W) (incl ⟨x₀, hx₀J⟩) = (φ.restrict W) (incl ⟨y₀, hy₀J⟩) :=
    (hφ_lc.comp_continuous hincl_cont).apply_eq_of_preconnectedSpace ⟨x₀, hx₀J⟩ ⟨y₀, hy₀J⟩
  exact hφ_ne heq

private lemma not_isPseudoexpansive_of_isTwoSidedEquicontinuous {X : Type*} [MetricSpace X]
    [PreconnectedSpace X] [Nontrivial X] {h : X ≃ₜ X} (hequi : IsTwoSidedEquicontinuous h) :
    ¬ IsPseudoexpansive h := by
  intro hpseudo
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨φ, hφ_exp, hφ_ne⟩ := hpseudo.exists_expansiveObservable_ne hxy
  rw [expansiveObservables_eq_constObservables_of_isTwoSidedEquicontinuous hequi] at hφ_exp
  exact hφ_ne (mem_constObservables_iff_forall_eq.mp hφ_exp x y)

private lemma exists_ne_in_open_unitInterval (U : Set unitInterval) (hU : IsOpen U)
    (x : unitInterval) (hx : x ∈ U) : ∃ y ∈ U, y ≠ x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  by_cases hx_half : (x : ℝ) ≤ 1 / 2
  · let y : unitInterval := ⟨(x : ℝ) + δ, ⟨by linarith [x.2.1], by linarith⟩⟩
    refine ⟨y, hball ?_, fun h ↦ ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      simp only [y, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact hδ_lt_ε
    · have hval := congrArg Subtype.val h
      dsimp only [y] at hval
      linarith
  · push Not at hx_half
    let y : unitInterval := ⟨(x : ℝ) - δ, ⟨by linarith, by linarith [x.2.2]⟩⟩
    refine ⟨y, hball ?_, fun h ↦ ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      simp only [y, sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
      exact hδ_lt_ε
    · have hval := congrArg Subtype.val h
      dsimp only [y] at hval
      linarith

private lemma exists_ne_in_open_unitAddCircle (U : Set UnitAddCircle) (hU : IsOpen U)
    (x : UnitAddCircle) (hx : x ∈ U) : ∃ y ∈ U, y ≠ x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  induction x using QuotientAddGroup.induction_on with | H r =>
  let δ : ℝ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  let y : UnitAddCircle := ((r + δ : ℝ) : UnitAddCircle)
  refine ⟨y, hball ?_, fun h ↦ ?_⟩
  · have hd := UnitAddCircle.dist_coe_le_abs_add_int_sub (r + δ) r 0
    rw [Int.cast_zero, add_zero, add_sub_cancel_left, abs_of_pos hδ_pos] at hd
    exact Metric.mem_ball.mpr (hd.trans_lt hδ_lt_ε)
  · obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (r + δ) r).mp h
    have hk_eq : (k : ℝ) = δ := by linarith
    have hk0 : |(k : ℝ)| < 1 := by rw [hk_eq, abs_of_pos hδ_pos]; linarith
    have hk_zero : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk0)
    rw [hk_zero, Int.cast_zero] at hk_eq
    linarith

private lemma strictMono_sq_unitInterval (f : unitInterval ≃ₜ unitInterval) :
    StrictMono ⇑(f ^ (2 : ℤ)) := by
  have hsq : f ^ (2 : ℤ) = f.trans f := by
    ext x
    change ((f ^ (2 : ℤ)) x : ℝ) = (f (f x) : ℝ)
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, homeomorph_zpow_natCast_eq_iterate]
    rfl
  rw [hsq]
  rcases f.continuous.strictMono_of_inj_boundedOrder' f.injective with hmono | hanti
  · exact hmono.comp hmono
  · exact hanti.comp hanti

private lemma not_mem_nonwanderingSet_of_strictMono_ne_unitInterval
    {h : unitInterval ≃ₜ unitInterval} (hsm : StrictMono ⇑h) {x₀ : unitInterval}
    (hne : h x₀ ≠ x₀) : x₀ ∉ nonwanderingSet ⇑h := by
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_image]
  push Not
  rcases lt_or_gt_of_ne hne.symm with hlt | hgt
  · obtain ⟨a, hxa, hah⟩ := exists_between hlt
    let U : Set unitInterval := {y : unitInterval | y < a ∧ a < h y}
    have hU_open : IsOpen U :=
      (isOpen_gt' a).inter (isOpen_lt continuous_const h.continuous)
    have hxU : x₀ ∈ U := ⟨hxa, hah⟩
    refine ⟨U, hU_open.mem_nhds hxU, fun n hn ↦ Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro _ ⟨⟨y, hyU, rfl⟩, hnyU⟩
    have hiter : ∀ k ≥ 1, a < (⇑h)^[k] y := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hyU.2
        | succ m =>
          rw [Function.iterate_succ_apply']
          exact hyU.2.trans (hsm (hyU.1.trans (ih (by omega))))
    exact lt_irrefl a ((hiter n hn).trans hnyU.1)
  · obtain ⟨a, hha, hax⟩ := exists_between hgt
    let U : Set unitInterval := {y : unitInterval | a < y ∧ h y < a}
    have hU_open : IsOpen U :=
      (isOpen_lt' a).inter (isOpen_lt h.continuous continuous_const)
    have hxU : x₀ ∈ U := ⟨hax, hha⟩
    refine ⟨U, hU_open.mem_nhds hxU, fun n hn ↦ Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro _ ⟨⟨y, hyU, rfl⟩, hnyU⟩
    have hiter : ∀ k ≥ 1, (⇑h)^[k] y < a := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hyU.2
        | succ m =>
          rw [Function.iterate_succ_apply']
          exact (hsm ((ih (by omega)).trans hyU.1)).trans hyU.2
    exact lt_irrefl a (hnyU.1.trans (hiter n hn))

/-- No self-homeomorphism $f : [0, 1] \simeq_t [0, 1]$ of the compact unit interval satisfies
`Papers.arxiv_2510_17255.IsPseudoexpansive`. -/
theorem not_isPseudoexpansive_unitInterval (f : unitInterval ≃ₜ unitInterval) :
    ¬ IsPseudoexpansive f := by
  rw [← isPseudoexpansive_zpow_iff (f := f) (k := 2) (by decide)]
  let h : unitInterval ≃ₜ unitInterval := f ^ (2 : ℤ)
  have hsm : StrictMono ⇑h := strictMono_sq_unitInterval f
  by_cases hid : ∀ x : unitInterval, h x = x
  · have heq_refl : f ^ (2 : ℤ) = Homeomorph.refl unitInterval := Homeomorph.ext hid
    rw [heq_refl]
    have : Nontrivial unitInterval := ⟨0, 1, zero_ne_one⟩
    exact not_isPseudoexpansive_of_isTwoSidedEquicontinuous
      (isTwoSidedEquicontinuous_of_isometry (Isometry.of_dist_eq fun _ _ ↦ rfl))
  · push Not at hid
    obtain ⟨x₀, hx₀⟩ := hid
    have : LocallyPathConnectedSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact not_isPseudoexpansive_of_nonempty_compl_nonwanderingSet
      exists_ne_in_open_unitInterval
      ⟨x₀, not_mem_nonwanderingSet_of_strictMono_ne_unitInterval hsm hx₀⟩
      fun _ hφ ↦ (mem_expansiveObservables_iff.mp
        hφ).isLocallyConstantOnSubspace_compl_nonwanderingSet_unitInterval

private lemma hasDegPosOneLift_sq (f : UnitAddCircle ≃ₜ UnitAddCircle) :
    HasDegPosOneLift (f ^ (2 : ℤ)) := by
  have hsq : f ^ (2 : ℤ) = f.trans f := by
    ext x
    change (f ^ (2 : ℤ)) x = f (f x)
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, homeomorph_zpow_natCast_eq_iterate]
    rfl
  rw [hsq]
  rcases hasDegPosOneLift_or_hasDegNegOneLift f with hpos | ⟨H, hL, hsa, hper⟩
  · exact hasDegPosOneLift_trans hpos hpos
  · refine ⟨H.trans H, ⟨(H.trans H).continuous, fun x ↦ ?_⟩, hsa.comp hsa, fun x ↦ ?_⟩
    · change ((H (H x) : ℝ) : UnitAddCircle) = f (f (x : UnitAddCircle))
      rw [← hL.semiconj x, ← hL.semiconj (H x)]
    · change H (H (x + 1)) = H (H x) + 1
      have hstep := hper (H x - 1)
      rw [sub_add_cancel] at hstep
      rw [hper x]
      linarith

private lemma hasDegPosOneLift_zpow_nat {g : UnitAddCircle ≃ₜ UnitAddCircle}
    (hg : HasDegPosOneLift g) (k : ℕ) : HasDegPosOneLift (g ^ (k : ℤ)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zpow_zero]
    exact hasDegPosOneLift_refl
  | succ m ih =>
    have hstep : g ^ ((m + 1 : ℕ) : ℤ) = (g ^ (m : ℤ)).trans g := by
      ext z
      rw [Nat.cast_add, Nat.cast_one, add_comm, homeomorph_zpow_add_apply, zpow_one]
      rfl
    rw [hstep]
    exact hasDegPosOneLift_trans ih hg

private lemma isometry_addLeft_unitAddCircle (c : UnitAddCircle) :
    Isometry ⇑(Homeomorph.addLeft c) :=
  Isometry.of_dist_eq fun x y ↦ dist_add_left c x y

private lemma not_mem_nonwanderingSet_of_hasDegPosOneLift_fixed_ne
    {h : UnitAddCircle ≃ₜ UnitAddCircle} (hh : HasDegPosOneLift h) {p z₀ : UnitAddCircle}
    (hp : h p = p) (hz₀ : h z₀ ≠ z₀) : z₀ ∉ nonwanderingSet ⇑h := by
  obtain ⟨H₀, hL₀, hsm₀, hper₀⟩ := hh
  induction p using QuotientAddGroup.induction_on with | H rp =>
  have hp_coe : ((H₀ rp : ℝ) : UnitAddCircle) = (rp : UnitAddCircle) :=
    (hL₀.semiconj rp).trans hp
  obtain ⟨m, hm⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (H₀ rp) rp).mp hp_coe
  let H : ℝ → ℝ := fun x ↦ H₀ x - m
  have hH_cont : Continuous H := H₀.continuous.sub continuous_const
  have hH_sm : StrictMono H := fun a b hab ↦ sub_lt_sub_right (hsm₀ hab) _
  have hH_per : ∀ x : ℝ, H (x + 1) = H x + 1 := fun x ↦ by dsimp only [H]; rw [hper₀]; ring
  have hH_sem : Function.Semiconj ((↑) : ℝ → UnitAddCircle) H ⇑h := fun x ↦ by
    dsimp only [H]
    rw [QuotientAddGroup.mk_sub, show ((m : ℝ) : UnitAddCircle) = 0 by simp, sub_zero]
    exact hL₀.semiconj x
  have hH_rp : H rp = rp := by dsimp only [H]; linarith
  have hH_rp1 : H (rp + 1) = rp + 1 := by rw [hH_per, hH_rp]
  have hz₀_ne_p : z₀ ≠ (rp : UnitAddCircle) := fun heq ↦ hz₀ (heq ▸ hp)
  let r₀ : ℝ := (AddCircle.equivIco (1 : ℝ) rp z₀ : ℝ)
  have hr₀_coe : (r₀ : UnitAddCircle) = z₀ := AddCircle.coe_equivIco
  have hr₀_mem : rp ≤ r₀ ∧ r₀ < rp + 1 := (AddCircle.equivIco (1 : ℝ) rp z₀).2
  have hr₀_gt : rp < r₀ := lt_of_le_of_ne hr₀_mem.1 fun heq ↦
    hz₀_ne_p (hr₀_coe ▸ congrArg ((↑) : ℝ → UnitAddCircle) heq.symm)
  have hHr₀_ne : H r₀ ≠ r₀ := fun heq ↦
    hz₀ (by rw [← hr₀_coe, ← hH_sem r₀, heq])
  have hHr₀_gt : rp < H r₀ := hH_rp ▸ hH_sm hr₀_gt
  have hHr₀_lt : H r₀ < rp + 1 := hH_rp1 ▸ hH_sm hr₀_mem.2
  have hinj_Ioo : Set.InjOn ((↑) : ℝ → UnitAddCircle) (Set.Ioo rp (rp + 1)) :=
    UnitAddCircle.injOn_coe_of_abs_sub_lt_one
      (fun a ha b hb ↦ abs_lt.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩)
  have hmaps_Ioo : ∀ x ∈ Set.Ioo rp (rp + 1), H x ∈ Set.Ioo rp (rp + 1) :=
    fun _ hx ↦ ⟨hH_rp ▸ hH_sm hx.1, hH_rp1 ▸ hH_sm hx.2⟩
  have hiter_Ioo : ∀ k : ℕ, ∀ x ∈ Set.Ioo rp (rp + 1), H^[k] x ∈ Set.Ioo rp (rp + 1) := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; rw [Function.iterate_succ_apply']; exact hmaps_Ioo _ (ih x hx)
  rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_image]
  push Not
  rcases lt_or_gt_of_ne hHr₀_ne.symm with hlt | hgt
  · obtain ⟨a, hr₀a, haH⟩ := exists_between hlt
    let V : Set ℝ := {x : ℝ | rp < x ∧ x < a ∧ a < H x ∧ H x < rp + 1}
    have hV_sub : V ⊆ Set.Ioo rp (rp + 1) := fun x hx ↦
      ⟨hx.1, hx.2.1.trans (haH.trans hHr₀_lt)⟩
    have hV_open : IsOpen V :=
      (isOpen_lt' rp).inter ((isOpen_gt' a).inter
        ((isOpen_lt continuous_const hH_cont).inter (isOpen_lt hH_cont continuous_const)))
    let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' V
    have hU_open : IsOpen U := QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap V hV_open
    have hz₀U : z₀ ∈ U := ⟨r₀, ⟨hr₀_gt, hr₀a, haH, hHr₀_lt⟩, hr₀_coe⟩
    refine ⟨U, hU_open.mem_nhds hz₀U, fun n hn ↦ Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro _ ⟨⟨_, ⟨x, hxV, rfl⟩, rfl⟩, ⟨y, hyV, hxy⟩⟩
    have hn_coe : ((H^[n] x : ℝ) : UnitAddCircle) = (y : UnitAddCircle) :=
      ((hH_sem.iterate_right n).eq x).trans hxy.symm
    have hn_eq : H^[n] x = y :=
      hinj_Ioo (hiter_Ioo n x (hV_sub hxV)) (hV_sub hyV) hn_coe
    have hiter_gt : ∀ k ≥ 1, a < H^[k] x := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hxV.2.2.1
        | succ m =>
          rw [Function.iterate_succ_apply']
          exact hxV.2.2.1.trans (hH_sm (hxV.2.1.trans (ih (by omega))))
    exact lt_irrefl a ((hiter_gt n hn).trans (hn_eq ▸ hyV.2.1))
  · obtain ⟨a, hHa, har₀⟩ := exists_between hgt
    let V : Set ℝ := {x : ℝ | rp < x ∧ a < x ∧ x < rp + 1 ∧ H x < a}
    have hV_sub : V ⊆ Set.Ioo rp (rp + 1) := fun x hx ↦ ⟨hx.1, hx.2.2.1⟩
    have hV_open : IsOpen V :=
      (isOpen_lt' rp).inter ((isOpen_lt' a).inter
        ((isOpen_gt' (rp + 1)).inter (isOpen_lt hH_cont continuous_const)))
    let U : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' V
    have hU_open : IsOpen U := QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap V hV_open
    have hz₀U : z₀ ∈ U := ⟨r₀, ⟨hr₀_gt, har₀, hr₀_mem.2, hHa⟩, hr₀_coe⟩
    refine ⟨U, hU_open.mem_nhds hz₀U, fun n hn ↦ Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro _ ⟨⟨_, ⟨x, hxV, rfl⟩, rfl⟩, ⟨y, hyV, hxy⟩⟩
    have hn_coe : ((H^[n] x : ℝ) : UnitAddCircle) = (y : UnitAddCircle) :=
      ((hH_sem.iterate_right n).eq x).trans hxy.symm
    have hn_eq : H^[n] x = y :=
      hinj_Ioo (hiter_Ioo n x (hV_sub hxV)) (hV_sub hyV) hn_coe
    have hiter_lt : ∀ k ≥ 1, H^[k] x < a := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simpa using hxV.2.2.2
        | succ m =>
          rw [Function.iterate_succ_apply']
          exact (hH_sm ((ih (by omega)).trans hxV.2.1)).trans hxV.2.2.2
    exact lt_irrefl a (hyV.2.1.trans (hn_eq ▸ hiter_lt n hn))

private lemma nontrivial_unitAddCircle : Nontrivial UnitAddCircle := by
  refine ⟨0, ((1 / 2 : ℝ) : UnitAddCircle), fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h.symm
  have hk2 := congrArg (fun t : ℝ ↦ 2 * t) hk
  simp only [zsmul_eq_mul, mul_one] at hk2
  have hodd : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
  omega

/-- No self-homeomorphism $f : \mathbb{R}/\mathbb{Z} \simeq_t \mathbb{R}/\mathbb{Z}$ of the
additive unit circle `Dynamics.UnitAddCircle` satisfies
`Papers.arxiv_2510_17255.IsPseudoexpansive`. -/
theorem not_isPseudoexpansive_unitAddCircle (f : UnitAddCircle ≃ₜ UnitAddCircle) :
    ¬ IsPseudoexpansive f := by
  have : LocallyConnectedSpace UnitAddCircle :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.isCoinducing.locallyConnectedSpace
  have : Nontrivial UnitAddCircle := nontrivial_unitAddCircle
  rw [← isPseudoexpansive_zpow_iff (f := f) (k := 2) (by decide)]
  let g : UnitAddCircle ≃ₜ UnitAddCircle := f ^ (2 : ℤ)
  have hg_pos : HasDegPosOneLift g := hasDegPosOneLift_sq f
  by_cases hΩ : nonwanderingSet ⇑g = Set.univ
  · by_cases hper : (Function.periodicPts ⇑g).Nonempty
    · obtain ⟨p, k, hk_pos, hp_per⟩ := hper
      rw [← isPseudoexpansive_zpow_iff (f := g) (k := (k : ℤ)) (Nat.cast_ne_zero.mpr hk_pos.ne')]
      let h : UnitAddCircle ≃ₜ UnitAddCircle := g ^ (k : ℤ)
      have hh_pos : HasDegPosOneLift h := hasDegPosOneLift_zpow_nat hg_pos k
      have hp_fix : h p = p := by
        change (g ^ (k : ℤ)) p = p
        rw [homeomorph_zpow_natCast_eq_iterate]
        exact hp_per
      by_cases hid : ∀ z : UnitAddCircle, h z = z
      · have heq_refl : g ^ (k : ℤ) = Homeomorph.refl UnitAddCircle := Homeomorph.ext hid
        rw [heq_refl]
        exact not_isPseudoexpansive_of_isTwoSidedEquicontinuous
          (isTwoSidedEquicontinuous_of_isometry (Isometry.of_dist_eq fun _ _ ↦ rfl))
      · push Not at hid
        obtain ⟨z₀, hz₀⟩ := hid
        exact not_isPseudoexpansive_of_nonempty_compl_nonwanderingSet
          exists_ne_in_open_unitAddCircle
          ⟨z₀, not_mem_nonwanderingSet_of_hasDegPosOneLift_fixed_ne hh_pos hp_fix hz₀⟩
          fun _ hφ ↦ (mem_expansiveObservables_iff.mp
            hφ).isLocallyConstantOnSubspace_compl_nonwanderingSet_unitAddCircle
    · rw [Set.not_nonempty_iff_eq_empty] at hper
      have hconj := hg_pos.isTopologicallyConjugate_addLeft_of_nonwanderingSet_eq_univ hper hΩ
      rw [isPseudoexpansive_iff_of_isTopologicallyConjugate hconj]
      exact not_isPseudoexpansive_of_isTwoSidedEquicontinuous
        (isTwoSidedEquicontinuous_of_isometry (isometry_addLeft_unitAddCircle _))
  · exact not_isPseudoexpansive_of_nonempty_compl_nonwanderingSet
      exists_ne_in_open_unitAddCircle
      (Set.nonempty_compl.mpr hΩ)
      fun _ hφ ↦ (mem_expansiveObservables_iff.mp
        hφ).isLocallyConstantOnSubspace_compl_nonwanderingSet_unitAddCircle

/-- No self-homeomorphism $f : S^1 \simeq_t S^1$ of the complex unit circle `Circle` satisfies
`Papers.arxiv_2510_17255.IsPseudoexpansive`. -/
theorem not_isPseudoexpansive_circle (f : Circle ≃ₜ Circle) :
    ¬ IsPseudoexpansive f := by
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let f₀ : UnitAddCircle ≃ₜ UnitAddCircle := e.trans (f.trans e.symm)
  have hconj : IsTopologicallyConjugate ⇑f₀ ⇑f :=
    ⟨e, fun x ↦ e.apply_symm_apply (f (e x))⟩
  exact (isPseudoexpansive_iff_of_isTopologicallyConjugate hconj).not.mp
    (not_isPseudoexpansive_unitAddCircle f₀)

/-- For every self-homeomorphism $f : [0, 1] \simeq_t [0, 1]$ of the compact unit interval,
`Papers.arxiv_2510_17255.expansiveObservables f ≠ Set.univ`. -/
theorem expansiveObservables_ne_univ_unitInterval (f : unitInterval ≃ₜ unitInterval) :
    expansiveObservables f ≠ Set.univ :=
  fun h ↦ not_isPseudoexpansive_unitInterval f (isPseudoexpansive_of_expansiveObservables_eq_univ h)

/-- For every self-homeomorphism $f : \mathbb{R}/\mathbb{Z} \simeq_t \mathbb{R}/\mathbb{Z}$ of
`Dynamics.UnitAddCircle`, `Papers.arxiv_2510_17255.expansiveObservables f ≠ Set.univ`. -/
theorem expansiveObservables_ne_univ_unitAddCircle (f : UnitAddCircle ≃ₜ UnitAddCircle) :
    expansiveObservables f ≠ Set.univ :=
  fun h ↦ not_isPseudoexpansive_unitAddCircle f
    (isPseudoexpansive_of_expansiveObservables_eq_univ h)

/-- For every self-homeomorphism $f : S^1 \simeq_t S^1$ of `Circle`,
`Papers.arxiv_2510_17255.expansiveObservables f ≠ Set.univ`. -/
theorem expansiveObservables_ne_univ_circle (f : Circle ≃ₜ Circle) :
    expansiveObservables f ≠ Set.univ :=
  fun h ↦ not_isPseudoexpansive_circle f (isPseudoexpansive_of_expansiveObservables_eq_univ h)

/-- No self-homeomorphism $f : [0, 1] \simeq_t [0, 1]$ of the compact unit interval satisfies
`Papers.arxiv_2510_17255.IsTwoSidedExpansive`. -/
theorem not_isTwoSidedExpansive_unitInterval (f : unitInterval ≃ₜ unitInterval) :
    ¬ IsTwoSidedExpansive f :=
  fun hf ↦ expansiveObservables_ne_univ_unitInterval f
    (expansiveObservables_eq_univ_of_isTwoSidedExpansive hf)

/-- No self-homeomorphism $f : \mathbb{R}/\mathbb{Z} \simeq_t \mathbb{R}/\mathbb{Z}$ of
`Dynamics.UnitAddCircle` satisfies `Papers.arxiv_2510_17255.IsTwoSidedExpansive`. -/
theorem not_isTwoSidedExpansive_unitAddCircle (f : UnitAddCircle ≃ₜ UnitAddCircle) :
    ¬ IsTwoSidedExpansive f :=
  fun hf ↦ expansiveObservables_ne_univ_unitAddCircle f
    (expansiveObservables_eq_univ_of_isTwoSidedExpansive hf)

/-- No self-homeomorphism $f : S^1 \simeq_t S^1$ of `Circle` satisfies
`Papers.arxiv_2510_17255.IsTwoSidedExpansive`. -/
theorem not_isTwoSidedExpansive_circle (f : Circle ≃ₜ Circle) :
    ¬ IsTwoSidedExpansive f :=
  fun hf ↦ expansiveObservables_ne_univ_circle f
    (expansiveObservables_eq_univ_of_isTwoSidedExpansive hf)

end OneDimensionalNonPseudoexpansive

end Papers.arxiv_2510_17255
