module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, John Sabol, Roan Talbut, Ruriko
   Yoshida, "Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics", arXiv:2505.09584v1,
   https://arxiv.org/abs/2505.09584v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09584.NestedFan
public import Papers.arxiv_2505_09584.TropicalTorus

import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-!
# Bergman Projection, Cone Boundary Distance, and Tropical Safety Radii

This module formalizes the tropical polytope structure and projection theory of Bergman fans,
the circuit-gap distance formula to maximal nested cone boundaries, the projection safety radius,
the symmetric tropical median theorem, and the deterministic Fermat–Weber $M$-ultrametric safety
radius from *Tropical Fermat-Weber Points over Spaces of $M$-Ultrametrics* (`arXiv:2505.09584v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_09584.bergmanFanTorus`, `Papers.arxiv_2505_09584.bergmanFanTP`,
  `Papers.arxiv_2505_09584.bergmanVertices`: Bergman fans in tropical spaces and flat vertices.
* `Papers.arxiv_2505_09584.bergmanProjReal`, `Papers.arxiv_2505_09584.bergmanProj`,
  `Papers.arxiv_2505_09584.isGreatest_bergmanFan_le_bergmanProjReal`,
  `Papers.arxiv_2505_09584.lipschitzWith_one_bergmanProj`: Bergman projection and properties.
* `Papers.arxiv_2505_09584.setMax₁` (`setMax₁_def`), `Papers.arxiv_2505_09584.setMax₂`,
  `Papers.arxiv_2505_09584.circuitGap`, `Papers.arxiv_2505_09584.circuitGapTorus`,
  `Papers.arxiv_2505_09584.infDist_nestedConeBoundaryTorus_eq_circuitGap`: circuit gap and
  distance to maximal cone boundaries.
* `Papers.arxiv_2505_09584.IsProjSafetyRadius`,
  `Papers.arxiv_2505_09584.isGreatest_isProjSafetyRadius`,
  `Papers.arxiv_2505_09584.uniformRankOneTwo`: projection safety radius `1 / 2` and rank-`1`
  counterexample.
* `Papers.arxiv_2505_09584.fwBergmanSet`,
  `Papers.arxiv_2505_09584.fermatWeberSet_inter_bergmanFanTorus_eq`,
  `Papers.arxiv_2505_09584.fwConeClearance`, `Papers.arxiv_2505_09584.IsFWSafetyRadius`,
  `Papers.arxiv_2505_09584.isFWSafetyRadius_half`: symmetric tropical median and Fermat–Weber
  $M$-ultrametric safety radius.

## Source correspondence

* `prop: bergman vertices` — `tconvTP_bergmanVertices_eq_bergmanFanTP`,
  `coe_mem_tconvFinset_bergmanVertices_iff`, `ofTorus_mem_tconvTP_bergmanVertices_iff`,
  `mk_flatTropVertex_notMem_tconvTP_erase`
* `prop: poset projection property` — `isGreatest_bergmanFan_le_bergmanProjReal`
* `lem: non-expansive` — `tropDist_bergmanProjReal_le_tropDist`, `dist_bergmanProj_le_dist`,
  `lipschitzWith_one_bergmanProj`
* `lemma: dist to cone boundary` — `circuitGap_pos_of_mem_intrinsicInterior_maximal`,
  `mem_intrinsicInterior_of_tropDist_lt_circuitGap`,
  `exists_mem_nestedConeBoundary_tropDist_eq_circuitGap`,
  `isLeast_tropDist_nestedConeBoundary`, `infDist_nestedConeBoundaryTorus_eq_circuitGap`
* `defn: safety radius` and projection safety radius theorem — `IsProjSafetyRadius`,
  `isProjSafetyRadius_iff_torus`, `isGreatest_isProjSafetyRadius`
* `defn: our method` and `thm: symmetric tropical median` — `fwBergmanSet`,
  `fermatWeberSet_inter_bergmanFanTorus_eq`, `fermatWeberSet_inter_bergmanFanTorus_nonempty`
* `defn: FW M-Ultrametric Safety Radius` and `thm: tropical safety radius` — `fwConeClearance`,
  `IsFWSafetyRadius`, `isFWSafetyRadius_half`

## Formalization Notes

1. **Rank-`1` boundary case**: On $U_{1,2}$ (`uniformRankOneTwo`), the cone $K_\emptyset$ has
   `circuitGap = 0` and $\partial K_\emptyset = \emptyset$, and every $s \ge 0$ satisfies
   `IsProjSafetyRadius` (`isProjSafetyRadius_uniformRankOneTwo`). Adding `2 ≤ M.rank` gives the
   sharp `1 / 2` theorem (`isGreatest_isProjSafetyRadius`), while `isFWSafetyRadius_half` holds for
   all ranks.
2. **Relative-interior domain in Fermat–Weber cone clearance**: `fwConeClearance` takes `sSup` of
   `circuitGapTorus M` over `fwBergmanSet M v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)` so
   that it equals the boundary-distance maximum (`fwConeClearance_eq_sSup_infDist`); the un-repaired
   variant over `K` is formalized as `fwConeClearanceUnrepaired` and `IsFWSafetyRadiusUnrepaired`.
-/

@[expose] public section

namespace Papers.arxiv_2505_09584

open Set Matroid
open scoped BigOperators

/-! ### 1. Bergman Fan in Tropical Spaces and Bergman Vertices -/

section BergmanVertices

/-- The Bergman fan $\mathcal{B}(M) \subseteq \mathbb{R}^\iota / \mathbb{R}\mathbf{1}$ in
`TropProjTorus ι`, defined as the quotient image of `bergmanFan M`. -/
def bergmanFanTorus {ι : Type*} (M : Matroid ι) : Set (TropProjTorus ι) :=
  TropProjTorus.mk '' bergmanFan M
theorem bergmanFanTorus_def {ι : Type*} (M : Matroid ι) :
    bergmanFanTorus M = TropProjTorus.mk '' bergmanFan M := rfl
@[simp] theorem mk_mem_bergmanFanTorus_iff {ι : Type*} {M : Matroid ι} {w : ι → ℝ} :
    TropProjTorus.mk w ∈ bergmanFanTorus M ↔ w ∈ bergmanFan M := by
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
  obtain ⟨c, rfl⟩ := TropProjTorus.mk_eq_mk_iff.1 heq; exact add_smul_one_mem_bergmanFan_iff.2 hu
theorem zero_mem_bergmanFanTorus {ι : Type*} [Finite ι] (M : Matroid ι) [M.Loopless] :
    (0 : TropProjTorus ι) ∈ bergmanFanTorus M := by
  rw [← TropProjTorus.mk.map_zero, mk_mem_bergmanFanTorus_iff]; exact zero_mem_bergmanFan M
theorem bergmanFanTorus_nonempty {ι : Type*} [Finite ι] (M : Matroid ι) [M.Loopless] :
    (bergmanFanTorus M).Nonempty := ⟨0, zero_mem_bergmanFanTorus M⟩

/-- A maximal proper flat of `M`: a flat `F` with `F ≠ M.E` maximal under inclusion. -/
def IsMaximalProperFlat {ι : Type*} (M : Matroid ι) (F : Set ι) : Prop :=
  Maximal (fun G ↦ M.IsFlat G ∧ G ≠ M.E) F
theorem isMaximalProperFlat_def {ι : Type*} (M : Matroid ι) (F : Set ι) :
    IsMaximalProperFlat M F ↔ Maximal (fun G ↦ M.IsFlat G ∧ G ≠ M.E) F := Iff.rfl
theorem isMaximalProperFlat_iff_isHyperplane {ι : Type*} {M : Matroid ι} {F : Set ι} :
    IsMaximalProperFlat M F ↔ M.IsHyperplane F := by
  have hpred : (fun G : Set ι ↦ M.IsFlat G ∧ G ≠ M.E) = fun G ↦ M.IsFlat G ∧ G ⊂ M.E := by
    ext G; exact and_congr_right fun hG ↦ ⟨ssubset_of_subset_of_ne hG.subset_ground, fun h ↦ h.ne⟩
  rw [isMaximalProperFlat_def, isHyperplane_def, hpred]
theorem IsMaximalProperFlat.isFlat {ι : Type*} {M : Matroid ι} {F : Set ι}
    (h : IsMaximalProperFlat M F) : M.IsFlat F := h.prop.1
theorem IsMaximalProperFlat.ne_ground {ι : Type*} {M : Matroid ι} {F : Set ι}
    (h : IsMaximalProperFlat M F) : F ≠ M.E := h.prop.2
theorem IsMaximalProperFlat.subset_ground {ι : Type*} {M : Matroid ι} {F : Set ι}
    (h : IsMaximalProperFlat M F) : F ⊆ M.E := h.isFlat.subset_ground
theorem IsMaximalProperFlat.ssubset_ground {ι : Type*} {M : Matroid ι} {F : Set ι}
    (h : IsMaximalProperFlat M F) : F ⊂ M.E := ssubset_of_subset_of_ne h.subset_ground h.ne_ground

/-- Matroid flat-element separation: for every flat `S` of `M` and `j ∈ M.E \ S`, there exists a
maximal proper flat `H` of `M` with `S ⊆ H` and `j ∉ H`. -/
theorem exists_isMaximalProperFlat_superset_notMem {ι : Type*} {M : Matroid ι} {S : Set ι}
    (hS : M.IsFlat S) {j : ι} (hj : j ∈ M.E \ S) :
    ∃ H, IsMaximalProperFlat M H ∧ S ⊆ H ∧ j ∉ H := by
  obtain ⟨I, hI⟩ := M.exists_isBasis S hS.subset_ground
  have hclI : M.closure I = S := hI.closure_eq_closure.trans hS.closure
  have hjI : j ∉ I := fun h ↦ hj.2 (hI.subset h)
  have hj_ind : M.Indep (insert j I) := hI.indep.insert_indep_iff.2 (Or.inl ⟨hj.1, hclI ▸ hj.2⟩)
  obtain ⟨B, hB, hIB⟩ := hj_ind.exists_isBase_superset
  have hjB : j ∈ B := hIB (mem_insert j I)
  have hI_sub : I ⊆ B \ {j} := fun x hx ↦ ⟨hIB (mem_insert_of_mem j hx), fun heq ↦ hjI (heq ▸ hx)⟩
  set H := M.closure (B \ {j})
  have hjH : j ∉ H := fun hmem ↦ by
    have hin : j ∈ M.closure (B \ {j}) ∩ B := ⟨hmem, hjB⟩
    rw [hB.indep.closure_inter_eq_self_of_subset sdiff_subset] at hin; exact hin.2 rfl
  refine ⟨H, ⟨⟨M.isFlat_closure _, fun heq ↦ hjH (heq ▸ hj.1)⟩, ?_⟩,
    hclI ▸ M.closure_subset_closure hI_sub, hjH⟩
  rintro G ⟨hGflat, hGne⟩ hHG; by_contra hnot; obtain ⟨f, hfG, hfH⟩ := not_subset.1 hnot
  have hB' : M.IsBase (insert f (B \ {j})) :=
    hB.exchange_base_of_notMem_closure hjB hfH (hGflat.subset_ground hfG)
  have hsubG : insert f (B \ {j}) ⊆ G :=
    insert_subset hfG ((M.subset_closure _ (sdiff_subset.trans hB.subset_ground)).trans hHG)
  exact hGne (hGflat.closure ▸ hB'.closure_of_superset hsubG)

/-- The tropical flat vertex $v_F : \iota \to \mathbb{R} \cup \{-\infty\}$ equal to `⊥` on `F` and
`0` outside `F`. -/
noncomputable def flatTropVertex {ι : Type*} (F : Set ι) : ι → WithBot ℝ :=
  fun i ↦ @ite _ (i ∈ F) (Classical.propDecidable _) ⊥ 0
theorem flatTropVertex_def {ι : Type*} (F : Set ι) :
    flatTropVertex F = fun i ↦ @ite _ (i ∈ F) (Classical.propDecidable _) ⊥ 0 := rfl
@[simp] theorem flatTropVertex_apply_of_mem {ι : Type*} {F : Set ι} {i : ι} (hi : i ∈ F) :
    flatTropVertex F i = ⊥ := ite_eq_left hi
@[simp] theorem flatTropVertex_apply_of_notMem {ι : Type*} {F : Set ι} {i : ι} (hi : i ∉ F) :
    flatTropVertex F i = 0 := ite_eq_right hi
@[simp] theorem flatTropVertex_eq_bot_iff {ι : Type*} {F : Set ι} {i : ι} :
    flatTropVertex F i = ⊥ ↔ i ∈ F := by by_cases hi : i ∈ F <;> simp [hi]
theorem flatTropVertex_ne_bot_iff {ι : Type*} {F : Set ι} {i : ι} :
    flatTropVertex F i ≠ ⊥ ↔ i ∉ F := flatTropVertex_eq_bot_iff.not
theorem flatTropVertex_injective {ι : Type*} : Function.Injective (flatTropVertex (ι := ι)) := by
  intro F₁ F₂ h; ext i; rw [← flatTropVertex_eq_bot_iff, ← flatTropVertex_eq_bot_iff, h]
theorem IsMaximalProperFlat.isTropNonzero_flatTropVertex {ι : Type*} {M : Matroid ι} {F : Set ι}
    (hF : IsMaximalProperFlat M F) : IsTropNonzero (flatTropVertex F) := by
  obtain ⟨i, _, hiF⟩ := exists_of_ssubset hF.ssubset_ground
  exact (isTropNonzero_def _).mpr ⟨i, flatTropVertex_ne_bot_iff.2 hiF⟩

/-- Finite set $V_M = \{v_F \mid F \text{ maximal proper flat of } M\}$ of Bergman fan vertices. -/
noncomputable def bergmanVertices {ι : Type*} (M : Matroid ι) [Fintype ι] :
    Finset (ι → WithBot ℝ) :=
  (({F : Set ι | IsMaximalProperFlat M F}.toFinite).image flatTropVertex).toFinset
theorem bergmanVertices_def {ι : Type*} (M : Matroid ι) [Fintype ι] :
    bergmanVertices M =
      (({F : Set ι | IsMaximalProperFlat M F}.toFinite).image flatTropVertex).toFinset := rfl
@[simp] theorem mem_bergmanVertices_iff {ι : Type*} [Fintype ι] {M : Matroid ι}
    {v : ι → WithBot ℝ} :
    v ∈ bergmanVertices M ↔ ∃ F, IsMaximalProperFlat M F ∧ flatTropVertex F = v := by
  simp [bergmanVertices]
theorem isTropNonzero_of_mem_bergmanVertices {ι : Type*} [Fintype ι] {M : Matroid ι}
    {v : ι → WithBot ℝ} (hv : v ∈ bergmanVertices M) : IsTropNonzero v := by
  obtain ⟨F, hF, rfl⟩ := mem_bergmanVertices_iff.1 hv; exact hF.isTropNonzero_flatTropVertex
theorem exists_mem_bergmanVertices_ne_bot {ι : Type*} [Fintype ι] {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) (j : ι) : ∃ v ∈ bergmanVertices M, v j ≠ ⊥ := by
  have hempty_flat : M.IsFlat (∅ : Set ι) := by
    rw [isFlat_iff_closure_eq]; ext x; simp only [mem_empty_iff_false, iff_false]
    exact fun hx ↦ (M.isNonloop_of_loopless (M.mem_ground_of_mem_closure hx)).not_isLoop hx
  obtain ⟨H, hH, -, hjH⟩ :=
    exists_isMaximalProperFlat_superset_notMem hempty_flat ⟨hE.symm ▸ mem_univ j, notMem_empty j⟩
  exact ⟨flatTropVertex H, mem_bergmanVertices_iff.2 ⟨H, hH, rfl⟩, flatTropVertex_ne_bot_iff.2 hjH⟩
theorem bergmanVertices_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) : (bergmanVertices M).Nonempty := by
  obtain ⟨v, hv, -⟩ := exists_mem_bergmanVertices_ne_bot hE (Classical.arbitrary ι); exact ⟨v, hv⟩

/-- Extended Bergman fan $\mathcal{B}(M) \subseteq \mathbb{TP}^{\iota}$ in `TropProjSpace ι`:
classes `[v]` whose maximum on every circuit of `M` is attained at least twice. -/
def bergmanFanTP {ι : Type*} (M : Matroid ι) : Set (TropProjSpace ι) :=
  {p | ∃ (v : ι → WithBot ℝ) (hv : IsTropNonzero v),
    (∀ C, M.IsCircuit C → 2 ≤ {e ∈ C | ∀ f ∈ C, v f ≤ v e}.ncard) ∧ TropProjSpace.mk v hv = p}
theorem bergmanFanTP_def {ι : Type*} (M : Matroid ι) :
    bergmanFanTP M = {p | ∃ (v : ι → WithBot ℝ) (hv : IsTropNonzero v),
      (∀ C, M.IsCircuit C → 2 ≤ {e ∈ C | ∀ f ∈ C, v f ≤ v e}.ncard) ∧
      TropProjSpace.mk v hv = p} := rfl
private lemma tropRealAct_le_iff {c : ℝ} {a b : WithBot ℝ} :
    (c : WithBot ℝ) + a ≤ (c : WithBot ℝ) + b ↔ a ≤ b := by
  cases a with
  | bot => simp
  | coe x =>
    cases b with
    | bot => simp [← WithBot.coe_add]
    | coe y =>
      simp only [← WithBot.coe_add, WithBot.coe_le_coe]; constructor <;> intro h <;> linarith
@[simp] theorem mk_mem_bergmanFanTP_iff {ι : Type*} {M : Matroid ι} {v : ι → WithBot ℝ}
    (hv : IsTropNonzero v) :
    TropProjSpace.mk v hv ∈ bergmanFanTP M ↔
      ∀ C, M.IsCircuit C → 2 ≤ {e ∈ C | ∀ f ∈ C, v f ≤ v e}.ncard := by
  refine ⟨?_, fun h ↦ ⟨v, hv, h, rfl⟩⟩
  rintro ⟨w, _, hw, heq⟩; obtain ⟨c, rfl⟩ := TropProjSpace.mk_eq_mk_iff.1 heq.symm
  simpa only [tropRealAct_apply, tropRealAct_le_iff] using hw
@[simp] theorem ofTorus_mem_bergmanFanTP_iff {ι : Type*} [Nonempty ι] {M : Matroid ι}
    {x : TropProjTorus ι} : TropProjSpace.ofTorus x ∈ bergmanFanTP M ↔ x ∈ bergmanFanTorus M := by
  induction x using TropProjTorus.induction_on with | h w =>
  rw [TropProjSpace.ofTorus_mk, mk_mem_bergmanFanTP_iff, mk_mem_bergmanFanTorus_iff,
    mem_bergmanFan]
  simp only [WithBot.coe_le_coe, circuitArgmax_def]

/-- Ambient `WithBot ℝ` characterization of `tconvFinset (bergmanVertices M)` via circuit maxima. -/
theorem mem_tconvFinset_bergmanVertices_iff {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] (hE : M.E = Set.univ) {v : ι → WithBot ℝ} :
    v ∈ tconvFinset (bergmanVertices M) ↔
      ∀ C, M.IsCircuit C → 2 ≤ {e ∈ C | ∀ f ∈ C, v f ≤ v e}.ncard := by
  rw [mem_tconvFinset_iff]; constructor
  · rintro ⟨μ, rfl⟩ C hC
    set A := {e ∈ C | ∀ f ∈ C, (bergmanVertices M).sup (fun u ↦ μ u + u f) ≤
      (bergmanVertices M).sup (fun u ↦ μ u + u e)}
    obtain ⟨e₀, he₀fin, hmax⟩ := (toFinite C).toFinset.exists_max_image
      (fun e ↦ (bergmanVertices M).sup (fun u ↦ μ u + u e)) (by simpa using hC.nonempty)
    have he₀C : e₀ ∈ C := by simpa using he₀fin
    have he₀A : e₀ ∈ A := ⟨he₀C, fun f hf ↦ hmax f (by simpa using hf)⟩
    rcases eq_or_ne ((bergmanVertices M).sup (fun u ↦ μ u + u e₀)) ⊥ with hbot | hne_bot
    · have hAC : A = C := Subset.antisymm (fun _ h ↦ h.1) fun f hf ↦
        ⟨hf, fun g hg ↦ (he₀A.2 g hg).trans (by rw [hbot]; exact bot_le)⟩
      rw [hAC]; exact two_le_ncard_of_isCircuit hC
    · obtain ⟨u, huV, humax⟩ :=
        (bergmanVertices M).exists_max_image (fun w ↦ μ w + w e₀) (bergmanVertices_nonempty hE)
      have hueq : (bergmanVertices M).sup (fun w ↦ μ w + w e₀) = μ u + u e₀ :=
        le_antisymm (Finset.sup_le fun w hw ↦ humax w hw)
          (Finset.le_sup (f := fun w ↦ μ w + w e₀) huV)
      obtain ⟨F, hF, rfl⟩ := mem_bergmanVertices_iff.1 huV
      have he₀_notF : e₀ ∉ F := fun hmem ↦ hne_bot (by simp [hueq, hmem])
      have hnot_sub : ¬ C \ {e₀} ⊆ F := fun hsub ↦
        he₀_notF (hF.isFlat.closure ▸ M.closure_subset_closure hsub
          (hC.subset_closure_sdiff_singleton e₀ he₀C))
      obtain ⟨e₁, he₁sdiff, he₁notF⟩ := not_subset.1 hnot_sub
      have hle₁ : (bergmanVertices M).sup (fun w ↦ μ w + w e₀) ≤
          (bergmanVertices M).sup (fun w ↦ μ w + w e₁) := by
        rw [hueq, flatTropVertex_apply_of_notMem he₀_notF, ← flatTropVertex_apply_of_notMem he₁notF]
        exact Finset.le_sup (f := fun w ↦ μ w + w e₁) huV
      have he₁A : e₁ ∈ A := ⟨he₁sdiff.1, fun f hf ↦ (he₀A.2 f hf).trans hle₁⟩
      exact (ncard_pair he₁sdiff.2).symm.trans_le
        (ncard_le_ncard (pair_subset he₁A he₀A) (toFinite A))
  · intro hcirc; classical
    let μ : (ι → WithBot ℝ) → WithBot ℝ := fun u ↦
      if h : (Finset.univ.filter (fun e ↦ u e ≠ ⊥)).Nonempty then
        (Finset.univ.filter (fun e ↦ u e ≠ ⊥)).inf' h v else ⊥
    refine ⟨μ, funext fun j ↦ le_antisymm ?_ (Finset.sup_le fun u huV ↦ ?_)⟩
    · rcases eq_or_ne (v j) ⊥ with hvj | hvj
      · rw [hvj]; exact bot_le
      · set S : Set ι := {e : ι | v e < v j}
        have hSflat : M.IsFlat S := by
          rw [isFlat_iff_closure_eq]
          refine Subset.antisymm (fun x hx ↦ ?_) (M.subset_closure S (hE.symm ▸ subset_univ S))
          by_contra hxnot
          obtain ⟨C, hCsub, hC, hxC⟩ := exists_isCircuit_of_mem_closure hx hxnot
          have harg : {e ∈ C | ∀ f ∈ C, v f ≤ v e} = {x} := Subset.antisymm
            (fun y ⟨hyC, hmax⟩ ↦ by_contra fun hyx ↦
              not_lt_of_ge (hmax x hxC) (((hCsub hyC).resolve_left hyx).trans_le (not_lt.1 hxnot)))
            (singleton_subset_iff.2 ⟨hxC, fun y hyC ↦ by
              rcases eq_or_ne y x with rfl | hyx
              · exact le_rfl
              · exact (((hCsub hyC).resolve_left hyx).trans_le (not_lt.1 hxnot)).le⟩)
          have h2 := hcirc C hC; rw [harg, ncard_singleton] at h2; omega
        obtain ⟨H, hH, hSH, hjH⟩ := exists_isMaximalProperFlat_superset_notMem hSflat
          ⟨hE.symm ▸ mem_univ j, lt_irrefl (v j)⟩
        have hH_mem : flatTropVertex H ∈ bergmanVertices M := mem_bergmanVertices_iff.2 ⟨H, hH, rfl⟩
        have hne : (Finset.univ.filter (fun e ↦ flatTropVertex H e ≠ ⊥)).Nonempty :=
          ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, flatTropVertex_ne_bot_iff.2 hjH⟩⟩
        have hμH : v j ≤ μ (flatTropVertex H) := by
          simp only [μ, hne, ↓reduceDIte]
          exact Finset.le_inf' hne v fun e he ↦ not_lt.1 fun hlt ↦
            (flatTropVertex_ne_bot_iff.1 (Finset.mem_filter.1 he).2) (hSH hlt)
        calc v j = v j + 0 := (add_zero _).symm
          _ ≤ μ (flatTropVertex H) + flatTropVertex H j := by
              rw [flatTropVertex_apply_of_notMem hjH]; exact add_le_add_left hμH 0
          _ ≤ (bergmanVertices M).sup (fun u ↦ μ u + u j) :=
              Finset.le_sup (f := fun u ↦ μ u + u j) hH_mem
    · obtain ⟨F, _, rfl⟩ := mem_bergmanVertices_iff.1 huV
      by_cases hjF : j ∈ F
      · simp [hjF]
      · have hne : (Finset.univ.filter (fun e ↦ flatTropVertex F e ≠ ⊥)).Nonempty :=
          ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, flatTropVertex_ne_bot_iff.2 hjF⟩⟩
        simp only [flatTropVertex_apply_of_notMem hjF, add_zero, μ, hne, ↓reduceDIte]
        exact Finset.inf'_le v
          (Finset.mem_filter.2 ⟨Finset.mem_univ j, flatTropVertex_ne_bot_iff.2 hjF⟩)

/-- A real vector `w : ι → ℝ` belongs to `bergmanFan M` if and only if its coercion to
`ι → WithBot ℝ` lies in `tconvFinset (bergmanVertices M)`. -/
theorem coe_mem_tconvFinset_bergmanVertices_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ) {w : ι → ℝ} :
    (fun i ↦ (w i : WithBot ℝ)) ∈ tconvFinset (bergmanVertices M) ↔ w ∈ bergmanFan M := by
  rw [mem_tconvFinset_bergmanVertices_iff hE, mem_bergmanFan]
  simp only [WithBot.coe_le_coe, circuitArgmax_def]

/-- Tropical polytope generation of the extended Bergman fan:
`tconvTP (bergmanVertices M) = bergmanFanTP M`. -/
theorem tconvTP_bergmanVertices_eq_bergmanFanTP {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ) :
    tconvTP (bergmanVertices M) = bergmanFanTP M := by
  ext p; obtain ⟨v, hv, rfl⟩ := TropProjSpace.mk_surjective p
  rw [mk_mem_tconvTP_iff hv, mk_mem_bergmanFanTP_iff hv, mem_tconvFinset_bergmanVertices_iff hE]

/-- Torus-slice tropical convex hull characterization: `TropProjSpace.ofTorus x ∈
tconvTP (bergmanVertices M)` if and only if `x ∈ bergmanFanTorus M`. -/
theorem ofTorus_mem_tconvTP_bergmanVertices_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ) {x : TropProjTorus ι} :
    TropProjSpace.ofTorus x ∈ tconvTP (bergmanVertices M) ↔ x ∈ bergmanFanTorus M := by
  rw [tconvTP_bergmanVertices_eq_bergmanFanTP hE, ofTorus_mem_bergmanFanTP_iff]

/-- Irredundancy of `bergmanVertices M` in `tconvFinset`: removing `flatTropVertex F` for any
maximal proper flat `F` of `M` excludes `flatTropVertex F` from the tropical convex hull. -/
theorem flatTropVertex_notMem_tconvFinset_erase {ι : Type*} [Fintype ι] {M : Matroid ι}
    {F : Set ι} (hF : IsMaximalProperFlat M F) :
    flatTropVertex F ∉
      tconvFinset (@Finset.erase _ (Classical.decEq _) (bergmanVertices M) (flatTropVertex F)) := by
  let _ := Classical.decEq (ι → WithBot ℝ)
  rw [mem_tconvFinset_iff]; rintro ⟨μ, heq⟩
  have hμ_bot : ∀ u ∈ (bergmanVertices M).erase (flatTropVertex F), μ u = ⊥ := by
    intro u hu; obtain ⟨hne, huV⟩ := Finset.mem_erase.1 hu
    obtain ⟨F', hF', rfl⟩ := mem_bergmanVertices_iff.1 huV
    have hnot_sub : ¬ F ⊆ F' := fun hsub ↦
      hne (congr_arg flatTropVertex (Subset.antisymm (hF.le_of_ge hF'.prop hsub) hsub))
    obtain ⟨i, hiF, hinotF'⟩ := not_subset.1 hnot_sub
    have hle : μ (flatTropVertex F') + flatTropVertex F' i ≤ flatTropVertex F i := by
      rw [congr_fun heq i]; exact Finset.le_sup (f := fun w ↦ μ w + w i) hu
    simpa [hiF, hinotF'] using hle
  obtain ⟨j, hj⟩ := (isTropNonzero_def _).mp hF.isTropNonzero_flatTropVertex
  apply hj; rw [congr_fun heq j, Finset.sup_eq_bot_iff]; intro u hu; simp [hμ_bot u hu]

/-- Projective vertex irredundancy: for every maximal proper flat `F` of `M`, `[flatTropVertex F]`
does not lie in `tconvTP ((bergmanVertices M).erase (flatTropVertex F))`. -/
theorem mk_flatTropVertex_notMem_tconvTP_erase {ι : Type*} [Fintype ι] {M : Matroid ι}
    {F : Set ι} (hF : IsMaximalProperFlat M F) :
    TropProjSpace.mk (flatTropVertex F) hF.isTropNonzero_flatTropVertex ∉
      tconvTP (@Finset.erase _ (Classical.decEq _) (bergmanVertices M) (flatTropVertex F)) := by
  rw [mk_mem_tconvTP_iff]; exact flatTropVertex_notMem_tconvFinset_erase hF

end BergmanVertices

/-! ### 2. Bergman Projection, Subdominant $M$-Ultrametric, and Non-Expansiveness -/

section BergmanProjection

variable {ι : Type*} [Fintype ι]

/-- Real-valued tropical projection $\pi_M : \mathbb{R}^\iota \to \widetilde{\mathcal{B}}(M)$ onto
the Bergman fan. -/
noncomputable def bergmanProjReal (M : Matroid ι) (w : ι → ℝ) : ι → ℝ :=
  tropProjReal (bergmanVertices M) w
theorem bergmanProjReal_def (M : Matroid ι) (w : ι → ℝ) :
    bergmanProjReal M w = tropProjReal (bergmanVertices M) w := rfl
@[simp] theorem bergmanProjReal_add_smul_one (M : Matroid ι) (w : ι → ℝ) (c : ℝ) :
    bergmanProjReal M (w + c • (1 : ι → ℝ)) = bergmanProjReal M w + c • (1 : ι → ℝ) :=
  tropProjReal_add_smul_one (bergmanVertices M) w c

/-- Tropical projection $\pi_M : \mathbb{R}^\iota / \mathbb{R}\mathbf{1} \to \mathcal{B}(M)$ on
`TropProjTorus ι`. -/
noncomputable def bergmanProj (M : Matroid ι) (x : TropProjTorus ι) : TropProjTorus ι :=
  tropProjTorus (bergmanVertices M) x
theorem bergmanProj_def (M : Matroid ι) (x : TropProjTorus ι) :
    bergmanProj M x = tropProjTorus (bergmanVertices M) x := rfl
@[simp] theorem bergmanProj_mk (M : Matroid ι) (w : ι → ℝ) :
    bergmanProj M (TropProjTorus.mk w) = TropProjTorus.mk (bergmanProjReal M w) :=
  tropProjTorus_mk (bergmanVertices M) w

/-- Ambient `WithBot ℝ` tropical projection `bergmanProjTPVec M` onto
`tconvFinset (bergmanVertices M)`. -/
noncomputable def bergmanProjTPVec (M : Matroid ι) (v : ι → WithBot ℝ) : ι → WithBot ℝ :=
  tropProjTPVec (bergmanVertices M) v
theorem bergmanProjTPVec_def (M : Matroid ι) (v : ι → WithBot ℝ) :
    bergmanProjTPVec M v = tropProjTPVec (bergmanVertices M) v := rfl
theorem bergmanProjTPVec_mem_tconvFinset (M : Matroid ι) (v : ι → WithBot ℝ) :
    bergmanProjTPVec M v ∈ tconvFinset (bergmanVertices M) :=
  tropProjTPVec_mem_tconvFinset (bergmanVertices M) v

theorem coe_bergmanProjReal_eq_bergmanProjTPVec {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) (w : ι → ℝ) :
    (fun j ↦ (bergmanProjReal M w j : WithBot ℝ)) =
      bergmanProjTPVec M (fun j ↦ (w j : WithBot ℝ)) :=
  coe_tropProjReal_eq_tropProjTPVec (fun _ hv ↦ isTropNonzero_of_mem_bergmanVertices hv)
    (exists_mem_bergmanVertices_ne_bot hE) w
theorem bergmanProjReal_mono (M : Matroid ι) : Monotone (bergmanProjReal M) :=
  tropProjReal_mono (bergmanVertices M)
theorem bergmanProjReal_mem_bergmanFan [Nonempty ι] {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) (w : ι → ℝ) : bergmanProjReal M w ∈ bergmanFan M :=
  (coe_mem_tconvFinset_bergmanVertices_iff hE).1
    (tropProjReal_mem_tconvFinset (exists_mem_bergmanVertices_ne_bot hE) w)
theorem bergmanProj_mem_bergmanFanTorus [Nonempty ι] {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) (x : TropProjTorus ι) : bergmanProj M x ∈ bergmanFanTorus M := by
  induction x using TropProjTorus.induction_on with | h w =>
  rw [bergmanProj_mk, mk_mem_bergmanFanTorus_iff]; exact bergmanProjReal_mem_bergmanFan hE w
theorem bergmanProjReal_le {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ) (w : ι → ℝ) :
    bergmanProjReal M w ≤ w :=
  tropProjReal_le (fun _ hv ↦ isTropNonzero_of_mem_bergmanVertices hv)
    (exists_mem_bergmanVertices_ne_bot hE) w
theorem le_bergmanProjReal [Nonempty ι] {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ)
    {u w : ι → ℝ} (hu : u ∈ bergmanFan M) (huw : u ≤ w) : u ≤ bergmanProjReal M w :=
  le_tropProjReal (fun _ hv ↦ isTropNonzero_of_mem_bergmanVertices hv)
    (exists_mem_bergmanVertices_ne_bot hE)
    ((coe_mem_tconvFinset_bergmanVertices_iff hE).2 hu) huw

/-- Subdominant $M$-ultrametric property: `bergmanProjReal M w` is the unique maximum element of
`{u ∈ bergmanFan M | u ≤ w}` under the coordinatewise order. -/
theorem isGreatest_bergmanFan_le_bergmanProjReal [Nonempty ι] {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) (w : ι → ℝ) :
    IsGreatest {u ∈ bergmanFan M | u ≤ w} (bergmanProjReal M w) :=
  ⟨⟨bergmanProjReal_mem_bergmanFan hE w, bergmanProjReal_le hE w⟩,
    fun _ ⟨hu, huw⟩ ↦ le_bergmanProjReal hE hu huw⟩

theorem bergmanProjReal_eq_self [Nonempty ι] {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ)
    {w : ι → ℝ} (hw : w ∈ bergmanFan M) : bergmanProjReal M w = w :=
  tropProjReal_eq_self (fun _ hv ↦ isTropNonzero_of_mem_bergmanVertices hv)
    (exists_mem_bergmanVertices_ne_bot hE) ((coe_mem_tconvFinset_bergmanVertices_iff hE).2 hw)
theorem bergmanProjReal_eq_self_iff [Nonempty ι] {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) {w : ι → ℝ} : bergmanProjReal M w = w ↔ w ∈ bergmanFan M :=
  ⟨fun h ↦ h ▸ bergmanProjReal_mem_bergmanFan hE w, bergmanProjReal_eq_self hE⟩
theorem bergmanProj_eq_self [Nonempty ι] {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ)
    {x : TropProjTorus ι} (hx : x ∈ bergmanFanTorus M) : bergmanProj M x = x := by
  induction x using TropProjTorus.induction_on with | h w =>
  rw [bergmanProj_mk, bergmanProjReal_eq_self hE (mk_mem_bergmanFanTorus_iff.1 hx)]
theorem bergmanProj_eq_self_iff [Nonempty ι] {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ)
    {x : TropProjTorus ι} : bergmanProj M x = x ↔ x ∈ bergmanFanTorus M :=
  ⟨fun h ↦ h ▸ bergmanProj_mem_bergmanFanTorus hE x, bergmanProj_eq_self hE⟩
theorem tropDist_bergmanProjReal_le [Nonempty ι] {M : Matroid ι} [M.Loopless]
    (hE : M.E = Set.univ) (w : ι → ℝ) {y : ι → ℝ} (hy : y ∈ bergmanFan M) :
    tropDist (bergmanProjReal M w) w ≤ tropDist y w :=
  tropDist_tropProjReal_le (fun _ hv ↦ isTropNonzero_of_mem_bergmanVertices hv)
    (exists_mem_bergmanVertices_ne_bot hE) w ((coe_mem_tconvFinset_bergmanVertices_iff hE).2 hy)
theorem dist_bergmanProj_le [Nonempty ι] {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ)
    (x : TropProjTorus ι) {y : TropProjTorus ι} (hy : y ∈ bergmanFanTorus M) :
    dist (bergmanProj M x) x ≤ dist y x :=
  TropProjTorus.dist_tropProjTorus_le (fun _ hv ↦ isTropNonzero_of_mem_bergmanVertices hv)
    (exists_mem_bergmanVertices_ne_bot hE) x ((ofTorus_mem_tconvTP_bergmanVertices_iff hE).2 hy)

/-- Non-expansiveness of `bergmanProjReal M` with respect to `tropDist`. -/
theorem tropDist_bergmanProjReal_le_tropDist (M : Matroid ι) (x y : ι → ℝ) :
    tropDist (bergmanProjReal M x) (bergmanProjReal M y) ≤ tropDist x y :=
  tropDist_tropProjReal_le_tropDist (bergmanVertices M) x y

/-- Non-expansiveness of `bergmanProj M` on `TropProjTorus ι`. -/
theorem dist_bergmanProj_le_dist (M : Matroid ι) (x y : TropProjTorus ι) :
    dist (bergmanProj M x) (bergmanProj M y) ≤ dist x y := by
  simpa [bergmanProj_def] using
    (lipschitzWith_one_tropProjTorus (bergmanVertices M)).dist_le_mul x y

/-- `bergmanProj M` is `1`-Lipschitz on `TropProjTorus ι`. -/
theorem lipschitzWith_one_bergmanProj (M : Matroid ι) : LipschitzWith 1 (bergmanProj M) :=
  lipschitzWith_one_tropProjTorus (bergmanVertices M)

end BergmanProjection

/-! ### 3. First/Second Maxima, Circuit Gap, and Distance to Cone Boundary -/

section ConeBoundaryDistance

section CircuitGap

variable {ι : Type*} [Fintype ι]

/-- First maximum $\max^1_{e \in C} w_e$ of `w : ι → ℝ` on `C : Set ι` (`0` if `C` is empty). -/
noncomputable def setMax₁ (C : Set ι) (w : ι → ℝ) : ℝ :=
  if h : (toFinite C).toFinset.Nonempty then (toFinite C).toFinset.sup' h w else 0
theorem setMax₁_def (C : Set ι) (w : ι → ℝ) :
    setMax₁ C w =
      if h : (toFinite C).toFinset.Nonempty then (toFinite C).toFinset.sup' h w else 0 := rfl
@[simp] theorem setMax₁_empty (w : ι → ℝ) : setMax₁ (∅ : Set ι) w = 0 := by simp [setMax₁]

theorem le_setMax₁ {C : Set ι} {w : ι → ℝ} {e : ι} (he : e ∈ C) : w e ≤ setMax₁ C w := by
  have he_fin : e ∈ (toFinite C).toFinset := (Set.Finite.mem_toFinset _).2 he
  have hne : (toFinite C).toFinset.Nonempty := ⟨e, he_fin⟩
  simp only [setMax₁, hne, ↓reduceDIte]; exact Finset.le_sup' w he_fin

theorem exists_mem_eq_setMax₁ {C : Set ι} (hC : C.Nonempty) (w : ι → ℝ) :
    ∃ e ∈ C, w e = setMax₁ C w := by
  have hne : (toFinite C).toFinset.Nonempty := by simpa using hC
  obtain ⟨e, he_fin, heq⟩ := Finset.exists_mem_eq_sup' hne w
  exact ⟨e, (Set.Finite.mem_toFinset _).1 he_fin, by simp [setMax₁, hne, heq]⟩

theorem mem_circuitArgmax_iff_eq_setMax₁ {C : Set ι} {w : ι → ℝ} {e : ι} :
    e ∈ circuitArgmax C w ↔ e ∈ C ∧ w e = setMax₁ C w := by
  refine ⟨fun ⟨heC, hmax⟩ ↦ ⟨heC, le_antisymm (le_setMax₁ heC) ?_⟩,
    fun ⟨heC, heq⟩ ↦ ⟨heC, fun f hfC ↦ (le_setMax₁ hfC).trans_eq heq.symm⟩⟩
  obtain ⟨f, hfC, hfeq⟩ := exists_mem_eq_setMax₁ ⟨e, heC⟩ w; exact hfeq ▸ hmax f hfC

theorem lt_setMax₁_of_mem_sdiff_circuitArgmax {C : Set ι} {w : ι → ℝ} {e : ι}
    (he : e ∈ C \ circuitArgmax C w) : w e < setMax₁ C w :=
  lt_of_le_of_ne (le_setMax₁ he.1) fun heq ↦
    he.2 (mem_circuitArgmax_iff_eq_setMax₁.2 ⟨he.1, heq⟩)

/-- Second maximum $\max^2_{e \in C} w_e$ of `w : ι → ℝ` on `C : Set ι`, defined as the maximum of
`w` on `C \ circuitArgmax C w`, or `setMax₁ C w` when `w` is constant on `C` (including `C = ∅`). -/
noncomputable def setMax₂ (C : Set ι) (w : ι → ℝ) : ℝ :=
  if h : (toFinite (C \ circuitArgmax C w)).toFinset.Nonempty then
    (toFinite (C \ circuitArgmax C w)).toFinset.sup' h w else setMax₁ C w
theorem setMax₂_def (C : Set ι) (w : ι → ℝ) :
    setMax₂ C w = if h : (toFinite (C \ circuitArgmax C w)).toFinset.Nonempty then
      (toFinite (C \ circuitArgmax C w)).toFinset.sup' h w else setMax₁ C w := rfl
@[simp] theorem setMax₂_empty (w : ι → ℝ) : setMax₂ (∅ : Set ι) w = 0 := by simp [setMax₂]

theorem le_setMax₂_of_mem_sdiff {C : Set ι} {w : ι → ℝ} {e : ι}
    (he : e ∈ C \ circuitArgmax C w) : w e ≤ setMax₂ C w := by
  have he_fin : e ∈ (toFinite (C \ circuitArgmax C w)).toFinset :=
    (Set.Finite.mem_toFinset _).2 he
  have hne : (toFinite (C \ circuitArgmax C w)).toFinset.Nonempty := ⟨e, he_fin⟩
  simp only [setMax₂, hne, ↓reduceDIte]; exact Finset.le_sup' w he_fin

theorem exists_mem_sdiff_eq_setMax₂ {C : Set ι} {w : ι → ℝ} (hss : circuitArgmax C w ⊂ C) :
    ∃ b ∈ C \ circuitArgmax C w, w b = setMax₂ C w := by
  have hne : (toFinite (C \ circuitArgmax C w)).toFinset.Nonempty :=
    (Set.Finite.toFinset_nonempty _).2
      (sdiff_nonempty.2 fun hsub ↦ hss.ne (Subset.antisymm hss.subset hsub))
  obtain ⟨b, hb_fin, hbeq⟩ := Finset.exists_mem_eq_sup' hne w
  exact ⟨b, (Set.Finite.mem_toFinset _).1 hb_fin, by simp [setMax₂, hne, hbeq]⟩

theorem setMax₂_le_setMax₁ (C : Set ι) (w : ι → ℝ) : setMax₂ C w ≤ setMax₁ C w := by
  by_cases hne : (toFinite (C \ circuitArgmax C w)).toFinset.Nonempty
  · simp only [setMax₂, hne, ↓reduceDIte]
    exact Finset.sup'_le hne w fun e he ↦ le_setMax₁ (((Set.Finite.mem_toFinset _).1 he).1)
  · simp [setMax₂, hne]
theorem setMax₁_sub_setMax₂_nonneg (C : Set ι) (w : ι → ℝ) : 0 ≤ setMax₁ C w - setMax₂ C w :=
  sub_nonneg.2 (setMax₂_le_setMax₁ C w)

theorem setMax₂_lt_setMax₁_iff {C : Set ι} {w : ι → ℝ} :
    setMax₂ C w < setMax₁ C w ↔ circuitArgmax C w ⊂ C := by
  refine ⟨fun hlt ↦ ssubset_of_subset_of_ne (circuitArgmax_subset C w) fun heq ↦ ?_, fun hss ↦ ?_⟩
  · have hemp : C \ circuitArgmax C w = ∅ := by rw [heq, sdiff_self]
    simp [setMax₂, hemp] at hlt
  · obtain ⟨b, hb, hbeq⟩ := exists_mem_sdiff_eq_setMax₂ hss
    exact hbeq ▸ lt_setMax₁_of_mem_sdiff_circuitArgmax hb
theorem setMax₁_sub_setMax₂_ne_zero_iff {C : Set ι} {w : ι → ℝ} :
    setMax₁ C w - setMax₂ C w ≠ 0 ↔ circuitArgmax C w ⊂ C := by
  rw [sub_ne_zero, ne_comm, (setMax₂_le_setMax₁ C w).lt_iff_ne.symm, setMax₂_lt_setMax₁_iff]
theorem setMax₁_sub_setMax₂_pos_iff {C : Set ι} {w : ι → ℝ} :
    0 < setMax₁ C w - setMax₂ C w ↔ circuitArgmax C w ⊂ C := by
  rw [sub_pos, setMax₂_lt_setMax₁_iff]

omit [Fintype ι] in
private lemma sup'_add_smul_one {s : Finset ι} (hs : s.Nonempty) (w : ι → ℝ) (c : ℝ) :
    s.sup' hs (w + c • (1 : ι → ℝ)) = s.sup' hs w + c := by
  refine le_antisymm (Finset.sup'_le hs _ fun e he ↦ by simp [Finset.le_sup' w he]) ?_
  obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_sup' hs w
  have hle := Finset.le_sup' (w + c • (1 : ι → ℝ)) he
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hle; linarith

@[simp] theorem setMax₁_sub_setMax₂_add_smul_one (C : Set ι) (w : ι → ℝ) (c : ℝ) :
    setMax₁ C (w + c • (1 : ι → ℝ)) - setMax₂ C (w + c • (1 : ι → ℝ)) =
      setMax₁ C w - setMax₂ C w := by
  by_cases hC : (toFinite C).toFinset.Nonempty
  · have harg : circuitArgmax C (w + c • (1 : ι → ℝ)) = circuitArgmax C w :=
      circuitArgmax_add_smul_one C w c
    by_cases hS : (toFinite (C \ circuitArgmax C w)).toFinset.Nonempty
    · have hS' : (toFinite (C \ circuitArgmax C (w + c • (1 : ι → ℝ)))).toFinset.Nonempty := by
        simpa [harg] using hS
      have hfin_eq : (toFinite (C \ circuitArgmax C (w + c • (1 : ι → ℝ)))).toFinset =
          (toFinite (C \ circuitArgmax C w)).toFinset := by ext x; simp [harg]
      simp only [setMax₁, setMax₂, hC, hS, hS', ↓reduceDIte]; rw [sup'_add_smul_one hC w c]
      have hsup2 : (toFinite (C \ circuitArgmax C (w + c • (1 : ι → ℝ)))).toFinset.sup' hS'
          (w + c • (1 : ι → ℝ)) = (toFinite (C \ circuitArgmax C w)).toFinset.sup' hS w + c := by
        rw [sup'_add_smul_one hS' w c]; congr 1
        exact le_antisymm
          (Finset.sup'_le hS' w fun e he ↦ Finset.le_sup' w (hfin_eq ▸ he))
          (Finset.sup'_le hS w fun e he ↦ Finset.le_sup' w (hfin_eq.symm ▸ he))
      rw [hsup2]; ring
    · have hS' : ¬ (toFinite (C \ circuitArgmax C (w + c • (1 : ι → ℝ)))).toFinset.Nonempty := by
        simpa [harg] using hS
      simp only [setMax₂, hS, hS', ↓reduceDIte, sub_self]
  · have hCemp : C = ∅ := by_contra fun hne ↦ hC (by simpa using nonempty_iff_ne_empty.2 hne)
    simp [hCemp]

/-- Minimum nonzero circuit gap of `w : ι → ℝ` with respect to `M`, equal to
$\min_{C : \max^1_C w - \max^2_C w \neq 0} (\max^1_{e \in C} w_e - \max^2_{e \in C} w_e)$ (`0` if
`w` is constant on every circuit). -/
noncomputable def circuitGap (M : Matroid ι) (w : ι → ℝ) : ℝ :=
  let S := ({C : Set ι | M.IsCircuit C ∧ setMax₁ C w - setMax₂ C w ≠ 0}.toFinite).toFinset
  if h : S.Nonempty then S.inf' h (fun C ↦ setMax₁ C w - setMax₂ C w) else 0
theorem circuitGap_def (M : Matroid ι) (w : ι → ℝ) :
    circuitGap M w =
      let S := ({C : Set ι | M.IsCircuit C ∧ setMax₁ C w - setMax₂ C w ≠ 0}.toFinite).toFinset
      if h : S.Nonempty then S.inf' h (fun C ↦ setMax₁ C w - setMax₂ C w) else 0 := rfl

theorem circuitGap_nonneg (M : Matroid ι) (w : ι → ℝ) : 0 ≤ circuitGap M w := by
  dsimp only [circuitGap]; split_ifs with h
  · exact Finset.le_inf' h _ fun C _ ↦ setMax₁_sub_setMax₂_nonneg C w
  · exact le_rfl

theorem circuitGap_le_of_isCircuit {M : Matroid ι} {w : ι → ℝ} {C : Set ι}
    (hC : M.IsCircuit C) (hss : circuitArgmax C w ⊂ C) :
    circuitGap M w ≤ setMax₁ C w - setMax₂ C w := by
  have hmem : C ∈ ({C' : Set ι | M.IsCircuit C' ∧
      setMax₁ C' w - setMax₂ C' w ≠ 0}.toFinite).toFinset :=
    (Set.Finite.mem_toFinset _).2 ⟨hC, setMax₁_sub_setMax₂_ne_zero_iff.2 hss⟩
  have hne : ({C' : Set ι | M.IsCircuit C' ∧
      setMax₁ C' w - setMax₂ C' w ≠ 0}.toFinite).toFinset.Nonempty := ⟨C, hmem⟩
  simp only [circuitGap, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun C' ↦ setMax₁ C' w - setMax₂ C' w) hmem

@[simp] theorem circuitGap_add_smul_one (M : Matroid ι) (w : ι → ℝ) (c : ℝ) :
    circuitGap M (w + c • (1 : ι → ℝ)) = circuitGap M w := by
  have hset : ({C : Set ι | M.IsCircuit C ∧
        setMax₁ C (w + c • (1 : ι → ℝ)) - setMax₂ C (w + c • (1 : ι → ℝ)) ≠ 0}.toFinite).toFinset =
      ({C : Set ι | M.IsCircuit C ∧ setMax₁ C w - setMax₂ C w ≠ 0}.toFinite).toFinset := by
    ext C; simp [setMax₁_sub_setMax₂_add_smul_one]
  have hfun : (fun C : Set ι ↦ setMax₁ C (w + c • (1 : ι → ℝ)) - setMax₂ C (w + c • (1 : ι → ℝ))) =
      fun C ↦ setMax₁ C w - setMax₂ C w := funext fun C ↦ setMax₁_sub_setMax₂_add_smul_one C w c
  dsimp only [circuitGap]; rw [hset, hfun]

private lemma circuitGap_eq_of_quotientRel (M : Matroid ι) {u v : ι → ℝ}
    (h : (linealitySubmodule ι).quotientRel u v) : circuitGap M u = circuitGap M v := by
  have hmk : TropProjTorus.mk u = TropProjTorus.mk v := by
    rw [TropProjTorus.mk_def, TropProjTorus.mk_def]; exact TropProjTorus.ext (Quotient.sound' h)
  obtain ⟨c, rfl⟩ := TropProjTorus.mk_eq_mk_iff.1 hmk
  exact (circuitGap_add_smul_one M u c).symm

/-- Quotient circuit gap $w_{\min}$ descended to `TropProjTorus ι`. -/
noncomputable def circuitGapTorus (M : Matroid ι) (x : TropProjTorus ι) : ℝ :=
  Quotient.liftOn' x.toQuot (circuitGap M) (by intro _ _ h; exact circuitGap_eq_of_quotientRel M h)
theorem circuitGapTorus_def (M : Matroid ι) (x : TropProjTorus ι) :
    circuitGapTorus M x = Quotient.liftOn' x.toQuot (circuitGap M)
      (by intro _ _ h; exact circuitGap_eq_of_quotientRel M h) := rfl
@[simp] theorem circuitGapTorus_mk (M : Matroid ι) (w : ι → ℝ) :
    circuitGapTorus M (TropProjTorus.mk w) = circuitGap M w := by
  rw [TropProjTorus.mk_def]; rfl
theorem circuitGapTorus_nonneg (M : Matroid ι) (x : TropProjTorus ι) :
    0 ≤ circuitGapTorus M x := by
  induction x using TropProjTorus.induction_on with | h w => simpa using circuitGap_nonneg M w

end CircuitGap

/-! #### Torus Images and Relative Interiors of Lineality-Invariant Cones -/

section TorusConeGeometry

/-- For `K : Set (ι → ℝ)` invariant under `+ c • 1`, `TropProjTorus.mk w ∈ TropProjTorus.mk '' K`
if and only if `w ∈ K`. -/
theorem mk_mem_image_mk_iff_of_add_smul_one {ι : Type*} {K : Set (ι → ℝ)}
    (hK : ∀ w : ι → ℝ, ∀ c : ℝ, w + c • (1 : ι → ℝ) ∈ K ↔ w ∈ K) {w : ι → ℝ} :
    TropProjTorus.mk w ∈ TropProjTorus.mk '' K ↔ w ∈ K := by
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hw ↦ ⟨w, hw, rfl⟩⟩
  obtain ⟨c, rfl⟩ := TropProjTorus.mk_eq_mk_iff.1 heq; exact (hK u c).2 hu

/-- If `K : Set (ι → ℝ)` is invariant under `+ c • 1`, so is `intrinsicInterior ℝ K`. -/
theorem add_smul_one_mem_intrinsicInterior_iff {ι : Type*} [Finite ι] {K : Set (ι → ℝ)}
    (hK : ∀ w : ι → ℝ, ∀ c : ℝ, w + c • (1 : ι → ℝ) ∈ K ↔ w ∈ K) (w : ι → ℝ) (c : ℝ) :
    w + c • (1 : ι → ℝ) ∈ intrinsicInterior ℝ K ↔ w ∈ intrinsicInterior ℝ K := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let τ : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ) := AffineEquiv.vaddConst ℝ (c • (1 : ι → ℝ))
  have hτ_apply : ∀ u : ι → ℝ, τ u = u + c • (1 : ι → ℝ) := fun u ↦ by
    dsimp only [τ]; rw [AffineEquiv.vaddConst_apply, vadd_eq_add, add_comm]
  have hτK : τ '' K = K := by
    ext x; simp only [mem_image, hτ_apply]
    exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ (hK u c).2 hu,
      fun hx ↦ ⟨x + (-c) • (1 : ι → ℝ), (hK x (-c)).2 hx, by ext i; simp⟩⟩
  have hint : τ '' intrinsicInterior ℝ K = intrinsicInterior ℝ K := by
    rw [← τ.intrinsicInterior_image K, hτK]
  exact ⟨fun hmem ↦ (τ.injective.mem_set_image).1 (by rwa [hint, hτ_apply]),
    fun hw ↦ hint ▸ ⟨w, hw, hτ_apply w⟩⟩

/-- Commutation of `TropProjTorus.mk` with `intrinsicInterior ℝ` and preservation of `IsClosed` on
lineality-invariant subsets `K : Set (ι → ℝ)`. -/
theorem image_mk_closed_and_intrinsicInterior_of_add_smul_one {ι : Type*} [Fintype ι]
    {K : Set (ι → ℝ)} (hK : ∀ w : ι → ℝ, ∀ c : ℝ, w + c • (1 : ι → ℝ) ∈ K ↔ w ∈ K) :
    (IsClosed K → IsClosed (TropProjTorus.mk '' K)) ∧
      intrinsicInterior ℝ (TropProjTorus.mk '' K) =
        TropProjTorus.mk '' intrinsicInterior ℝ K := by
  let L : Submodule ℝ (ι → ℝ) := linealitySubmodule ι
  obtain ⟨W, hLW⟩ := L.exists_isCompl
  let e : (L × W) ≃ₗ[ℝ] (ι → ℝ) := L.prodEquivOfIsCompl W hLW
  let f : W →ₗ[ℝ] TropProjTorus ι := TropProjTorus.mk.comp W.subtype
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ hw
    have h0 : TropProjTorus.mk (w₁ - w₂ : W).1 = 0 := by simpa [f, map_sub] using sub_eq_zero.2 hw
    obtain ⟨c, hc⟩ := TropProjTorus.mk_eq_zero_iff.1 h0
    have hmemL : (w₁ - w₂ : W).1 ∈ L := mem_linealitySubmodule_iff.2 ⟨c, hc⟩
    exact sub_eq_zero.1 (Subtype.ext <| Submodule.disjoint_def.1 hLW.disjoint _ hmemL (w₁ - w₂).2)
  have hf_surj : Function.Surjective f := by
    intro q; obtain ⟨x, rfl⟩ := TropProjTorus.mk_surjective q
    have hx_top : x ∈ (L ⊔ W : Submodule ℝ (ι → ℝ)) := hLW.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨l, hl, w, hw, rfl⟩ := Submodule.mem_sup.1 hx_top
    obtain ⟨c, rfl⟩ := mem_linealitySubmodule_iff.1 hl
    refine ⟨⟨w, hw⟩, ?_⟩
    change TropProjTorus.mk w = TropProjTorus.mk (c • (1 : ι → ℝ) + w)
    rw [map_add, TropProjTorus.mk_smul_one, zero_add]
  let φ : W ≃ₗ[ℝ] TropProjTorus ι := LinearEquiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hcomp : ∀ (l : L) (w : W), TropProjTorus.mk (e (l, w)) = φ w := fun l w ↦ by
    obtain ⟨c, hcl⟩ := mem_linealitySubmodule_iff.1 l.2
    change TropProjTorus.mk (l.1 + w.1) = TropProjTorus.mk w.1
    rw [map_add, hcl, TropProjTorus.mk_smul_one, zero_add]
  let KW : Set W := (↑) ⁻¹' K
  have heK : e.toAffineEquiv '' (Set.univ ×ˢ KW) = K := by
    ext x; constructor
    · rintro ⟨⟨l, w⟩, ⟨-, hw⟩, rfl⟩
      obtain ⟨c, hcl⟩ := mem_linealitySubmodule_iff.1 l.2
      change l.1 + w.1 ∈ K; rw [hcl, add_comm]; exact (hK w.1 c).2 hw
    · intro hx; set p := e.symm x
      refine ⟨p, ⟨trivial, ?_⟩, e.apply_symm_apply x⟩
      have heq : p.1.1 + p.2.1 = x := e.apply_symm_apply x
      obtain ⟨c, hcl⟩ := mem_linealitySubmodule_iff.1 p.1.2
      rw [hcl, add_comm] at heq; change p.2.1 ∈ K; rw [← heq] at hx; exact (hK p.2.1 c).1 hx
  have himg_prod : ∀ A : Set W,
      TropProjTorus.mk '' (e.toAffineEquiv '' (Set.univ ×ˢ A)) = φ.toAffineEquiv '' A := by
    intro A; ext q; simp only [mem_image, mem_prod, mem_univ, true_and, Prod.exists]; constructor
    · rintro ⟨_, ⟨l, w, hwA, rfl⟩, rfl⟩; exact ⟨w, hwA, (hcomp l w).symm⟩
    · rintro ⟨w, hwA, rfl⟩; exact ⟨e (0, w), ⟨0, w, hwA, rfl⟩, hcomp 0 w⟩
  have hint_univ : intrinsicInterior ℝ (Set.univ : Set L) = Set.univ :=
    Subset.antisymm intrinsicInterior_subset
      (by simpa using interior_subset_intrinsicInterior (𝕜 := ℝ) (s := (Set.univ : Set L)))
  refine ⟨fun hKclosed ↦ ?_, ?_⟩
  · have hKWclosed : IsClosed KW := hKclosed.preimage continuous_subtype_val
    let hφhomeo := φ.toContinuousLinearEquiv.toHomeomorph
    have hcoe : (hφhomeo : W → TropProjTorus ι) = φ.toAffineEquiv := rfl
    rw [← heK, himg_prod KW, ← hcoe]; exact hφhomeo.isClosedMap KW hKWclosed
  · rw [← heK, himg_prod KW, AffineEquiv.intrinsicInterior_image,
      AffineEquiv.intrinsicInterior_image, intrinsicInterior_prod_eq, hint_univ,
      himg_prod (intrinsicInterior ℝ KW)]

theorem intrinsicInterior_image_mk_of_mem_nestedFan {ι : Type*} [Fintype ι] {M : Matroid ι}
    {K : Set (ι → ℝ)} (hK : K ∈ nestedFan M) :
    intrinsicInterior ℝ (TropProjTorus.mk '' K) = TropProjTorus.mk '' intrinsicInterior ℝ K := by
  obtain ⟨S, _, rfl⟩ := hK
  exact (image_mk_closed_and_intrinsicInterior_of_add_smul_one
    fun _ _ ↦ add_smul_one_mem_nestedCone_iff).2
theorem isClosed_image_mk_of_mem_nestedFan {ι : Type*} [Fintype ι] {M : Matroid ι} [M.Loopless]
    [M.Connected] {K : Set (ι → ℝ)} (hK : K ∈ nestedFan M) : IsClosed (TropProjTorus.mk '' K) := by
  obtain ⟨S, hS, rfl⟩ := hK
  exact (image_mk_closed_and_intrinsicInterior_of_add_smul_one
    fun _ _ ↦ add_smul_one_mem_nestedCone_iff).1 hS.isClosed_nestedCone
theorem mk_mem_image_mk_of_mem_nestedFan {ι : Type*} [Finite ι] {M : Matroid ι} {K : Set (ι → ℝ)}
    (hK : K ∈ nestedFan M) {w : ι → ℝ} : TropProjTorus.mk w ∈ TropProjTorus.mk '' K ↔ w ∈ K := by
  obtain ⟨S, _, rfl⟩ := hK
  exact mk_mem_image_mk_iff_of_add_smul_one fun _ _ ↦ add_smul_one_mem_nestedCone_iff
theorem mk_mem_image_mk_intrinsicInterior_of_mem_nestedFan {ι : Type*} [Finite ι] {M : Matroid ι}
    {K : Set (ι → ℝ)} (hK : K ∈ nestedFan M) {w : ι → ℝ} :
    TropProjTorus.mk w ∈ TropProjTorus.mk '' intrinsicInterior ℝ K ↔
      w ∈ intrinsicInterior ℝ K := by
  obtain ⟨S, _, rfl⟩ := hK
  exact mk_mem_image_mk_iff_of_add_smul_one
    (add_smul_one_mem_intrinsicInterior_iff fun _ _ ↦ add_smul_one_mem_nestedCone_iff)

/-- Quotient image of `nestedConeBoundary K` as the relative boundary in `TropProjTorus ι`. -/
theorem image_mk_nestedConeBoundary_eq {ι : Type*} [Fintype ι] {M : Matroid ι} {K : Set (ι → ℝ)}
    (hK : K ∈ nestedFan M) :
    TropProjTorus.mk '' nestedConeBoundary K =
      (TropProjTorus.mk '' K) \ intrinsicInterior ℝ (TropProjTorus.mk '' K) := by
  rw [intrinsicInterior_image_mk_of_mem_nestedFan hK]
  ext x; induction x using TropProjTorus.induction_on with | h w =>
  simp only [mem_sdiff, mk_mem_image_mk_of_mem_nestedFan hK,
    mk_mem_image_mk_intrinsicInterior_of_mem_nestedFan hK]
  refine ⟨fun ⟨u, ⟨huK, hunot⟩, heq⟩ ↦ ?_, fun ⟨hwK, hwnot⟩ ↦ ⟨w, ⟨hwK, hwnot⟩, rfl⟩⟩
  obtain ⟨S, _, rfl⟩ := hK; obtain ⟨c, rfl⟩ := TropProjTorus.mk_eq_mk_iff.1 heq
  exact ⟨add_smul_one_mem_nestedCone_iff.2 huK,
    fun hw_int ↦ hunot ((add_smul_one_mem_intrinsicInterior_iff
      (fun _ _ ↦ add_smul_one_mem_nestedCone_iff) u c).1 hw_int)⟩

end TorusConeGeometry

/-! #### Proof of the Cone Boundary Distance Formula -/

section DistToBoundaryProof

variable {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι} [M.Loopless] [M.Connected]

/-- For `w ∈ intrinsicInterior ℝ K` in a maximal cone `K` (`2 ≤ M.rank`), there exists a circuit `C`
of `M` with `circuitArgmax C w ⊂ C` realizing `setMax₁ C w - setMax₂ C w = circuitGap M w`. -/
theorem exists_isCircuit_eq_circuitGap (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank) {K : Set (ι → ℝ)}
    (hK : IsMaximalNestedCone M K) {w : ι → ℝ} (hw : w ∈ intrinsicInterior ℝ K) :
    ∃ C, M.IsCircuit C ∧ circuitArgmax C w ⊂ C ∧ setMax₁ C w - setMax₂ C w = circuitGap M w := by
  obtain ⟨C₀, hC₀, hss₀, -⟩ := exists_circuit_nonconst_of_mem_intrinsicInterior_maximal hE hrk hK hw
  set S := ({C : Set ι | M.IsCircuit C ∧ setMax₁ C w - setMax₂ C w ≠ 0}.toFinite).toFinset
  have hSne : S.Nonempty :=
    ⟨C₀, (Set.Finite.mem_toFinset _).2 ⟨hC₀, setMax₁_sub_setMax₂_ne_zero_iff.2 hss₀⟩⟩
  obtain ⟨C, hCS, heq⟩ := Finset.exists_mem_eq_inf' hSne (fun C' ↦ setMax₁ C' w - setMax₂ C' w)
  obtain ⟨hC, hne⟩ := (Set.Finite.mem_toFinset _).1 hCS
  refine ⟨C, hC, setMax₁_sub_setMax₂_ne_zero_iff.1 hne, ?_⟩
  rw [circuitGap_def]
  change setMax₁ C w - setMax₂ C w =
    if h : S.Nonempty then S.inf' h (fun C' ↦ setMax₁ C' w - setMax₂ C' w) else 0
  simp only [hSne, ↓reduceDIte, heq]

/-- Positivity of `circuitGap M w` on the relative interior of any maximal cone (`2 ≤ M.rank`). -/
theorem circuitGap_pos_of_mem_intrinsicInterior_maximal (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank)
    {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K) {w : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) : 0 < circuitGap M w := by
  obtain ⟨C, _, hss, heq⟩ := exists_isCircuit_eq_circuitGap hE hrk hK hw
  exact heq ▸ setMax₁_sub_setMax₂_pos_iff.2 hss

/-- For any maximal cone `K`, `w ∈ intrinsicInterior ℝ K`, and `u ∈ bergmanFan M`, if
`tropDist u w < circuitGap M w`, then `u ∈ intrinsicInterior ℝ K`. -/
theorem mem_intrinsicInterior_of_tropDist_lt_circuitGap (hE : M.E = Set.univ) {K : Set (ι → ℝ)}
    (hK : IsMaximalNestedCone M K) {w u : ι → ℝ} (hw : w ∈ intrinsicInterior ℝ K)
    (hu : u ∈ bergmanFan M) (hd : tropDist u w < circuitGap M w) :
    u ∈ intrinsicInterior ℝ K := by
  set Su := nestedSetOfUltrametric M u
  have hSu : IsNestedSet M Su := isNestedSet_nestedSetOfUltrametric hE hu
  have hu_int : u ∈ intrinsicInterior ℝ (nestedCone Su) :=
    mem_intrinsicInterior_nestedCone_nestedSetOfUltrametric hE hu
  have hKu : nestedCone Su ∈ nestedFan M := ⟨Su, hSu, rfl⟩
  suffices hsub : K ⊆ nestedCone Su by rwa [← Subset.antisymm (hK.le_of_ge hKu hsub) hsub]
  rw [nestedCone_subset_iff_forall_circuitArgmax_subset hE hK.prop hKu hw hu_int]
  intro C hC a ha_u; by_contra ha_not_w
  obtain ⟨b, hb_w⟩ := circuitArgmax_nonempty hC.nonempty w
  have hss : circuitArgmax C w ⊂ C :=
    ssubset_of_subset_of_ne (circuitArgmax_subset C w) fun heq ↦ ha_not_w (heq.symm ▸ ha_u.1)
  have hgap_le : circuitGap M w ≤ w b - w a := by
    linarith [circuitGap_le_of_isCircuit hC hss, le_setMax₂_of_mem_sdiff ⟨ha_u.1, ha_not_w⟩,
      (mem_circuitArgmax_iff_eq_setMax₁.1 hb_w).2]
  have hdiff_le : (w b - u b) - (w a - u a) ≤ tropDist u w := by
    simpa [tropDist_def] using sub_le_tropNorm (w - u) b a
  exact not_lt_of_ge (ha_u.2 b hb_w.1) (by linarith)

/-- Torus form of `mem_intrinsicInterior_of_tropDist_lt_circuitGap`. -/
theorem mem_image_intrinsicInterior_of_dist_lt_circuitGapTorus (hE : M.E = Set.univ)
    {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K) {x y : TropProjTorus ι}
    (hx : x ∈ TropProjTorus.mk '' intrinsicInterior ℝ K) (hy : y ∈ bergmanFanTorus M)
    (hd : dist y x < circuitGapTorus M x) : y ∈ TropProjTorus.mk '' intrinsicInterior ℝ K := by
  obtain ⟨w, hw, rfl⟩ := hx; obtain ⟨u, hu, rfl⟩ := hy
  rw [TropProjTorus.dist_mk, circuitGapTorus_mk] at hd
  exact ⟨u, mem_intrinsicInterior_of_tropDist_lt_circuitGap hE hK hw hu hd, rfl⟩

/-- Explicit boundary witness construction: for `2 ≤ M.rank`, `IsMaximalNestedCone M K`, and
`w ∈ intrinsicInterior ℝ K`, there exists `B ⊆ ι` such that `w + circuitGap M w • indicatorVec B`
lies in `nestedConeBoundary K` at tropical distance `circuitGap M w` from `w`. -/
theorem exists_indicatorVec_mem_nestedConeBoundary_tropDist_eq_circuitGap (hE : M.E = Set.univ)
    (hrk : 2 ≤ M.rank) {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K) {w : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) :
    ∃ B : Set ι,
      w + circuitGap M w • indicatorVec B ∈ nestedConeBoundary K ∧
      tropDist w (w + circuitGap M w • indicatorVec B) = circuitGap M w := by
  obtain ⟨C', hC', hss', hgap_eq⟩ := exists_isCircuit_eq_circuitGap hE hrk hK hw
  set wmin := circuitGap M w
  have hwmin_pos : 0 < wmin := hgap_eq ▸ setMax₁_sub_setMax₂_pos_iff.2 hss'
  set m₂ := setMax₂ C' w; set B : Set ι := {b : ι | w b = m₂}
  set u : ι → ℝ := w + wmin • indicatorVec B
  obtain ⟨b₀, hb₀_sdiff, hb₀_eq⟩ := exists_mem_sdiff_eq_setMax₂ hss'
  have hb₀B : b₀ ∈ B := hb₀_eq
  obtain ⟨a₀, ha₀_arg⟩ := circuitArgmax_nonempty hC'.nonempty w
  have ha₀_eq : w a₀ = m₂ + wmin := by
    have h1 := (mem_circuitArgmax_iff_eq_setMax₁.1 ha₀_arg).2; linarith
  have ha₀_notB : a₀ ∉ B := by change w a₀ ≠ m₂; linarith
  have hu_mem : ∀ e ∈ B, u e = m₂ + wmin := fun e heB ↦ by
    have hwe : w e = m₂ := heB; simp [u, hwe, indicatorVec_apply_of_mem heB]
  have hu_notMem : ∀ e ∉ B, u e = w e := fun e henotB ↦ by
    simp [u, indicatorVec_apply_of_notMem henotB]
  have hdist : tropDist w u = wmin := by
    rw [tropDist_def, show u - w = wmin • indicatorVec B by simp [u]]
    refine le_antisymm ((tropNorm_le_iff hwmin_pos.le).2 fun i j ↦ ?_) ?_
    · have hi : (wmin • indicatorVec B) i ≤ wmin := by by_cases h : i ∈ B <;> simp [h, hwmin_pos.le]
      have hj : 0 ≤ (wmin • indicatorVec B) j := by by_cases h : j ∈ B <;> simp [h, hwmin_pos.le]
      linarith
    · simpa [hb₀B, ha₀_notB] using sub_le_tropNorm (wmin • indicatorVec B) b₀ a₀
  have harg_sub : ∀ C, M.IsCircuit C → circuitArgmax C w ⊆ circuitArgmax C u := by
    intro C hC
    by_cases hBC : (B ∩ C).Nonempty
    · obtain ⟨b, hbB, hbC⟩ := hBC; have hwb : w b = m₂ := hbB
      rcases eq_or_lt_of_le (hwb ▸ le_setMax₁ hbC : m₂ ≤ setMax₁ C w) with hm₂_eq | hm₂_lt
      · intro a ha; obtain ⟨haC, hwa⟩ := mem_circuitArgmax_iff_eq_setMax₁.1 ha
        refine ⟨haC, fun f hfC ↦ ?_⟩; rw [hu_mem a (hwa.trans hm₂_eq.symm)]
        by_cases hfB : f ∈ B
        · rw [hu_mem f hfB]
        · rw [hu_notMem f hfB]; linarith [hm₂_eq ▸ le_setMax₁ hfC]
      · rcases lt_or_ge (setMax₁ C w) (m₂ + wmin) with hcase3 | hcase2
        · exfalso
          have hb_not : b ∉ circuitArgmax C w := fun hb_arg ↦ by
            have := (mem_circuitArgmax_iff_eq_setMax₁.1 hb_arg).2; linarith
          have hssC : circuitArgmax C w ⊂ C :=
            ssubset_of_subset_of_ne (circuitArgmax_subset C w) fun heq ↦ hb_not (heq.symm ▸ hbC)
          linarith [circuitGap_le_of_isCircuit hC hssC,
            hwb ▸ le_setMax₂_of_mem_sdiff ⟨hbC, hb_not⟩]
        · intro a ha; obtain ⟨haC, hwa⟩ := mem_circuitArgmax_iff_eq_setMax₁.1 ha
          have ha_notB : a ∉ B := by change w a ≠ m₂; linarith
          refine ⟨haC, fun f hfC ↦ ?_⟩; rw [hu_notMem a ha_notB, hwa]
          by_cases hfB : f ∈ B
          · rw [hu_mem f hfB]; exact hcase2
          · rw [hu_notMem f hfB]; exact le_setMax₁ hfC
    · have hdisj : ∀ e ∈ C, e ∉ B := fun e heC heB ↦ hBC ⟨e, heB, heC⟩
      exact fun a ⟨haC, hmax⟩ ↦ ⟨haC, fun f hfC ↦ by
        rw [hu_notMem a (hdisj a haC), hu_notMem f (hdisj f hfC)]; exact hmax f hfC⟩
  obtain ⟨S, hS, hKS⟩ := hK.prop
  have hw_berg : w ∈ bergmanFan M :=
    hS.nestedCone_subset_bergmanFan (hKS ▸ intrinsicInterior_subset hw)
  have hu_berg : u ∈ bergmanFan M := fun C hC ↦
    (hw_berg C hC).trans (ncard_le_ncard (harg_sub C hC) (toFinite _))
  have huK : u ∈ K :=
    (mem_nestedCone_iff_forall_circuitArgmax_subset hE hK.prop hw hu_berg).2 harg_sub
  have hb₀_arg_u : b₀ ∈ circuitArgmax C' u := ⟨hb₀_sdiff.1, fun f hfC' ↦ by
    rw [hu_mem b₀ hb₀B]
    by_cases hfB : f ∈ B
    · rw [hu_mem f hfB]
    · rw [hu_notMem f hfB]; linarith [le_setMax₁ (w := w) hfC']⟩
  have hss_u : circuitArgmax C' w ⊂ circuitArgmax C' u :=
    ssubset_of_subset_of_ne (harg_sub C' hC') fun heq ↦ hb₀_sdiff.2 (heq ▸ hb₀_arg_u)
  exact ⟨B, (mem_nestedConeBoundary_iff_exists_circuitArgmax_ssubset hE hK.prop hw huK).2
    ⟨C', hC', hss_u⟩, hdist⟩

/-- Existence of `u ∈ nestedConeBoundary K` with `tropDist w u = circuitGap M w`. -/
theorem exists_mem_nestedConeBoundary_tropDist_eq_circuitGap (hE : M.E = Set.univ)
    (hrk : 2 ≤ M.rank) {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K) {w : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) :
    ∃ u ∈ nestedConeBoundary K, tropDist w u = circuitGap M w := by
  obtain ⟨B, hu, hd⟩ :=
    exists_indicatorVec_mem_nestedConeBoundary_tropDist_eq_circuitGap hE hrk hK hw
  exact ⟨w + circuitGap M w • indicatorVec B, hu, hd⟩

/-- Every `u ∈ nestedConeBoundary K` has tropical distance at least `circuitGap M w` from `w`. -/
theorem circuitGap_le_tropDist_of_mem_nestedConeBoundary (hE : M.E = Set.univ) {K : Set (ι → ℝ)}
    (hK : IsMaximalNestedCone M K) {w u : ι → ℝ} (hw : w ∈ intrinsicInterior ℝ K)
    (hu : u ∈ nestedConeBoundary K) : circuitGap M w ≤ tropDist w u := by
  by_contra hlt; obtain ⟨S, hS, hKS⟩ := hK.prop
  have hu_berg : u ∈ bergmanFan M := hS.nestedCone_subset_bergmanFan (hKS ▸ hu.1)
  rw [not_le, tropDist_comm] at hlt
  exact hu.2 (mem_intrinsicInterior_of_tropDist_lt_circuitGap hE hK hw hu_berg hlt)

/-- For `2 ≤ M.rank`, `IsMaximalNestedCone M K`, and `w ∈ intrinsicInterior ℝ K`, `circuitGap M w`
is the least tropical distance from `w` to `nestedConeBoundary K`. -/
theorem isLeast_tropDist_nestedConeBoundary (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank)
    {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K) {w : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) :
    IsLeast ((tropDist w) '' nestedConeBoundary K) (circuitGap M w) := by
  obtain ⟨u₀, hu₀, hd₀⟩ := exists_mem_nestedConeBoundary_tropDist_eq_circuitGap hE hrk hK hw
  refine ⟨⟨u₀, hu₀, hd₀⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; exact circuitGap_le_tropDist_of_mem_nestedConeBoundary hE hK hw hu

/-- Quotient metric form of the cone boundary distance formula on `TropProjTorus ι`. -/
theorem infDist_nestedConeBoundaryTorus_eq_circuitGap (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank)
    {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K) {w : ι → ℝ}
    (hw : w ∈ intrinsicInterior ℝ K) :
    Metric.infDist (TropProjTorus.mk w) (TropProjTorus.mk '' nestedConeBoundary K) =
      circuitGap M w := by
  obtain ⟨u₀, hu₀, hd₀⟩ := exists_mem_nestedConeBoundary_tropDist_eq_circuitGap hE hrk hK hw
  refine le_antisymm
    ((Metric.infDist_le_dist_of_mem (mem_image_of_mem TropProjTorus.mk hu₀)).trans_eq
      (by rw [TropProjTorus.dist_mk, hd₀]))
    ((Metric.le_infDist ⟨TropProjTorus.mk u₀, mem_image_of_mem TropProjTorus.mk hu₀⟩).2 ?_)
  rintro _ ⟨u, hu, rfl⟩; rw [TropProjTorus.dist_mk]
  exact circuitGap_le_tropDist_of_mem_nestedConeBoundary hE hK hw hu

end DistToBoundaryProof

end ConeBoundaryDistance

/-! ### 4. Projection Safety Radius = 1/2 and the Rank-1 $U_{1,2}$ Counterexample -/

section ProjSafetyRadius

/-- Predicate stating that `s : ℝ` (`0 ≤ s`) is a safety radius of the Bergman projection $\pi_M$:
for every maximal cone `K`, `w ∈ intrinsicInterior ℝ K`, and `ε : ι → ℝ` with
`ε e ∈ (-s * circuitGap M w, s * circuitGap M w)` for all `e`, `bergmanProjReal M (w + ε)` remains
in `intrinsicInterior ℝ K`. -/
def IsProjSafetyRadius {ι : Type*} (M : Matroid ι) [Fintype ι] (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ K : Set (ι → ℝ), IsMaximalNestedCone M K →
    ∀ w ∈ intrinsicInterior ℝ K, ∀ ε : ι → ℝ,
      (∀ e : ι, ε e ∈ Set.Ioo (-(s * circuitGap M w)) (s * circuitGap M w)) →
      bergmanProjReal M (w + ε) ∈ intrinsicInterior ℝ K
theorem isProjSafetyRadius_def {ι : Type*} (M : Matroid ι) [Fintype ι] (s : ℝ) :
    IsProjSafetyRadius M s ↔
      0 ≤ s ∧ ∀ K : Set (ι → ℝ), IsMaximalNestedCone M K →
        ∀ w ∈ intrinsicInterior ℝ K, ∀ ε : ι → ℝ,
          (∀ e : ι, ε e ∈ Set.Ioo (-(s * circuitGap M w)) (s * circuitGap M w)) →
          bergmanProjReal M (w + ε) ∈ intrinsicInterior ℝ K := Iff.rfl

theorem isProjSafetyRadius_zero {ι : Type*} [Fintype ι] [Nonempty ι] (M : Matroid ι) :
    IsProjSafetyRadius M 0 := by
  refine ⟨le_rfl, fun _ _ _ _ ε hε ↦ False.elim ?_⟩
  have h := hε (Classical.arbitrary ι); simp at h
theorem IsProjSafetyRadius.anti {ι : Type*} [Fintype ι] {M : Matroid ι} {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) (h₂ : IsProjSafetyRadius M s₂) : IsProjSafetyRadius M s₁ := by
  refine ⟨hs₁, fun K hK w hw ε hε ↦ h₂.2 K hK w hw ε fun e ↦ ?_⟩
  have hmul : s₁ * circuitGap M w ≤ s₂ * circuitGap M w :=
    mul_le_mul_of_nonneg_right hle (circuitGap_nonneg M w)
  exact ⟨by linarith [(hε e).1], by linarith [(hε e).2]⟩

/-- Equivalence of `IsProjSafetyRadius M s` with the `TropProjTorus ι` metric ball formulation. -/
theorem isProjSafetyRadius_iff_torus {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    {s : ℝ} :
    IsProjSafetyRadius M s ↔
      0 ≤ s ∧ ∀ K : Set (ι → ℝ), IsMaximalNestedCone M K →
        ∀ x ∈ TropProjTorus.mk '' intrinsicInterior ℝ K, ∀ v : TropProjTorus ι,
          dist x v < 2 * s * circuitGapTorus M x →
          bergmanProj M v ∈ TropProjTorus.mk '' intrinsicInterior ℝ K := by
  refine ⟨fun ⟨hs0, hs⟩ ↦ ⟨hs0, fun K hK x hx v hd ↦ ?_⟩,
    fun ⟨hs0, htor⟩ ↦ ⟨hs0, fun K hK w hw ε hε ↦ ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := hx; rw [circuitGapTorus_mk, mul_assoc] at hd
    obtain ⟨ε, hε_abs, rfl⟩ := TropProjTorus.exists_rep_add_lt_of_dist_lt rfl hd
    rw [bergmanProj_mk]
    exact mem_image_of_mem TropProjTorus.mk (hs K hK w hw ε fun e ↦ abs_lt.1 (hε_abs e))
  · set r := s * circuitGap M w
    have hr : 0 < r := by have h0 := hε (Classical.arbitrary ι); linarith [h0.1, h0.2]
    have hd : dist (TropProjTorus.mk w) (TropProjTorus.mk (w + ε)) <
        2 * s * circuitGapTorus M (TropProjTorus.mk w) := by
      rw [circuitGapTorus_mk, mul_assoc]
      exact TropProjTorus.dist_mk_add_lt_two_mul hr fun e ↦ abs_lt.2 (hε e)
    have hmem := htor K hK (TropProjTorus.mk w) (mem_image_of_mem TropProjTorus.mk hw)
      (TropProjTorus.mk (w + ε)) hd
    rwa [bergmanProj_mk, mk_mem_image_mk_intrinsicInterior_of_mem_nestedFan hK.prop] at hmem

/-- `1 / 2` is a projection safety radius of any loopless connected finite matroid with
`M.E = Set.univ`. -/
theorem isProjSafetyRadius_half {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) : IsProjSafetyRadius M (1 / 2) := by
  rw [isProjSafetyRadius_iff_torus]; refine ⟨by norm_num, fun K hK x hx v hd ↦ ?_⟩
  obtain ⟨w, hw, rfl⟩ := hx; obtain ⟨S, hS, hKS⟩ := hK.prop
  have hx_berg : TropProjTorus.mk w ∈ bergmanFanTorus M :=
    mk_mem_bergmanFanTorus_iff.2
      (hS.nestedCone_subset_bergmanFan (hKS ▸ intrinsicInterior_subset hw))
  have hd_proj : dist (bergmanProj M v) (TropProjTorus.mk w) <
      circuitGapTorus M (TropProjTorus.mk w) := by
    calc dist (bergmanProj M v) (TropProjTorus.mk w)
      _ = dist (bergmanProj M v) (bergmanProj M (TropProjTorus.mk w)) := by
          rw [bergmanProj_eq_self hE hx_berg]
      _ ≤ dist v (TropProjTorus.mk w) := dist_bergmanProj_le_dist M v (TropProjTorus.mk w)
      _ = dist (TropProjTorus.mk w) v := dist_comm _ _
      _ < circuitGapTorus M (TropProjTorus.mk w) := by linarith
  exact mem_image_intrinsicInterior_of_dist_lt_circuitGapTorus hE hK
    (mem_image_of_mem TropProjTorus.mk hw) (bergmanProj_mem_bergmanFanTorus hE v) hd_proj

theorem le_half_of_isProjSafetyRadius {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank) {s : ℝ}
    (hs : IsProjSafetyRadius M s) : s ≤ 1 / 2 := by
  by_contra hgt; rw [not_le] at hgt
  obtain ⟨K, hK, -⟩ := exists_maximalNestedCone_superset (M := M) ⟨∅, isNestedSet_empty M, rfl⟩
  obtain ⟨S, hS, hKS⟩ := hK.prop
  set w : ι → ℝ := (0 : ℝ) • (1 : ι → ℝ) - ∑ F ∈ (toFinite S).toFinset, (1 : ℝ) • indicatorVec F
  have hw : w ∈ intrinsicInterior ℝ K := by
    rw [hKS, hS.intrinsicInterior_nestedCone]; exact ⟨0, fun _ ↦ 1, fun _ _ ↦ zero_lt_one, rfl⟩
  have hwmin_pos : 0 < circuitGap M w :=
    circuitGap_pos_of_mem_intrinsicInterior_maximal hE hrk hK hw
  obtain ⟨B, hu_bd, -⟩ :=
    exists_indicatorVec_mem_nestedConeBoundary_tropDist_eq_circuitGap hE hrk hK hw
  set wmin := circuitGap M w; set u := w + wmin • indicatorVec B
  let ε : ι → ℝ := (wmin / 2) • ((2 : ℝ) • indicatorVec B - 1)
  have hε_mem : ∀ e : ι, ε e ∈ Set.Ioo (-(s * wmin)) (s * wmin) := fun e ↦ by
    have hlt : wmin / 2 < s * wmin := by have := mul_lt_mul_of_pos_right hgt hwmin_pos; linarith
    by_cases heB : e ∈ B
    · simp only [ε, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, indicatorVec_apply_of_mem heB,
        smul_eq_mul]; constructor <;> linarith
    · simp only [ε, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, indicatorVec_apply_of_notMem heB,
        smul_eq_mul]; constructor <;> linarith
  have hwε_eq : w + ε = u + (-(wmin / 2)) • (1 : ι → ℝ) := by
    ext e; by_cases heB : e ∈ B
    · simp [u, ε, indicatorVec_apply_of_mem heB]; ring
    · simp [u, ε, indicatorVec_apply_of_notMem heB]
  have hu_berg : u ∈ bergmanFan M := hS.nestedCone_subset_bergmanFan (hKS ▸ hu_bd.1)
  have hwε_berg : w + ε ∈ bergmanFan M := hwε_eq ▸ add_smul_one_mem_bergmanFan_iff.2 hu_berg
  have hproj_in : w + ε ∈ intrinsicInterior ℝ K := by
    have h := hs.2 K hK w hw ε hε_mem; rwa [bergmanProjReal_eq_self hE hwε_berg] at h
  have hu_in : u ∈ intrinsicInterior ℝ K := by
    have h := (add_smul_one_mem_intrinsicInterior_iff
      (fun x c ↦ by rw [hKS]; exact add_smul_one_mem_nestedCone_iff) (w + ε) (wmin / 2)).2 hproj_in
    convert h using 1; rw [hwε_eq]; ext e; simp
  exact hu_bd.2 hu_in

/-- For any loopless connected finite matroid `M` on a nonempty ground set `M.E = Set.univ` of rank
`2 ≤ M.rank`, the greatest projection safety radius of $\pi_M$ is `1 / 2`. -/
theorem isGreatest_isProjSafetyRadius {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank) :
    IsGreatest {s : ℝ | IsProjSafetyRadius M s} (1 / 2) :=
  ⟨isProjSafetyRadius_half hE, fun _ hs ↦ le_half_of_isProjSafetyRadius hE hrk hs⟩

theorem not_isConnectedFlat_of_rank_le_one {ι : Type*} [Finite ι] {M : Matroid ι} [M.Loopless]
    (hrk : M.rank ≤ 1) {F : Set ι} : ¬ IsConnectedFlat M F := by
  intro hF; obtain ⟨e, heF⟩ := hF.nonempty
  obtain ⟨B, hB, heB⟩ :=
    (M.isNonloop_of_loopless (hF.subset_ground heF)).indep.exists_isBase_superset
  have hBsing : M.IsBase {e} :=
    (eq_of_subset_of_ncard_le heB (by simpa using hB.ncard_eq_rank.trans_le hrk)
      (toFinite B)).symm ▸ hB
  exact hF.ne_ground (hF.isFlat.closure ▸ hBsing.closure_of_superset (singleton_subset_iff.2 heF))
theorem eq_empty_of_isNestedSet_of_rank_le_one {ι : Type*} [Finite ι] {M : Matroid ι} [M.Loopless]
    (hrk : M.rank ≤ 1) {S : Set (Set ι)} (hS : IsNestedSet M S) : S = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ hFS ↦ not_isConnectedFlat_of_rank_le_one hrk (hS.1 _ hFS)
theorem nestedFan_eq_singleton_of_rank_le_one {ι : Type*} [Finite ι] {M : Matroid ι} [M.Loopless]
    (hrk : M.rank ≤ 1) : nestedFan M = {nestedCone ∅} := by
  ext K; simp only [mem_nestedFan, mem_singleton_iff]; constructor
  · rintro ⟨S, hS, rfl⟩; rw [eq_empty_of_isNestedSet_of_rank_le_one hrk hS]
  · intro h; exact ⟨∅, isNestedSet_empty M, h⟩
theorem isMaximalNestedCone_iff_of_rank_le_one {ι : Type*} [Finite ι] {M : Matroid ι} [M.Loopless]
    (hrk : M.rank ≤ 1) {K : Set (ι → ℝ)} : IsMaximalNestedCone M K ↔ K = nestedCone ∅ := by
  rw [isMaximalNestedCone_def, nestedFan_eq_singleton_of_rank_le_one hrk]
  exact ⟨fun h ↦ h.prop, fun h ↦ ⟨h, fun _ hK' _ ↦ by rw [h, hK']⟩⟩

@[simp] theorem intrinsicInterior_nestedCone_empty {ι : Type*} [Finite ι] :
    intrinsicInterior ℝ (nestedCone (∅ : Set (Set ι))) = nestedCone (∅ : Set (Set ι)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcone : nestedCone (∅ : Set (Set ι)) = Set.range (fun c : ℝ ↦ c • (1 : ι → ℝ)) := by
    ext w; simp only [mem_nestedCone, Set.Finite.toFinset_empty, Finset.sum_empty, sub_zero,
      mem_range, mem_empty_iff_false, IsEmpty.forall_iff, implies_true, true_and]
    exact ⟨fun ⟨c, _, h⟩ ↦ ⟨c, h.symm⟩, fun ⟨c, h⟩ ↦ ⟨c, fun _ ↦ 0, h.symm⟩⟩
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hsing : nestedCone (∅ : Set (Set ι)) = {0} := by
      ext w; simp only [hcone, mem_range, mem_singleton_iff]
      exact ⟨fun ⟨_, _⟩ ↦ Subsingleton.elim w 0, fun h ↦ ⟨0, by simp [h]⟩⟩
    rw [hsing, intrinsicInterior_singleton]
  · obtain ⟨i₀⟩ := hNe
    let f : ℝ →ₗ[ℝ] (ι → ℝ) := LinearMap.toSpanSingleton ℝ (ι → ℝ) 1
    have hf_inj : Function.Injective f := fun a b hab ↦ by simpa [f] using congr_fun hab i₀
    let W := LinearMap.range f; let ef : ℝ ≃ₗ[ℝ] W := LinearEquiv.ofInjective f hf_inj
    have himg : nestedCone (∅ : Set (Set ι)) =
        W.subtypeₗᵢ.toAffineIsometry '' (ef.toAffineEquiv '' (Set.univ : Set ℝ)) := by
      rw [← image_comp]; ext w; simp [hcone, f, ef, W]
    have hint_R : intrinsicInterior ℝ (Set.univ : Set ℝ) = Set.univ :=
      Subset.antisymm intrinsicInterior_subset
        (by simpa using interior_subset_intrinsicInterior (𝕜 := ℝ) (s := (Set.univ : Set ℝ)))
    rw [himg, AffineIsometry.intrinsicInterior_image, AffineEquiv.intrinsicInterior_image, hint_R]
@[simp] theorem nestedConeBoundary_nestedCone_empty {ι : Type*} [Finite ι] :
    nestedConeBoundary (nestedCone (∅ : Set (Set ι))) = ∅ := by
  rw [nestedConeBoundary_def, intrinsicInterior_nestedCone_empty, sdiff_self]
theorem bergmanFan_eq_nestedCone_empty_of_rank_le_one {ι : Type*} [Finite ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) (hrk : M.rank ≤ 1) :
    bergmanFan M = nestedCone ∅ := by
  rw [← sUnion_nestedFan_eq_bergmanFan hE, nestedFan_eq_singleton_of_rank_le_one hrk,
    sUnion_singleton]

/-- The rank-`1` uniform matroid $U_{1,2}$ (`Matroid.unif 1 2`) on `Fin 2`. -/
def uniformRankOneTwo : Matroid (Fin 2) := Matroid.unif 1 2
theorem uniformRankOneTwo_def : uniformRankOneTwo = Matroid.unif 1 2 := rfl
@[simp] theorem uniformRankOneTwo_ground : uniformRankOneTwo.E = Set.univ := unif_ground 1 2
@[simp] theorem uniformRankOneTwo_rank : uniformRankOneTwo.rank = 1 := by simp [uniformRankOneTwo]

instance instLooplessUniformRankOneTwo : uniformRankOneTwo.Loopless := by
  refine loopless_iff_forall_isCircuit.2 fun C hC ↦ ?_
  rw [uniformRankOneTwo_def, unif_isCircuit_iff, Nat.cast_one,
    show (1 : ℕ∞) + 1 = 2 from rfl, encard_eq_two] at hC
  obtain ⟨a, b, hab, rfl⟩ := hC
  exact ⟨a, mem_insert a _, b, mem_insert_of_mem a (mem_singleton b), hab⟩
instance instConnectedUniformRankOneTwo : uniformRankOneTwo.Connected :=
  unif_connected_iff.2 (Or.inr ⟨le_rfl, Nat.one_lt_two⟩)

theorem uniformRankOneTwo_isBase_iff {B : Set (Fin 2)} :
    uniformRankOneTwo.IsBase B ↔ B = {0} ∨ B = {1} := by
  rw [uniformRankOneTwo_def, unif_isBase_iff (by omega), Nat.cast_one, encard_eq_one]
  exact ⟨fun ⟨e, he⟩ ↦ by fin_cases e <;> [exact Or.inl he; exact Or.inr he],
    fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
theorem uniformRankOneTwo_isCircuit_iff {C : Set (Fin 2)} :
    uniformRankOneTwo.IsCircuit C ↔ C = {0, 1} := by
  rw [uniformRankOneTwo_def, unif_isCircuit_iff, Nat.cast_one,
    show (1 : ℕ∞) + 1 = 2 from rfl, encard_eq_two]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · rfl
    · exact pair_comm 1 0
    · exact absurd rfl hab
  · exact fun h ↦ ⟨0, 1, by decide, h⟩

/-- Every nonnegative `s ≥ 0` is a projection safety radius of `uniformRankOneTwo` ($U_{1,2}$). -/
theorem isProjSafetyRadius_uniformRankOneTwo {s : ℝ} (hs : 0 ≤ s) :
    IsProjSafetyRadius uniformRankOneTwo s :=
  ⟨hs, fun K hK w _ ε _ ↦ by
    rw [(isMaximalNestedCone_iff_of_rank_le_one uniformRankOneTwo_rank.le).1 hK,
      intrinsicInterior_nestedCone_empty,
      ← bergmanFan_eq_nestedCone_empty_of_rank_le_one uniformRankOneTwo_ground
        uniformRankOneTwo_rank.le]
    exact bergmanProjReal_mem_bergmanFan uniformRankOneTwo_ground (w + ε)⟩

/-- Counterexample showing `2 ≤ M.rank` is necessary for `isGreatest_isProjSafetyRadius`: on
`uniformRankOneTwo` ($U_{1,2}$), `1 / 2` is not the greatest projection safety radius. -/
theorem not_isGreatest_isProjSafetyRadius_uniformRankOneTwo :
    ¬ IsGreatest {s : ℝ | IsProjSafetyRadius uniformRankOneTwo s} (1 / 2) := fun ⟨_, hmax⟩ ↦ by
  have h1 := hmax (isProjSafetyRadius_uniformRankOneTwo (s := 1) zero_le_one); norm_num at h1

end ProjSafetyRadius

/-! ### 5. Symmetric Tropical Median and Fermat–Weber $M$-Ultrametric Safety Radius -/

section FWSafetyRadius

/-- Set $\pi_M(\mathrm{FW}(v))$ of Fermat–Weber $M$-ultrametric points for a finite sample
`v : κ → TropProjTorus ι`. -/
noncomputable def fwBergmanSet {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*} [Fintype κ]
    (v : κ → TropProjTorus ι) : Set (TropProjTorus ι) :=
  bergmanProj M '' fermatWeberSet v
theorem fwBergmanSet_def {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*} [Fintype κ]
    (v : κ → TropProjTorus ι) : fwBergmanSet M v = bergmanProj M '' fermatWeberSet v := rfl
@[simp] theorem mem_fwBergmanSet_iff {ι : Type*} {M : Matroid ι} [Fintype ι] {κ : Type*}
    [Fintype κ] {v : κ → TropProjTorus ι} {y : TropProjTorus ι} :
    y ∈ fwBergmanSet M v ↔ ∃ x ∈ fermatWeberSet v, bergmanProj M x = y := Iff.rfl

theorem isCompact_fwBergmanSet {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*} [Fintype κ]
    [Nonempty κ] (v : κ → TropProjTorus ι) : IsCompact (fwBergmanSet M v) :=
  (isCompact_fermatWeberSet v).image (lipschitzWith_one_bergmanProj M).continuous
theorem fwBergmanSet_nonempty {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*} [Fintype κ]
    [Nonempty κ] (v : κ → TropProjTorus ι) : (fwBergmanSet M v).Nonempty :=
  (fermatWeberSet_nonempty v).image (bergmanProj M)
theorem fwBergmanSet_subset_bergmanFanTorus {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] (hE : M.E = Set.univ) {κ : Type*} [Fintype κ] (v : κ → TropProjTorus ι) :
    fwBergmanSet M v ⊆ bergmanFanTorus M := by
  rintro _ ⟨x, -, rfl⟩; exact bergmanProj_mem_bergmanFanTorus hE x

theorem fermatWeberFun_bergmanProj_le {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] (hE : M.E = Set.univ) {κ : Type*} [Fintype κ] {v : κ → TropProjTorus ι}
    (hv : ∀ j : κ, v j ∈ bergmanFanTorus M) (x : TropProjTorus ι) :
    fermatWeberFun v (bergmanProj M x) ≤ fermatWeberFun v x := by
  rw [fermatWeberFun_def, fermatWeberFun_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  calc dist (bergmanProj M x) (v j)
    _ = dist (bergmanProj M x) (bergmanProj M (v j)) := by rw [bergmanProj_eq_self hE (hv j)]
    _ ≤ dist x (v j) := dist_bergmanProj_le_dist M x (v j)

/-- Symmetric tropical median theorem: for any sample `v` in `bergmanFanTorus M`,
`fermatWeberSet v ∩ bergmanFanTorus M = fwBergmanSet M v`. -/
theorem fermatWeberSet_inter_bergmanFanTorus_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ) {κ : Type*} [Fintype κ]
    {v : κ → TropProjTorus ι} (hv : ∀ j : κ, v j ∈ bergmanFanTorus M) :
    fermatWeberSet v ∩ bergmanFanTorus M = fwBergmanSet M v := by
  ext y; constructor
  · rintro ⟨hy_fw, hy_berg⟩; exact ⟨y, hy_fw, bergmanProj_eq_self hE hy_berg⟩
  · rintro ⟨x, hx_fw, rfl⟩
    exact ⟨mem_fermatWeberSet_iff.2 fun z ↦
      (fermatWeberFun_bergmanProj_le hE hv x).trans (mem_fermatWeberSet_iff.1 hx_fw z),
      bergmanProj_mem_bergmanFanTorus hE x⟩

theorem fermatWeberSet_inter_bergmanFanTorus_nonempty {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] (hE : M.E = Set.univ) {κ : Type*} [Fintype κ] [Nonempty κ]
    {v : κ → TropProjTorus ι} (hv : ∀ j : κ, v j ∈ bergmanFanTorus M) :
    (fermatWeberSet v ∩ bergmanFanTorus M).Nonempty := by
  rw [fermatWeberSet_inter_bergmanFanTorus_eq hE hv]; exact fwBergmanSet_nonempty M v

/-- Repaired Fermat–Weber cone clearance
$\widetilde{w}_{\min} := \sup_{w \in \pi_M(\mathrm{FW}(v)) \cap \mathrm{relint}\, K} w_{\min}$. -/
noncomputable def fwConeClearance {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*} [Fintype κ]
    (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)) : ℝ :=
  sSup (circuitGapTorus M '' (fwBergmanSet M v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)))
theorem fwConeClearance_def {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*} [Fintype κ]
    (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)) :
    fwConeClearance M v K = sSup (circuitGapTorus M ''
      (fwBergmanSet M v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K))) := rfl

/-- Un-repaired cone clearance expression taking `sSup` of `circuitGapTorus M` over `K`. -/
noncomputable def fwConeClearanceUnrepaired {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*}
    [Fintype κ] (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)) : ℝ :=
  sSup (circuitGapTorus M '' (fwBergmanSet M v ∩ (TropProjTorus.mk '' K)))
theorem fwConeClearanceUnrepaired_def {ι : Type*} (M : Matroid ι) [Fintype ι] {κ : Type*}
    [Fintype κ] (v : κ → TropProjTorus ι) (K : Set (ι → ℝ)) :
    fwConeClearanceUnrepaired M v K =
      sSup (circuitGapTorus M '' (fwBergmanSet M v ∩ (TropProjTorus.mk '' K))) := rfl

/-- Joint characterization of `fwConeClearance` for `2 ≤ M.rank`: boundary-distance supremum
identity, strict positivity, and attainment at `bergmanProj M z` for `z ∈ fermatWeberSet v`. -/
theorem fwConeClearance_eq_and_pos_and_attained {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank)
    {κ : Type*} [Fintype κ] [Nonempty κ] {v : κ → TropProjTorus ι} {K : Set (ι → ℝ)}
    (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty) :
    fwConeClearance M v K =
        sSup ((fun x ↦ Metric.infDist x (TropProjTorus.mk '' nestedConeBoundary K)) ''
          (fwBergmanSet M v ∩ (TropProjTorus.mk '' K))) ∧
      0 < fwConeClearance M v K ∧
      ∃ z ∈ fermatWeberSet v,
        bergmanProj M z ∈ TropProjTorus.mk '' intrinsicInterior ℝ K ∧
        circuitGapTorus M (bergmanProj M z) = fwConeClearance M v K := by
  set Aint := fwBergmanSet M v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)
  set AK := fwBergmanSet M v ∩ (TropProjTorus.mk '' K)
  set d : TropProjTorus ι → ℝ :=
    fun x ↦ Metric.infDist x (TropProjTorus.mk '' nestedConeBoundary K)
  obtain ⟨x₀, hx₀_fw, ⟨w₀, hw₀_int, rfl⟩⟩ := hFW; obtain ⟨S, hS, hKS⟩ := hK.prop
  have hw₀_berg : TropProjTorus.mk w₀ ∈ bergmanFanTorus M :=
    mk_mem_bergmanFanTorus_iff.2
      (hS.nestedCone_subset_bergmanFan (hKS ▸ intrinsicInterior_subset hw₀_int))
  have hx₀_Aint : TropProjTorus.mk w₀ ∈ Aint :=
    ⟨⟨TropProjTorus.mk w₀, hx₀_fw, bergmanProj_eq_self hE hw₀_berg⟩,
      mem_image_of_mem TropProjTorus.mk hw₀_int⟩
  have hsub_A : Aint ⊆ AK := inter_subset_inter_right _ (image_mono intrinsicInterior_subset)
  have heq_on_int : ∀ x ∈ Aint, circuitGapTorus M x = d x := by
    rintro _ ⟨-, w, hw, rfl⟩; rw [circuitGapTorus_mk]
    exact (infDist_nestedConeBoundaryTorus_eq_circuitGap hE hrk hK hw).symm
  have hzero_outside : ∀ x ∈ AK, x ∉ Aint → d x = 0 := by
    rintro _ ⟨hx_fwB, w, hwK, rfl⟩ hx_not
    have hbd : w ∈ nestedConeBoundary K :=
      ⟨hwK, fun hw_int ↦ hx_not ⟨hx_fwB, mem_image_of_mem TropProjTorus.mk hw_int⟩⟩
    exact le_antisymm
      ((Metric.infDist_le_dist_of_mem (mem_image_of_mem TropProjTorus.mk hbd)).trans_eq
        (dist_self _)) Metric.infDist_nonneg
  have hAK_comp : IsCompact AK :=
    (isCompact_fwBergmanSet M v).inter_right (isClosed_image_mk_of_mem_nestedFan hK.prop)
  have hd_comp : IsCompact (d '' AK) := hAK_comp.image (Metric.continuous_infDist_pt _)
  obtain ⟨x_star, hx_star_AK, hx_star_sup⟩ :=
    hd_comp.sSup_mem ⟨d (TropProjTorus.mk w₀), mem_image_of_mem d (hsub_A hx₀_Aint)⟩
  have hd_w₀_pos : 0 < d (TropProjTorus.mk w₀) := by
    rw [← heq_on_int _ hx₀_Aint, circuitGapTorus_mk]
    exact circuitGap_pos_of_mem_intrinsicInterior_maximal hE hrk hK hw₀_int
  have hx_star_pos : 0 < d x_star := hd_w₀_pos.trans_le
    (hx_star_sup.symm ▸ le_csSup hd_comp.bddAbove (mem_image_of_mem d (hsub_A hx₀_Aint)))
  have hx_star_Aint : x_star ∈ Aint :=
    by_contra fun hnot ↦ hx_star_pos.ne' (hzero_outside x_star hx_star_AK hnot)
  have himg_eq : circuitGapTorus M '' Aint = d '' Aint := image_congr heq_on_int
  have hbdd_int : BddAbove (circuitGapTorus M '' Aint) :=
    himg_eq ▸ hd_comp.bddAbove.mono (image_mono hsub_A)
  have hcl_eq : fwConeClearance M v K = sSup (d '' AK) := by
    rw [fwConeClearance_def]; change sSup (circuitGapTorus M '' Aint) = sSup (d '' AK)
    refine le_antisymm ?_ ?_
    · rw [himg_eq]
      exact csSup_le_csSup hd_comp.bddAbove
        ⟨d (TropProjTorus.mk w₀), mem_image_of_mem d hx₀_Aint⟩ (image_mono hsub_A)
    · rw [← hx_star_sup, ← heq_on_int x_star hx_star_Aint]
      exact le_csSup hbdd_int (mem_image_of_mem (circuitGapTorus M) hx_star_Aint)
  obtain ⟨z, hz_fw, hproj_z⟩ := hx_star_Aint.1
  refine ⟨hcl_eq, hcl_eq ▸ hx_star_sup ▸ hx_star_pos, z, hz_fw, hproj_z ▸ hx_star_Aint.2, ?_⟩
  rw [hproj_z, heq_on_int x_star hx_star_Aint, hx_star_sup, hcl_eq]

theorem fwConeClearance_eq_sSup_infDist {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank) {κ : Type*} [Fintype κ]
    [Nonempty κ] {v : κ → TropProjTorus ι} {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty) :
    fwConeClearance M v K =
      sSup ((fun x ↦ Metric.infDist x (TropProjTorus.mk '' nestedConeBoundary K)) ''
        (fwBergmanSet M v ∩ (TropProjTorus.mk '' K))) :=
  (fwConeClearance_eq_and_pos_and_attained hE hrk hK hFW).1

theorem fwConeClearance_pos {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι} [M.Loopless]
    [M.Connected] (hE : M.E = Set.univ) (hrk : 2 ≤ M.rank) {κ : Type*} [Fintype κ] [Nonempty κ]
    {v : κ → TropProjTorus ι} {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty) :
    0 < fwConeClearance M v K := (fwConeClearance_eq_and_pos_and_attained hE hrk hK hFW).2.1

theorem exists_mem_fermatWeberSet_bergmanProj_eq_fwConeClearance {ι : Type*} [Fintype ι]
    [Nonempty ι] {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ)
    (hrk : 2 ≤ M.rank) {κ : Type*} [Fintype κ] [Nonempty κ] {v : κ → TropProjTorus ι}
    {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty) :
    ∃ z ∈ fermatWeberSet v,
      bergmanProj M z ∈ TropProjTorus.mk '' intrinsicInterior ℝ K ∧
      circuitGapTorus M (bergmanProj M z) = fwConeClearance M v K :=
  (fwConeClearance_eq_and_pos_and_attained hE hrk hK hFW).2.2

/-- Safety radius predicate for the Fermat–Weber $M$-ultrametric method. -/
def IsFWSafetyRadius {ι : Type*} (M : Matroid ι) [Fintype ι] (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ (n : ℕ) [NeZero n] (v : Fin n → TropProjTorus ι) (K : Set (ι → ℝ)),
    IsMaximalNestedCone M K →
    (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
    ∀ ε : Fin n → ι → ℝ,
      ∑ j : Fin n, tropNorm (ε j) < s * fwConeClearance M v K →
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty
theorem isFWSafetyRadius_def {ι : Type*} (M : Matroid ι) [Fintype ι] (s : ℝ) :
    IsFWSafetyRadius M s ↔
      0 ≤ s ∧ ∀ (n : ℕ) [NeZero n] (v : Fin n → TropProjTorus ι) (K : Set (ι → ℝ)),
        IsMaximalNestedCone M K →
        (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
        ∀ ε : Fin n → ι → ℝ,
          ∑ j : Fin n, tropNorm (ε j) < s * fwConeClearance M v K →
          (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
            (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty := Iff.rfl

/-- Un-repaired Fermat–Weber safety radius predicate using `fwConeClearanceUnrepaired` over `K`. -/
def IsFWSafetyRadiusUnrepaired {ι : Type*} (M : Matroid ι) [Fintype ι] (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ (n : ℕ) [NeZero n] (v : Fin n → TropProjTorus ι) (K : Set (ι → ℝ)),
    IsMaximalNestedCone M K →
    (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
    ∀ ε : Fin n → ι → ℝ,
      ∑ j : Fin n, tropNorm (ε j) < s * fwConeClearanceUnrepaired M v K →
      (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
        (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty
theorem isFWSafetyRadiusUnrepaired_def {ι : Type*} (M : Matroid ι) [Fintype ι] (s : ℝ) :
    IsFWSafetyRadiusUnrepaired M s ↔
      0 ≤ s ∧ ∀ (n : ℕ) [NeZero n] (v : Fin n → TropProjTorus ι) (K : Set (ι → ℝ)),
        IsMaximalNestedCone M K →
        (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty →
        ∀ ε : Fin n → ι → ℝ,
          ∑ j : Fin n, tropNorm (ε j) < s * fwConeClearanceUnrepaired M v K →
          (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
            (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty := Iff.rfl

theorem isFWSafetyRadius_zero {ι : Type*} (M : Matroid ι) [Fintype ι] :
    IsFWSafetyRadius M 0 := by
  refine ⟨le_rfl, fun n _ _ _ _ _ ε hε ↦ False.elim ?_⟩
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ tropNorm_nonneg (ε j)]

theorem fermatWeberFun_comp_equiv {X α β : Type*} [PseudoMetricSpace X] [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → X) (x : X) : fermatWeberFun (v ∘ e) x = fermatWeberFun v x := by
  rw [fermatWeberFun_def, fermatWeberFun_def, Fintype.card_congr e]
  simp only [Function.comp_apply]; rw [e.sum_comp (fun j ↦ dist x (v j))]
theorem fermatWeberSet_comp_equiv {X α β : Type*} [PseudoMetricSpace X] [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → X) : fermatWeberSet (v ∘ e) = fermatWeberSet v := by
  ext x; simp [fermatWeberSet_def, fermatWeberFun_comp_equiv e v]
theorem fwBergmanSet_comp_equiv {ι α β : Type*} (M : Matroid ι) [Fintype ι] [Fintype α]
    [Fintype β] (e : α ≃ β) (v : β → TropProjTorus ι) :
    fwBergmanSet M (v ∘ e) = fwBergmanSet M v := by
  rw [fwBergmanSet_def, fwBergmanSet_def, fermatWeberSet_comp_equiv e v]
theorem fwConeClearance_comp_equiv {ι α β : Type*} (M : Matroid ι) [Fintype ι] [Fintype α]
    [Fintype β] (e : α ≃ β) (v : β → TropProjTorus ι) (K : Set (ι → ℝ)) :
    fwConeClearance M (v ∘ e) K = fwConeClearance M v K := by
  rw [fwConeClearance_def, fwConeClearance_def, fwBergmanSet_comp_equiv M e v]
theorem fwConeClearanceUnrepaired_comp_equiv {ι α β : Type*} (M : Matroid ι) [Fintype ι]
    [Fintype α] [Fintype β] (e : α ≃ β) (v : β → TropProjTorus ι) (K : Set (ι → ℝ)) :
    fwConeClearanceUnrepaired M (v ∘ e) K = fwConeClearanceUnrepaired M v K := by
  rw [fwConeClearanceUnrepaired_def, fwConeClearanceUnrepaired_def, fwBergmanSet_comp_equiv M e v]

/-- Polymorphic sample transfer for `IsFWSafetyRadius` to any nonempty finite sample index `κ`. -/
theorem IsFWSafetyRadius.apply_fintype {ι : Type*} {M : Matroid ι} [Fintype ι] {s : ℝ}
    (hs : IsFWSafetyRadius M s) {κ : Type*} [Fintype κ] [Nonempty κ]
    (v : κ → TropProjTorus ι) {K : Set (ι → ℝ)} (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty)
    (ε : κ → ι → ℝ) (hε : ∑ j : κ, tropNorm (ε j) < s * fwConeClearance M v K) :
    (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
      (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty := by
  set n := Fintype.card κ; have _ : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : Fin n ≃ κ := (Fintype.equivFin κ).symm
  have hFW' : (fermatWeberSet (v ∘ e) ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty := by
    rwa [fermatWeberSet_comp_equiv e v]
  have hε' : ∑ j : Fin n, tropNorm ((ε ∘ e) j) < s * fwConeClearance M (v ∘ e) K := by
    simp only [Function.comp_apply]
    rwa [e.sum_comp (fun j ↦ tropNorm (ε j)), fwConeClearance_comp_equiv M e v K]
  have hres := hs.2 n (v ∘ e) K hK hFW' (ε ∘ e) hε'
  rwa [show (fun j : Fin n ↦ (v ∘ e) j + TropProjTorus.mk ((ε ∘ e) j)) =
      (fun j : κ ↦ v j + TropProjTorus.mk (ε j)) ∘ e from rfl,
    fwBergmanSet_comp_equiv M e] at hres

/-- For any loopless connected finite matroid `M` on a nonempty ground set `M.E = Set.univ`,
every `s ∈ [0, 1 / 2]` satisfies `IsFWSafetyRadius M s`. -/
theorem isFWSafetyRadius_of_le_half {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 2) :
    IsFWSafetyRadius M s := by
  refine ⟨hs0, fun n _ v K hK hFW ε hε ↦ ?_⟩
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (NeZero.pos n)
  set v' : Fin n → TropProjTorus ι := fun j ↦ v j + TropProjTorus.mk (ε j)
  rcases le_or_gt M.rank 1 with hrk1 | hrk2
  · rw [(isMaximalNestedCone_iff_of_rank_le_one hrk1).1 hK, intrinsicInterior_nestedCone_empty,
      ← bergmanFan_eq_nestedCone_empty_of_rank_le_one hE hrk1, ← bergmanFanTorus_def]
    obtain ⟨y, hy⟩ := fwBergmanSet_nonempty M v'
    exact ⟨y, hy, fwBergmanSet_subset_bergmanFanTorus hE v' hy⟩
  · have hrk : 2 ≤ M.rank := by omega
    have hcl_pos : 0 < fwConeClearance M v K := fwConeClearance_pos hE hrk hK hFW
    obtain ⟨z, hz_fw, hz_int, hz_gap⟩ :=
      exists_mem_fermatWeberSet_bergmanProj_eq_fwConeClearance hE hrk hK hFW
    obtain ⟨z', hz'_fw, hdist_eq⟩ := exists_mem_fermatWeberSet_dist_eq_infDist v' z
    have hfin : Metric.hausdorffEDist (fermatWeberSet v) (fermatWeberSet v') ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (fermatWeberSet_nonempty v) (fermatWeberSet_nonempty v')
        (isCompact_fermatWeberSet v).isBounded (isCompact_fermatWeberSet v').isBounded
    have hd_zz' : dist z z' < fwConeClearance M v K := by
      linarith [hdist_eq ▸ Metric.infDist_le_hausdorffDist_of_mem hz_fw hfin,
        hausdorffDist_fermatWeberSet_le v ε, mul_le_mul_of_nonneg_right hs hcl_pos.le]
    have hd_proj : dist (bergmanProj M z') (bergmanProj M z) <
        circuitGapTorus M (bergmanProj M z) := by
      calc dist (bergmanProj M z') (bergmanProj M z)
        _ ≤ dist z' z := dist_bergmanProj_le_dist M z' z
        _ = dist z z' := dist_comm _ _
        _ < fwConeClearance M v K := hd_zz'
        _ = circuitGapTorus M (bergmanProj M z) := hz_gap.symm
    exact ⟨bergmanProj M z', mem_image_of_mem (bergmanProj M) hz'_fw,
      mem_image_intrinsicInterior_of_dist_lt_circuitGapTorus hE hK hz_int
        (bergmanProj_mem_bergmanFanTorus hE z') hd_proj⟩

/-- The Fermat–Weber $M$-ultrametric method has a safety radius of `1 / 2`. -/
theorem isFWSafetyRadius_half {ι : Type*} [Fintype ι] [Nonempty ι] {M : Matroid ι}
    [M.Loopless] [M.Connected] (hE : M.E = Set.univ) : IsFWSafetyRadius M (1 / 2) :=
  isFWSafetyRadius_of_le_half hE (by norm_num) le_rfl

/-- Polymorphic form of `isFWSafetyRadius_half` over any nonempty finite sample index type `κ`. -/
theorem fwBergmanSet_add_inter_intrinsicInterior_nonempty_of_lt_half {ι : Type*} [Fintype ι]
    [Nonempty ι] {M : Matroid ι} [M.Loopless] [M.Connected] (hE : M.E = Set.univ)
    {κ : Type*} [Fintype κ] [Nonempty κ] (v : κ → TropProjTorus ι) {K : Set (ι → ℝ)}
    (hK : IsMaximalNestedCone M K)
    (hFW : (fermatWeberSet v ∩ (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty)
    (ε : κ → ι → ℝ) (hε : ∑ j : κ, tropNorm (ε j) < (1 / 2) * fwConeClearance M v K) :
    (fwBergmanSet M (fun j ↦ v j + TropProjTorus.mk (ε j)) ∩
      (TropProjTorus.mk '' intrinsicInterior ℝ K)).Nonempty :=
  (isFWSafetyRadius_half hE).apply_fintype v hK hFW ε hε

end FWSafetyRadius

end Papers.arxiv_2505_09584
