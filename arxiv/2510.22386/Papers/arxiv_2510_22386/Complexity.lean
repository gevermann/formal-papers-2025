module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Nivasch, "On the complexity of the
   free space of a translating box in R^3", arXiv:2510.22386, https://arxiv.org/abs/2510.22386.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22386.ComplexityBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.PathConnected

/-!
# Section 2 Free-Space Complexity Reduction (Vertices to Edges and Faces)

This module completes Section 2 (`main.tex:125–136`) of Gabriel Nivasch,
*"On the complexity of the free space of a translating box in R^3"* (`arXiv:2510.22386`):
bounding `freeSpaceEdges B scene`, `freeSpaceFaces B scene`, and `freeSpaceComplexity B scene`
linearly in terms of `(freeSpaceVertices B scene).ncard` (and hence reducing asymptotic complexity
bounds to `TripleContactPlacements B scene`).

## Main results

* `Papers.arxiv_2510_22386.card_freeSpaceEdges_le`:
  Finiteness and linear-in-vertices bound on `freeSpaceEdges B scene`.
* `Papers.arxiv_2510_22386.card_freeSpaceFaces_le`:
  Finiteness and linear-in-edges bound on `freeSpaceFaces B scene`.
* `Papers.arxiv_2510_22386.card_freeSpaceComplexity_le`:
  Section 2 reduction (`main.tex:136`) reducing `freeSpaceComplexity B scene` to
  `TripleContactPlacements B scene`.
-/

namespace Papers.arxiv_2510_22386

open Set Finset Filter Topology

private lemma card_singlyDeg_components_le {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) (hVfin : (freeSpaceVertices B scene).Finite)
    (D : SinglyDegenerateSpec B scene) :
    let S := (freeSpace B.body scene ∩ singlyDegPatch D) \ freeSpaceVertices B scene
    ({E : Set Point3 | ∃ x ∈ S, E = connectedComponentIn S x}).Finite ∧
    ({E : Set Point3 | ∃ x ∈ S, E = connectedComponentIn S x}).ncard ≤
      1 + (freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v}).ncard := by
  classical
  intro S
  let o : Point3 := match D with
    | .vertexEdge p _ eC _ => eC.a - p
    | .edgeVertex eB _ q _ => q - eB.a
  let d : Point3 := match D with
    | .vertexEdge _ _ eC _ => eC.dir
    | .edgeVertex eB _ _ _ => -eB.dir
  have hd_ne : d ≠ 0 := by
    cases D with
    | vertexEdge _ _ eC _ => exact eC.dir_ne_zero
    | edgeVertex eB _ _ _ => exact neg_ne_zero.mpr eB.dir_ne_zero
  let γ : ℝ → Point3 := fun t => o + t • d
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h => by
    have h1 : (t₁ - t₂) • d = 0 := by
      have : t₁ • d = t₂ • d := add_left_cancel h
      rw [sub_smul, this, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hd_ne)
  have hpatch : singlyDegPatch D = γ '' Icc (0 : ℝ) 1 := by
    ext v; cases D with
    | vertexEdge p _ eC _ =>
        simp only [mem_singlyDegPatch_iff, realizesClosedSinglyDeg_vertexEdge,
          ObstacleEdge.toSet_eq_segment, segment_eq_image',
          Set.mem_image, γ, o, d]
        constructor
        · rintro ⟨t, ht, htEq⟩; refine ⟨t, ht, ?_⟩
          calc eC.a - p + t • eC.dir = (eC.a + t • (eC.b - eC.a)) - p := by
                simp only [ObstacleEdge.dir_eq_sub]; abel
            _ = (p + v) - p := by rw [htEq]
            _ = v := by abel
        · rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩
          change eC.a + t • (eC.b - eC.a) = p + (eC.a - p + t • (eC.b - eC.a)); module
    | edgeVertex eB _ q _ =>
        simp only [mem_singlyDegPatch_iff, realizesClosedSinglyDeg_edgeVertex,
          RobotEdge.toSet_eq_segment, segment_eq_image',
          Set.mem_image, γ, o, d]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hbv⟩; refine ⟨t, ht, ?_⟩
          calc q - eB.a + t • (-eB.dir)
              = (eB.a + t • (eB.b - eB.a) + v) - eB.a + t • -(eB.b - eB.a) := by
                rw [hbv]; simp only [RobotEdge.dir_eq_sub]
            _ = v := by module
        · rintro ⟨t, ht, rfl⟩; refine ⟨eB.a + t • eB.dir, ⟨t, ht, rfl⟩, ?_⟩
          change eB.a + t • (eB.b - eB.a) + (q - eB.a + t • -(eB.b - eB.a)) = q; module
  have hstrict : {v | RealizesStrictSinglyDeg D v} = γ '' Ioo (0 : ℝ) 1 := by
    ext v; cases D with
    | vertexEdge p _ eC _ =>
        simp only [realizesStrictSinglyDeg_vertexEdge,
          ObstacleEdge.openSet_eq_openSegment, openSegment_eq_image',
          Set.mem_image, mem_ofPred_eq, γ, o, d]
        constructor
        · rintro ⟨t, ht, htEq⟩; refine ⟨t, ht, ?_⟩
          calc eC.a - p + t • eC.dir = (eC.a + t • (eC.b - eC.a)) - p := by
                simp only [ObstacleEdge.dir_eq_sub]; abel
            _ = (p + v) - p := by rw [htEq]
            _ = v := by abel
        · rintro ⟨t, ht, rfl⟩; refine ⟨t, ht, ?_⟩
          change eC.a + t • (eC.b - eC.a) = p + (eC.a - p + t • (eC.b - eC.a)); module
    | edgeVertex eB _ q _ =>
        simp only [realizesStrictSinglyDeg_edgeVertex,
          RobotEdge.openSet_eq_openSegment, openSegment_eq_image',
          Set.mem_image, mem_ofPred_eq, γ, o, d]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hbv⟩; refine ⟨t, ht, ?_⟩
          calc q - eB.a + t • (-eB.dir)
              = (eB.a + t • (eB.b - eB.a) + v) - eB.a + t • -(eB.b - eB.a) := by
                rw [hbv]; simp only [RobotEdge.dir_eq_sub]
            _ = v := by module
        · rintro ⟨t, ht, rfl⟩; refine ⟨eB.a + t • eB.dir, ⟨t, ht, rfl⟩, ?_⟩
          change eB.a + t • (eB.b - eB.a) + (q - eB.a + t • -(eB.b - eB.a)) = q; module
  have hend_vert : ∀ t : ℝ, (t = 0 ∨ t = 1) → IsFreePlacement B.body scene (γ t) →
      γ t ∈ freeSpaceVertices B scene := by
    intro t ht hfree
    right; refine ⟨hfree, ?_⟩
    cases D with
    | vertexEdge p hp eC heC =>
        rcases Set.mem_iUnion.mp heC with ⟨i, hi⟩
        have hve := (scene.obstacles i).edge_verts_mem eC hi
        rcases ht with rfl | rfl
        · refine ⟨⟨p, hp, eC.a, Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hve.1⟩⟩, ?_⟩
          change p + (eC.a - p + (0 : ℝ) • eC.dir) = eC.a; module
        · refine ⟨⟨p, hp, eC.b, Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hve.2⟩⟩, ?_⟩
          change p + (eC.a - p + (1 : ℝ) • (eC.b - eC.a)) = eC.b; module
    | edgeVertex eB heB q hq =>
        have hve := B.edge_verts_mem eB heB
        rcases ht with rfl | rfl
        · refine ⟨⟨eB.a, hve.1, q, hq⟩, ?_⟩
          change eB.a + (q - eB.a + (0 : ℝ) • -eB.dir) = q; module
        · refine ⟨⟨eB.b, hve.2, q, hq⟩, ?_⟩
          change eB.b + (q - eB.a + (1 : ℝ) • -(eB.b - eB.a)) = q; module
  let F : Set ℝ := γ ⁻¹' freeSpace B.body scene
  let V : Set ℝ := γ ⁻¹' freeSpaceVertices B scene
  let U : Set ℝ := (F ∩ Ioo (0 : ℝ) 1) \ V
  have hS_eq : S = γ '' U := by
    ext v; constructor
    · rintro ⟨⟨hfree, hmem⟩, hnotV⟩
      rw [hpatch] at hmem; rcases hmem with ⟨t, ⟨ht0, ht1⟩, rfl⟩
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht0 fun h => hnotV (hend_vert t (Or.inl h.symm) hfree),
          lt_of_le_of_ne ht1 fun h => hnotV (hend_vert t (Or.inr h) hfree)⟩
      exact ⟨t, ⟨⟨hfree, ht_oo⟩, hnotV⟩, rfl⟩
    · rintro ⟨t, ⟨⟨hfree, htoo⟩, hnotV⟩, rfl⟩
      exact ⟨⟨hfree, hpatch ▸ ⟨t, Ioo_subset_Icc_self htoo, rfl⟩⟩, hnotV⟩
  have hF_closed : IsClosed F := (isClosed_freeSpace B.body scene).preimage hγ_cont
  have hV_fin : V.Finite := hVfin.preimage hγ_inj.injOn
  have hU_open : IsOpen U := by
    rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
    intro seq t₀ hseq htend
    by_contra htU
    rw [Set.mem_compl_iff, not_not] at htU
    have htoo : t₀ ∈ Ioo (0 : ℝ) 1 := htU.1.2
    have hnotV : γ t₀ ∉ freeSpaceVertices B scene := htU.2
    have hV_ev : ∀ᶠ n in atTop, seq n ∉ V := by
      have hopenVc : IsOpen Vᶜ := hV_fin.isClosed.isOpen_compl
      exact htend.eventually (hopenVc.mem_nhds hnotV)
    have hI_ev : ∀ᶠ n in atTop, seq n ∈ Ioo (0 : ℝ) 1 :=
      htend.eventually (isOpen_Ioo.mem_nhds htoo)
    have hbad_ev : ∀ᶠ n in atTop, ¬ IsFreePlacement B.body scene (γ (seq n)) := by
      filter_upwards [hV_ev, hI_ev] with n hnV hnI
      intro hfree
      exact hseq n ⟨⟨hfree, hnI⟩, hnV⟩
    rcases Filter.eventually_atTop.mp hbad_ev with ⟨N, hN⟩
    let u : ℕ → Point3 := fun n => γ (seq (n + N))
    have hu_tend : Tendsto u atTop (nhds (γ t₀)) :=
      (hγ_cont.tendsto t₀).comp (htend.comp (tendsto_add_atTop_nat N))
    rcases exists_contact_of_tendsto_nonFree hgp htU.1.1 hu_tend (fun n => hN (n + N) (by omega))
      with ⟨φ, hφ, ⟨⟨D2, hD2⟩, _⟩ | ⟨D', hD', hnot_line⟩ | ⟨O, hO, _⟩⟩
    · exact hnotV (Or.inr ⟨htU.1.1, D2, hD2⟩)
    · by_cases hDeq : D' = D
      · subst hDeq
        apply hnot_line
        have hsign : ∃ c : ℝ, d = c • singlyDegDir D' := by
          cases D' with
          | vertexEdge _ _ _ _ => exact ⟨1, by simp [d]⟩
          | edgeVertex _ _ _ _ => exact ⟨-1, by simp [d]⟩
        rcases hsign with ⟨c, hc⟩
        refine ⟨fun n => c * (seq (φ n + N) - t₀), ?_, fun n => ?_⟩
        · have hsub : Tendsto (fun n => seq (φ n + N) - t₀) atTop (nhds 0) := by
            have h1 := (htend.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)).sub
              (tendsto_const_nhds (x := t₀))
            simpa using h1
          simpa using hsub.const_mul c
        · change o + seq (φ n + N) • d - (o + t₀ • d) =
            (c * (seq (φ n + N) - t₀)) • singlyDegDir D'
          rw [mul_comm c, mul_smul, ← hc]; module
      · have hst : RealizesStrictSinglyDeg D (γ t₀) := by
          change γ t₀ ∈ {v | RealizesStrictSinglyDeg D v}
          rw [hstrict]; exact ⟨t₀, htoo, rfl⟩
        exact hgp.no_two_distinct_singly_deg D D' (Ne.symm hDeq) (γ t₀) htU.1.1 hst hD'
    · have hpt : RealizesClosedSinglyDeg D (γ t₀) := by
        change γ t₀ ∈ singlyDegPatch D
        rw [hpatch]; exact ⟨t₀, Ioo_subset_Icc_self htoo, rfl⟩
      exact hnotV (Or.inl (Or.inr ⟨htU.1.1, D, O, hpt, hO⟩))
  have h1D := card_components_open_diff_finite_Ioo hF_closed hV_fin hU_open
  let CompsU : Set (Set ℝ) := {C | ∃ t ∈ U, C = connectedComponentIn U t}
  let CompsS : Set (Set Point3) := {E | ∃ x ∈ S, E = connectedComponentIn S x}
  have himg_eq : CompsS = (Set.image γ) '' CompsU := by
    ext E; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hS_eq] at hx ⊢
      rcases hx with ⟨t, ht, rfl⟩
      exact ⟨connectedComponentIn U t, ⟨t, ht, rfl⟩,
        (connectedComponentIn_image_line hd_ne U ht).symm⟩
    · rintro ⟨C, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨γ t, hS_eq ▸ ⟨t, ht, rfl⟩, ?_⟩
      rw [hS_eq, connectedComponentIn_image_line hd_ne U ht]
  have hV_eq : V ∩ Ioo (0 : ℝ) 1 =
      γ ⁻¹' (freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v}) := by
    ext t; simp only [V, Set.mem_inter_iff, Set.mem_preimage, hstrict, Set.mem_image]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, t, h2, rfl⟩,
      fun ⟨h1, t', h2, heq⟩ => ⟨h1, hγ_inj heq ▸ h2⟩⟩
  have hV_card_le : (V ∩ Ioo (0 : ℝ) 1).ncard ≤
      (freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v}).ncard := by
    rw [hV_eq]
    have himg : γ '' (γ ⁻¹' (freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v})) ⊆
        freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v} :=
      Set.image_preimage_subset _ _
    rw [← Set.ncard_image_of_injective _ hγ_inj]
    exact Set.ncard_le_ncard himg (hVfin.inter_of_left _)
  change CompsS.Finite ∧ CompsS.ncard ≤ _
  rw [himg_eq]
  refine ⟨h1D.1.image _, (Set.ncard_image_le h1D.1).trans (h1D.2.trans (by omega))⟩

private lemma card_doubleGeneric_components_le {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) (hfaces_ne : B.faces.Nonempty)
    (hpar_faces : ∀ F₁ ∈ B.faces, ∀ F₂ ∈ B.faces, F₁ ≠ F₂ → AreParallel3 F₁.normal F₂.normal →
      Disjoint F₁.toSet F₂.toSet)
    (hVfin : (freeSpaceVertices B scene).Finite)
    (O₁ O₂ : GenericContactSpec B scene) (hne : O₁ ≠ O₂) :
    let J := {v : Point3 | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v}
    let S := (freeSpace B.body scene ∩ J) \ freeSpaceVertices B scene
    ({E : Set Point3 | ∃ x ∈ S, E = connectedComponentIn S x}).Finite ∧
    ({E : Set Point3 | ∃ x ∈ S, E = connectedComponentIn S x}).ncard ≤
      1 + (freeSpaceVertices B scene ∩ J).ncard := by
  classical
  intro J S
  by_cases hJne : J.Nonempty
  · rcases hJne with ⟨v₀, hv₀⟩
    set n₁ := contactNormal O₁
    set n₂ := contactNormal O₂
    set d := cross3 n₁ n₂
    have hd_ne : d ≠ 0 := contactNormals_nonparallel hgp hfaces_ne hpar_faces hne
      hv₀.1.toClosed hv₀.2.toClosed
    let γ : ℝ → Point3 := fun t => v₀ + t • d
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_inj : Function.Injective γ := fun t₁ t₂ h => by
      have h1 : (t₁ - t₂) • d = 0 := by
        have : t₁ • d = t₂ • d := add_left_cancel h
        rw [sub_smul, this, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hd_ne)
    have hdn1 : inner ℝ n₁ d = 0 := by rw [real_inner_comm]; exact inner_cross3_left _ _
    have hdn2 : inner ℝ n₂ d = 0 := by rw [real_inner_comm]; exact inner_cross3_right _ _
    have hγ_pl1 : ∀ t, inner ℝ n₁ (γ t) = contactOffset O₁ := fun t => by
      simp only [γ, inner_add_right, inner_smul_right, hdn1, mul_zero, add_zero]
      exact realizesClosedContact_mem_plane hv₀.1.toClosed
    have hγ_pl2 : ∀ t, inner ℝ n₂ (γ t) = contactOffset O₂ := fun t => by
      simp only [γ, inner_add_right, inner_smul_right, hdn2, mul_zero, add_zero]
      exact realizesClosedContact_mem_plane hv₀.2.toClosed
    have hJ_on_line : ∀ v ∈ J, ∃ t : ℝ, γ t = v := fun v hv => by
      have h1 : inner ℝ n₁ (v - v₀) = 0 := by
        rw [inner_sub_right, realizesClosedContact_mem_plane hv.1.toClosed,
          realizesClosedContact_mem_plane hv₀.1.toClosed, sub_self]
      have h2 : inner ℝ n₂ (v - v₀) = 0 := by
        rw [inner_sub_right, realizesClosedContact_mem_plane hv.2.toClosed,
          realizesClosedContact_mem_plane hv₀.2.toClosed, sub_self]
      have hcr : cross3 (v - v₀) d = 0 := by
        rw [show d = cross3 n₁ n₂ from rfl, cross3_triple_right,
          real_inner_comm n₂ (v - v₀), h2, real_inner_comm n₁ (v - v₀), h1]; simp
      have hsm := eq_smul_of_cross3_eq_zero hd_ne hcr
      refine ⟨inner ℝ (v - v₀) d / ‖d‖ ^ 2, ?_⟩
      simp only [γ, ← hsm]; abel
    let I : Set ℝ := γ ⁻¹' J
    have hI_ne : I.Nonempty := ⟨0, by simpa [I, γ] using hv₀⟩
    obtain ⟨hcvx1, ⟨R₁, hR₁⟩, hopen1⟩ := realizesStrictContact_props hgp O₁
    obtain ⟨hcvx2, _, hopen2⟩ := realizesStrictContact_props hgp O₂
    have hI_cvx : Convex ℝ I := by
      intro t₁ ht₁ t₂ ht₂ a b ha hb hab
      have hlin : γ (a * t₁ + b * t₂) = a • γ t₁ + b • γ t₂ := by
        have := congrArg (· • v₀) hab; rw [one_smul, add_smul] at this
        change v₀ + (a * t₁ + b * t₂) • d = a • (v₀ + t₁ • d) + b • (v₀ + t₂ • d)
        calc v₀ + (a * t₁ + b * t₂) • d
            = (a • v₀ + b • v₀) + (a * t₁ + b * t₂) • d := by rw [this]
          _ = a • (v₀ + t₁ • d) + b • (v₀ + t₂ • d) := by module
      change γ (a * t₁ + b * t₂) ∈ J
      rw [hlin]
      exact ⟨hcvx1 ht₁.1 ht₂.1 ha hb hab, hcvx2 ht₁.2 ht₂.2 ha hb hab⟩
    have hI_open : IsOpen I := by
      rw [Metric.isOpen_iff]
      intro t ht
      rcases hopen1 (γ t) ht.1 with ⟨ε₁, hε₁, hb₁⟩
      rcases hopen2 (γ t) ht.2 with ⟨ε₂, hε₂, hb₂⟩
      have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      refine ⟨min ε₁ ε₂ / ‖d‖, by positivity, fun s hs => ?_⟩
      have hdist : ‖γ s - γ t‖ < min ε₁ ε₂ := by
        rw [show γ s - γ t = (s - t) • d by simp only [γ]; module, norm_smul, Real.norm_eq_abs]
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have h1 : |s - t| * ‖d‖ < (min ε₁ ε₂ / ‖d‖) * ‖d‖ := mul_lt_mul_of_pos_right hs hdpos
        rwa [div_mul_cancel₀ _ hdpos.ne'] at h1
      exact ⟨hb₁ (γ s) (hγ_pl1 s) (lt_of_lt_of_le hdist (min_le_left _ _)),
        hb₂ (γ s) (hγ_pl2 s) (lt_of_lt_of_le hdist (min_le_right _ _))⟩
    have hI_bdd : BddBelow I ∧ BddAbove I := by
      have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
      let Bnd : ℝ := (R₁ + ‖v₀‖) / ‖d‖
      have habs : ∀ t ∈ I, |t| ≤ Bnd := fun t ht => by
        have h1 : ‖γ t‖ ≤ R₁ := hR₁ (γ t) ht.1
        have h2 : |t| * ‖d‖ ≤ R₁ + ‖v₀‖ := by
          calc |t| * ‖d‖ = ‖t • d‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ = ‖γ t - v₀‖ := by congr 1; simp only [γ]; abel
            _ ≤ ‖γ t‖ + ‖v₀‖ := norm_sub_le _ _
            _ ≤ R₁ + ‖v₀‖ := by linarith
        exact (le_div_iff₀ hdpos).mpr h2
      exact ⟨⟨-Bnd, fun t ht => (abs_le.mp (habs t ht)).1⟩,
        ⟨Bnd, fun t ht => (abs_le.mp (habs t ht)).2⟩⟩
    set a := sInf I
    set b := sSup I
    have hI_eq : I = Ioo a b := by
      ext t; constructor
      · intro ht
        rcases Metric.isOpen_iff.mp hI_open t ht with ⟨δ, hδ, hball⟩
        have hm : t - δ / 2 ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show t - δ / 2 - t = -(δ / 2) by ring, abs_neg,
            abs_of_pos (half_pos hδ)]; linarith)
        have hp : t + δ / 2 ∈ I := hball (by
          rw [Metric.mem_ball, Real.dist_eq, show t + δ / 2 - t = δ / 2 by ring,
            abs_of_pos (half_pos hδ)]; linarith)
        exact ⟨lt_of_le_of_lt (csInf_le hI_bdd.1 hm) (by linarith),
          lt_of_lt_of_le (by linarith) (le_csSup hI_bdd.2 hp)⟩
      · rintro ⟨ha, hb⟩
        rcases exists_lt_of_csInf_lt hI_ne ha with ⟨t₁, ht₁, ht₁t⟩
        rcases exists_lt_of_lt_csSup hI_ne hb with ⟨t₂, ht₂, htt₂⟩
        exact hI_cvx.ordConnected.out ht₁ ht₂ ⟨ht₁t.le, htt₂.le⟩
    let F : Set ℝ := γ ⁻¹' freeSpace B.body scene
    let V : Set ℝ := γ ⁻¹' freeSpaceVertices B scene
    let U : Set ℝ := (F ∩ Ioo a b) \ V
    have hS_eq : S = γ '' U := by
      ext v; constructor
      · rintro ⟨⟨hfree, hvJ⟩, hnotV⟩
        rcases hJ_on_line v hvJ with ⟨t, rfl⟩
        have htI : t ∈ Ioo a b := (Set.ext_iff.mp hI_eq t).mp hvJ
        exact ⟨t, ⟨⟨hfree, htI⟩, hnotV⟩, rfl⟩
      · rintro ⟨t, ⟨⟨hfree, htI⟩, hnotV⟩, rfl⟩
        exact ⟨⟨hfree, (Set.ext_iff.mp hI_eq t).mpr htI⟩, hnotV⟩
    have hF_closed : IsClosed F := (isClosed_freeSpace B.body scene).preimage hγ_cont
    have hV_fin : V.Finite := hVfin.preimage hγ_inj.injOn
    have hU_open : IsOpen U := by
      rw [← isClosed_compl_iff, ← isSeqClosed_iff_isClosed]
      intro seq t₀ hseq htend
      by_contra htU
      rw [Set.mem_compl_iff, not_not] at htU
      have htoo : t₀ ∈ Ioo a b := htU.1.2
      have hnotV : γ t₀ ∉ freeSpaceVertices B scene := htU.2
      have hV_ev : ∀ᶠ n in atTop, seq n ∉ V :=
        htend.eventually (hV_fin.isClosed.isOpen_compl.mem_nhds hnotV)
      have hI_ev : ∀ᶠ n in atTop, seq n ∈ Ioo a b :=
        htend.eventually (isOpen_Ioo.mem_nhds htoo)
      have hbad_ev : ∀ᶠ n in atTop, ¬ IsFreePlacement B.body scene (γ (seq n)) := by
        filter_upwards [hV_ev, hI_ev] with n hnV hnI
        intro hfree; exact hseq n ⟨⟨hfree, hnI⟩, hnV⟩
      rcases Filter.eventually_atTop.mp hbad_ev with ⟨N, hN⟩
      let u : ℕ → Point3 := fun n => γ (seq (n + N))
      have hu_tend : Tendsto u atTop (nhds (γ t₀)) :=
        (hγ_cont.tendsto t₀).comp (htend.comp (tendsto_add_atTop_nat N))
      have htJ : γ t₀ ∈ J := (Set.ext_iff.mp hI_eq t₀).mpr htoo
      rcases exists_contact_of_tendsto_nonFree hgp htU.1.1 hu_tend (fun n => hN (n + N) (by omega))
        with ⟨φ, _, ⟨⟨D2, hD2⟩, _⟩ | ⟨D, hD, _⟩ | ⟨O₃, hO₃, hnot_pl⟩⟩
      · exact hnotV (Or.inr ⟨htU.1.1, D2, hD2⟩)
      · exact hnotV (Or.inl (Or.inr ⟨htU.1.1, D, O₁, hD.toClosed, htJ.1⟩))
      · by_cases h31 : O₃ = O₁
        · subst h31; apply hnot_pl; intro n
          rw [inner_sub_right, hγ_pl1, hγ_pl1, sub_self]
        · by_cases h32 : O₃ = O₂
          · subst h32; apply hnot_pl; intro n
            rw [inner_sub_right, hγ_pl2, hγ_pl2, sub_self]
          · exact hnotV (Or.inl (Or.inl ⟨htU.1.1, O₁, O₂, O₃, hne, Ne.symm h31, Ne.symm h32,
              htJ.1, htJ.2, hO₃⟩))
    have h1D := card_components_open_diff_finite_Ioo hF_closed hV_fin hU_open
    let CompsU : Set (Set ℝ) := {C | ∃ t ∈ U, C = connectedComponentIn U t}
    let CompsS : Set (Set Point3) := {E | ∃ x ∈ S, E = connectedComponentIn S x}
    have himg_eq : CompsS = (Set.image γ) '' CompsU := by
      ext E; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [hS_eq] at hx ⊢
        rcases hx with ⟨t, ht, rfl⟩
        exact ⟨connectedComponentIn U t, ⟨t, ht, rfl⟩,
          (connectedComponentIn_image_line hd_ne U ht).symm⟩
      · rintro ⟨C, ⟨t, ht, rfl⟩, rfl⟩
        refine ⟨γ t, hS_eq ▸ ⟨t, ht, rfl⟩, ?_⟩
        rw [hS_eq, connectedComponentIn_image_line hd_ne U ht]
    have hV_eq : V ∩ Ioo a b = γ ⁻¹' (freeSpaceVertices B scene ∩ J) := by
      ext t; simp only [V, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (Set.ext_iff.mp hI_eq t).mpr h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, (Set.ext_iff.mp hI_eq t).mp h2⟩⟩
    have hV_card_le : (V ∩ Ioo a b).ncard ≤ (freeSpaceVertices B scene ∩ J).ncard := by
      rw [hV_eq]
      rw [← Set.ncard_image_of_injective _ hγ_inj]
      exact Set.ncard_le_ncard (Set.image_preimage_subset _ _) (hVfin.inter_of_left _)
    change CompsS.Finite ∧ CompsS.ncard ≤ _
    rw [himg_eq]
    refine ⟨h1D.1.image _, (Set.ncard_image_le h1D.1).trans (h1D.2.trans (by omega))⟩
  · have hSemp : S = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]; rintro ⟨⟨_, hxJ⟩, _⟩
      exact hJne ⟨x, hxJ⟩
    have hCemp : {E : Set Point3 | ∃ x ∈ S, E = connectedComponentIn S x} = ∅ := by
      ext E; simp [hSemp]
    rw [hCemp]; simp

private lemma finite_singlyDegSpec (B : ConvexPolyhedralRobot) (scene : ObstacleScene) :
    (Set.univ : Set (SinglyDegenerateSpec B scene)).Finite ∧
    (Set.univ : Set (SinglyDegenerateSpec B scene)).ncard ≤
      B.vertices.card * scene.edgeCount + B.edges.card * scene.vertexCount := by
  classical
  let hV := scene.finite_allVertices
  let hE := scene.finite_allEdges
  let fVE : (Point3 × ObstacleEdge) → Option (SinglyDegenerateSpec B scene) := fun x =>
    if h : x.1 ∈ B.vertices ∧ x.2 ∈ scene.allEdges then some (.vertexEdge x.1 h.1 x.2 h.2) else none
  let fEV : (RobotEdge × Point3) → Option (SinglyDegenerateSpec B scene) := fun x =>
    if h : x.1 ∈ B.edges ∧ x.2 ∈ scene.allVertices then some (.edgeVertex x.1 h.1 x.2 h.2) else none
  let S_opt : Finset (Option (SinglyDegenerateSpec B scene)) :=
    (B.vertices ×ˢ hE.toFinset).image fVE ∪ (B.edges ×ˢ hV.toFinset).image fEV
  let S_fin : Finset (SinglyDegenerateSpec B scene) := S_opt.biUnion Option.toFinset
  have hmem : ∀ D : SinglyDegenerateSpec B scene, D ∈ S_fin := fun D => by
    rw [Finset.mem_biUnion]
    refine ⟨some D, ?_, by simp⟩
    cases D with
    | vertexEdge p hp eC heC =>
        exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨(p, eC), Finset.mem_product.mpr ⟨hp, hE.mem_toFinset.mpr heC⟩, by simp [fVE, hp, heC]⟩)
    | edgeVertex eB heB q hq =>
        exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨(eB, q), Finset.mem_product.mpr ⟨heB, hV.mem_toFinset.mpr hq⟩, by simp [fEV, heB, hq]⟩)
  have huniv : (Set.univ : Set (SinglyDegenerateSpec B scene)) = (S_fin : Set _) := by
    ext D; simp [hmem D]
  rw [huniv, Set.ncard_coe_finset]
  refine ⟨S_fin.finite_toSet, ?_⟩
  have h1 : S_fin.card ≤ S_opt.card := by
    calc S_fin.card ≤ ∑ o ∈ S_opt, o.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _o ∈ S_opt, 1 := Finset.sum_le_sum fun o _ => by cases o <;> simp
      _ = S_opt.card := by simp
  have h2 : S_opt.card ≤ B.vertices.card * scene.edgeCount + B.edges.card * scene.vertexCount := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · rw [ObstacleScene.edgeCount_eq_ncard, Set.ncard_eq_toFinset_card _ hE]
      exact Finset.card_image_le.trans (by rw [Finset.card_product])
    · rw [ObstacleScene.vertexCount_eq_ncard, Set.ncard_eq_toFinset_card _ hV]
      exact Finset.card_image_le.trans (by rw [Finset.card_product])
  exact h1.trans h2

private lemma ncard_biUnion_sum_le {α ι : Type*} (I : Finset ι) (F : ι → Set α)
    (hfin : ∀ i ∈ I, (F i).Finite) :
    (⋃ i ∈ (I : Set ι), F i).Finite ∧
    (⋃ i ∈ (I : Set ι), F i).ncard ≤ ∑ i ∈ I, (F i).ncard := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfa := hfin a (Finset.mem_insert_self a s)
      have hih := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
      have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), F i) =
          F a ∪ ⋃ i ∈ (s : Set ι), F i := by ext x; simp
      rw [hEq, Finset.sum_insert ha]
      exact ⟨hfa.union hih.1, (Set.ncard_union_le _ _).trans (Nat.add_le_add_left hih.2 _)⟩

private lemma realize_closed_not_strict_singlyDeg
    {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    {O : GenericContactSpec B scene} {y : Point3}
    (hclosed : RealizesClosedContact O y) (hnot_strict : ¬ RealizesStrictContact O y) :
    ∃ D : SinglyDegenerateSpec B scene, RealizesClosedSinglyDeg D y := by
  cases O with
  | vertex p hp T hT =>
      rcases Set.mem_iUnion.mp hT with ⟨i, hi⟩
      rcases Set.mem_iUnion₂.mp ((scene.obstacles i).face_edges_mem T hi ⟨hclosed, hnot_strict⟩)
        with ⟨eC, heC, hyeC⟩
      exact ⟨.vertexEdge p hp eC (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr heC⟩), hyeC⟩
  | edge eB heB eC heC =>
      rcases hclosed with ⟨x, ⟨b, hb, hbv⟩, hxC⟩
      by_cases hbo : b ∈ eB.openSet
      · by_cases hxo : x ∈ eC.openSet
        · exact absurd ⟨x, ⟨b, hbo, hbv⟩, hxo⟩ hnot_strict
        · rcases Set.mem_iUnion.mp heC with ⟨i, hi⟩
          have hve := (scene.obstacles i).edge_verts_mem eC hi
          rcases not_mem_openSet_implies_endpoints_obs eC hxC hxo with rfl | rfl
          · exact ⟨.edgeVertex eB heB eC.a (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hve.1⟩),
              ⟨b, hb, hbv⟩⟩
          · exact ⟨.edgeVertex eB heB eC.b (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hve.2⟩),
              ⟨b, hb, hbv⟩⟩
      · have hve := B.edge_verts_mem eB heB
        rcases not_mem_openSet_implies_endpoints_rob eB hb hbo with rfl | rfl
        · exact ⟨.vertexEdge eB.a hve.1 eC heC, by
            dsimp only at hbv; change eB.a + y ∈ eC.toSet; rw [hbv]; exact hxC⟩
        · exact ⟨.vertexEdge eB.b hve.2 eC heC, by
            dsimp only at hbv; change eB.b + y ∈ eC.toSet; rw [hbv]; exact hxC⟩
  | face F hF q hq =>
      rcases hclosed with ⟨f, hf, hfv⟩
      have hfnot : f ∉ F.relint := fun h => hnot_strict ⟨f, h, hfv⟩
      rcases Set.mem_iUnion₂.mp (B.face_frontier_subset_edges F hF ⟨hf, hfnot⟩) with ⟨eB, heB, hfeB⟩
      exact ⟨.edgeVertex eB heB q hq, ⟨f, hfeB, hfv⟩⟩

private lemma isOpen_in_plane_faceStratum {B : ConvexPolyhedralRobot} {scene : ObstacleScene}
    (hgp : InGeneralPosition B scene) (O : GenericContactSpec B scene) :
    let BndSet := (⋃ (O' : GenericContactSpec B scene) (_ : O' ≠ O), contactPatch O') ∪
      (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D)
    let S := (freeSpace B.body scene ∩ {v | RealizesStrictContact O v}) \ BndSet
    ∀ v ∈ S, ∃ ε > 0, ∀ w : Point3,
      inner ℝ (contactNormal O) w = contactOffset O → ‖w - v‖ < ε → w ∈ S := by
  intro BndSet S v hv
  have hBnd_closed : IsClosed BndSet := by
    have h1 : IsClosed (⋃ (O' : GenericContactSpec B scene) (_ : O' ≠ O), contactPatch O') := by
      have hfin := finite_genericContactSpec B scene
      have hEq : (⋃ (O' : GenericContactSpec B scene) (_ : O' ≠ O), contactPatch O') =
          ⋃ O' ∈ {O' : GenericContactSpec B scene | O' ≠ O}, contactPatch O' := by ext x; simp
      rw [hEq]
      exact (hfin.subset (Set.subset_univ _)).isClosed_biUnion fun O' _ => isClosed_contactPatch O'
    have h2 : IsClosed (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D) := by
      have hfin := (finite_singlyDegSpec B scene).1
      have hEq : (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D) =
          ⋃ D ∈ (Set.univ : Set (SinglyDegenerateSpec B scene)), singlyDegPatch D := by ext x; simp
      rw [hEq]
      exact hfin.isClosed_biUnion fun D _ => isClosed_singlyDegPatch D
    exact h1.union h2
  rcases (realizesStrictContact_props hgp O).2.2 v hv.1.2 with ⟨ε₁, hε₁, hUball⟩
  rcases Metric.isOpen_iff.mp hBnd_closed.isOpen_compl v hv.2 with ⟨ε₂, hε₂, hBndball⟩
  by_contra hno; push Not at hno
  have hex : ∀ n : ℕ, ∃ w : Point3, inner ℝ (contactNormal O) w = contactOffset O ∧
      ‖w - v‖ < min ε₁ ε₂ / ((n : ℝ) + 1) ∧ w ∉ S := fun n =>
    hno (min ε₁ ε₂ / ((n : ℝ) + 1)) (by positivity)
  choose u hu_pl hu_dist hu_notS using hex
  have hu_tend : Tendsto u atTop (nhds v) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (min ε₁ ε₂ / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have h1 : min ε₁ ε₂ / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hden]
      have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h2 := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact lt_trans (hu_dist n) h1
  have hu_notfree : ∀ n, ¬ IsFreePlacement B.body scene (u n) := by
    intro n hfree
    have hlt : ‖u n - v‖ < min ε₁ ε₂ := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : min ε₁ ε₂ / ((n : ℝ) + 1) ≤ min ε₁ ε₂ := div_le_self (le_min hε₁.le hε₂.le) h1
      exact lt_of_lt_of_le (hu_dist n) h2
    have hU : RealizesStrictContact O (u n) :=
      hUball (u n) (hu_pl n) (lt_of_lt_of_le hlt (min_le_left _ _))
    have hnotBnd : u n ∉ BndSet := hBndball (by
      rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le hlt (min_le_right _ _))
    exact hu_notS n ⟨⟨hfree, hU⟩, hnotBnd⟩
  rcases exists_contact_of_tendsto_nonFree hgp hv.1.1 hu_tend hu_notfree with
    ⟨φ, _, ⟨_, ⟨D₁, hD₁⟩⟩ | ⟨D, hD, _⟩ | ⟨O', hO', hnot_pl⟩⟩
  · exact hv.2 (Or.inr (Set.mem_iUnion.mpr ⟨D₁, hD₁⟩))
  · exact hv.2 (Or.inr (Set.mem_iUnion.mpr ⟨D, hD.toClosed⟩))
  · by_cases hOeq : O' = O
    · subst hOeq; apply hnot_pl; intro n
      rw [inner_sub_right, hu_pl (φ n), realizesClosedContact_mem_plane hv.1.2.toClosed, sub_self]
    · exact hv.2 (Or.inl (Set.mem_iUnion₂.mpr ⟨O', hOeq, hO'.toClosed⟩))

public section

/-- **Free-Space Edges Bound** (`main.tex:127, 136`): under standing general position, the set of
1D free-space edges `freeSpaceEdges B scene` is finite and bounded linearly in terms of
`(freeSpaceVertices B scene).ncard` plus quadratic contact-specification counts. -/
theorem card_freeSpaceEdges_le (B : ConvexPolyhedralRobot) (scene : ObstacleScene)
    (hgp : InGeneralPosition B scene) (hfaces_ne : B.faces.Nonempty)
    (hpar_faces : ∀ F₁ ∈ B.faces, ∀ F₂ ∈ B.faces, F₁ ≠ F₂ → AreParallel3 F₁.normal F₂.normal →
      Disjoint F₁.toSet F₂.toSet)
    (hVfin : (freeSpaceVertices B scene).Finite) :
    let S_sing := B.vertices.card * scene.edgeCount + B.edges.card * scene.vertexCount
    let G := B.vertices.card * scene.faceCount + B.edges.card * scene.edgeCount +
      B.faces.card * scene.vertexCount
    (freeSpaceEdges B scene).Finite ∧
    (freeSpaceEdges B scene).ncard ≤ S_sing + G ^ 2 + 7 * (freeSpaceVertices B scene).ncard := by
  classical
  intro S_sing G
  have hSD_fin := (finite_singlyDegSpec B scene).1
  have hSD_card := (finite_singlyDegSpec B scene).2
  have hG_fin := finite_genericContactSpec B scene
  have hG_card := card_genericContactSpec_le B scene
  let SingFin : Finset (SinglyDegenerateSpec B scene) := hSD_fin.toFinset
  let GenFin : Finset (GenericContactSpec B scene) := hG_fin.toFinset
  have hSing_card : SingFin.card ≤ S_sing := by
    rwa [← Set.ncard_eq_toFinset_card _ hSD_fin]
  have hGen_card : GenFin.card ≤ G := by
    rwa [← Set.ncard_eq_toFinset_card _ hG_fin]
  -- Part 1: Singly-degenerate edges.
  let EdgeSing (D : SinglyDegenerateSpec B scene) : Set (Set Point3) :=
    {E | ∃ x ∈ (freeSpace B.body scene ∩ singlyDegPatch D) \ freeSpaceVertices B scene,
      E = connectedComponentIn
        ((freeSpace B.body scene ∩ singlyDegPatch D) \ freeSpaceVertices B scene) x}
  let AllSing := ⋃ D ∈ (SingFin : Set _), EdgeSing D
  have hSingU := ncard_biUnion_sum_le SingFin EdgeSing
    (fun D _ => (card_singlyDeg_components_le hgp hVfin D).1)
  -- Sum of `(freeSpaceVertices ∩ strict(D)).ncard` over `D ∈ SingFin` is `≤ V.ncard`.
  have hSingV_sum :
      ∑ D ∈ SingFin, (freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v}).ncard ≤
        (freeSpaceVertices B scene).ncard := by
    let Vfin := hVfin.toFinset
    rw [Set.ncard_eq_toFinset_card _ hVfin]
    have hterm : ∀ D ∈ SingFin,
        (freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v}).ncard =
          (Vfin.filter fun v => RealizesStrictSinglyDeg D v).card := fun D _ => by
      have hEq : freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v} =
          ((Vfin.filter fun v => RealizesStrictSinglyDeg D v) : Set Point3) := by
        ext v; simp [Vfin, hVfin.mem_toFinset]
      rw [hEq, Set.ncard_coe_finset]
    rw [Finset.sum_congr rfl hterm]
    calc ∑ D ∈ SingFin, (Vfin.filter fun v => RealizesStrictSinglyDeg D v).card
        = ∑ D ∈ SingFin, ∑ v ∈ Vfin, if RealizesStrictSinglyDeg D v then 1 else 0 := by
            refine Finset.sum_congr rfl fun D _ => by rw [Finset.card_filter]
      _ = ∑ v ∈ Vfin, ∑ D ∈ SingFin, if RealizesStrictSinglyDeg D v then 1 else 0 :=
            Finset.sum_comm
      _ ≤ ∑ _v ∈ Vfin, 1 := by
            refine Finset.sum_le_sum fun v hv => ?_
            rw [← Finset.card_filter]
            refine Finset.card_le_one.mpr fun D₁ hD₁ D₂ hD₂ => ?_
            by_contra hne
            have hvfree : IsFreePlacement B.body scene v := by
              have hvm := hVfin.mem_toFinset.mp hv
              rcases hvm with (h1 | h2) | h3
              · exact h1.1
              · exact h2.1
              · exact h3.1
            exact hgp.no_two_distinct_singly_deg D₁ D₂ hne v hvfree
              (Finset.mem_filter.mp hD₁).2 (Finset.mem_filter.mp hD₂).2
      _ = Vfin.card := by simp
  have hAllSing_le : AllSing.ncard ≤ S_sing + (freeSpaceVertices B scene).ncard := by
    have hsum1 : ∑ D ∈ SingFin, (EdgeSing D).ncard ≤
        ∑ D ∈ SingFin,
          (1 + (freeSpaceVertices B scene ∩ {v | RealizesStrictSinglyDeg D v}).ncard) :=
      Finset.sum_le_sum fun D _ => (card_singlyDeg_components_le hgp hVfin D).2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    exact hSingU.2.trans (hsum1.trans (Nat.add_le_add hSing_card hSingV_sum))
  -- Part 2: Double-generic edges.
  let Pairs : Finset (GenericContactSpec B scene × GenericContactSpec B scene) :=
    (GenFin ×ˢ GenFin).filter fun p => p.1 ≠ p.2
  let EdgePair (p : GenericContactSpec B scene × GenericContactSpec B scene) : Set (Set Point3) :=
    let J := {v : Point3 | RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v}
    let S := (freeSpace B.body scene ∩ J) \ freeSpaceVertices B scene
    {E | ∃ x ∈ S, E = connectedComponentIn S x}
  let AllPair := ⋃ p ∈ (Pairs : Set _), EdgePair p
  have hPairU := ncard_biUnion_sum_le Pairs EdgePair (fun p hp =>
    (card_doubleGeneric_components_le hgp hfaces_ne hpar_faces hVfin p.1 p.2
      (Finset.mem_filter.mp hp).2).1)
  have hPairV_sum :
      ∑ p ∈ Pairs, (freeSpaceVertices B scene ∩
        {v | RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v}).ncard ≤
        6 * (freeSpaceVertices B scene).ncard := by
    let Vfin := hVfin.toFinset
    rw [Set.ncard_eq_toFinset_card _ hVfin]
    have hterm : ∀ p ∈ Pairs,
        (freeSpaceVertices B scene ∩
          {v | RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v}).ncard =
        (Vfin.filter fun v => RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v).card :=
      fun p _ => by
        have hEq : freeSpaceVertices B scene ∩
            {v | RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v} =
            ((Vfin.filter fun v =>
              RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v) : Set Point3) := by
          ext v; simp only [Set.mem_inter_iff, mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
            Vfin, hVfin.mem_toFinset]
        rw [hEq, Set.ncard_coe_finset]
    rw [Finset.sum_congr rfl hterm]
    calc ∑ p ∈ Pairs, (Vfin.filter fun v =>
            RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v).card
        = ∑ p ∈ Pairs, ∑ v ∈ Vfin,
            if RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v then 1 else 0 := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
      _ = ∑ v ∈ Vfin, ∑ p ∈ Pairs,
            if RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v then 1 else 0 :=
            Finset.sum_comm
      _ ≤ ∑ _v ∈ Vfin, 6 := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [← Finset.card_filter]
            let Gv := GenFin.filter fun O => RealizesStrictContact O v
            have hGv_le3 : Gv.card ≤ 3 := by
              by_contra hgt; push Not at hgt
              have h4 : 4 ≤ Gv.card := hgt
              rcases Finset.exists_subset_card_eq h4 with ⟨s, hs_sub, hs_card⟩
              rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨O₁, h1⟩
              let s1 := s.erase O₁
              have hs1 : s1.card = 3 := by rw [Finset.card_erase_of_mem h1, hs_card]
              rcases Finset.card_pos.mp (by omega : 0 < s1.card) with ⟨O₂, h2⟩
              let s2 := s1.erase O₂
              have hs2 : s2.card = 2 := by rw [Finset.card_erase_of_mem h2, hs1]
              rcases Finset.card_pos.mp (by omega : 0 < s2.card) with ⟨O₃, h3⟩
              let s3 := s2.erase O₃
              have hs3 : s3.card = 1 := by rw [Finset.card_erase_of_mem h3, hs2]
              rcases Finset.card_pos.mp (by omega : 0 < s3.card) with ⟨O₄, h4'⟩
              have h21 : O₂ ≠ O₁ := (Finset.mem_erase.mp h2).1
              have h32 : O₃ ≠ O₂ := (Finset.mem_erase.mp h3).1
              have h31 : O₃ ≠ O₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp h3).2).1
              have h43 : O₄ ≠ O₃ := (Finset.mem_erase.mp h4').1
              have h42 : O₄ ≠ O₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp h4').2).1
              have h41 : O₄ ≠ O₁ :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp h4').2).2).1
              have hr1 : RealizesStrictContact O₁ v := (Finset.mem_filter.mp (hs_sub h1)).2
              have hr2 : RealizesStrictContact O₂ v :=
                (Finset.mem_filter.mp (hs_sub (Finset.mem_erase.mp h2).2)).2
              have hr3 : RealizesStrictContact O₃ v :=
                (Finset.mem_filter.mp (hs_sub (Finset.mem_erase.mp (Finset.mem_erase.mp h3).2).2)).2
              have hr4 : RealizesStrictContact O₄ v :=
                (Finset.mem_filter.mp (hs_sub (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp h4').2).2).2)).2
              exact hgp.no_four_strict_generic v O₁ O₂ O₃ O₄ h21.symm h31.symm h41.symm
                h32.symm h42.symm h43.symm ⟨hr1, hr2, hr3, hr4⟩
            have hsub : Pairs.filter (fun p =>
                RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v) ⊆
                (Gv ×ˢ Gv).filter fun p => p.1 ≠ p.2 := by
              intro p hp
              rcases Finset.mem_filter.mp hp with ⟨hpP, hr1, hr2⟩
              rcases Finset.mem_filter.mp hpP with ⟨hpProd, hne⟩
              rcases Finset.mem_product.mp hpProd with ⟨h1, h2⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_filter.mpr ⟨h1, hr1⟩, Finset.mem_filter.mpr ⟨h2, hr2⟩⟩, hne⟩
            have hdiag : ((Gv ×ˢ Gv).filter fun p => p.1 ≠ p.2).card + Gv.card =
                Gv.card * Gv.card := by
              have h1 := Finset.card_filter_add_card_filter_not (s := Gv ×ˢ Gv) (fun p => p.1 ≠ p.2)
              have h2 : ((Gv ×ˢ Gv).filter fun p => ¬ p.1 ≠ p.2).card = Gv.card := by
                refine Finset.card_bij (fun p _ => p.1)
                  (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
                  (fun p₁ hp₁ p₂ hp₂ heq => by
                    have h1' : p₁.1 = p₁.2 := not_not.mp (Finset.mem_filter.mp hp₁).2
                    have h2' : p₂.1 = p₂.2 := not_not.mp (Finset.mem_filter.mp hp₂).2
                    exact Prod.ext heq (h1'.symm.trans (heq.trans h2')))
                  (fun O hO => ⟨(O, O), Finset.mem_filter.mpr
                    ⟨Finset.mem_product.mpr ⟨hO, hO⟩, not_not.mpr rfl⟩, rfl⟩)
              rw [h2, Finset.card_product] at h1; exact h1
            have hle := Finset.card_le_card hsub
            have hsq : Gv.card * Gv.card - Gv.card ≤ 6 := by
              have : Gv.card = 0 ∨ Gv.card = 1 ∨ Gv.card = 2 ∨ Gv.card = 3 := by omega
              rcases this with h | h | h | h <;> simp [h]
            omega
      _ = Vfin.card * 6 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 6 * Vfin.card := mul_comm _ _
  have hPairs_card : Pairs.card ≤ G ^ 2 := by
    calc Pairs.card ≤ (GenFin ×ˢ GenFin).card := Finset.card_filter_le _ _
      _ = GenFin.card * GenFin.card := Finset.card_product _ _
      _ ≤ G * G := Nat.mul_le_mul hGen_card hGen_card
      _ = G ^ 2 := (sq G).symm
  have hAllPair_le : AllPair.ncard ≤ G ^ 2 + 6 * (freeSpaceVertices B scene).ncard := by
    have hsum1 : ∑ p ∈ Pairs, (EdgePair p).ncard ≤
        ∑ p ∈ Pairs, (1 + (freeSpaceVertices B scene ∩
          {v | RealizesStrictContact p.1 v ∧ RealizesStrictContact p.2 v}).ncard) :=
      Finset.sum_le_sum fun p hp =>
        (card_doubleGeneric_components_le hgp hfaces_ne hpar_faces hVfin p.1 p.2
          (Finset.mem_filter.mp hp).2).2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum1
    exact hPairU.2.trans (hsum1.trans (Nat.add_le_add hPairs_card hPairV_sum))
  -- Cover `freeSpaceEdges B scene ⊆ AllSing ∪ AllPair`.
  have hcov : freeSpaceEdges B scene ⊆ AllSing ∪ AllPair := by
    rintro E ⟨_, ⟨D, x, hx, rfl⟩ | ⟨O₁, O₂, hne, x, hx, rfl⟩⟩
    · left
      exact Set.mem_iUnion₂.mpr ⟨D, Finset.mem_coe.mpr (hSD_fin.mem_toFinset.mpr trivial),
        ⟨x, hx, rfl⟩⟩
    · right
      exact Set.mem_iUnion₂.mpr ⟨(O₁, O₂), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hG_fin.mem_toFinset.mpr trivial, hG_fin.mem_toFinset.mpr trivial⟩,
          hne⟩), ⟨x, hx, rfl⟩⟩
  have hUfin : (AllSing ∪ AllPair).Finite := hSingU.1.union hPairU.1
  refine ⟨hUfin.subset hcov, ?_⟩
  have hle := (Set.ncard_le_ncard hcov hUfin).trans (Set.ncard_union_le AllSing AllPair)
  omega

/-- **Free-Space Faces Bound** (`main.tex:125, 136`): under standing general position, the set of
2D free-space faces `freeSpaceFaces B scene` is finite and bounded by
`|Generic| + 4 * (freeSpaceEdges B scene).ncard`. -/
theorem card_freeSpaceFaces_le (B : ConvexPolyhedralRobot) (scene : ObstacleScene)
    (hgp : InGeneralPosition B scene) (hfaces_ne : B.faces.Nonempty)
    (hpar_faces : ∀ F₁ ∈ B.faces, ∀ F₂ ∈ B.faces, F₁ ≠ F₂ → AreParallel3 F₁.normal F₂.normal →
      Disjoint F₁.toSet F₂.toSet)
    (hVfin : (freeSpaceVertices B scene).Finite)
    (hEfin : (freeSpaceEdges B scene).Finite) :
    let G := B.vertices.card * scene.faceCount + B.edges.card * scene.edgeCount +
      B.faces.card * scene.vertexCount
    (freeSpaceFaces B scene).Finite ∧
    (freeSpaceFaces B scene).ncard ≤ G + 4 * (freeSpaceEdges B scene).ncard := by
  classical
  intro G
  have hG_fin := finite_genericContactSpec B scene
  have hG_card := card_genericContactSpec_le B scene
  let GenFin : Finset (GenericContactSpec B scene) := hG_fin.toFinset
  have hGen_card : GenFin.card ≤ G := by rwa [← Set.ncard_eq_toFinset_card _ hG_fin]
  let Bnd_of (O : GenericContactSpec B scene) : Set Point3 :=
    (⋃ (O' : GenericContactSpec B scene) (_ : O' ≠ O), contactPatch O') ∪
    (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D)
  let S_of (O : GenericContactSpec B scene) : Set Point3 :=
    (freeSpace B.body scene ∩ {v | RealizesStrictContact O v}) \ Bnd_of O
  let FreeFacesOf (O : GenericContactSpec B scene) : Set (Set Point3) :=
    {F | F.Nonempty ∧ ∃ x ∈ S_of O, F = connectedComponentIn (S_of O) x}
  -- Split `freeSpaceFaces B scene` into:
  -- (A) faces whose relative boundary in `{strict O}` lies entirely inside `freeSpaceVertices`,
  -- (B) faces with a boundary point `y ∈ (closure F ∩ {strict O}) \ F` outside `freeSpaceVertices`.
  let FacesA (O : GenericContactSpec B scene) : Set (Set Point3) :=
    {F ∈ FreeFacesOf O | (closure F ∩ {v | RealizesStrictContact O v}) \ F ⊆
      freeSpaceVertices B scene}
  let FacesB : Set (Set Point3) :=
    {F ∈ freeSpaceFaces B scene | ∃ O : GenericContactSpec B scene,
      F ∈ FreeFacesOf O ∧
      ∃ y ∈ (closure F ∩ {v | RealizesStrictContact O v}) \ F, y ∉ freeSpaceVertices B scene}
  -- Part A: At most 1 face per `O` in `FacesA O`!
  have hFacesA_sub : ∀ O : GenericContactSpec B scene, (FacesA O).Subsingleton := by
    intro O F₁ hF₁ F₂ hF₂
    let U := {v : Point3 | RealizesStrictContact O v}
    have hUconn : IsPreconnected (U \ freeSpaceVertices B scene) := by
      have hprops := realizesStrictContact_props hgp O
      exact isPreconnected_open_convex_diff_finite_plane (contactNormal_ne_zero hgp O)
        (fun x hx => realizesClosedContact_mem_plane hx.toClosed) hprops.1 hprops.2.2 hVfin
    -- For each `F ∈ FacesA O`, `F \ freeSpaceVertices` is nonempty and clopen in `U \ V`,
    -- hence equals `U \ V`.
    have hF_eq : ∀ F ∈ FacesA O, F \ freeSpaceVertices B scene = U \ freeSpaceVertices B scene := by
      intro F ⟨⟨⟨x₀, hx₀⟩, x, hxS, hFeq⟩, hbdV⟩
      subst hFeq
      set C := connectedComponentIn (S_of O) x
      have hC_sub_S : C ⊆ S_of O := connectedComponentIn_subset _ _
      have hC_sub_U : C ⊆ U := hC_sub_S.trans fun _ h => h.1.2
      have hC_open_in_P : ∀ v ∈ C, ∃ ε > 0, ∀ w : Point3,
          inner ℝ (contactNormal O) w = contactOffset O → ‖w - v‖ < ε → w ∈ C := by
        intro v hv
        rcases isOpen_in_plane_faceStratum hgp O v (hC_sub_S hv) with ⟨ε, hε, hball⟩
        refine ⟨ε, hε, fun w hw hdist => ?_⟩
        -- The open ball `D_P(v, ε)` in the contact plane is convex, `⊆ S_of O`, contains `v ∈ C`.
        let Dball : Set Point3 := {z | inner ℝ (contactNormal O) z = contactOffset O ∧ ‖z - v‖ < ε}
        have hDcvx : Convex ℝ Dball := by
          intro a ha b hb s t hs ht hst
          refine ⟨by rw [inner_add_right, inner_smul_right, inner_smul_right, ha.1, hb.1]
                     linear_combination contactOffset O * hst, ?_⟩
          have hsub : s • a + t • b - v = s • (a - v) + t • (b - v) := by
            have := congrArg (· • v) hst; rw [one_smul, add_smul] at this
            calc s • a + t • b - v = s • a + t • b - (s • v + t • v) := by rw [this]
              _ = s • (a - v) + t • (b - v) := by module
          rw [hsub]
          calc ‖s • (a - v) + t • (b - v)‖ ≤ ‖s • (a - v)‖ + ‖t • (b - v)‖ := norm_add_le _ _
            _ = s * ‖a - v‖ + t * ‖b - v‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht]
            _ < s * ε + t * ε := by
                by_cases hs0 : s = 0
                · have ht1 : t = 1 := by linarith
                  rw [hs0, ht1]; linarith [hb.2]
                · nlinarith [ha.2, hb.2, lt_of_le_of_ne hs (Ne.symm hs0)]
            _ = ε := by linear_combination ε * hst
        have hDsub : Dball ⊆ S_of O := fun z hz => hball z hz.1 hz.2
        have hvD : v ∈ Dball :=
          ⟨realizesClosedContact_mem_plane (hC_sub_U hv).toClosed, by simp [hε]⟩
        have hD_in : Dball ⊆ C := by
          dsimp only [C]
          rw [connectedComponentIn_eq hv]
          exact hDcvx.isPreconnected.subset_connectedComponentIn hvD hDsub
        exact hD_in ⟨hw, hdist⟩
      have hC_diff_ne : (C \ freeSpaceVertices B scene).Nonempty := by
        rcases hC_open_in_P x₀ hx₀ with ⟨ε, hε, hball⟩
        rcases exists_orth_in_plane (contactNormal_ne_zero hgp O) 0 (by simp) with ⟨w, hw0, hwn, _⟩
        have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let f : ℝ → Point3 := fun t => x₀ + t • w
        have hfinj : Function.Injective f := fun t₁ t₂ h => by
          have : (t₁ - t₂) • w = 0 := by rw [sub_smul, add_left_cancel h, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw0)
        have hsubC : f '' Ioo (0 : ℝ) (ε / ‖w‖) ⊆ C := by
          rintro _ ⟨t, ht, rfl⟩
          refine hball (x₀ + t • w) ?_ ?_
          · rw [inner_add_right, realizesClosedContact_mem_plane (hC_sub_U hx₀).toClosed,
              inner_smul_right, hwn, mul_zero, add_zero]
          · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
            have h1 : t * ‖w‖ < (ε / ‖w‖) * ‖w‖ := mul_lt_mul_of_pos_right ht.2 hwpos
            rwa [div_mul_cancel₀ _ hwpos.ne'] at h1
        have hinf : (f '' Ioo (0 : ℝ) (ε / ‖w‖)).Infinite :=
          (Set.Ioo_infinite (div_pos hε hwpos)).image hfinj.injOn
        rcases (hinf.sdiff hVfin).nonempty with ⟨z, hz1, hz2⟩
        exact ⟨z, hsubC hz1, hz2⟩
      -- Show `C \ V = U \ V` via connectedness of `U \ V`!
      refine Set.Subset.antisymm (fun _ h => ⟨hC_sub_U h.1, h.2⟩) ?_
      by_contra hnsub
      rw [Set.not_subset] at hnsub
      rcases hnsub with ⟨y₀, hy₀UV, hy₀notC⟩
      -- Open sets `W1` containing `C \ V` and `W2 = (closure C)ᶜ` containing `(U \ V) \ C`:
      let rC : Point3 → ℝ := fun v => if hv : v ∈ C then (hC_open_in_P v hv).choose else 0
      let W1 : Set Point3 := ⋃ v ∈ C, Metric.ball v (rC v)
      let W2 : Set Point3 := (closure C)ᶜ
      have hW1_open : IsOpen W1 := isOpen_biUnion fun v _ => Metric.isOpen_ball
      have hW2_open : IsOpen W2 := isClosed_closure.isOpen_compl
      have hcov : U \ freeSpaceVertices B scene ⊆ W1 ∪ W2 := by
        intro z ⟨hzU, hznotV⟩
        by_cases hzC : z ∈ C
        · left
          refine Set.mem_biUnion hzC ?_
          rw [Metric.mem_ball, dist_self]
          simp only [rC, hzC, ↓reduceDIte]
          exact (hC_open_in_P z hzC).choose_spec.1
        · right
          intro hzcl
          exact hznotV (hbdV ⟨⟨hzcl, hzU⟩, hzC⟩)
      have hne1 : ((U \ freeSpaceVertices B scene) ∩ W1).Nonempty := by
        rcases hC_diff_ne with ⟨z, hzC, hznotV⟩
        refine ⟨z, ⟨hC_sub_U hzC, hznotV⟩, Set.mem_biUnion hzC ?_⟩
        rw [Metric.mem_ball, dist_self]; simp only [rC, hzC, ↓reduceDIte]
        exact (hC_open_in_P z hzC).choose_spec.1
      have hne2 : ((U \ freeSpaceVertices B scene) ∩ W2).Nonempty := by
        refine ⟨y₀, hy₀UV, fun hycl =>
          hy₀UV.2 (hbdV ⟨⟨hycl, hy₀UV.1⟩, fun h => hy₀notC ⟨h, hy₀UV.2⟩⟩)⟩
      rcases hUconn W1 W2 hW1_open hW2_open hcov hne1 hne2 with ⟨z, ⟨hzU, _⟩, hzW1, hzW2⟩
      rcases Set.mem_iUnion₂.mp hzW1 with ⟨v, hvC, hzv⟩
      have hzv' : ‖z - v‖ < (hC_open_in_P v hvC).choose := by
        rw [Metric.mem_ball, dist_eq_norm] at hzv
        simpa [rC, hvC] using hzv
      have hzC : z ∈ C := (hC_open_in_P v hvC).choose_spec.2 z
        (realizesClosedContact_mem_plane hzU.toClosed) hzv'
      exact hzW2 (subset_closure hzC)
    have heq1 := hF_eq F₁ hF₁
    have heq2 := hF_eq F₂ hF₂
    have hne1 : (F₁ \ freeSpaceVertices B scene).Nonempty := by
      -- Already shown `F₁ \ V` is nonempty since `F₁` is nonempty open in `P`!
      rcases hF₁.1.1 with ⟨x₀, hx₀⟩
      rcases hF₁.1.2 with ⟨x, hxS, hF1eq⟩
      have hsubS : F₁ ⊆ S_of O := hF1eq ▸ connectedComponentIn_subset _ _
      rcases isOpen_in_plane_faceStratum hgp O x₀ (hsubS hx₀) with ⟨ε, hε, hball⟩
      rcases exists_orth_in_plane (contactNormal_ne_zero hgp O) 0 (by simp) with ⟨w, hw0, hwn, _⟩
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let f : ℝ → Point3 := fun t => x₀ + t • w
      have hfinj : Function.Injective f := fun t₁ t₂ h => by
        have : (t₁ - t₂) • w = 0 := by rw [sub_smul, add_left_cancel h, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hw0)
      have hsubS2 : f '' Ioo (0 : ℝ) (ε / ‖w‖) ⊆ F₁ := by
        have hseg_in : f '' Ico (0 : ℝ) (ε / ‖w‖) ⊆ S_of O := by
          rintro _ ⟨t, ht, rfl⟩
          refine hball (x₀ + t • w) ?_ ?_
          · rw [inner_add_right, realizesClosedContact_mem_plane (hsubS hx₀).1.2.toClosed,
              inner_smul_right, hwn, mul_zero, add_zero]
          · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
            have h1 : t * ‖w‖ < (ε / ‖w‖) * ‖w‖ := mul_lt_mul_of_pos_right ht.2 hwpos
            rwa [div_mul_cancel₀ _ hwpos.ne'] at h1
        have hconn : IsPreconnected (f '' Ico (0 : ℝ) (ε / ‖w‖)) :=
          isPreconnected_Ico.image f
            (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        have hx0_in : x₀ ∈ f '' Ico (0 : ℝ) (ε / ‖w‖) :=
          ⟨0, ⟨le_rfl, div_pos hε hwpos⟩, by simp [f]⟩
        have hF1_in : f '' Ico (0 : ℝ) (ε / ‖w‖) ⊆ F₁ := by
          rw [hF1eq, connectedComponentIn_eq (hF1eq ▸ hx₀)]
          exact hconn.subset_connectedComponentIn hx0_in hseg_in
        exact (Set.image_mono Set.Ioo_subset_Ico_self).trans hF1_in
      have hinf := (Set.Ioo_infinite (div_pos hε hwpos)).image hfinj.injOn
      rcases (hinf.sdiff hVfin).nonempty with ⟨z, hz1, hz2⟩
      exact ⟨z, hsubS2 hz1, hz2⟩
    rcases hne1 with ⟨z, hz1⟩
    have hz2 : z ∈ F₂ \ freeSpaceVertices B scene := heq2.symm ▸ heq1 ▸ hz1
    rcases hF₁.1.2 with ⟨x₁, _, rfl⟩
    rcases hF₂.1.2 with ⟨x₂, _, rfl⟩
    rw [connectedComponentIn_eq hz1.1, connectedComponentIn_eq hz2.1]
  let AllA : Set (Set Point3) := ⋃ O ∈ (GenFin : Set _), FacesA O
  have hAllA_le := ncard_biUnion_sum_le GenFin FacesA (fun O _ => (hFacesA_sub O).finite)
  have hAllA_card : AllA.ncard ≤ G := by
    have h1 : ∑ O ∈ GenFin, (FacesA O).ncard ≤ ∑ _O ∈ GenFin, 1 :=
      Finset.sum_le_sum fun O _ => by
        rcases (hFacesA_sub O).eq_empty_or_singleton with h | ⟨x, h⟩ <;> simp [h]
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h1
    exact hAllA_le.2.trans (h1.trans hGen_card)
  -- Part B: Charge each `F ∈ FacesB` to `(E, O, side) ∈ freeSpaceEdges × Generic × Bool`.
  have hchargeB : ∀ F ∈ FacesB,
      ∃ (E : Set Point3) (O O' : GenericContactSpec B scene) (side : Bool),
      E ∈ freeSpaceEdges B scene ∧ O ≠ O' ∧ F ∈ FreeFacesOf O ∧
      (∀ z ∈ E, RealizesStrictContact O z ∧ RealizesStrictContact O' z ∧
        z ∉ freeSpaceVertices B scene) ∧
      (∀ z ∈ E, ∃ r > 0,
        {w : Point3 | inner ℝ (contactNormal O) w = contactOffset O ∧ ‖w - z‖ < r ∧
          if side then contactOffset O' < inner ℝ (contactNormal O') w
          else inner ℝ (contactNormal O') w < contactOffset O'} ⊆ F) := by
    intro F ⟨_, O, hFO, y, ⟨⟨hycl, hyU⟩, hynotF⟩, hynotV⟩
    have hyfree : y ∈ freeSpace B.body scene := by
      rcases hFO.2 with ⟨x, _, rfl⟩
      exact (isClosed_freeSpace B.body scene).closure_subset_iff.mpr
        ((connectedComponentIn_subset (S_of O) x).trans fun _ h => h.1.1) hycl
    have hynotS : y ∉ S_of O := by
      intro hyS
      rcases hFO.2 with ⟨x, _, rfl⟩
      rcases isOpen_in_plane_faceStratum hgp O y hyS with ⟨ε, hε, hball⟩
      rcases Metric.mem_closure_iff.mp hycl ε hε with ⟨z, hzF, hzy⟩
      -- Connect `y` to `z` via the segment `[y, z] ⊆ D_P(y, ε) ⊆ S_of O`.
      have hseg_in : segment ℝ y z ⊆ S_of O := by
        rintro w hw
        rw [segment_eq_image'] at hw; rcases hw with ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine hball (y + t • (z - y)) ?_ ?_
        · have hzU : RealizesStrictContact O z := (connectedComponentIn_subset _ _ hzF).1.2
          rw [inner_add_right, inner_smul_right, inner_sub_right,
            realizesClosedContact_mem_plane hzU.toClosed,
            realizesClosedContact_mem_plane hyU.toClosed]; ring
        · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          rw [dist_comm, dist_eq_norm] at hzy
          nlinarith [norm_nonneg (z - y)]
      have hconn : IsPreconnected (segment ℝ y z) := (convex_segment y z).isPreconnected
      have hy_in : y ∈ connectedComponentIn (S_of O) x := by
        rw [connectedComponentIn_eq hzF]
        exact hconn.subset_connectedComponentIn (right_mem_segment ℝ y z) hseg_in
          (left_mem_segment ℝ y z)
      exact hynotF hy_in
    have hyBnd : y ∈ Bnd_of O := by
      by_contra hnotBnd; exact hynotS ⟨⟨hyfree, hyU⟩, hnotBnd⟩
    have hynotSD : ∀ D : SinglyDegenerateSpec B scene, y ∉ singlyDegPatch D := fun D hD =>
      hynotV (Or.inl (Or.inr ⟨hyfree, D, O, hD, hyU⟩))
    rcases hyBnd with hyG | hySD
    · rcases Set.mem_iUnion₂.mp hyG with ⟨O', hO'ne, hyO'cl⟩
      have hyO' : RealizesStrictContact O' y := by
        by_contra hns
        rcases realize_closed_not_strict_singlyDeg hyO'cl hns with ⟨D, hD⟩
        exact hynotSD D hD
      let J := {v : Point3 | RealizesStrictContact O v ∧ RealizesStrictContact O' v}
      let S1 := (freeSpace B.body scene ∩ J) \ freeSpaceVertices B scene
      have hyS1 : y ∈ S1 := ⟨⟨hyfree, hyU, hyO'⟩, hynotV⟩
      let E : Set Point3 := connectedComponentIn S1 y
      have hE_mem : E ∈ freeSpaceEdges B scene :=
        ⟨⟨y, mem_connectedComponentIn hyS1⟩, Or.inr ⟨O, O', hO'ne.symm, y, hyS1, rfl⟩⟩
      have hE_props : ∀ z ∈ E, RealizesStrictContact O z ∧ RealizesStrictContact O' z ∧
          z ∉ freeSpaceVertices B scene := fun z hz =>
        let h := connectedComponentIn_subset S1 y hz
        ⟨h.1.2.1, h.1.2.2, h.2⟩
      have hnc : cross3 (contactNormal O) (contactNormal O') ≠ 0 :=
        contactNormals_nonparallel hgp hfaces_ne hpar_faces hO'ne.symm hyU.toClosed hyO'.toClosed
      -- For every `z ∈ E`, pick `r_z > 0` avoiding all other contact and singly-deg patches.
      have hrz : ∀ z ∈ E, ∃ r > 0,
          (∀ w, inner ℝ (contactNormal O) w = contactOffset O → ‖w - z‖ < r →
            RealizesStrictContact O w) ∧
          (∀ w, inner ℝ (contactNormal O') w = contactOffset O' → ‖w - z‖ < r →
            RealizesStrictContact O' w) ∧
          (∀ w, ‖w - z‖ < r → w ∉ (⋃ (O'' : GenericContactSpec B scene)
              (_ : O'' ≠ O ∧ O'' ≠ O'), contactPatch O'') ∪
              (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D)) := by
        intro z hz
        have hzp := hE_props z hz
        have hzfree : z ∈ freeSpace B.body scene := (connectedComponentIn_subset S1 y hz).1.1
        rcases (realizesStrictContact_props hgp O).2.2 z hzp.1 with ⟨r₁, hr₁, hb₁⟩
        rcases (realizesStrictContact_props hgp O').2.2 z hzp.2.1 with ⟨r₂, hr₂, hb₂⟩
        let Bnd' : Set Point3 :=
          (⋃ (O'' : GenericContactSpec B scene) (_ : O'' ≠ O ∧ O'' ≠ O'), contactPatch O'') ∪
          (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D)
        have hBnd'_closed : IsClosed Bnd' := by
          have h1 : IsClosed (⋃ (O'' : GenericContactSpec B scene)
              (_ : O'' ≠ O ∧ O'' ≠ O'), contactPatch O'') := by
            have hEq : (⋃ (O'' : GenericContactSpec B scene)
                (_ : O'' ≠ O ∧ O'' ≠ O'), contactPatch O'') =
                ⋃ O'' ∈ {O'' : GenericContactSpec B scene | O'' ≠ O ∧ O'' ≠ O'},
                  contactPatch O'' := by ext w; simp
            rw [hEq]
            exact (hG_fin.subset (Set.subset_univ _)).isClosed_biUnion fun O'' _ =>
              isClosed_contactPatch O''
          have h2 : IsClosed (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D) := by
            have hfin := (finite_singlyDegSpec B scene).1
            have hEq : (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D) =
                ⋃ D ∈ (Set.univ : Set (SinglyDegenerateSpec B scene)), singlyDegPatch D := by
              ext w; simp
            rw [hEq]
            exact hfin.isClosed_biUnion fun D _ => isClosed_singlyDegPatch D
          exact h1.union h2
        have hznotBnd' : z ∉ Bnd' := by
          rintro (hG' | hSD')
          · rcases Set.mem_iUnion₂.mp hG' with ⟨O'', ⟨h1, h2⟩, hzO''⟩
            by_cases hs : RealizesStrictContact O'' z
            · exact hzp.2.2 (Or.inl (Or.inl ⟨hzfree, O, O', O'', hO'ne.symm, h1.symm, h2.symm,
                hzp.1, hzp.2.1, hs⟩))
            · rcases realize_closed_not_strict_singlyDeg hzO'' hs with ⟨D, hD⟩
              exact hzp.2.2 (Or.inl (Or.inr ⟨hzfree, D, O, hD, hzp.1⟩))
          · rcases Set.mem_iUnion.mp hSD' with ⟨D, hD⟩
            exact hzp.2.2 (Or.inl (Or.inr ⟨hzfree, D, O, hD, hzp.1⟩))
        rcases Metric.isOpen_iff.mp hBnd'_closed.isOpen_compl z hznotBnd' with ⟨r₃, hr₃, hb₃⟩
        refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃),
          fun w hw hd => hb₁ w hw (lt_of_lt_of_le hd (min_le_left _ _)),
          fun w hw hd => hb₂ w hw (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))),
          fun w hd => hb₃ (by
            rw [Metric.mem_ball, dist_eq_norm]
            exact lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _)))⟩
      let Hdisk (z : Point3) (r : ℝ) (side : Bool) : Set Point3 :=
        {w | inner ℝ (contactNormal O) w = contactOffset O ∧ ‖w - z‖ < r ∧
          if side then contactOffset O' < inner ℝ (contactNormal O') w
          else inner ℝ (contactNormal O') w < contactOffset O'}
      -- Dichotomy on any half-disk `Hdisk z r side`: either `⊆ F` or disjoint from `F`.
      have hH_dich : ∀ (z : Point3) (hz : z ∈ E) (r : ℝ) (hr : 0 < r) (side : Bool),
          (∀ w, inner ℝ (contactNormal O) w = contactOffset O → ‖w - z‖ < r →
            RealizesStrictContact O w) →
          (∀ w, ‖w - z‖ < r → w ∉ (⋃ (O'' : GenericContactSpec B scene)
              (_ : O'' ≠ O ∧ O'' ≠ O'), contactPatch O'') ∪
              (⋃ D : SinglyDegenerateSpec B scene, singlyDegPatch D)) →
          Hdisk z r side ⊆ F ∨ Disjoint (Hdisk z r side) F := by
        intro z hz r hr side hU_r hBnd'_r
        have hH_in_Udiff : ∀ w ∈ Hdisk z r side, RealizesStrictContact O w ∧ w ∉ Bnd_of O := by
          intro w hw
          refine ⟨hU_r w hw.1 hw.2.1, ?_⟩
          rintro (hG' | hSD')
          · rcases Set.mem_iUnion₂.mp hG' with ⟨O'', hO''ne, hwO''⟩
            by_cases heq : O'' = O'
            · subst heq
              have hpl := realizesClosedContact_mem_plane hwO''
              have hside := hw.2.2
              cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at hside <;> linarith
            · exact hBnd'_r w hw.2.1 (Or.inl (Set.mem_iUnion₂.mpr ⟨O'', ⟨hO''ne, heq⟩, hwO''⟩))
          · exact hBnd'_r w hw.2.1 (Or.inr hSD')
        by_cases hmeet : (Hdisk z r side ∩ F).Nonempty
        · left
          rcases hmeet with ⟨w₀, hw₀H, hw₀F⟩
          have hHconn := (isOpen_in_plane_halfDisk
            (realizesClosedContact_mem_plane (hE_props z hz).1.toClosed)
            (realizesClosedContact_mem_plane (hE_props z hz).2.1.toClosed)
            hnc hr side).2
          -- Show `Hdisk z r side ⊆ S_of O` via clopenness of `freeSpace` in connected `Hdisk`.
          have hH_sub_S : Hdisk z r side ⊆ S_of O := by
            by_contra hnsub; rw [Set.not_subset] at hnsub
            rcases hnsub with ⟨w₁, hw₁H, hw₁notS⟩
            have hw₁notfree : w₁ ∉ freeSpace B.body scene := fun hf =>
              hw₁notS ⟨⟨hf, (hH_in_Udiff w₁ hw₁H).1⟩, (hH_in_Udiff w₁ hw₁H).2⟩
            have hSopen : ∀ w ∈ Hdisk z r side ∩ S_of O, ∃ δ > 0,
                ∀ u, inner ℝ (contactNormal O) u = contactOffset O → ‖u - w‖ < δ → u ∈ S_of O :=
              fun w hw => isOpen_in_plane_faceStratum hgp O w hw.2
            let rS : Point3 → ℝ := fun w =>
              if hw : w ∈ Hdisk z r side ∩ S_of O then (hSopen w hw).choose else 0
            let W1 : Set Point3 := ⋃ w ∈ Hdisk z r side ∩ S_of O, Metric.ball w (rS w)
            let W2 : Set Point3 := (freeSpace B.body scene)ᶜ
            have hW1 : IsOpen W1 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
            have hW2 : IsOpen W2 := (isClosed_freeSpace B.body scene).isOpen_compl
            have hcov : Hdisk z r side ⊆ W1 ∪ W2 := fun w hw => by
              by_cases hwf : w ∈ freeSpace B.body scene
              · left
                have hwS : w ∈ Hdisk z r side ∩ S_of O :=
                  ⟨hw, ⟨hwf, (hH_in_Udiff w hw).1⟩, (hH_in_Udiff w hw).2⟩
                refine Set.mem_biUnion hwS ?_
                rw [Metric.mem_ball, dist_self]; simp only [rS, hwS, ↓reduceDIte]
                exact (hSopen w hwS).choose_spec.1
              · exact Or.inr hwf
            rcases hFO.2 with ⟨x, _, hFeq⟩
            have hw₀S : w₀ ∈ S_of O := (hFeq ▸ connectedComponentIn_subset _ _) hw₀F
            have hne1 : (Hdisk z r side ∩ W1).Nonempty := by
              refine ⟨w₀, hw₀H, Set.mem_biUnion ⟨hw₀H, hw₀S⟩ ?_⟩
              rw [Metric.mem_ball, dist_self]; simp only [rS, hw₀H, hw₀S, mem_inter_iff,
                and_self, ↓reduceDIte]
              exact (hSopen w₀ ⟨hw₀H, hw₀S⟩).choose_spec.1
            have hne2 : (Hdisk z r side ∩ W2).Nonempty := ⟨w₁, hw₁H, hw₁notfree⟩
            rcases hHconn W1 W2 hW1 hW2 hcov hne1 hne2 with ⟨u, huH, huW1, huW2⟩
            rcases Set.mem_iUnion₂.mp huW1 with ⟨w, hw, huw⟩
            have huw' : ‖u - w‖ < (hSopen w hw).choose := by
              rw [Metric.mem_ball, dist_eq_norm] at huw
              have hrS : rS w = (hSopen w hw).choose := by simp only [rS, hw, ↓reduceDIte]
              rwa [hrS] at huw
            exact huW2 ((hSopen w hw).choose_spec.2 u huH.1 huw').1.1
          rcases hFO.2 with ⟨x, _, hFeq⟩
          rw [hFeq, connectedComponentIn_eq (hFeq ▸ hw₀F)]
          exact hHconn.subset_connectedComponentIn hw₀H hH_sub_S
        · right
          rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
          exact hmeet
      -- At `y ∈ closure F ∩ E`, one of `side = true` or `side = false` meets `F`!
      have hy_side : ∃ side : Bool, ∃ r > 0, Hdisk y r side ⊆ F := by
        rcases hrz y (mem_connectedComponentIn hyS1) with ⟨r, hr, hU_r, hU'_r, hBnd'_r⟩
        rcases Metric.mem_closure_iff.mp hycl r hr with ⟨w, hwF, hwy⟩
        rw [dist_comm, dist_eq_norm] at hwy
        rcases hFO.2 with ⟨x, _, hFeq⟩
        have hwS : w ∈ S_of O := (hFeq ▸ connectedComponentIn_subset _ _) hwF
        have hwPl : inner ℝ (contactNormal O) w = contactOffset O :=
          realizesClosedContact_mem_plane hwS.1.2.toClosed
        have hwPl'_ne : inner ℝ (contactNormal O') w ≠ contactOffset O' := fun heq => by
          have hwO' : RealizesStrictContact O' w := hU'_r w heq hwy
          exact hwS.2 (Or.inl (Set.mem_iUnion₂.mpr ⟨O', hO'ne, hwO'.toClosed⟩))
        rcases lt_or_gt_of_ne hwPl'_ne with hlt | hgt
        · refine ⟨false, r, hr,
            (hH_dich y (mem_connectedComponentIn hyS1) r hr false hU_r hBnd'_r).resolve_right ?_⟩
          intro hdisj
          exact Set.disjoint_left.mp hdisj ⟨hwPl, hwy, by simpa using hlt⟩ hwF
        · refine ⟨true, r, hr,
            (hH_dich y (mem_connectedComponentIn hyS1) r hr true hU_r hBnd'_r).resolve_right ?_⟩
          intro hdisj
          exact Set.disjoint_left.mp hdisj ⟨hwPl, hwy, by simpa using hgt⟩ hwF
      rcases hy_side with ⟨side, ry, hry, hHyF⟩
      -- Now propagate `A := {z ∈ E | ∃ r > 0, Hdisk z r side ⊆ F}` to ALL of `E` by connectedness!
      refine ⟨E, O, O', side, hE_mem, hO'ne.symm, hFO, hE_props, ?_⟩
      let A : Set Point3 := {z ∈ E | ∃ r > 0, Hdisk z r side ⊆ F}
      have hA_eq_E : A = E := by
        apply Set.Subset.antisymm (fun _ (h : _ ∈ A) => h.1)
        by_contra hnsub; rw [Set.not_subset] at hnsub
        rcases hnsub with ⟨z₁, hz₁E, hz₁notA⟩
        let rE : Point3 → ℝ := fun z => if hz : z ∈ E then (hrz z hz).choose else 0
        let W1 : Set Point3 := ⋃ z ∈ A, Metric.ball z (rE z)
        let W2 : Set Point3 := ⋃ z ∈ E \ A, Metric.ball z (rE z)
        have hW1 : IsOpen W1 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
        have hW2 : IsOpen W2 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
        have hcov : E ⊆ W1 ∪ W2 := fun z hz => by
          by_cases hzA : z ∈ A
          · left; refine Set.mem_biUnion hzA ?_
            rw [Metric.mem_ball, dist_self]; simp only [rE, hz, ↓reduceDIte]
            exact (hrz z hz).choose_spec.1
          · right; refine Set.mem_biUnion ⟨hz, hzA⟩ ?_
            rw [Metric.mem_ball, dist_self]; simp only [rE, hz, ↓reduceDIte]
            exact (hrz z hz).choose_spec.1
        have hyE : y ∈ E := mem_connectedComponentIn hyS1
        have hyA : y ∈ A := ⟨hyE, ry, hry, hHyF⟩
        have hne1 : (E ∩ W1).Nonempty := ⟨y, hyE, Set.mem_biUnion hyA (by
          rw [Metric.mem_ball, dist_self]
          have hrE : rE y = (hrz y hyE).choose := by simp only [rE, hyE, ↓reduceDIte]
          rw [hrE]
          exact (hrz y hyE).choose_spec.1)⟩
        have hne2 : (E ∩ W2).Nonempty := ⟨z₁, hz₁E, Set.mem_biUnion ⟨hz₁E, hz₁notA⟩ (by
          rw [Metric.mem_ball, dist_self]; simp only [rE, hz₁E, ↓reduceDIte]
          exact (hrz z₁ hz₁E).choose_spec.1)⟩
        rcases isPreconnected_connectedComponentIn W1 W2 hW1 hW2 hcov hne1 hne2 with
          ⟨z, hzE, hzW1, hzW2⟩
        rcases Set.mem_iUnion₂.mp hzW1 with ⟨a, haA, hza⟩
        rcases Set.mem_iUnion₂.mp hzW2 with ⟨b, ⟨hbE, hbnotA⟩, hzb⟩
        have hza' : ‖z - a‖ < (hrz a haA.1).choose := by
          rw [Metric.mem_ball, dist_eq_norm] at hza; simpa [rE, haA.1] using hza
        have hzb' : ‖z - b‖ < (hrz b hbE).choose := by
          rw [Metric.mem_ball, dist_eq_norm] at hzb; simpa [rE, hbE] using hzb
        -- First: `Hdisk a (r_a) side ⊆ F` (since `a ∈ A` and dichotomy holds).
        have ha_spec := (hrz a haA.1).choose_spec
        have hHa_sub : Hdisk a (hrz a haA.1).choose side ⊆ F := by
          rcases hH_dich a haA.1 _ ha_spec.1 side ha_spec.2.1 ha_spec.2.2.2 with hsub | hdisj
          · exact hsub
          · exfalso
            rcases haA.2 with ⟨ra, hra, hHar⟩
            have hne_m := (isOpen_in_plane_halfDisk
              (realizesClosedContact_mem_plane (hE_props a haA.1).1.toClosed)
              (realizesClosedContact_mem_plane (hE_props a haA.1).2.1.toClosed)
              hnc (lt_min ha_spec.1 hra) side).1
            rcases hne_m with ⟨w, hw⟩
            exact Set.disjoint_left.mp hdisj
              ⟨hw.1, lt_of_lt_of_le hw.2.1 (min_le_left _ _), hw.2.2⟩
              (hHar ⟨hw.1, lt_of_lt_of_le hw.2.1 (min_le_right _ _), hw.2.2⟩)
        -- Second: `Hdisk b (r_b) side` is DISJOINT from `F` (since `b ∉ A`).
        have hb_spec := (hrz b hbE).choose_spec
        have hHb_disj : Disjoint (Hdisk b (hrz b hbE).choose side) F := by
          rcases hH_dich b hbE _ hb_spec.1 side hb_spec.2.1 hb_spec.2.2.2 with hsub | hdisj
          · exact absurd ⟨hbE, _, hb_spec.1, hsub⟩ hbnotA
          · exact hdisj
        -- Third: `Hdisk z δ side ⊆ Hdisk a r_a side ∩ Hdisk b r_b side` for small `δ > 0`!
        let δ : ℝ := min ((hrz a haA.1).choose - ‖z - a‖) ((hrz b hbE).choose - ‖z - b‖)
        have hδ : 0 < δ := lt_min (by linarith) (by linarith)
        have hne_z := (isOpen_in_plane_halfDisk
          (realizesClosedContact_mem_plane (hE_props z hzE).1.toClosed)
          (realizesClosedContact_mem_plane (hE_props z hzE).2.1.toClosed)
          hnc hδ side).1
        rcases hne_z with ⟨w, hw⟩
        have hwa : ‖w - a‖ < (hrz a haA.1).choose := by
          calc ‖w - a‖ = ‖(w - z) + (z - a)‖ := by congr 1; abel
            _ ≤ ‖w - z‖ + ‖z - a‖ := norm_add_le _ _
            _ < (hrz a haA.1).choose := by
                linarith [hw.2.1, min_le_left ((hrz a haA.1).choose - ‖z - a‖)
                  ((hrz b hbE).choose - ‖z - b‖)]
        have hwb : ‖w - b‖ < (hrz b hbE).choose := by
          calc ‖w - b‖ = ‖(w - z) + (z - b)‖ := by congr 1; abel
            _ ≤ ‖w - z‖ + ‖z - b‖ := norm_add_le _ _
            _ < (hrz b hbE).choose := by
                linarith [hw.2.1, min_le_right ((hrz a haA.1).choose - ‖z - a‖)
                  ((hrz b hbE).choose - ‖z - b‖)]
        exact Set.disjoint_left.mp hHb_disj ⟨hw.1, hwb, hw.2.2⟩ (hHa_sub ⟨hw.1, hwa, hw.2.2⟩)
      intro z hz
      exact (hA_eq_E.symm ▸ hz).2
    · rcases Set.mem_iUnion.mp hySD with ⟨D, hD⟩
      exact absurd hD (hynotSD D)
  -- Bound `FacesB` by `4 * (freeSpaceEdges B scene).ncard` via an injection into a finite target.
  let EdgeFin : Finset (Set Point3) := hEfin.toFinset
  let Fiber (E : Set Point3) : Set (Set Point3) :=
    {F ∈ FacesB | ∃ (O O' : GenericContactSpec B scene) (side : Bool),
      O ≠ O' ∧ F ∈ FreeFacesOf O ∧
      (∀ z ∈ E, RealizesStrictContact O z ∧ RealizesStrictContact O' z ∧
        z ∉ freeSpaceVertices B scene) ∧
      (∀ z ∈ E, ∃ r > 0,
        {w : Point3 | inner ℝ (contactNormal O) w = contactOffset O ∧ ‖w - z‖ < r ∧
          if side then contactOffset O' < inner ℝ (contactNormal O') w
          else inner ℝ (contactNormal O') w < contactOffset O'} ⊆ F)}
  have hFiber_le : ∀ E ∈ EdgeFin, (Fiber E).Finite ∧ (Fiber E).ncard ≤ 4 := by
    intro E hE
    have hEne : E.Nonempty := (hEfin.mem_toFinset.mp hE).1
    rcases hEne with ⟨z₀, hz₀⟩
    -- At `z₀`, there are at most 2 distinct `O` with `RealizesStrictContact O z₀` (if `z₀ ∉ V`).
    by_cases hz₀V : z₀ ∈ freeSpaceVertices B scene
    · have hemp : Fiber E = ∅ := by
        ext F; simp only [mem_empty_iff_false, iff_false]
        rintro ⟨_, _, _, _, _, _, hEp, _⟩; exact (hEp z₀ hz₀).2.2 hz₀V
      rw [hemp]; simp
    · -- Otherwise, let `Gz := {O ∈ GenFin | RealizesStrictContact O z₀}` (`card ≤ 2`).
      by_cases hFne : (Fiber E).Nonempty
      · rcases hFne with ⟨F₀, hF₀⟩
        have hz₀free : IsFreePlacement B.body scene z₀ := by
          rcases hEfin.mem_toFinset.mp hE with ⟨_, ⟨D, x, _, hEq⟩ | ⟨O₁, O₂, _, x, _, hEq⟩⟩
          · exact (connectedComponentIn_subset
              ((freeSpace B.body scene ∩ singlyDegPatch D) \ freeSpaceVertices B scene) x
              (hEq ▸ hz₀)).1.1
          · exact (connectedComponentIn_subset
              ((freeSpace B.body scene ∩
                {v | RealizesStrictContact O₁ v ∧ RealizesStrictContact O₂ v}) \
                freeSpaceVertices B scene) x
              (hEq ▸ hz₀)).1.1
        let Gz := GenFin.filter fun O => RealizesStrictContact O z₀
        have hGz_le2 : Gz.card ≤ 2 := by
          by_contra hgt; push Not at hgt
          rcases Finset.exists_subset_card_eq (show 3 ≤ Gz.card from hgt) with ⟨s, hs, hsc⟩
          rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨O₁, h1⟩
          let s1 := s.erase O₁
          have hs1 : s1.card = 2 := by rw [Finset.card_erase_of_mem h1, hsc]
          rcases Finset.card_pos.mp (by omega : 0 < s1.card) with ⟨O₂, h2⟩
          let s2 := s1.erase O₂
          have hs2 : s2.card = 1 := by rw [Finset.card_erase_of_mem h2, hs1]
          rcases Finset.card_pos.mp (by omega : 0 < s2.card) with ⟨O₃, h3⟩
          have h21 : O₂ ≠ O₁ := (Finset.mem_erase.mp h2).1
          have h32 : O₃ ≠ O₂ := (Finset.mem_erase.mp h3).1
          have h31 : O₃ ≠ O₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp h3).2).1
          exact hz₀V (Or.inl (Or.inl ⟨hz₀free, O₁, O₂, O₃, h21.symm, h31.symm, h32.symm,
            (Finset.mem_filter.mp (hs h1)).2,
            (Finset.mem_filter.mp (hs (Finset.mem_erase.mp h2).2)).2,
            (Finset.mem_filter.mp (hs (Finset.mem_erase.mp (Finset.mem_erase.mp h3).2).2)).2⟩))
        -- Map each `F ∈ Fiber E` to `(O, side) ∈ Gz × Bool`!
        let tag : Set Point3 → GenericContactSpec B scene × Bool := fun F =>
          if h : F ∈ Fiber E then (h.2.choose, h.2.choose_spec.choose_spec.choose)
          else (hF₀.2.choose, true)
        have hmaps : MapsTo tag (Fiber E)
            ((Gz ×ˢ (Finset.univ : Finset Bool) : Finset _) : Set _) := by
          intro F hF
          simp only [tag, hF, ↓reduceDIte, Finset.mem_coe, Finset.mem_product,
            Finset.mem_univ, and_true]
          exact Finset.mem_filter.mpr ⟨hG_fin.mem_toFinset.mpr trivial,
            (hF.2.choose_spec.choose_spec.choose_spec.2.2.1 z₀ hz₀).1⟩
        have hinj : InjOn tag (Fiber E) := by
          intro F₁ hF₁ F₂ hF₂ heq
          simp only [tag, hF₁, hF₂, ↓reduceDIte, Prod.mk.injEq] at heq
          rcases heq with ⟨hOeq, hseq⟩
          let O₁ := hF₁.2.choose
          let O₁' := hF₁.2.choose_spec.choose
          let s₁ := hF₁.2.choose_spec.choose_spec.choose
          have h1 : O₁ ≠ O₁' ∧ F₁ ∈ FreeFacesOf O₁ ∧
              (∀ z ∈ E, RealizesStrictContact O₁ z ∧ RealizesStrictContact O₁' z ∧
                z ∉ freeSpaceVertices B scene) ∧
              (∀ z ∈ E, ∃ r > 0,
                {w : Point3 | inner ℝ (contactNormal O₁) w = contactOffset O₁ ∧ ‖w - z‖ < r ∧
                  if s₁ then contactOffset O₁' < inner ℝ (contactNormal O₁') w
                  else inner ℝ (contactNormal O₁') w < contactOffset O₁'} ⊆ F₁) :=
            hF₁.2.choose_spec.choose_spec.choose_spec
          let O₂ := hF₂.2.choose
          let O₂' := hF₂.2.choose_spec.choose
          let s₂ := hF₂.2.choose_spec.choose_spec.choose
          have h2 : O₂ ≠ O₂' ∧ F₂ ∈ FreeFacesOf O₂ ∧
              (∀ z ∈ E, RealizesStrictContact O₂ z ∧ RealizesStrictContact O₂' z ∧
                z ∉ freeSpaceVertices B scene) ∧
              (∀ z ∈ E, ∃ r > 0,
                {w : Point3 | inner ℝ (contactNormal O₂) w = contactOffset O₂ ∧ ‖w - z‖ < r ∧
                  if s₂ then contactOffset O₂' < inner ℝ (contactNormal O₂') w
                  else inner ℝ (contactNormal O₂') w < contactOffset O₂'} ⊆ F₂) :=
            hF₂.2.choose_spec.choose_spec.choose_spec
          have hOeq' : O₁ = O₂ := hOeq
          have hseq' : s₁ = s₂ := hseq
          -- Since `Gz.card ≤ 2` and `O₁ ≠ O₁'`, `O₂ ≠ O₂'`, `O₁ = O₂` forces `O₁' = O₂'`!
          have hO'eq : O₁' = O₂' := by
            by_contra hne'
            have h1in : O₁ ∈ Gz := Finset.mem_filter.mpr
              ⟨hG_fin.mem_toFinset.mpr trivial, (h1.2.2.1 z₀ hz₀).1⟩
            have h1'in : O₁' ∈ Gz := Finset.mem_filter.mpr
              ⟨hG_fin.mem_toFinset.mpr trivial, (h1.2.2.1 z₀ hz₀).2.1⟩
            have h2'in : O₂' ∈ Gz := Finset.mem_filter.mpr
              ⟨hG_fin.mem_toFinset.mpr trivial, (h2.2.2.1 z₀ hz₀).2.1⟩
            have hsub3 : ({O₁, O₁', O₂'} : Finset _) ⊆ Gz := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hne12' : O₁ ≠ O₂' := by rw [hOeq']; exact h2.1
            have hcard3 : ({O₁, O₁', O₂'} : Finset _).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [h1.1, hne12']),
                Finset.card_insert_of_notMem (by simp [hne']), Finset.card_singleton]
            have := Finset.card_le_card hsub3; omega
          rcases h1.2.2.2 z₀ hz₀ with ⟨r₁, hr₁, hH₁⟩
          rcases h2.2.2.2 z₀ hz₀ with ⟨r₂, hr₂, hH₂⟩
          have hnc := contactNormals_nonparallel hgp hfaces_ne hpar_faces h1.1
            (h1.2.2.1 z₀ hz₀).1.toClosed (h1.2.2.1 z₀ hz₀).2.1.toClosed
          rcases (isOpen_in_plane_halfDisk
            (realizesClosedContact_mem_plane (h1.2.2.1 z₀ hz₀).1.toClosed)
            (realizesClosedContact_mem_plane (h1.2.2.1 z₀ hz₀).2.1.toClosed)
            hnc (lt_min hr₁ hr₂) s₁).1 with ⟨w, hw⟩
          have hw1 : w ∈ F₁ := hH₁ ⟨hw.1, lt_of_lt_of_le hw.2.1 (min_le_left _ _), hw.2.2⟩
          have hw2 : w ∈ F₂ := hH₂ (by
            refine ⟨by rw [← hOeq']; exact hw.1, lt_of_lt_of_le hw.2.1 (min_le_right _ _), ?_⟩
            rw [← hO'eq, ← hseq']; exact hw.2.2)
          rcases h1.2.1.2 with ⟨x₁, _, hF1eq⟩
          rcases h2.2.1.2 with ⟨x₂, _, hF2eq⟩
          have hF2eq' : F₂ = connectedComponentIn (S_of O₁) x₂ := by rw [hOeq']; exact hF2eq
          rw [hF1eq, hF2eq']
          exact (connectedComponentIn_eq (hF1eq ▸ hw1)).trans
            (connectedComponentIn_eq (hF2eq' ▸ hw2)).symm
        let Tfin : Finset (GenericContactSpec B scene × Bool) := Gz ×ˢ (Finset.univ : Finset Bool)
        have hTfin : (Tfin : Set (GenericContactSpec B scene × Bool)).Finite :=
          Finset.finite_toSet Tfin
        have hFfin : (Fiber E).Finite :=
          (hTfin.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj
        refine ⟨hFfin, ?_⟩
        have hle : (Fiber E).ncard ≤ Tfin.card := by
          rw [Set.ncard_eq_toFinset_card _ hFfin]
          exact Finset.card_le_card_of_injOn tag
            (fun F hF => hmaps (hFfin.mem_toFinset.mp hF))
            (fun F₁ h1 F₂ h2 => hinj (hFfin.mem_toFinset.mp h1) (hFfin.mem_toFinset.mp h2))
        simp only [Tfin, Finset.card_product, Finset.card_univ, Fintype.card_bool] at hle
        omega
      · rw [Set.not_nonempty_iff_eq_empty.mp hFne]; simp
  have hBcov : FacesB ⊆ ⋃ E ∈ (EdgeFin : Set _), Fiber E := by
    intro F hFB
    rcases hchargeB F hFB with ⟨E, O, O', side, hEmem, hne, hFO, hEp, hH⟩
    exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_coe.mpr (hEfin.mem_toFinset.mpr hEmem),
      ⟨hFB, O, O', side, hne, hFO, hEp, hH⟩⟩
  have hBU := ncard_biUnion_finset_le EdgeFin Fiber 4 (fun E hE => (hFiber_le E hE).1)
    (fun E hE => (hFiber_le E hE).2)
  have hBfin : FacesB.Finite := hBU.1.subset hBcov
  have hBcard : FacesB.ncard ≤ 4 * (freeSpaceEdges B scene).ncard := by
    have h1 := (Set.ncard_le_ncard hBcov hBU.1).trans hBU.2
    rw [← Set.ncard_eq_toFinset_card _ hEfin] at h1
    linarith
  -- Cover `freeSpaceFaces B scene ⊆ AllA ∪ FacesB`.
  have hFcov : freeSpaceFaces B scene ⊆ AllA ∪ FacesB := by
    intro F hF
    rcases hF with ⟨hFne, O, x, hxS, hFeq⟩
    have hFO : F ∈ FreeFacesOf O := ⟨hFne, x, hxS, hFeq⟩
    by_cases hbd : (closure F ∩ {v | RealizesStrictContact O v}) \ F ⊆ freeSpaceVertices B scene
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨O, Finset.mem_coe.mpr (hG_fin.mem_toFinset.mpr trivial),
        ⟨hFO, hbd⟩⟩)
    · rw [Set.not_subset] at hbd
      rcases hbd with ⟨y, hybd, hynotV⟩
      exact Or.inr ⟨⟨hFne, O, x, hxS, hFeq⟩, O, hFO, y, hybd, hynotV⟩
  have hTotFin : (AllA ∪ FacesB).Finite := hAllA_le.1.union hBfin
  refine ⟨hTotFin.subset hFcov, ?_⟩
  have hle := (Set.ncard_le_ncard hFcov hTotFin).trans (Set.ncard_union_le AllA FacesB)
  omega

/-- **Section 2 Free-Space Complexity Reduction** (`main.tex:125–136`):
Under standing general position, if the obstacle scene has linear feature complexity
(`|E| ≤ cE * n`, `|F| ≤ cF * n`), then `freeSpaceComplexity B scene` is bounded linearly in
`(TripleContactPlacements B scene).ncard` plus an explicit `O_B(n²)` term. -/
theorem card_freeSpaceComplexity_le (B : ConvexPolyhedralRobot) (scene : ObstacleScene)
    (hgp : InGeneralPosition B scene) (hfaces_ne : B.faces.Nonempty)
    (hpar_faces : ∀ F₁ ∈ B.faces, ∀ F₂ ∈ B.faces, F₁ ≠ F₂ → AreParallel3 F₁.normal F₂.normal →
      Disjoint F₁.toSet F₂.toSet)
    (htriple_fin : (TripleContactPlacements B scene).Finite) :
    let S_sing := B.vertices.card * scene.edgeCount + B.edges.card * scene.vertexCount
    let G := B.vertices.card * scene.faceCount + B.edges.card * scene.edgeCount +
      B.faces.card * scene.vertexCount
    freeSpaceComplexity B scene ≤
      36 * (TripleContactPlacements B scene).ncard +
      36 * (S_sing * G) + 36 * (B.vertices.card * scene.vertexCount) +
      5 * S_sing + 5 * G ^ 2 + G := by
  intro S_sing G
  have hV := card_freeSpaceVertices_le B scene hgp htriple_fin
  have hE := card_freeSpaceEdges_le B scene hgp hfaces_ne hpar_faces hV.1
  have hF := card_freeSpaceFaces_le B scene hgp hfaces_ne hpar_faces hV.1 hE.1
  simp only [freeSpaceComplexity_eq_add]
  have hVle := hV.2
  have hEle := hE.2
  have hFle := hF.2
  dsimp only [S_sing, G] at hVle hEle hFle ⊢
  omega

end

end Papers.arxiv_2510_22386

