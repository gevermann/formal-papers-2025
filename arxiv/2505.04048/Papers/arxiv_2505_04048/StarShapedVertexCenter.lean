module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Munch, Elena Xinyi Wang, Carola
   Wenk, "The Kinetic Hourglass Data Structure for Computing the Bottleneck Distance of Dynamic
   Data", arXiv:2505.04048, https://arxiv.org/abs/2505.04048. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_04048.StarShapedCenterSwap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Vertex-Center Critical Transitions for Star-Shaped PHTs

This module proves `Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂)` for swaps involving
`center ∈ K.vertices` (`h.v.1 = center` upward crossing in `step_vertex_center_up`, `h.u.1 = center`
downward crossing in `step_vertex_center_down`) and assembles the combined non-interior result
`step_above_or_center` covering all swaps with `h_{θ₀}(center) ≤ h_{θ₀}(h.u)`.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Shared Helpers for Vertex-Center Swaps -/

private theorem ge_k2_empty_of_center_eq {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} (hcenter : center ∈ K.space)
    (hstar : StarConvex ℝ center K.space) {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (huc : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) center) :
    let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
    (∀ m : Fin (genericOrder K hfin θ₁).length, k + 2 ≤ m.1 →
      elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m = []) ∧
    (∀ m : Fin (genericOrder K hfin θ₂).length, k + 2 ≤ m.1 →
      elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m = []) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  constructor
  · intro m hm
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    have hdeath := starShaped_death_le_center hfin hcenter hstar h1
      ((mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mpr ⟨m, hp⟩)
    obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hp
    have hgt₀ : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) p.2.1 := by
      rw [congrArg Prod.snd hpeq, ← huc]
      exact ge_k2_height_gt_crit hfin h10 hgen₁ h heq_uv huniq hm
    have hgt₁ := height_gt_center_left_of_crit_gt h10 hreg₁ hgt₀
    rcases hdeath.1 with hlt | heq
    · linarith
    · rw [heq] at hgt₀; exact lt_irrefl _ hgt₀
  · intro m hm
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    have hdeath := starShaped_death_le_center hfin hcenter hstar h2
      ((mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mpr ⟨m, hp⟩)
    obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hp
    have hm₁ : m.1 < (genericOrder K hfin θ₁).length := by have := h.len_eq; omega
    have heqm := h.eq_other m.1 hm₁ (by omega) (by omega)
    have hgt₀ : heightFn (unitVec θ₀) center < heightFn (unitVec θ₀) p.2.1 := by
      rw [congrArg Prod.snd hpeq, ← huc]
      have hgt := ge_k2_height_gt_crit hfin h10 hgen₁ h heq_uv huniq (m := ⟨m.1, hm₁⟩) hm
      change heightFn (unitVec θ₀) h.u.1 <
        heightFn (unitVec θ₀) ((genericOrder K hfin θ₁)[m.1]'hm₁).1 at hgt
      rwa [← heqm] at hgt
    have hgt₂ := height_gt_center_right_of_crit_gt h02 hreg₂ hgt₀
    rcases hdeath.1 with hlt | heq
    · linarith
    · rw [heq] at hgt₀; exact lt_irrefl _ hgt₀

private theorem step_empty_of_k_zero {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ₁ θ₀ θ₂ : ℝ}
    (hge₁ : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      ∀ m : Fin (genericOrder K hfin θ₁).length, 2 ≤ m.1 →
        elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m = [])
    (hge₂ : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      ∀ m : Fin (genericOrder K hfin θ₂).length, 2 ≤ m.1 →
        elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m = []) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have hnil : ∀ (ord : List K.vertices),
      (∀ m : Fin ord.length, 2 ≤ m.1 → elderStepPairs (oneSkeleton K) ord m = []) →
      ∀ p, p ∉ dgm0AllVertexPairs (oneSkeleton K) ord := by
    intro ord hge p hp
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) ord p).mp hp
    by_cases h0 : m.1 = 0
    · obtain ⟨c, _, _, _⟩ := (mem_elderStepPairs_iff (oneSkeleton K) ord m p).mp hm
      obtain ⟨_, hjk, _⟩ := compBirthIdx_spec c; omega
    · by_cases h1 : m.1 = 1
      · obtain ⟨c, _, ⟨c', _, hlt⟩, _⟩ := (mem_elderStepPairs_iff (oneSkeleton K) ord m p).mp hm
        obtain ⟨_, hc1, _⟩ := compBirthIdx_spec c
        obtain ⟨_, hc2, _⟩ := compBirthIdx_spec c'
        omega
      · rw [hge m (by omega)] at hm; cases hm
  have hD1 := hnil _ hge₁
  have hD2 := hnil _ hge₂
  exact ⟨{
    next := some
    prev := some
    next_mem := fun p hp => absurd hp (hD1 p)
    prev_mem := fun q hq => absurd hq (hD2 q)
    prev_next := fun p hp => absurd hp (hD1 p)
    next_prev := fun q hq => absurd hq (hD2 q)
    cont_at := fun p hp => absurd hp (hD1 p)
    surviving_off_diag := fun p hp => absurd hp (hD1 p)
    death_on_diag := fun p hp => absurd hp (hD1 p)
    birth_on_diag := fun q hq => absurd hq (hD2 q)
    birth_unique := fun q hq => absurd hq (hD2 q)
    birth_local_min := fun q hq => absurd hq (hD2 q)
    state_mono := fun p hp => absurd hp (hD1 p)
    angle_mono := fun p hp => absurd hp (hD1 p)
    switch_bounds := fun p hp => absurd hp (hD1 p)
    no_birth_and_death := Or.inl fun _ _ h => by cases h
  }⟩

/-- Helper: `compVertFinset` is preserved under `prefixIsoLe`. -/
theorem compVertFinset_prefixIsoLe {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {ord₁ ord₂ : List K.vertices} {k : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k)
    (c : (prefixGraph (oneSkeleton K) ord₁ k).ConnectedComponent) :
    compVertFinset hfin
        (SimpleGraph.ConnectedComponent.map (prefixIsoLe (oneSkeleton K) h le_rfl).toHom c) =
      compVertFinset hfin c := by
  let ep := prefixIsoLe (oneSkeleton K) h le_rfl
  ext v
  rw [mem_compVertFinset_iff, mem_compVertFinset_iff]
  constructor
  · rintro ⟨hv, hmk⟩
    have hv₁ : v ∈ prefixVerts ord₁ k := (prefixVerts_eq_of_le h le_rfl).symm ▸ hv
    have hEq : ep.symm ⟨v, hv⟩ = ⟨v, hv₁⟩ := Subtype.ext (prefixIsoLe_symm_apply_val _ _ _ _)
    have h1' := congrArg (SimpleGraph.ConnectedComponent.map ep.symm.toHom) hmk
    rw [map_prefixIsoLe_symm_apply] at h1'
    have hmk₁ : (prefixGraph (oneSkeleton K) ord₁ k).connectedComponentMk ⟨v, hv₁⟩ = c := by
      rw [← hEq]; exact h1'
    exact ⟨hv₁, hmk₁⟩
  · rintro ⟨hv, hmk⟩
    have hv₂ : v ∈ prefixVerts ord₂ k := (prefixVerts_eq_of_le h le_rfl) ▸ hv
    have hEq : ep ⟨v, hv⟩ = ⟨v, hv₂⟩ := Subtype.ext (prefixIsoLe_apply_val _ _ _ _)
    exact ⟨hv₂, by rw [← hEq, ← hmk]; rfl⟩

/-- Helper: `PrefixCompSlopeLt` transfers across `prefixIsoLe` when every vertex of
`prefixVerts ord₁ k` has unchanged `unwrappedAngle` between `θ₁` and `θ₂`. -/
theorem prefixCompSlopeLt_prefixIsoLe_iff {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ₁ θ₂ : ℝ} {k : ℕ}
    (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (hunwrap : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1)
    (c₁ c₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent) :
    PrefixCompSlopeLt center θ₁ c₁ c₂ ↔
      PrefixCompSlopeLt center θ₂
        (SimpleGraph.ConnectedComponent.map (prefixIsoLe (oneSkeleton K) h le_rfl).toHom c₁)
        (SimpleGraph.ConnectedComponent.map (prefixIsoLe (oneSkeleton K) h le_rfl).toHom c₂) := by
  let ep := prefixIsoLe (oneSkeleton K) h le_rfl
  rw [prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
  constructor
  · intro hlt u₁ u₂ hu₁ hu₂
    have h1' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
        (ep.symm u₁) = c₁ := by
      have := congrArg (SimpleGraph.ConnectedComponent.map ep.symm.toHom) hu₁
      rwa [map_prefixIsoLe_symm_apply] at this
    have h2' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
        (ep.symm u₂) = c₂ := by
      have := congrArg (SimpleGraph.ConnectedComponent.map ep.symm.toHom) hu₂
      rwa [map_prefixIsoLe_symm_apply] at this
    have hlt₁ := hlt (ep.symm u₁) (ep.symm u₂) h1' h2'
    rw [← unwrappedAngle_lt_iff center θ₁, hunwrap (ep.symm u₁), hunwrap (ep.symm u₂),
      unwrappedAngle_lt_iff center θ₂, prefixIsoLe_symm_apply_val,
      prefixIsoLe_symm_apply_val] at hlt₁
    exact hlt₁
  · intro hlt u₁ u₂ hu₁ hu₂
    have hlt₂ := hlt (ep u₁) (ep u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
    rw [prefixIsoLe_apply_val, prefixIsoLe_apply_val, ← unwrappedAngle_lt_iff center θ₂,
      ← hunwrap u₁, ← hunwrap u₂, unwrappedAngle_lt_iff center θ₁] at hlt₂
    exact hlt₂

/-- Helper: build an identity `TransitionStep` when `D₁ = D₂` and every pair keeps exact state and
angle. -/
theorem mkIdTransitionStep {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀)
    (hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (hD_iff : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      ∀ p, p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁) ↔
        p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂))
    (hinv : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
        (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
        pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hgen₁ θ₁ ⟨le_rfl, h10⟩
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hlt1_uv : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin h1 ⟨k, hk_len1⟩ ⟨k + 1, h.hk⟩).mp (by dsimp; omega)
  have hne_uv : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
      p ≠ (h.u, h.v) := by
    intro p hp hEq; subst hEq
    have hmem₂ := (hD_iff (h.u, h.v)).mp hp
    obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ hmem₂
    have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
    have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
      have := h.len_eq; have := h.hk; omega
    have hi_eq : i.1 = k + 1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
      (show (genericOrder K hfin θ₂)[i] = (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)] from
        hi.trans (h.u_eq.trans h.swap_k1.symm)))
    have hj_eq : j.1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
      (show (genericOrder K hfin θ₂)[j] = (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)] from
        hj.trans (h.v_eq.trans h.swap_k.symm)))
    omega
  exact ⟨{
    next := some
    prev := some
    next_mem := fun p hp q hq => by cases hq; exact (hD_iff p).mp hp
    prev_mem := fun q hq p hp => by cases hp; exact (hD_iff q).mpr hq
    prev_next := fun _ _ _ hq => by cases hq; rfl
    next_prev := fun _ _ _ hp => by cases hp; rfl
    cont_at := fun _ _ _ hq => by cases hq; rfl
    surviving_off_diag := fun p hp _ _ =>
      off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp (hne_uv p hp)
    death_on_diag := fun _ _ h => by cases h
    birth_on_diag := fun _ _ h => by cases h
    birth_unique := fun _ _ _ _ h => by cases h
    birth_local_min := fun _ _ h => by cases h
    state_mono := fun p hp q hq hr => by cases hq; exact (hinv p hp).1.mp hr
    angle_mono := fun p hp q hq _ => by cases hq; exact le_of_eq (hinv p hp).2.symm
    switch_bounds := fun p hp q hq hnr hr => by cases hq; exact absurd ((hinv p hp).1.mpr hr) hnr
    no_birth_and_death := Or.inl fun _ _ h => by cases h
  }⟩

/-! ## Case 3a: Upward Vertex-Center Crossing (`h.v.1 = center`) -/

/-- **Case 3a (Upward vertex-center crossing: `h.v.1 = center`, `0 < perp(h.u - center)`)**:
`S_v = Set.univ` (Lemma 8c), `S_u.Subsingleton` (Lemma 8), and every surviving pair keeps exact
`IsRightState` and `pairAngle` (using Lemma 8b and `unwrappedAngle_boundary_pos`). -/
theorem step_vertex_center_up {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (hp_pos : 0 < heightFn (perpVec θ₀) (h.u.1 - h.v.1))
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (hvc : h.v.1 = center) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have huc : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) center := hvc ▸ heq_uv
  have hu_ne_c : h.u.1 ≠ center := fun hEq => h.u_ne_v (Subtype.ext (hEq.trans hvc.symm))
  have hpw : 0 < heightFn (perpVec θ₀) (h.u.1 - center) := hvc ▸ hp_pos
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
  have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
    have := h.len_eq; have := h.hk; omega
  have hlt1_uv : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k, hk_len1⟩ ⟨k + 1, h.hk⟩).mp
      (by dsimp; omega)
  obtain ⟨hge_empty₁, hge_empty₂⟩ :=
    ge_k2_empty_of_center_eq hfin hcenter hstar h10 h02 hreg₁ hreg₂ h heq_uv huniq huc
  by_cases hk0 : k = 0
  · subst hk0; exact step_empty_of_k_zero hfin hge_empty₁ hge_empty₂
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  obtain ⟨a₀, ha₀_lt, hiff₀, hgap₀⟩ :=
    exists_crit_threshold_prefix_k hfin h10 hgen₁ h heq_uv huniq hkpos
  have ha₀_c : a₀ < heightFn (unitVec θ₀) center := huc ▸ ha₀_lt
  let e₀ := prefixSublevelIsoAtCrit hfin hiff₀
  let ep := prefixIsoLe (oneSkeleton K) h le_rfl
  let φ := SimpleGraph.ConnectedComponent.map ep.toHom
  let ψ := SimpleGraph.ConnectedComponent.map ep.symm.toHom
  have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoLe_apply_symm (oneSkeleton K) h le_rfl
  have hSu_sub :
      (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩).Subsingleton := by
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨x₁, hx₁, hadj₁⟩ := (mem_adjPrevComps_iff (oneSkeleton K) _ _ c₁).mp hc₁
    obtain ⟨x₂, hx₂, hadj₂⟩ := (mem_adjPrevComps_iff (oneSkeleton K) _ _ c₂).mp hc₂
    have heq_sub := starShaped_center_boundary_deg_le_one hfin hstar ha₀_c hu_ne_c huc
      (fun z hz => hgap₀ z (huc.symm ▸ hz)) (u₁ := e₀ x₁) (u₂ := e₀ x₂)
      (by rw [prefixSublevelIsoAtCrit_apply_val, h.u_eq]; exact hadj₁)
      (by rw [prefixSublevelIsoAtCrit_apply_val, h.u_eq]; exact hadj₂)
    have h1' : SimpleGraph.ConnectedComponent.map e₀.toHom c₁ =
        SimpleGraph.ConnectedComponent.map e₀.toHom c₂ := by rw [← hx₁, ← hx₂]; exact heq_sub
    have := congrArg (SimpleGraph.ConnectedComponent.map e₀.symm.toHom) h1'
    rwa [map_iso_symm_apply e₀, map_iso_symm_apply e₀] at this
  have hk_empty₁ : elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    obtain ⟨c, hc, ⟨c', hc', hlt⟩, _⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
    rw [hSu_sub hc hc'] at hlt; exact lt_irrefl _ hlt
  have hSv_all : ∀ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
      c ∈ adjV (oneSkeleton K) h := by
    intro c
    let e₂ := prefixSublevelIso hfin h2.isGeneric hkpos (le_of_lt hk_len2)
    let a₂ := heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[k - 1]'(by omega)).1
    have ha₂_c : a₂ < heightFn (unitVec θ₂) center := by
      have hvk : (genericOrder K hfin θ₂)[k]'hk_len2 = h.v := h.swap_k.trans h.v_eq.symm
      rw [← hvc, ← hvk]
      exact (genericOrder_strictMono_iff hfin h2.isGeneric ⟨k - 1, by omega⟩ ⟨k, hk_len2⟩).mp
        (by dsimp; omega)
    have huniq₂ : ∀ z : K.vertices, heightFn (unitVec θ₂) z.1 ≤ heightFn (unitVec θ₂) center →
        z.1 ≠ center → heightFn (unitVec θ₂) z.1 ≤ a₂ := by
      intro z hzle hzne
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ₂).complete z)
      have hjk : j < k := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact hzne (by rw [← hjeq, h.swap_k, ← h.v_eq, hvc])
        · have hlt := (genericOrder_strictMono_iff hfin h2.isGeneric ⟨k, hk_len2⟩ ⟨j, hj⟩).mp hgt
          change heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[k]'hk_len2).1 <
            heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[j]'hj).1 at hlt
          rw [h.swap_k, ← h.v_eq, hvc, hjeq] at hlt; linarith
      have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ₂)
        (i := ⟨j, hj⟩) (j := ⟨k - 1, by omega⟩) (by dsimp; omega)
      change heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[j]'hj).1 ≤ a₂ at hle
      rwa [hjeq] at hle
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      have hcvert : center ∈ K.vertices := hvc ▸ h.v.2
      obtain ⟨x, hx_eq, hadj_c⟩ := starShaped_center_adj_all_comps hfin hcvert hstar ha₂_c huniq₂
        (e₂ (ep u))
      have hx_val : (e₂.symm x).1 = x.1 :=
        prefixSublevelIso_symm_apply_val hfin h2.isGeneric hkpos (le_of_lt hk_len2) x
      have hx₁ : x.1 ∈ prefixVerts (genericOrder K hfin θ₁) k :=
        (prefixVerts_eq_of_le h le_rfl).symm ▸ (hx_val ▸ (e₂.symm x).2)
      have hx_img : e₂ (ep ⟨x.1, hx₁⟩) = x := by
        apply Subtype.ext
        rw [prefixSublevelIso_apply_val, prefixIsoLe_apply_val]
      have hcomp_eq : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
            ⟨x.1, hx₁⟩ =
          (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk u := by
        have h1' : SimpleGraph.ConnectedComponent.map e₂.toHom
              (SimpleGraph.ConnectedComponent.map ep.toHom
                ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
                  ⟨x.1, hx₁⟩)) =
            SimpleGraph.ConnectedComponent.map e₂.toHom
              (SimpleGraph.ConnectedComponent.map ep.toHom
                ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk u))
                  := by
          simp only [SimpleGraph.ConnectedComponent.map_mk]
          change (sublevelGraph (oneSkeleton K) (fun z : K.vertices => heightFn (unitVec θ₂) z.1)
              a₂).connectedComponentMk (e₂ (ep ⟨x.1, hx₁⟩)) = _
          rw [hx_img]; exact hx_eq
        have h2' := congrArg (SimpleGraph.ConnectedComponent.map e₂.symm.toHom) h1'
        rw [map_iso_symm_apply e₂, map_iso_symm_apply e₂] at h2'
        have h3' := congrArg (SimpleGraph.ConnectedComponent.map ep.symm.toHom) h2'
        rwa [map_iso_symm_apply ep, map_iso_symm_apply ep] at h3'
      have hv_eq_c : (⟨center, hcvert⟩ : K.vertices) = h.v := Subtype.ext hvc.symm
      exact (mem_adjV_iff (oneSkeleton K) h _).mpr ⟨⟨x.1, hx₁⟩, hcomp_eq, hv_eq_c ▸ hadj_c⟩
  have hSv_ne : (adjV (oneSkeleton K) h).Nonempty :=
    ⟨(prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
      ⟨(genericOrder K hfin θ₁)[0]'(by omega),
        (mem_prefixVerts_iff _ k _).mpr ⟨⟨0, by omega⟩, hkpos, rfl⟩⟩,
      hSv_all _⟩
  have hk1_empty₂ : elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩ =
    [] :=
    by
    rw [List.eq_nil_iff_forall_not_mem]; intro q hq
    obtain ⟨d, _, ⟨d', _, hlt⟩, _⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ q).mp hq
    let u₀ : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₂) (k + 1)} :=
      ⟨(genericOrder K hfin θ₂)[k]'hk_len2,
        (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨k, hk_len2⟩, Nat.lt_succ_self k, rfl⟩⟩
    have hto : ∀ a : (prefixGraph (oneSkeleton K)
          (genericOrder K hfin θ₂) (k + 1)).ConnectedComponent,
        a = (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) (k +
          1)).connectedComponentMk u₀ :=
      by
      intro a
      induction a using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        by_cases hxk : x.1 ∈ prefixVerts (genericOrder K hfin θ₂) k
        · let c := (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).connectedComponentMk
            ⟨x.1, hxk⟩
          have hc : c ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ := by
            rw [← hφψ c, adjPrevComps_ord2_k_iff]; exact hSv_all _
          rw [← prefixStepHom_mk (oneSkeleton K) (genericOrder K hfin θ₂) k hxk x.2]
          exact step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len2⟩ hc
        · obtain ⟨j, hjk1, hjeq⟩ := (mem_prefixVerts_iff _ (k + 1) x.1).mp x.2
          have hjk : j.1 = k := by
            by_contra hne'
            exact hxk ((mem_prefixVerts_iff _ k x.1).mpr ⟨j, by omega, hjeq⟩)
          congr 1; apply Subtype.ext; rw [← hjeq]
          change (genericOrder K hfin θ₂)[j.1]'j.2 = (genericOrder K hfin θ₂)[k]'hk_len2
          simp only [hjk]
    rw [(hto d).trans (hto d').symm] at hlt; exact lt_irrefl _ hlt
  have hunwrap_k : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 ∧
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₀ x.1.1 := by
    intro x
    have hlt₀ : heightFn (unitVec θ₀) x.1.1 < heightFn (unitVec θ₀) center :=
      huc ▸ prefixVerts_k_height_lt_crit hfin h10 hgen₁ h huniq x.2
    have hlt₁ := height_lt_center_left_of_crit_lt h10 hreg₁ hlt₀
    have hlt₂ := height_lt_center_right_of_crit_lt h02 hreg₂ hlt₀
    exact ⟨unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos]) hlt₁ hlt₂,
      unwrappedAngle_eq_of_endpoints h10 (by linarith [Real.pi_pos]) hlt₁ hlt₀⟩
  obtain ⟨c_ess, _, hcess_min⟩ := exists_min_compBirthIdx (oneSkeleton K) _ k hSv_ne
  have hcess_min_all :
      ∀ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
        compBirthIdx c_ess ≤ compBirthIdx c := fun c => hcess_min c (hSv_all c)
  have hcess_lt_k : compBirthIdx c_ess < k := (compBirthIdx_spec c_ess).2.1
  have hmin₂ : ∀ c' ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩,
      compBirthIdx (φ c_ess) ≤ compBirthIdx c' := by
    intro c' _
    rw [← hφψ c', compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
    exact hcess_min_all (ψ c')
  have hslope_φ : ∀ c₁ c₂,
      PrefixCompSlopeLt center θ₁ c₁ c₂ ↔ PrefixCompSlopeLt center θ₂ (φ c₁) (φ c₂) :=
    prefixCompSlopeLt_prefixIsoLe_iff hfin h fun x => (hunwrap_k x).1
  by_cases hSu_empty : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = ∅
  · let step := SimpleGraph.ConnectedComponent.map
      (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k)
    let du := (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k + 1)).connectedComponentMk
      ⟨h.u, (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩
    have hdu_k : compBirthIdx du = k := by
      have hle : compBirthIdx du ≤ k :=
        compBirthIdx_le (j := ⟨k, hk_len1⟩) (Nat.lt_succ_self k)
          (by congr 1; exact Subtype.ext h.u_eq.symm)
      by_contra hne'
      obtain ⟨hj, _, hspec⟩ := compBirthIdx_spec du
      have hxv : (genericOrder K hfin θ₁)[compBirthIdx du]'hj ∈
          prefixVerts (genericOrder K hfin θ₁) k :=
        (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, by dsimp; omega, rfl⟩
      have hnc' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
            ⟨_, hxv⟩ ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ := by
        rw [hSu_empty]; exact id
      have hset := compVertFinset_step_notMem hfin h.nodup₁ ⟨k, hk_len1⟩ _ hnc'
      have hu_in : h.u ∈ compVertFinset hfin
          (step ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
            ⟨_, hxv⟩)) := by
        rw [mem_compVertFinset_iff]
        refine ⟨(mem_prefixVerts_iff _ (k + 1) _).mpr
          ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, h.u_eq.symm⟩, ?_⟩
        exact hspec.symm.trans (prefixStepHom_mk _ _ _ hxv _).symm
      rw [hset, mem_compVertFinset_iff] at hu_in
      obtain ⟨j', hj'k, hj'eq⟩ := (mem_prefixVerts_iff _ k h.u).mp hu_in.1
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁)
        (show (genericOrder K hfin θ₁)[j'] = (genericOrder K hfin θ₁)[(⟨k, hk_len1⟩ : Fin _)] from
          hj'eq.trans h.u_eq))
      dsimp at this; omega
    have hdu_v : compBirthVert du = h.u := by
      rw [compBirthVert_eq, h.u_eq]
      obtain ⟨hj, _, _⟩ := compBirthIdx_spec du
      change (genericOrder K hfin θ₁)[compBirthIdx du]'hj = (genericOrder K hfin θ₁)[k]'hk_len1
      simp only [hdu_k]
    have htype2_inv : ∀ p, p ≠ (h.u, h.v) →
        p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩ →
        (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
        pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
      intro p hnp hp
      obtain ⟨d, hd, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
      rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d).mp hd with ⟨_, rfl⟩ | ⟨c, hc, rfl⟩
      · exact absurd (hpeq.trans (Prod.ext hdu_v h.v_eq.symm)) hnp
      have hnc : c ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ := by
        rw [hSu_empty]; exact id
      have hnc_ess : c_ess ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k,
        hk_len1⟩ := by
        rw [hSu_empty]; exact id
      have hb_c := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c hnc
      have hb_ess := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c_ess hnc_ess
      have hmin₁ : ∀ d₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩,
          compBirthIdx (step c_ess) ≤ compBirthIdx d₀ := by
        intro d₀ hd₀
        rw [hb_ess.1]
        rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d₀).mp hd₀ with ⟨_, rfl⟩ | ⟨c₀, _, rfl⟩
        · rw [hdu_k]; exact le_of_lt hcess_lt_k
        · have hnc₀ : c₀ ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ := by
            rw [hSu_empty]; exact id
          rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c₀ hnc₀).1]
          exact hcess_min_all c₀
      have hpb₁ : compBirthVert (step c) = p.1 := (congrArg Prod.fst hpeq).symm
      have hpd₁ : (genericOrder K hfin θ₁)[(⟨k + 1, h.hk⟩ : Fin _)] = p.2 :=
        (congrArg Prod.snd hpeq).symm
      have hpb₂ : compBirthVert (φ c) = p.1 := by
        rw [compBirthVert_prefixIsoLe (oneSkeleton K) h le_rfl, ← hb_c.2]; exact hpb₁
      have hpd₂ : (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)] = p.2 := h.swap_k.trans hpd₁
      have hset_c := compVertFinset_step_notMem hfin h.nodup₁ ⟨k, hk_len1⟩ c hnc
      have hset_ess := compVertFinset_step_notMem hfin h.nodup₁ ⟨k, hk_len1⟩ c_ess hnc_ess
      have hslope_step : PrefixCompSlopeLt center θ₁ (step c) (step c_ess) ↔
          PrefixCompSlopeLt center θ₁ c c_ess := by
        rw [prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
        constructor
        · intro hlt' u₁ u₂ hu₁ hu₂
          have h1' := hlt' (prefixStepHom (oneSkeleton K) _ k u₁)
            (prefixStepHom (oneSkeleton K) _ k u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
          rwa [prefixStepHom_apply_val, prefixStepHom_apply_val] at h1'
        · intro hlt' u₁ u₂ hu₁ hu₂
          have hv₁ : u₁.1 ∈ compVertFinset hfin c := by
            rw [← hset_c, mem_compVertFinset_iff]; exact ⟨u₁.2, hu₁⟩
          have hv₂ : u₂.1 ∈ compVertFinset hfin c_ess := by
            rw [← hset_ess, mem_compVertFinset_iff]; exact ⟨u₂.2, hu₂⟩
          obtain ⟨h1k, h1mk⟩ := (mem_compVertFinset_iff hfin c u₁.1).mp hv₁
          obtain ⟨h2k, h2mk⟩ := (mem_compVertFinset_iff hfin c_ess u₂.1).mp hv₂
          exact hlt' ⟨u₁.1, h1k⟩ ⟨u₂.1, h2k⟩ h1mk h2mk
      have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
        rw [isRightState_iff_of_witness hfin hd
            ((mem_adjPrevComps_k1_iff (oneSkeleton K) h _).mpr (Or.inr ⟨c_ess, hSv_all c_ess, rfl⟩))
            hmin₁ hpb₁ hpd₁,
          isRightState_iff_of_witness hfin ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c).mpr hc)
            ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_ess).mpr (hSv_all c_ess))
            hmin₂ hpb₂ hpd₂, hslope_step, hslope_φ]
      refine ⟨hstate_iff, ?_⟩
      have hp2c : p.2.1 = center := by
        rw [← hpd₁]; change ((genericOrder K hfin θ₁)[k + 1]'h.hk).1 = center
        rw [← h.v_eq]; exact hvc
      have himg : (compVertFinset hfin (step c)).image
            (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
          (compVertFinset hfin (φ c)).image
            (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
        rw [hset_c, compVertFinset_prefixIsoLe]
        refine Finset.image_congr fun v hv => ?_
        obtain ⟨hvk, _⟩ := (mem_compVertFinset_iff hfin c v).mp hv
        exact (hunwrap_k ⟨v, hvk⟩).1
      rw [pairAngle_eq_type2 hfin center θ₁ hp2c hpb₁ hpd₁,
        pairAngle_eq_type2 hfin center θ₂ hp2c hpb₂ hpd₂]
      by_cases hr : IsRightState K hfin center θ₁ p
      · have hr₂ := hstate_iff.mp hr; simp only [hr, hr₂, ↓reduceIte, himg]
      · have hr₂ := mt hstate_iff.mpr hr; simp only [hr, hr₂, ↓reduceIte, himg]
    have hinv_surv : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
        p ≠ (h.u, h.v) →
        (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
        pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
      intro p hp hne
      obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
      by_cases hlt : m.1 < k
      · exact state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
          (by linarith [Real.pi_pos]) h1 h2 h hlt hm
      · by_cases hmk : m.1 = k
        · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk; rw [this, hk_empty₁] at hm; cases hm
        · by_cases hmk1 : m.1 = k + 1
          · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1; rw [this] at hm; exact htype2_inv p hne hm
          · rw [hge_empty₁ m (by omega)] at hm; cases hm
    by_cases hadj : (oneSkeleton K).Adj h.u h.v
    · obtain ⟨_, huv_nin₂, hother⟩ := transposition_case_D (oneSkeleton K) h hSu_empty hSv_ne hadj
      exact ⟨{
        next := fun p => if p = (h.u, h.v) then none else some p
        prev := some
        next_mem := fun p hp q hq => by
          by_cases hpe : p = (h.u, h.v)
          · simp [hpe] at hq
          · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq
            subst hq; exact (hother p hpe).mp hp
        prev_mem := fun q hq p hp => by
          cases hp
          exact (hother q (fun hEq => huv_nin₂ (hEq ▸ hq))).mpr hq
        prev_next := fun p _ q hq => by
          by_cases hpe : p = (h.u, h.v)
          · simp [hpe] at hq
          · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq; rfl
        next_prev := fun q hq p hp => by
          cases hp; simp [show q ≠ (h.u, h.v) from fun hEq => huv_nin₂ (hEq ▸ hq)]
        cont_at := fun p _ q hq => by
          by_cases hpe : p = (h.u, h.v)
          · simp [hpe] at hq
          · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq; rfl
        surviving_off_diag := fun p hp q hq => by
          by_cases hpe : p = (h.u, h.v)
          · simp [hpe] at hq
          · exact off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp hpe
        death_on_diag := fun p _ hnone => by
          by_cases hpe : p = (h.u, h.v)
          · rw [hpe]; exact heq_uv
          · simp [hpe] at hnone
        birth_on_diag := fun _ _ h => by cases h
        birth_unique := fun _ _ _ _ h => by cases h
        birth_local_min := fun _ _ h => by cases h
        state_mono := fun p hp q hq hr => by
          by_cases hpe : p = (h.u, h.v)
          · simp [hpe] at hq
          · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq
            exact (hinv_surv p hp hpe).1.mp hr
        angle_mono := fun p hp q hq _ => by
          by_cases hpe : p = (h.u, h.v)
          · simp [hpe] at hq
          · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq
            exact le_of_eq (hinv_surv p hp hpe).2.symm
        switch_bounds := fun p hp q hq hnr hr => by
          by_cases hpe : p = (h.u, h.v)
          · simp [hpe] at hq
          · simp only [hpe, ↓reduceIte, Option.some.injEq] at hq; subst hq
            exact absurd ((hinv_surv p hp hpe).1.mpr hr) hnr
        no_birth_and_death := Or.inr fun _ _ h => by cases h
      }⟩
    · have heq_D := transposition_case_C (oneSkeleton K) h hSu_empty hSv_ne hadj
      refine mkIdTransitionStep hfin h10 hgen₁ h huniq heq_D fun p hp => hinv_surv p hp ?_
      intro hEq; subst hEq
      obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ ((heq_D _).mp hp)
      have hi_eq : i.1 = k + 1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
        (show (genericOrder K hfin θ₂)[i] =
            (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)] from
          hi.trans (h.u_eq.trans h.swap_k1.symm)))
      have hj_eq : j.1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
        (show (genericOrder K hfin θ₂)[j] =
            (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)] from
          hj.trans (h.v_eq.trans h.swap_k.symm)))
      omega
  · obtain ⟨c_w, hcw_u⟩ := Set.nonempty_iff_ne_empty.mpr hSu_empty
    let step := SimpleGraph.ConnectedComponent.map
      (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k)
    have hcw_leftmost :
        ∀ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
          c ≠ c_w → PrefixCompSlopeLt center θ₁ c_w c := by
      intro c hcne
      obtain ⟨x₁, hx₁, hadj₁⟩ := (mem_adjPrevComps_iff (oneSkeleton K) _ _ c_w).mp hcw_u
      obtain ⟨x₂, hx₂⟩ := c.exists_rep
      have hne_sub : SimpleGraph.ConnectedComponent.map e₀.toHom c_w ≠
          SimpleGraph.ConnectedComponent.map e₀.toHom c := by
        intro hEq
        have := congrArg (SimpleGraph.ConnectedComponent.map e₀.symm.toHom) hEq
        rw [map_iso_symm_apply e₀, map_iso_symm_apply e₀] at this; exact hcne this.symm
      have hlt_c := starShaped_center_boundary_extreme_pos hfin hstar ha₀_c huc hpw
        (fun z hz => hgap₀ z (huc.symm ▸ hz)) (u₁ := e₀ x₁) (u₂ := e₀ x₂)
        (by rw [prefixSublevelIsoAtCrit_apply_val, h.u_eq]; exact hadj₁)
        (by
          have hx₂' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
              x₂ = c := hx₂
          change SimpleGraph.ConnectedComponent.map e₀.toHom
              ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk x₁) ≠
            SimpleGraph.ConnectedComponent.map e₀.toHom
              ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk x₂)
          rw [hx₁, hx₂']; exact hne_sub)
      refine (prefixCompSlopeLt_iff_compSlopeLt_at_crit hfin h10 (by linarith [Real.pi_pos])
        hreg₁ ha₀_c hiff₀ c_w c).mpr ?_
      have h1' : (sublevelGraph (oneSkeleton K)
          (fun z : K.vertices => heightFn (unitVec θ₀) z.1) a₀).connectedComponentMk (e₀ x₁) =
          SimpleGraph.ConnectedComponent.map e₀.toHom c_w := by rw [← hx₁]; rfl
      have h2' : (sublevelGraph (oneSkeleton K)
          (fun z : K.vertices => heightFn (unitVec θ₀) z.1) a₀).connectedComponentMk (e₀ x₂) =
          SimpleGraph.ConnectedComponent.map e₀.toHom c := by rw [← hx₂]; rfl
      rwa [h1', h2'] at hlt_c
    have hu_angle : unwrappedAngle center θ₁ h.u.1 = θ₀ + Real.pi / 2 :=
      unwrappedAngle_boundary_pos huc hpw (by linarith [Real.pi_pos]) h10
    have hu_lt_all : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k},
        unwrappedAngle center θ₁ h.u.1 < unwrappedAngle center θ₁ x.1.1 := by
      intro x; rw [hu_angle, (hunwrap_k x).2]; exact (unwrappedAngle_mem_Ioo center θ₀ x.1.1).1
    have hstep_birth :
        ∀ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
          compBirthIdx (step c) = compBirthIdx c ∧ compBirthVert (step c) = compBirthVert c := by
      intro c
      by_cases hcc : c = c_w
      · subst hcc
        exact compBirthIdx_step_mem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ hcw_u hcw_u
          (fun c₀ hc₀ => le_of_eq (congrArg compBirthIdx (hSu_sub hcw_u hc₀)))
      · exact compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c
          (fun hc => hcc (hSu_sub hc hcw_u))
    have hstep_adj :
        ∀ d : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k + 1)).ConnectedComponent,
          d ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩ ↔
            ∃ c, d = step c := by
      intro d
      constructor
      · intro hd
        rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d).mp hd with ⟨_, rfl⟩ | ⟨c, _, rfl⟩
        · refine ⟨c_w, ?_⟩
          have h1' := step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len1⟩ hcw_u
          rw [show step c_w = SimpleGraph.ConnectedComponent.map
            (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k) c_w from rfl, h1']
          congr 1; exact Subtype.ext h.u_eq
        · exact ⟨c, rfl⟩
      · rintro ⟨c, rfl⟩
        exact (mem_adjPrevComps_k1_iff (oneSkeleton K) h _).mpr (Or.inr ⟨c, hSv_all c, rfl⟩)
    have hstep_eq_k : ∀ p, p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k +
      1, h.hk⟩ ↔
        p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ := by
      intro p
      rw [mem_elderStepPairs_iff, mem_elderStepPairs_ord2_k_iff (oneSkeleton K) h]
      constructor
      · rintro ⟨d, hd, ⟨d', hd', hlt⟩, rfl⟩
        obtain ⟨c, rfl⟩ := (hstep_adj d).mp hd
        obtain ⟨c', rfl⟩ := (hstep_adj d').mp hd'
        rw [(hstep_birth c).1, (hstep_birth c').1] at hlt
        exact ⟨c, hSv_all c, ⟨c', hSv_all c', hlt⟩, Prod.ext (hstep_birth c).2 h.v_eq.symm⟩
      · rintro ⟨c, _, ⟨c', _, hlt⟩, rfl⟩
        refine ⟨step c, (hstep_adj _).mpr ⟨c, rfl⟩,
          ⟨step c', (hstep_adj _).mpr ⟨c', rfl⟩,
            by rw [(hstep_birth c).1, (hstep_birth c').1]; exact hlt⟩,
          Prod.ext (hstep_birth c).2.symm h.v_eq⟩
    have hD_iff : ∀ p, p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁) ↔
        p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂) := by
      intro p; simp only [mem_dgm0AllVertexPairs_iff]
      constructor
      · rintro ⟨m, hm⟩
        by_cases hlt : m.1 < k
        · exact ⟨⟨m.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_eq_of_lt (oneSkeleton K) h hlt p).mpr hm⟩
        · by_cases hmk : m.1 = k
          · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk; rw [this, hk_empty₁] at hm; cases hm
          · by_cases hmk1 : m.1 = k + 1
            · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1
              rw [this] at hm; exact ⟨⟨k, hk_len2⟩, (hstep_eq_k p).mp hm⟩
            · rw [hge_empty₁ m (by omega)] at hm; cases hm
      · rintro ⟨m, hm⟩
        by_cases hlt : m.1 < k
        · exact ⟨⟨m.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_eq_of_lt (oneSkeleton K) h hlt p).mp hm⟩
        · by_cases hmk : m.1 = k
          · have : m = ⟨k, hk_len2⟩ := Fin.ext hmk
            rw [this] at hm; exact ⟨⟨k + 1, h.hk⟩, (hstep_eq_k p).mpr hm⟩
          · by_cases hmk1 : m.1 = k + 1
            · have : m = ⟨k + 1, hk1_len2⟩ := Fin.ext hmk1; rw [this, hk1_empty₂] at hm; cases hm
            · rw [hge_empty₂ m (by omega)] at hm; cases hm
    refine mkIdTransitionStep hfin h10 hgen₁ h huniq hD_iff fun p hp => ?_
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
    by_cases hlt : m.1 < k
    · exact state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
        (by linarith [Real.pi_pos]) h1 h2 h hlt hm
    · by_cases hmk : m.1 = k
      · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk; rw [this, hk_empty₁] at hm; cases hm
      · by_cases hmk1 : m.1 = k + 1
        · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1; rw [this] at hm
          obtain ⟨d, hd, ⟨d', hd', hlt'⟩, hpeq⟩ :=
            (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hm
          obtain ⟨c, rfl⟩ := (hstep_adj d).mp hd
          obtain ⟨c', rfl⟩ := (hstep_adj d').mp hd'
          rw [(hstep_birth c).1, (hstep_birth c').1] at hlt'
          have hc_ne_ess : c ≠ c_ess := fun hEq => by
            rw [hEq] at hlt'; exact not_lt_of_ge (hcess_min_all c') hlt'
          have hmin₁ : ∀ d₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩,
              compBirthIdx (step c_ess) ≤ compBirthIdx d₀ := by
            intro d₀ hd₀; obtain ⟨c₀, rfl⟩ := (hstep_adj d₀).mp hd₀
            rw [(hstep_birth c_ess).1, (hstep_birth c₀).1]; exact hcess_min_all c₀
          have hpb₁ : compBirthVert (step c) = p.1 := (congrArg Prod.fst hpeq).symm
          have hpd₁ : (genericOrder K hfin θ₁)[(⟨k + 1, h.hk⟩ : Fin _)] = p.2 :=
            (congrArg Prod.snd hpeq).symm
          have hpb₂ : compBirthVert (φ c) = p.1 := by
            rw [compBirthVert_prefixIsoLe (oneSkeleton K) h le_rfl, ← (hstep_birth c).2]; exact hpb₁
          have hpd₂ : (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)] = p.2 := h.swap_k.trans hpd₁
          have hstep_ne : step c ≠ step c_ess := fun hEq =>
            hc_ne_ess (by
              rcases (prefixStep_merge_iff (oneSkeleton K) h.nodup₁
                ⟨k, hk_len1⟩ c c_ess).mp hEq with h1' | ⟨hc1, hc2⟩
              · exact h1'
              · exact hSu_sub hc1 hc2)
          have hslope_step : PrefixCompSlopeLt center θ₁ (step c) (step c_ess) ↔
              PrefixCompSlopeLt center θ₁ c c_ess := by
            have hlt_c1 : heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k]'hk_len1).1 <
                heightFn (unitVec θ₁) center := by rw [← h.u_eq, ← hvc]; exact hlt1_uv
            constructor
            · intro hlt''
              rw [prefixCompSlopeLt_iff] at hlt'' ⊢
              intro u₁ u₂ hu₁ hu₂
              have h1' := hlt'' (prefixStepHom (oneSkeleton K) _ k u₁)
                (prefixStepHom (oneSkeleton K) _ k u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
              rwa [prefixStepHom_apply_val, prefixStepHom_apply_val] at h1'
            · intro hlt''
              rcases prefixCompSlopeLt_trichotomous hfin hstar h1.isGeneric (Nat.succ_pos k)
                  (le_of_lt h.hk) hlt_c1 (step c) (step c_ess) with h12 | hEq | h21
              · exact h12
              · exact absurd hEq hstep_ne
              · exfalso
                obtain ⟨u₁, hu₁⟩ := c.exists_rep; obtain ⟨u₂, hu₂⟩ := c_ess.exists_rep
                have ha := (prefixCompSlopeLt_iff.mp hlt'') u₁ u₂ hu₁ hu₂
                have hb := (prefixCompSlopeLt_iff.mp h21) (prefixStepHom (oneSkeleton K) _ k u₂)
                  (prefixStepHom (oneSkeleton K) _ k u₁) (by rw [← hu₂]; rfl) (by rw [← hu₁]; rfl)
                rw [prefixStepHom_apply_val, prefixStepHom_apply_val] at hb
                linarith
          have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
            rw [isRightState_iff_of_witness hfin hd ((hstep_adj _).mpr ⟨c_ess,
              rfl⟩) hmin₁ hpb₁ hpd₁,
              isRightState_iff_of_witness hfin
                ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c).mpr (hSv_all c))
                ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_ess).mpr (hSv_all c_ess))
                hmin₂ hpb₂ hpd₂, hslope_step, hslope_φ]
          refine ⟨hstate_iff, ?_⟩
          have hp2c : p.2.1 = center := by
            rw [← hpd₁]; change ((genericOrder K hfin θ₁)[k + 1]'h.hk).1 = center
            rw [← h.v_eq]; exact hvc
          rw [pairAngle_eq_type2 hfin center θ₁ hp2c hpb₁ hpd₁,
            pairAngle_eq_type2 hfin center θ₂ hp2c hpb₂ hpd₂]
          by_cases hcc : c = c_w
          · have hr₁ : IsRightState K hfin center θ₁ p := by
              rw [isRightState_iff_of_witness hfin hd ((hstep_adj _).mpr ⟨c_ess, rfl⟩)
                  hmin₁ hpb₁ hpd₁, hslope_step, hcc]
              exact hcw_leftmost c_ess (hcc ▸ hc_ne_ess.symm)
            have hr₂ := hstate_iff.mp hr₁
            simp only [hr₁, hr₂, ↓reduceIte]
            have hset₁ : compVertFinset hfin (step c) = insert h.u (compVertFinset hfin c) := by
              rw [hcc, h.u_eq]
              exact compVertFinset_step_singleton hfin h.nodup₁ ⟨k, hk_len1⟩ c_w hcw_u hSu_sub
            have himg_k : (compVertFinset hfin c).image
                  (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
                (compVertFinset hfin (φ c)).image
                  (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
              rw [compVertFinset_prefixIsoLe]
              refine Finset.image_congr fun v hv => ?_
              obtain ⟨hvk, _⟩ := (mem_compVertFinset_iff hfin c v).mp hv
              exact (hunwrap_k ⟨v, hvk⟩).1
            have hs_ne : ((compVertFinset hfin c).image
                (fun v : K.vertices => unwrappedAngle center θ₁ v.1)).Nonempty := by
              obtain ⟨u₀, hu₀⟩ := c.exists_rep
              exact ⟨_, Finset.mem_image.mpr ⟨u₀.1, (mem_compVertFinset_iff hfin c u₀.1).mpr
                ⟨u₀.2, hu₀⟩, rfl⟩⟩
            have hlt_img : ∀ x ∈ (compVertFinset hfin c).image
                (fun v : K.vertices => unwrappedAngle center θ₁ v.1),
                unwrappedAngle center θ₁ h.u.1 < x := by
              rintro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨hvk, _⟩ := (mem_compVertFinset_iff hfin c v).mp hv; exact hu_lt_all ⟨v, hvk⟩
            have h1' : (compVertFinset hfin (step c)).image
                  (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
                insert (unwrappedAngle center θ₁ h.u.1)
                  ((compVertFinset hfin c).image
                    (fun v : K.vertices => unwrappedAngle center θ₁ v.1)) := by
              rw [hset₁, Finset.image_insert]
            calc ((compVertFinset hfin (step c)).image
                    (fun v : K.vertices => unwrappedAngle center θ₁ v.1)).max' _
                = (insert (unwrappedAngle center θ₁ h.u.1)
                    ((compVertFinset hfin c).image
                      (fun v : K.vertices => unwrappedAngle center θ₁ v.1))).max'
                    (Finset.insert_nonempty _ _) := by congr 1
              _ = ((compVertFinset hfin c).image
                    (fun v : K.vertices => unwrappedAngle center θ₁ v.1)).max' hs_ne :=
                  finset_max'_insert_of_lt hs_ne hlt_img
              _ = ((compVertFinset hfin (φ c)).image
                    (fun v : K.vertices => unwrappedAngle center θ₂ v.1)).max' _ := by congr 1
          · have hset₁ := compVertFinset_step_notMem hfin h.nodup₁ ⟨k, hk_len1⟩ c
              (fun hc => hcc (hSu_sub hc hcw_u))
            have himg : (compVertFinset hfin (step c)).image
                  (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
                (compVertFinset hfin (φ c)).image
                  (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
              rw [hset₁, compVertFinset_prefixIsoLe]
              refine Finset.image_congr fun v hv => ?_
              obtain ⟨hvk, _⟩ := (mem_compVertFinset_iff hfin c v).mp hv
              exact (hunwrap_k ⟨v, hvk⟩).1
            by_cases hr : IsRightState K hfin center θ₁ p
            · have hr₂ := hstate_iff.mp hr; simp only [hr, hr₂, ↓reduceIte, himg]
            · have hr₂ := mt hstate_iff.mpr hr; simp only [hr, hr₂, ↓reduceIte, himg]
        · rw [hge_empty₁ m (by omega)] at hm; cases hm

/-! ## Case 3b: Downward Vertex-Center Crossing (`h.u.1 = center`) -/

/-- **Case 3b (Downward vertex-center crossing: `h.u.1 = center`, `perp(h.v - center) < 0`)**:
Exact dual of `step_vertex_center_up`, using Lemma 8c at `θ₁`, Lemma 8/8b at `θ₀`, and
`unwrappedAngle_boundary_neg`. -/
theorem step_vertex_center_down {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (hp_pos : 0 < heightFn (perpVec θ₀) (h.u.1 - h.v.1))
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (huc_eq : h.u.1 = center) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have hvc : heightFn (unitVec θ₀) h.v.1 = heightFn (unitVec θ₀) center := huc_eq ▸ heq_uv.symm
  have hv_ne_c : h.v.1 ≠ center := fun hEq => h.u_ne_v (Subtype.ext (huc_eq.trans hEq.symm))
  have hpw : heightFn (perpVec θ₀) (h.v.1 - center) < 0 := by
    rw [← huc_eq, heightFn_sub] at *; linarith
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
  have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
    have := h.len_eq; have := h.hk; omega
  have hlt1_uv : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k, hk_len1⟩ ⟨k + 1, h.hk⟩).mp
      (by dsimp; omega)
  have hlt2_vu : heightFn (unitVec θ₂) h.v.1 < heightFn (unitVec θ₂) h.u.1 := by
    have hlt := (genericOrder_strictMono_iff hfin h2.isGeneric ⟨k, hk_len2⟩ ⟨k + 1, hk1_len2⟩).mp
      (by dsimp; omega)
    change heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[k]'hk_len2).1 <
      heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[k + 1]'hk1_len2).1 at hlt
    rwa [h.swap_k, h.swap_k1, ← h.v_eq, ← h.u_eq] at hlt
  obtain ⟨hge_empty₁, hge_empty₂⟩ := ge_k2_empty_of_center_eq hfin hcenter hstar h10 h02 hreg₁
    hreg₂ h heq_uv huniq (by rw [huc_eq])
  by_cases hk0 : k = 0
  · subst hk0; exact step_empty_of_k_zero hfin hge_empty₁ hge_empty₂
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  obtain ⟨a₀, ha₀_lt, hiff₀, hgap₀⟩ :=
    exists_crit_threshold_prefix_k hfin h10 hgen₁ h heq_uv huniq hkpos
  have ha₀_c : a₀ < heightFn (unitVec θ₀) center := huc_eq ▸ ha₀_lt
  let e₀ := prefixSublevelIsoAtCrit hfin hiff₀
  let ep := prefixIsoLe (oneSkeleton K) h le_rfl
  let φ := SimpleGraph.ConnectedComponent.map ep.toHom
  let ψ := SimpleGraph.ConnectedComponent.map ep.symm.toHom
  have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoLe_apply_symm (oneSkeleton K) h le_rfl
  have hSv_sub : (adjV (oneSkeleton K) h).Subsingleton := by
    intro c₁ hc₁ c₂ hc₂
    obtain ⟨x₁, hx₁, hadj₁⟩ := (mem_adjV_iff (oneSkeleton K) h c₁).mp hc₁
    obtain ⟨x₂, hx₂, hadj₂⟩ := (mem_adjV_iff (oneSkeleton K) h c₂).mp hc₂
    have heq_sub := starShaped_center_boundary_deg_le_one hfin hstar ha₀_c hv_ne_c hvc
      (fun z hz => hgap₀ z (huc_eq.symm ▸ hz)) (u₁ := e₀ x₁) (u₂ := e₀ x₂)
      (by rw [prefixSublevelIsoAtCrit_apply_val]; exact hadj₁)
      (by rw [prefixSublevelIsoAtCrit_apply_val]; exact hadj₂)
    have h1' : SimpleGraph.ConnectedComponent.map e₀.toHom c₁ =
        SimpleGraph.ConnectedComponent.map e₀.toHom c₂ := by rw [← hx₁, ← hx₂]; exact heq_sub
    have := congrArg (SimpleGraph.ConnectedComponent.map e₀.symm.toHom) h1'
    rwa [map_iso_symm_apply e₀, map_iso_symm_apply e₀] at this
  have hk_empty₂ : elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro q hq
    obtain ⟨c, hc, ⟨c', hc', hlt⟩, _⟩ := (mem_elderStepPairs_ord2_k_iff (oneSkeleton K) h q).mp hq
    rw [hSv_sub hc hc'] at hlt; exact lt_irrefl _ hlt
  have hSu_all : ∀ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
      c ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ := by
    intro c
    let e₁ := prefixSublevelIso hfin h1.isGeneric hkpos (le_of_lt hk_len1)
    let a₁ := heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k - 1]'(by omega)).1
    have ha₁_c : a₁ < heightFn (unitVec θ₁) center := by
      rw [← huc_eq, h.u_eq]
      exact (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k - 1, by omega⟩ ⟨k, hk_len1⟩).mp
        (by dsimp; omega)
    have huniq₁ : ∀ z : K.vertices, heightFn (unitVec θ₁) z.1 ≤ heightFn (unitVec θ₁) center →
        z.1 ≠ center → heightFn (unitVec θ₁) z.1 ≤ a₁ := by
      intro z hzle hzne
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((genericOrder_sorted K hfin θ₁).complete z)
      have hjk : j < k := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · exact hzne (by rw [← hjeq, ← h.u_eq, huc_eq])
        · have hlt := (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k, hk_len1⟩ ⟨j, hj⟩).mp hgt
          change heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k]'hk_len1).1 <
            heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[j]'hj).1 at hlt
          rw [← h.u_eq, huc_eq, hjeq] at hlt; linarith
      have hle := sortedVertexOrder_mono (genericOrder_sorted K hfin θ₁)
        (i := ⟨j, hj⟩) (j := ⟨k - 1, by omega⟩) (by dsimp; omega)
      change heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[j]'hj).1 ≤ a₁ at hle
      rwa [hjeq] at hle
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ u =>
      have hcvert : center ∈ K.vertices := huc_eq ▸ h.u.2
      obtain ⟨x, hx_eq, hadj_c⟩ := starShaped_center_adj_all_comps hfin hcvert hstar ha₁_c huniq₁
        (e₁ u)
      have hx_val : (e₁.symm x).1 = x.1 :=
        prefixSublevelIso_symm_apply_val hfin h1.isGeneric hkpos (le_of_lt hk_len1) x
      have hx₁ : x.1 ∈ prefixVerts (genericOrder K hfin θ₁) k := hx_val ▸ (e₁.symm x).2
      have hx_img : e₁ ⟨x.1, hx₁⟩ = x := by
        apply Subtype.ext; rw [prefixSublevelIso_apply_val]
      have hcomp_eq : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
            ⟨x.1, hx₁⟩ =
          (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk u := by
        have h1' : SimpleGraph.ConnectedComponent.map e₁.toHom
              ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
                ⟨x.1, hx₁⟩) =
            SimpleGraph.ConnectedComponent.map e₁.toHom
              ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk u)
                := by
          simp only [SimpleGraph.ConnectedComponent.map_mk]
          change (sublevelGraph (oneSkeleton K) (fun z : K.vertices => heightFn (unitVec θ₁) z.1)
              a₁).connectedComponentMk (e₁ ⟨x.1, hx₁⟩) = _
          rw [hx_img]; exact hx_eq
        have := congrArg (SimpleGraph.ConnectedComponent.map e₁.symm.toHom) h1'
        rwa [map_iso_symm_apply e₁, map_iso_symm_apply e₁] at this
      have hu_eq_c : (⟨center, hcvert⟩ : K.vertices) = (genericOrder K hfin θ₁)[k]'hk_len1 :=
        Subtype.ext (by rw [← h.u_eq, huc_eq])
      exact (mem_adjPrevComps_iff (oneSkeleton K) _ _ _).mpr ⟨⟨x.1, hx₁⟩, hcomp_eq,
        hu_eq_c ▸ hadj_c⟩
  have hSu_ne : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩).Nonempty :=
    ⟨(prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
      ⟨(genericOrder K hfin θ₁)[0]'(by omega),
        (mem_prefixVerts_iff _ k _).mpr ⟨⟨0, by omega⟩, hkpos, rfl⟩⟩,
      hSu_all _⟩
  have hk1_empty₁ : elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]; intro p hp
    obtain ⟨d, _, ⟨d', _, hlt⟩, _⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
    let u₀ : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) (k + 1)} :=
      ⟨(genericOrder K hfin θ₁)[k]'hk_len1,
        (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, rfl⟩⟩
    have hto : ∀ a : (prefixGraph (oneSkeleton K)
          (genericOrder K hfin θ₁) (k + 1)).ConnectedComponent,
        a = (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k +
          1)).connectedComponentMk u₀ :=
      by
      intro a
      induction a using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        by_cases hxk : x.1 ∈ prefixVerts (genericOrder K hfin θ₁) k
        · rw [← prefixStepHom_mk (oneSkeleton K) (genericOrder K hfin θ₁) k hxk x.2]
          exact step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len1⟩ (hSu_all _)
        · obtain ⟨j, hjk1, hjeq⟩ := (mem_prefixVerts_iff _ (k + 1) x.1).mp x.2
          have hjk : j.1 = k := by
            by_contra hne'
            exact hxk ((mem_prefixVerts_iff _ k x.1).mpr ⟨j, by omega, hjeq⟩)
          congr 1; apply Subtype.ext; rw [← hjeq]
          change (genericOrder K hfin θ₁)[j.1]'j.2 = (genericOrder K hfin θ₁)[k]'hk_len1
          simp only [hjk]
    rw [(hto d).trans (hto d').symm] at hlt; exact lt_irrefl _ hlt
  have hunwrap_k : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 ∧
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₀ x.1.1 := by
    intro x
    have hlt₀ : heightFn (unitVec θ₀) x.1.1 < heightFn (unitVec θ₀) center :=
      huc_eq ▸ prefixVerts_k_height_lt_crit hfin h10 hgen₁ h huniq x.2
    have hlt₁ := height_lt_center_left_of_crit_lt h10 hreg₁ hlt₀
    have hlt₂ := height_lt_center_right_of_crit_lt h02 hreg₂ hlt₀
    exact ⟨unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos]) hlt₁ hlt₂,
      unwrappedAngle_eq_of_endpoints h10 (by linarith [Real.pi_pos]) hlt₁ hlt₀⟩
  obtain ⟨c_ess, _, hcess_min⟩ := exists_min_compBirthIdx (oneSkeleton K) _ k hSu_ne
  have hcess_min_all :
      ∀ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
        compBirthIdx c_ess ≤ compBirthIdx c := fun c => hcess_min c (hSu_all c)
  have hcess_lt_k : compBirthIdx c_ess < k := (compBirthIdx_spec c_ess).2.1
  have hslope_φ : ∀ c₁ c₂,
      PrefixCompSlopeLt center θ₁ c₁ c₂ ↔ PrefixCompSlopeLt center θ₂ (φ c₁) (φ c₂) :=
    prefixCompSlopeLt_prefixIsoLe_iff hfin h fun x => (hunwrap_k x).1
  have hSu2_all :
      ∀ c' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).ConnectedComponent,
      c' ∈ adjV (oneSkeleton K) h.symm := by
    intro c'
    obtain ⟨x, hx, hadj⟩ := (mem_adjPrevComps_iff (oneSkeleton K) (genericOrder K hfin θ₁)
      ⟨k, hk_len1⟩ (ψ c')).mp (hSu_all (ψ c'))
    exact (mem_adjV_iff (oneSkeleton K) h.symm c').mpr ⟨ep x, by rw [← hφψ c', ← hx]; rfl,
      by rw [prefixIsoLe_apply_val, h.symm_v, h.u_eq]; exact hadj⟩
  let step₂ := SimpleGraph.ConnectedComponent.map
    (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k)
  by_cases hSv_empty : adjV (oneSkeleton K) h = ∅
  · have hSu2_empty : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ = ∅ := by
      ext c'; simp only [Set.mem_empty_iff_false, iff_false]; intro hc'
      rw [← hφψ c', adjPrevComps_ord2_k_iff, hSv_empty] at hc'; exact hc'
    let dv := (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) (k + 1)).connectedComponentMk
      ⟨h.symm.u, (mem_prefixVerts_iff _ (k + 1) _).mpr
        ⟨⟨k, hk_len2⟩, Nat.lt_succ_self k, h.symm.u_eq.symm⟩⟩
    have hdv_k : compBirthIdx dv = k := by
      have hle : compBirthIdx dv ≤ k :=
        compBirthIdx_le (j := ⟨k, hk_len2⟩) (Nat.lt_succ_self k)
          (by congr 1; exact Subtype.ext h.symm.u_eq.symm)
      by_contra hne'
      obtain ⟨hj, _, hspec⟩ := compBirthIdx_spec dv
      have hxv : (genericOrder K hfin θ₂)[compBirthIdx dv]'hj ∈
          prefixVerts (genericOrder K hfin θ₂) k :=
        (mem_prefixVerts_iff _ k _).mpr ⟨⟨_, hj⟩, by dsimp; omega, rfl⟩
      have hnc' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).connectedComponentMk
            ⟨_, hxv⟩ ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ := by
        rw [hSu2_empty]; exact id
      have hset := compVertFinset_step_notMem hfin h.nodup₂ ⟨k, hk_len2⟩ _ hnc'
      have hv_in : h.symm.u ∈ compVertFinset hfin
          (step₂ ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).connectedComponentMk
            ⟨_, hxv⟩)) := by
        rw [mem_compVertFinset_iff]
        refine ⟨(mem_prefixVerts_iff _ (k + 1) _).mpr
          ⟨⟨k, hk_len2⟩, Nat.lt_succ_self k, h.symm.u_eq.symm⟩, ?_⟩
        exact hspec.symm.trans (prefixStepHom_mk _ _ _ hxv _).symm
      rw [hset, mem_compVertFinset_iff] at hv_in
      obtain ⟨j', hj'k, hj'eq⟩ := (mem_prefixVerts_iff _ k h.symm.u).mp hv_in.1
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
        (show (genericOrder K hfin θ₂)[j'] = (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)] from
          hj'eq.trans h.symm.u_eq))
      dsimp at this; omega
    have htype2_inv : ∀ p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩,
        (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
        pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
      intro p hp
      obtain ⟨c, hc, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
      have hnc : φ c ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ := by
        rw [hSu2_empty]; exact id
      have hnc_ess : φ c_ess ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂)
          ⟨k, hk_len2⟩ := by rw [hSu2_empty]; exact id
      have hb_c := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ (φ c) hnc
      have hb_ess := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k,
        hk_len2⟩ (φ c_ess) hnc_ess
      have hmin₂ : ∀ d₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩,
          compBirthIdx (step₂ (φ c_ess)) ≤ compBirthIdx d₀ := by
        intro d₀ hd₀
        rw [hb_ess.1, compBirthIdx_prefixIsoLe (oneSkeleton K) h le_rfl]
        rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm d₀).mp hd₀ with
            ⟨_, rfl⟩ | ⟨c₀', _, rfl⟩
        · rw [hdv_k]; exact le_of_lt hcess_lt_k
        · have hnc₀ : c₀' ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ := by
            rw [hSu2_empty]; exact id
          rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ c₀' hnc₀).1,
            ← hφψ c₀', compBirthIdx_prefixIsoLe]
          exact hcess_min_all (ψ c₀')
      have hpb₁ : compBirthVert c = p.1 := (congrArg Prod.fst hpeq).symm
      have hpd₁ : (genericOrder K hfin θ₁)[(⟨k, hk_len1⟩ : Fin _)] = p.2 :=
        (congrArg Prod.snd hpeq).symm
      have hpb₂ : compBirthVert (step₂ (φ c)) = p.1 := by
        rw [hb_c.2, compBirthVert_prefixIsoLe (oneSkeleton K) h le_rfl]; exact hpb₁
      have hpd₂ : (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)] = p.2 :=
        h.swap_k1.trans hpd₁
      have hset_c := compVertFinset_step_notMem hfin h.nodup₂ ⟨k, hk_len2⟩ (φ c) hnc
      have hset_ess := compVertFinset_step_notMem hfin h.nodup₂ ⟨k, hk_len2⟩ (φ c_ess) hnc_ess
      have hslope_step : PrefixCompSlopeLt center θ₂ (step₂ (φ c)) (step₂ (φ c_ess)) ↔
          PrefixCompSlopeLt center θ₂ (φ c) (φ c_ess) := by
        rw [prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
        constructor
        · intro hlt' u₁ u₂ hu₁ hu₂
          have h1' := hlt' (prefixStepHom (oneSkeleton K) _ k u₁)
            (prefixStepHom (oneSkeleton K) _ k u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
          rwa [prefixStepHom_apply_val, prefixStepHom_apply_val] at h1'
        · intro hlt' u₁ u₂ hu₁ hu₂
          have hv₁ : u₁.1 ∈ compVertFinset hfin (φ c) := by
            rw [← hset_c, mem_compVertFinset_iff]; exact ⟨u₁.2, hu₁⟩
          have hv₂ : u₂.1 ∈ compVertFinset hfin (φ c_ess) := by
            rw [← hset_ess, mem_compVertFinset_iff]; exact ⟨u₂.2, hu₂⟩
          obtain ⟨h1k, h1mk⟩ := (mem_compVertFinset_iff hfin (φ c) u₁.1).mp hv₁
          obtain ⟨h2k, h2mk⟩ := (mem_compVertFinset_iff hfin (φ c_ess) u₂.1).mp hv₂
          exact hlt' ⟨u₁.1, h1k⟩ ⟨u₂.1, h2k⟩ h1mk h2mk
      have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
        rw [isRightState_iff_of_witness hfin hc (hSu_all c_ess) hcess_min hpb₁ hpd₁,
          isRightState_iff_of_witness hfin
            ((mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr
              (Or.inr ⟨φ c, hSu2_all (φ c), rfl⟩))
            ((mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr
              (Or.inr ⟨φ c_ess, hSu2_all (φ c_ess), rfl⟩))
            hmin₂ hpb₂ hpd₂, hslope_step, hslope_φ]
      refine ⟨hstate_iff, ?_⟩
      have hp2c : p.2.1 = center := by
        rw [← hpd₁]; change ((genericOrder K hfin θ₁)[k]'hk_len1).1 = center
        rw [← h.u_eq]; exact huc_eq
      have himg : (compVertFinset hfin c).image
            (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
          (compVertFinset hfin (step₂ (φ c))).image
            (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
        rw [hset_c, compVertFinset_prefixIsoLe]
        refine Finset.image_congr fun v hv => ?_
        obtain ⟨hvk, _⟩ := (mem_compVertFinset_iff hfin c v).mp hv
        exact (hunwrap_k ⟨v, hvk⟩).1
      rw [pairAngle_eq_type2 hfin center θ₁ hp2c hpb₁ hpd₁,
        pairAngle_eq_type2 hfin center θ₂ hp2c hpb₂ hpd₂]
      by_cases hr : IsRightState K hfin center θ₁ p
      · have hr₂ := hstate_iff.mp hr; simp only [hr, hr₂, ↓reduceIte, himg]
      · have hr₂ := mt hstate_iff.mpr hr; simp only [hr, hr₂, ↓reduceIte, himg]
    have hinv_all : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
        (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
        pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
      intro p hp
      obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
      by_cases hlt : m.1 < k
      · exact state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
          (by linarith [Real.pi_pos]) h1 h2 h hlt hm
      · by_cases hmk : m.1 = k
        · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk; rw [this] at hm; exact htype2_inv p hm
        · by_cases hmk1 : m.1 = k + 1
          · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1; rw [this, hk1_empty₁] at hm; cases hm
          · rw [hge_empty₁ m (by omega)] at hm; cases hm
    by_cases hadj : (oneSkeleton K).Adj h.u h.v
    · obtain ⟨_, hvu_nin₁, hother⟩ := transposition_case_D' (oneSkeleton K) h hSu_ne hSv_empty hadj
      have hne_uv : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
          p ≠ (h.u, h.v) := by
        intro p hp hEq; subst hEq
        have hmem₂ := (hother (h.u, h.v) (fun h1' => h.u_ne_v (congrArg Prod.fst h1'))).mp hp
        obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ hmem₂
        have hi_eq : i.1 = k + 1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
          (show (genericOrder K hfin θ₂)[i] =
              (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)] from
            hi.trans (h.u_eq.trans h.swap_k1.symm)))
        have hj_eq : j.1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
          (show (genericOrder K hfin θ₂)[j] =
              (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)] from
            hj.trans (h.v_eq.trans h.swap_k.symm)))
        omega
      exact ⟨{
        next := some
        prev := fun q => if q = (h.v, h.u) then none else some q
        next_mem := fun p hp q hq => by
          cases hq; exact (hother p (fun hEq => hvu_nin₁ (hEq ▸ hp))).mp hp
        prev_mem := fun q hq p hp => by
          by_cases hqe : q = (h.v, h.u)
          · simp [hqe] at hp
          · simp only [hqe, ↓reduceIte, Option.some.injEq] at hp
            subst hp; exact (hother q hqe).mpr hq
        prev_next := fun p hp q hq => by
          cases hq; simp [show p ≠ (h.v, h.u) from fun hEq => hvu_nin₁ (hEq ▸ hp)]
        next_prev := fun q _ p hp => by
          by_cases hqe : q = (h.v, h.u)
          · simp [hqe] at hp
          · simp only [hqe, ↓reduceIte, Option.some.injEq] at hp; subst hp; rfl
        cont_at := fun _ _ _ hq => by cases hq; rfl
        surviving_off_diag := fun p hp _ _ =>
          off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp (hne_uv p hp)
        death_on_diag := fun _ _ h => by cases h
        birth_on_diag := fun q _ hnone => by
          by_cases hqe : q = (h.v, h.u)
          · rw [hqe]; exact heq_uv.symm
          · simp [hqe] at hnone
        birth_unique := fun q₁ _ q₂ _ h1' h2' => by
          by_cases hq1 : q₁ = (h.v, h.u)
          · by_cases hq2 : q₂ = (h.v, h.u)
            · exact hq1.trans hq2.symm
            · simp [hq2] at h2'
          · simp [hq1] at h1'
        birth_local_min := fun q _ hnone => by
          by_cases hqe : q = (h.v, h.u)
          · rw [hqe]
            exact birth_local_min_of_caseD' hfin h1.isGeneric h2.isGeneric h hSv_empty hadj
          · simp [hqe] at hnone
        state_mono := fun p hp q hq hr => by cases hq; exact (hinv_all p hp).1.mp hr
        angle_mono := fun p hp q hq _ => by cases hq; exact le_of_eq (hinv_all p hp).2.symm
        switch_bounds := fun p hp q hq hnr hr => by
          cases hq; exact absurd ((hinv_all p hp).1.mpr hr) hnr
        no_birth_and_death := Or.inl fun _ _ h => by cases h
      }⟩
    · exact mkIdTransitionStep hfin h10 hgen₁ h huniq
        (transposition_case_C' (oneSkeleton K) h hSu_ne hSv_empty hadj) hinv_all
  · obtain ⟨c_w, hcw_v⟩ := Set.nonempty_iff_ne_empty.mpr hSv_empty
    have hcw2_mem : φ c_w ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ :=
      (adjPrevComps_ord2_k_iff (oneSkeleton K) h c_w).mpr hcw_v
    have hSu2_sub :
        (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩).Subsingleton := by
      intro a ha b hb
      have ha' := (adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ a)).mp
        (by rw [map_prefixIsoLe_apply_symm]; exact ha)
      have hb' := (adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ b)).mp
        (by rw [map_prefixIsoLe_apply_symm]; exact hb)
      have := congrArg φ (hSv_sub ha' hb')
      rwa [hφψ, hφψ] at this
    have hcw_rightmost :
        ∀ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
          c ≠ c_w → PrefixCompSlopeLt center θ₁ c c_w := by
      intro c hcne
      obtain ⟨x₁, hx₁, hadj₁⟩ := (mem_adjV_iff (oneSkeleton K) h c_w).mp hcw_v
      obtain ⟨x₂, hx₂⟩ := c.exists_rep
      have hne_sub : SimpleGraph.ConnectedComponent.map e₀.toHom c_w ≠
          SimpleGraph.ConnectedComponent.map e₀.toHom c := by
        intro hEq
        have := congrArg (SimpleGraph.ConnectedComponent.map e₀.symm.toHom) hEq
        rw [map_iso_symm_apply e₀, map_iso_symm_apply e₀] at this; exact hcne this.symm
      have hlt_c := starShaped_center_boundary_extreme_neg hfin hstar ha₀_c hvc hpw
        (fun z hz => hgap₀ z (huc_eq.symm ▸ hz)) (u₁ := e₀ x₁) (u₂ := e₀ x₂)
        (by rw [prefixSublevelIsoAtCrit_apply_val]; exact hadj₁)
        (by
          have hx₂' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk
              x₂ = c := hx₂
          change SimpleGraph.ConnectedComponent.map e₀.toHom
              ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk x₁) ≠
            SimpleGraph.ConnectedComponent.map e₀.toHom
              ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).connectedComponentMk x₂)
          rw [hx₁, hx₂']; exact hne_sub)
      refine (prefixCompSlopeLt_iff_compSlopeLt_at_crit hfin h10 (by linarith [Real.pi_pos])
        hreg₁ ha₀_c hiff₀ c c_w).mpr ?_
      have h1' : (sublevelGraph (oneSkeleton K)
          (fun z : K.vertices => heightFn (unitVec θ₀) z.1) a₀).connectedComponentMk (e₀ x₁) =
          SimpleGraph.ConnectedComponent.map e₀.toHom c_w := by rw [← hx₁]; rfl
      have h2' : (sublevelGraph (oneSkeleton K)
          (fun z : K.vertices => heightFn (unitVec θ₀) z.1) a₀).connectedComponentMk (e₀ x₂) =
          SimpleGraph.ConnectedComponent.map e₀.toHom c := by rw [← hx₂]; rfl
      rwa [h1', h2'] at hlt_c
    have hv_angle : unwrappedAngle center θ₂ h.v.1 = θ₀ + 3 * Real.pi / 2 :=
      unwrappedAngle_boundary_neg hvc hpw h02 (by linarith [Real.pi_pos])
    have hv_gt_all : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k},
        unwrappedAngle center θ₂ x.1.1 < unwrappedAngle center θ₂ h.v.1 := by
      intro x; rw [hv_angle, ← (hunwrap_k x).1, (hunwrap_k x).2]
      exact (unwrappedAngle_mem_Ioo center θ₀ x.1.1).2
    have hstep₂_birth :
        ∀ c' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) k).ConnectedComponent,
          compBirthIdx (step₂ c') = compBirthIdx c' ∧ compBirthVert (step₂ c') = compBirthVert c' :=
      by
      intro c'
      by_cases hcc : c' = φ c_w
      · subst hcc
        exact compBirthIdx_step_mem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ hcw2_mem hcw2_mem
          (fun c₀ hc₀ => le_of_eq (congrArg compBirthIdx (hSu2_sub hcw2_mem hc₀)))
      · exact compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ c'
          (fun hc => hcc (hSu2_sub hc hcw2_mem))
    have hstep₂_adj :
        ∀ d : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) (k + 1)).ConnectedComponent,
          d ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩ ↔
            ∃ c', d = step₂ c' := by
      intro d
      constructor
      · intro hd
        rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm d).mp hd with
            ⟨_, rfl⟩ | ⟨c', _, rfl⟩
        · refine ⟨φ c_w, ?_⟩
          have h1' := step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len2⟩ hcw2_mem
          rw [show step₂ (φ c_w) = SimpleGraph.ConnectedComponent.map
            (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k) (φ c_w) from rfl, h1']
          congr 1; exact Subtype.ext h.symm.u_eq
        · exact ⟨c', rfl⟩
      · rintro ⟨c', rfl⟩
        exact (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr
          (Or.inr ⟨c', hSu2_all c', rfl⟩)
    have hstep_eq_k : ∀ p, p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k,
      hk_len1⟩ ↔
        p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩ := by
      intro p; rw [mem_elderStepPairs_iff, mem_elderStepPairs_iff]
      constructor
      · rintro ⟨c, _, ⟨c', _, hlt⟩, rfl⟩
        refine ⟨step₂ (φ c), (hstep₂_adj _).mpr ⟨φ c, rfl⟩,
          ⟨step₂ (φ c'), (hstep₂_adj _).mpr ⟨φ c', rfl⟩,
            by rw [(hstep₂_birth (φ c)).1, (hstep₂_birth (φ c')).1,
                compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]; exact hlt⟩,
          Prod.ext (by rw [(hstep₂_birth (φ c)).2, compBirthVert_prefixIsoLe]) h.swap_k1.symm⟩
      · rintro ⟨d, hd, ⟨d', hd', hlt⟩, rfl⟩
        obtain ⟨c₂, rfl⟩ := (hstep₂_adj d).mp hd
        obtain ⟨c₂', rfl⟩ := (hstep₂_adj d').mp hd'
        rw [(hstep₂_birth c₂).1, (hstep₂_birth c₂').1, ← hφψ c₂, ← hφψ c₂',
          compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe] at hlt
        refine ⟨ψ c₂, hSu_all (ψ c₂), ⟨ψ c₂', hSu_all (ψ c₂'), hlt⟩,
          Prod.ext ?_ h.swap_k1⟩
        calc compBirthVert (step₂ c₂) = compBirthVert c₂ := (hstep₂_birth c₂).2
          _ = compBirthVert (φ (ψ c₂)) := by rw [hφψ]
          _ = compBirthVert (ψ c₂) := compBirthVert_prefixIsoLe (oneSkeleton K) h le_rfl (ψ c₂)
    have hD_iff : ∀ p, p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁) ↔
        p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂) := by
      intro p; simp only [mem_dgm0AllVertexPairs_iff]
      constructor
      · rintro ⟨m, hm⟩
        by_cases hlt : m.1 < k
        · exact ⟨⟨m.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_eq_of_lt (oneSkeleton K) h hlt p).mpr hm⟩
        · by_cases hmk : m.1 = k
          · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk
            rw [this] at hm; exact ⟨⟨k + 1, hk1_len2⟩, (hstep_eq_k p).mp hm⟩
          · by_cases hmk1 : m.1 = k + 1
            · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1; rw [this, hk1_empty₁] at hm; cases hm
            · rw [hge_empty₁ m (by omega)] at hm; cases hm
      · rintro ⟨m, hm⟩
        by_cases hlt : m.1 < k
        · exact ⟨⟨m.1, by have := h.len_eq; omega⟩,
            (elderStepPairs_eq_of_lt (oneSkeleton K) h hlt p).mp hm⟩
        · by_cases hmk : m.1 = k
          · have : m = ⟨k, hk_len2⟩ := Fin.ext hmk; rw [this, hk_empty₂] at hm; cases hm
          · by_cases hmk1 : m.1 = k + 1
            · have : m = ⟨k + 1, hk1_len2⟩ := Fin.ext hmk1
              rw [this] at hm; exact ⟨⟨k, hk_len1⟩, (hstep_eq_k p).mpr hm⟩
            · rw [hge_empty₂ m (by omega)] at hm; cases hm
    refine mkIdTransitionStep hfin h10 hgen₁ h huniq hD_iff fun p hp => ?_
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
    by_cases hlt : m.1 < k
    · exact state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
        (by linarith [Real.pi_pos]) h1 h2 h hlt hm
    · by_cases hmk : m.1 = k
      · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk; rw [this] at hm
        obtain ⟨c, hc, ⟨c', _, hlt'⟩, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hm
        have hc_ne_ess : c ≠ c_ess := fun hEq => by
          rw [hEq] at hlt'; exact not_lt_of_ge (hcess_min_all c') hlt'
        have hmin₂ : ∀ d₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩,
            compBirthIdx (step₂ (φ c_ess)) ≤ compBirthIdx d₀ := by
          intro d₀ hd₀; obtain ⟨c₀', rfl⟩ := (hstep₂_adj d₀).mp hd₀
          rw [(hstep₂_birth (φ c_ess)).1, (hstep₂_birth c₀').1, ← hφψ c₀',
            compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
          exact hcess_min_all (ψ c₀')
        have hpb₁ : compBirthVert c = p.1 := (congrArg Prod.fst hpeq).symm
        have hpd₁ : (genericOrder K hfin θ₁)[(⟨k, hk_len1⟩ : Fin _)] = p.2 :=
          (congrArg Prod.snd hpeq).symm
        have hpb₂ : compBirthVert (step₂ (φ c)) = p.1 := by
          rw [(hstep₂_birth (φ c)).2,
            compBirthVert_prefixIsoLe (oneSkeleton K) h le_rfl]; exact hpb₁
        have hpd₂ : (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)] = p.2 :=
          h.swap_k1.trans hpd₁
        have hstep_ne : step₂ (φ c) ≠ step₂ (φ c_ess) := fun hEq =>
          hc_ne_ess (by
            rcases (prefixStep_merge_iff (oneSkeleton K) h.nodup₂
              ⟨k, hk_len2⟩ (φ c) (φ c_ess)).mp hEq with h1' | ⟨hc1, hc2⟩
            · exact map_prefixIsoLe_injective (oneSkeleton K) h le_rfl h1'
            · exact map_prefixIsoLe_injective (oneSkeleton K) h le_rfl (hSu2_sub hc1 hc2))
        have hslope_step : PrefixCompSlopeLt center θ₂ (step₂ (φ c)) (step₂ (φ c_ess)) ↔
            PrefixCompSlopeLt center θ₂ (φ c) (φ c_ess) := by
          have hlt_c2 : heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[k]'hk_len2).1 <
              heightFn (unitVec θ₂) center := by
            rw [h.swap_k, ← h.v_eq, ← huc_eq]; exact hlt2_vu
          constructor
          · intro hlt''
            rw [prefixCompSlopeLt_iff] at hlt'' ⊢
            intro u₁ u₂ hu₁ hu₂
            have h1' := hlt'' (prefixStepHom (oneSkeleton K) _ k u₁)
              (prefixStepHom (oneSkeleton K) _ k u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
            rwa [prefixStepHom_apply_val, prefixStepHom_apply_val] at h1'
          · intro hlt''
            rcases prefixCompSlopeLt_trichotomous hfin hstar h2.isGeneric (Nat.succ_pos k)
                (le_of_lt hk1_len2) hlt_c2 (step₂ (φ c)) (step₂ (φ c_ess)) with h12 | hEq | h21
            · exact h12
            · exact absurd hEq hstep_ne
            · exfalso
              obtain ⟨u₁, hu₁⟩ := (φ c).exists_rep; obtain ⟨u₂, hu₂⟩ := (φ c_ess).exists_rep
              have ha := (prefixCompSlopeLt_iff.mp hlt'') u₁ u₂ hu₁ hu₂
              have hb := (prefixCompSlopeLt_iff.mp h21) (prefixStepHom (oneSkeleton K) _ k u₂)
                (prefixStepHom (oneSkeleton K) _ k u₁) (by rw [← hu₂]; rfl) (by rw [← hu₁]; rfl)
              rw [prefixStepHom_apply_val, prefixStepHom_apply_val] at hb
              linarith
        have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
          rw [isRightState_iff_of_witness hfin hc (hSu_all c_ess) hcess_min hpb₁ hpd₁,
            isRightState_iff_of_witness hfin ((hstep₂_adj _).mpr ⟨φ c, rfl⟩)
              ((hstep₂_adj _).mpr ⟨φ c_ess, rfl⟩) hmin₂ hpb₂ hpd₂, hslope_step, hslope_φ]
        refine ⟨hstate_iff, ?_⟩
        have hp2c : p.2.1 = center := by
          rw [← hpd₁]; change ((genericOrder K hfin θ₁)[k]'hk_len1).1 = center
          rw [← h.u_eq]; exact huc_eq
        rw [pairAngle_eq_type2 hfin center θ₁ hp2c hpb₁ hpd₁,
          pairAngle_eq_type2 hfin center θ₂ hp2c hpb₂ hpd₂]
        by_cases hcc : c = c_w
        · have hnr₁ : ¬IsRightState K hfin center θ₁ p := by
            rw [isRightState_iff_of_witness hfin hc (hSu_all c_ess) hcess_min hpb₁ hpd₁, hcc]
            intro hlt''
            have hrev := hcw_rightmost c_ess (hcc ▸ hc_ne_ess.symm)
            obtain ⟨u₁, hu₁⟩ := c_w.exists_rep; obtain ⟨u₂, hu₂⟩ := c_ess.exists_rep
            have ha := (prefixCompSlopeLt_iff.mp hlt'') u₁ u₂ hu₁ hu₂
            have hb := (prefixCompSlopeLt_iff.mp hrev) u₂ u₁ hu₂ hu₁
            linarith
          have hnr₂ := mt hstate_iff.mpr hnr₁
          simp only [hnr₁, hnr₂, ↓reduceIte]
          have hset₂ : compVertFinset hfin (step₂ (φ c)) =
              insert h.v (compVertFinset hfin (φ c)) := by
            have hv2 : (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)] = h.v :=
              h.swap_k.trans h.v_eq.symm
            rw [hcc, ← hv2]
            exact compVertFinset_step_singleton hfin h.nodup₂ ⟨k, hk_len2⟩ (φ c_w) hcw2_mem hSu2_sub
          have himg_k : (compVertFinset hfin c).image
                (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
              (compVertFinset hfin (φ c)).image
                (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
            rw [compVertFinset_prefixIsoLe]
            refine Finset.image_congr fun v hv => ?_
            obtain ⟨hvk, _⟩ := (mem_compVertFinset_iff hfin c v).mp hv
            exact (hunwrap_k ⟨v, hvk⟩).1
          have hs_ne : ((compVertFinset hfin (φ c)).image
              (fun v : K.vertices => unwrappedAngle center θ₂ v.1)).Nonempty := by
            obtain ⟨u₀, hu₀⟩ := (φ c).exists_rep
            exact ⟨_, Finset.mem_image.mpr ⟨u₀.1, (mem_compVertFinset_iff hfin (φ c) u₀.1).mpr
              ⟨u₀.2, hu₀⟩, rfl⟩⟩
          have hgt_img : ∀ x ∈ (compVertFinset hfin (φ c)).image
              (fun v : K.vertices => unwrappedAngle center θ₂ v.1),
              x < unwrappedAngle center θ₂ h.v.1 := by
            rintro x hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
            rw [compVertFinset_prefixIsoLe] at hv
            obtain ⟨hvk, _⟩ := (mem_compVertFinset_iff hfin c v).mp hv; exact hv_gt_all ⟨v, hvk⟩
          have h2' : (compVertFinset hfin (step₂ (φ c))).image
                (fun v : K.vertices => unwrappedAngle center θ₂ v.1) =
              insert (unwrappedAngle center θ₂ h.v.1)
                ((compVertFinset hfin (φ c)).image
                  (fun v : K.vertices => unwrappedAngle center θ₂ v.1)) := by
            rw [hset₂, Finset.image_insert]
          calc ((compVertFinset hfin c).image
                  (fun v : K.vertices => unwrappedAngle center θ₁ v.1)).min' _
              = ((compVertFinset hfin (φ c)).image
                  (fun v : K.vertices => unwrappedAngle center θ₂ v.1)).min' hs_ne := by congr 1
            _ = (insert (unwrappedAngle center θ₂ h.v.1)
                  ((compVertFinset hfin (φ c)).image
                    (fun v : K.vertices => unwrappedAngle center θ₂ v.1))).min'
                  (Finset.insert_nonempty _ _) := (finset_min'_insert_of_gt hs_ne hgt_img).symm
            _ = ((compVertFinset hfin (step₂ (φ c))).image
                  (fun v : K.vertices => unwrappedAngle center θ₂ v.1)).min' _ := by
                congr 1; exact h2'.symm
        · have hset₂ := compVertFinset_step_notMem hfin h.nodup₂ ⟨k, hk_len2⟩ (φ c)
            (fun hc' => hcc (map_prefixIsoLe_injective (oneSkeleton K) h le_rfl
              (hSu2_sub hc' hcw2_mem)))
          have himg : (compVertFinset hfin c).image
                (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
              (compVertFinset hfin (step₂ (φ c))).image
                (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
            rw [hset₂, compVertFinset_prefixIsoLe]
            refine Finset.image_congr fun v hv => ?_
            obtain ⟨hvk, _⟩ := (mem_compVertFinset_iff hfin c v).mp hv
            exact (hunwrap_k ⟨v, hvk⟩).1
          by_cases hr : IsRightState K hfin center θ₁ p
          · have hr₂ := hstate_iff.mp hr; simp only [hr, hr₂, ↓reduceIte, himg]
          · have hr₂ := mt hstate_iff.mpr hr; simp only [hr, hr₂, ↓reduceIte, himg]
      · by_cases hmk1 : m.1 = k + 1
        · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1; rw [this, hk1_empty₁] at hm; cases hm
        · rw [hge_empty₁ m (by omega)] at hm; cases hm

/-- Combined non-interior swap transition (`h_{θ₀}(center) ≤ h_{θ₀}(h.u)`). -/
theorem step_above_or_center {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (hp_pos : 0 < heightFn (perpVec θ₀) (h.u.1 - h.v.1))
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (hge : heightFn (unitVec θ₀) center ≤ heightFn (unitVec θ₀) h.u.1) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  rcases lt_or_eq_of_le hge with hgt | heq
  · exact step_above_center hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h heq_uv huniq hgt
  · by_cases hcvert : center ∈ K.vertices
    · by_cases huc : h.u.1 = center
      · exact step_vertex_center_down hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h
          heq_uv hp_pos huniq huc
      · have hpair := huniq h.u ⟨center, hcvert⟩ (fun hEq => huc (congrArg Subtype.val hEq))
          heq.symm
        have hcin : center ∈ ({h.u.1, h.v.1} : Finset Plane) := by rw [← hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcin
        have hvc : h.v.1 = center := (hcin.resolve_left (Ne.symm huc)).symm
        exact step_vertex_center_up hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h
          heq_uv hp_pos huniq hvc
    · exact step_nonvert_center hfin hcenter hstar hcvert h10 h02 hgap hreg₁ hreg₂ h
        heq_uv huniq heq.symm

end Papers.arxiv_2505_04048

end
