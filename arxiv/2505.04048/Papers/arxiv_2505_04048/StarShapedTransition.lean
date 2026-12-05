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

public import Papers.arxiv_2505_04048.StarShapedInteriorAB

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Interior Cases C–E2 and Unified Single-Step Transition Theorem

Completes the interior swap classification (`step_interior_C_D_E1`, `step_interior_E2`) and
assembles the full single-step transition theorem `exists_starShaped_transitionStep`.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-- Helper: for interior swaps with `S_v.Nonempty`, `Disjoint S_u S_v`, and `S_u = ∅ ∨ ¬Adj u v`,
every pair `p ∈ elderStepPairs ord₁ (k + 1)` other than `(h.u, h.v)` keeps exact `IsRightState` and
`pairAngle` across the interior swap. -/
private theorem interior_k1_to_k_inv {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂)
    (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (hint : heightFn (unitVec θ₀) h.u.1 < heightFn (unitVec θ₀) center)
    (hSv : (adjV (oneSkeleton K) h).Nonempty)
    (hdisj : Disjoint (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
      ⟨k, by have := h.hk; omega⟩) (adjV (oneSkeleton K) h))
    (hcase : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
      ⟨k, by have := h.hk; omega⟩ = ∅ ∨ ¬(oneSkeleton K).Adj h.u h.v)
    {p : K.vertices × K.vertices} (hnp : p ≠ (h.u, h.v))
    (hp : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩) :
    (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
    pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
  let step := SimpleGraph.ConnectedComponent.map
    (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k)
  let ep := prefixIsoLe (oneSkeleton K) h le_rfl
  let φ := SimpleGraph.ConnectedComponent.map ep.toHom
  let ψ := SimpleGraph.ConnectedComponent.map ep.symm.toHom
  have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoLe_apply_symm (oneSkeleton K) h le_rfl
  obtain ⟨d, hd, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
  obtain ⟨c_old, hcold, hmin_v⟩ := exists_min_compBirthIdx (oneSkeleton K) _ k hSv
  have hcold_lt_k : compBirthIdx c_old < k := (compBirthIdx_spec c_old).2.1
  have hnc_old : c_old ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ :=
    Set.disjoint_right.mp hdisj hcold
  have hb_old := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c_old hnc_old
  -- Extract `c ∈ S_v` with `d = step c`.
  have hd_is_step : ∃ c ∈ adjV (oneSkeleton K) h, d = step c := by
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d).mp hd with ⟨hadj, rfl⟩ | ⟨c, hc, rfl⟩
    · exfalso
      have hSu_empty : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = ∅ :=
        hcase.resolve_right (not_not.mpr hadj)
      let du := (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k + 1)).connectedComponentMk
        ⟨h.u, (mem_prefixVerts_iff _ (k + 1) _).mpr ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩
      have hdu_k : compBirthIdx du = k := by
        have hle : compBirthIdx du ≤ k := compBirthIdx_le (j := ⟨k, hk_len1⟩)
          (Nat.lt_succ_self k) (by congr 1; exact Subtype.ext h.u_eq.symm)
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
        rw [compBirthVert_eq, h.u_eq]; obtain ⟨hj, _, _⟩ := compBirthIdx_spec du
        change (genericOrder K hfin θ₁)[compBirthIdx du]'hj = (genericOrder K hfin θ₁)[k]'hk_len1
        simp only [hdu_k]
      exact hnp (hpeq.trans (Prod.ext hdu_v h.v_eq.symm))
    · exact ⟨c, hc, rfl⟩
  obtain ⟨c, hc, rfl⟩ := hd_is_step
  have hnc : c ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ :=
    Set.disjoint_right.mp hdisj hc
  have hb_c := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c hnc
  have hmin₁ : ∀ d₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩,
      compBirthIdx (step c_old) ≤ compBirthIdx d₀ := by
    intro d₀ hd₀
    rw [hb_old.1]
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d₀).mp hd₀ with ⟨hadj, rfl⟩ | ⟨c₀, hc₀, rfl⟩
    · have hSu_empty : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = ∅ :=
        hcase.resolve_right (not_not.mpr hadj)
      by_contra hlt'; push Not at hlt'
      obtain ⟨hj, _, hspec⟩ := compBirthIdx_spec
        ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k + 1)).connectedComponentMk
          ⟨h.u, (mem_prefixVerts_iff _ (k +
            1) _).mpr ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩)
      have hxv : (genericOrder K hfin θ₁)[_]'hj ∈ prefixVerts (genericOrder K hfin θ₁) k :=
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
    · have hnc₀ := Set.disjoint_right.mp hdisj hc₀
      rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c₀ hnc₀).1]
      exact hmin_v c₀ hc₀
  have hmin₂ : ∀ c' ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩,
      compBirthIdx (φ c_old) ≤ compBirthIdx c' := by
    intro c' hc'
    rw [← hφψ c', compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
    exact hmin_v (ψ c')
      ((adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ c')).mp
        (by rw [map_prefixIsoLe_apply_symm]; exact hc'))
  have hpb₁ : compBirthVert (step c) = p.1 := (congrArg Prod.fst hpeq).symm
  have hpd₁ : (genericOrder K hfin θ₁)[(⟨k + 1, h.hk⟩ : Fin _)] = p.2 :=
    (congrArg Prod.snd hpeq).symm
  have hpb₂ : compBirthVert (φ c) = p.1 := by
    rw [compBirthVert_prefixIsoLe (oneSkeleton K) h le_rfl, ← hb_c.2]; exact hpb₁
  have hpd₂ : (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)] = p.2 := h.swap_k.trans hpd₁
  have hset_c := compVertFinset_step_notMem hfin h.nodup₁ ⟨k, hk_len1⟩ c hnc
  have hset_old := compVertFinset_step_notMem hfin h.nodup₁ ⟨k, hk_len1⟩ c_old hnc_old
  have hslope_step : PrefixCompSlopeLt center θ₁ (step c) (step c_old) ↔
      PrefixCompSlopeLt center θ₁ c c_old := by
    rw [prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
    constructor
    · intro hlt' u₁ u₂ hu₁ hu₂
      have h1' := hlt' (prefixStepHom (oneSkeleton K) _ k u₁) (prefixStepHom (oneSkeleton K) _ k u₂)
        (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
      rwa [prefixStepHom_apply_val, prefixStepHom_apply_val] at h1'
    · intro hlt' u₁ u₂ hu₁ hu₂
      have hv₁ : u₁.1 ∈ compVertFinset hfin c := by
        rw [← hset_c, mem_compVertFinset_iff]; exact ⟨u₁.2, hu₁⟩
      have hv₂ : u₂.1 ∈ compVertFinset hfin c_old := by
        rw [← hset_old, mem_compVertFinset_iff]; exact ⟨u₂.2, hu₂⟩
      obtain ⟨h1k, h1mk⟩ := (mem_compVertFinset_iff hfin c u₁.1).mp hv₁
      obtain ⟨h2k, h2mk⟩ := (mem_compVertFinset_iff hfin c_old u₂.1).mp hv₂
      exact hlt' ⟨u₁.1, h1k⟩ ⟨u₂.1, h2k⟩ h1mk h2mk
  have hunwrap_k : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 := by
    intro x
    have hlt₀ : heightFn (unitVec θ₀) x.1.1 < heightFn (unitVec θ₀) center :=
      (prefixVerts_k_height_lt_crit hfin h10 hgen₁ h huniq x.2).trans hint
    exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos])
      (height_lt_center_left_of_crit_lt h10 hreg₁ hlt₀)
      (height_lt_center_right_of_crit_lt h02 hreg₂ hlt₀)
  have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
    rw [isRightState_iff_of_witness hfin hd
        ((mem_adjPrevComps_k1_iff (oneSkeleton K) h _).mpr (Or.inr ⟨c_old, hcold, rfl⟩))
        hmin₁ hpb₁ hpd₁,
      isRightState_iff_of_witness hfin ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c).mpr hc)
        ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_old).mpr hcold) hmin₂ hpb₂ hpd₂,
      hslope_step]
    exact prefixCompSlopeLt_prefixIsoLe_iff hfin h hunwrap_k c c_old
  refine ⟨hstate_iff, ?_⟩
  have hp2_eq : p.2 = h.v := hpd₁.symm.trans h.v_eq.symm
  have hv_lt₀ : heightFn (unitVec θ₀) p.2.1 < heightFn (unitVec θ₀) center := by
    rw [hp2_eq, ← heq_uv]; exact hint
  have hp2_ne : p.2.1 ≠ center := fun hEq => by rw [hEq] at hv_lt₀; exact lt_irrefl _ hv_lt₀
  rw [pairAngle_eq_type1 hfin center θ₁ hp2_ne, pairAngle_eq_type1 hfin center θ₂ hp2_ne]
  exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos])
    (height_lt_center_left_of_crit_lt h10 hreg₁ hv_lt₀)
    (height_lt_center_right_of_crit_lt h02 hreg₂ hv_lt₀)

/-- Helper: dual of `interior_k1_to_k_inv` for pairs dying at `ord₁, k` → `ord₂, k + 1`. -/
private theorem interior_k_to_k1_inv {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂)
    (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (hint : heightFn (unitVec θ₀) h.u.1 < heightFn (unitVec θ₀) center)
    (hSu : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
      ⟨k, by have := h.hk; omega⟩).Nonempty)
    (hdisj : Disjoint (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
      ⟨k, by have := h.hk; omega⟩) (adjV (oneSkeleton K) h))
    (hcase : adjV (oneSkeleton K) h = ∅ ∨ ¬(oneSkeleton K).Adj h.u h.v)
    {p : K.vertices × K.vertices}
    (hp : let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
      p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, by have := h.hk; omega⟩) :
    (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
    pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
  have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
    have := h.len_eq; have := h.hk; omega
  let ep := prefixIsoLe (oneSkeleton K) h le_rfl
  let φ := SimpleGraph.ConnectedComponent.map ep.toHom
  let ψ := SimpleGraph.ConnectedComponent.map ep.symm.toHom
  have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoLe_apply_symm (oneSkeleton K) h le_rfl
  let step₂ := SimpleGraph.ConnectedComponent.map
    (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k)
  have hSu2_iff : ∀ c, φ c ∈ adjV (oneSkeleton K) h.symm ↔
      c ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ := by
    intro c; rw [mem_adjV_iff, mem_adjPrevComps_iff, h.symm_v, h.u_eq]
    constructor
    · rintro ⟨x, hx, hadj⟩
      refine ⟨ep.symm x, ?_, by rw [prefixIsoLe_symm_apply_val]; exact hadj⟩
      have := congrArg (SimpleGraph.ConnectedComponent.map ep.symm.toHom) hx
      rwa [map_prefixIsoLe_symm_apply] at this
    · rintro ⟨x, hx, hadj⟩
      exact ⟨ep x, by rw [← hx]; rfl, by rw [prefixIsoLe_apply_val]; exact hadj⟩
  have hdisj₂ : Disjoint (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩)
      (adjV (oneSkeleton K) h.symm) := by
    rw [Set.disjoint_left]; intro c' h1' h2'
    have hu := (hSu2_iff (ψ c')).mp (by rw [hφψ]; exact h2')
    have hv := (adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ c')).mp
      (by rw [map_prefixIsoLe_apply_symm]; exact h1')
    exact Set.disjoint_left.mp hdisj hu hv
  obtain ⟨c, hc, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hp
  obtain ⟨c_old, hcold, hmin₁⟩ := exists_min_compBirthIdx (oneSkeleton K) _ k hSu
  have hcold_lt_k : compBirthIdx c_old < k := (compBirthIdx_spec c_old).2.1
  have hnc : φ c ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ :=
    Set.disjoint_right.mp hdisj₂ ((hSu2_iff c).mpr hc)
  have hnc_old : φ c_old ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ :=
    Set.disjoint_right.mp hdisj₂ ((hSu2_iff c_old).mpr hcold)
  have hb_c := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ (φ c) hnc
  have hb_old := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ (φ c_old) hnc_old
  have hmin₂ : ∀ d₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩,
      compBirthIdx (step₂ (φ c_old)) ≤ compBirthIdx d₀ := by
    intro d₀ hd₀
    rw [hb_old.1, compBirthIdx_prefixIsoLe (oneSkeleton K) h le_rfl]
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm d₀).mp hd₀ with
        ⟨hadj, rfl⟩ | ⟨c₀', hc₀', rfl⟩
    · have hadj' : (oneSkeleton K).Adj h.u h.v := by
        rw [h.symm_u, h.symm_v] at hadj; exact hadj.symm
      have hSv_empty : adjV (oneSkeleton K) h = ∅ := hcase.resolve_right (not_not.mpr hadj')
      have hSu2_empty : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ = ∅ := by
        ext a; simp only [Set.mem_empty_iff_false, iff_false]; intro ha
        rw [← hφψ a, adjPrevComps_ord2_k_iff, hSv_empty] at ha; exact ha
      by_contra hlt'; push Not at hlt'
      obtain ⟨hj, _, hspec⟩ := compBirthIdx_spec
        ((prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) (k + 1)).connectedComponentMk
          ⟨h.symm.u, (mem_prefixVerts_iff _ (k + 1) _).mpr
            ⟨⟨k, hk_len2⟩, Nat.lt_succ_self k, h.symm.u_eq.symm⟩⟩)
      have hxv : (genericOrder K hfin θ₂)[_]'hj ∈ prefixVerts (genericOrder K hfin θ₂) k :=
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
    · have hnc₀ := Set.disjoint_right.mp hdisj₂ hc₀'
      rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ c₀' hnc₀).1,
        ← hφψ c₀', compBirthIdx_prefixIsoLe]
      exact hmin₁ (ψ c₀') ((hSu2_iff (ψ c₀')).mp (by rw [hφψ]; exact hc₀'))
  have hpb₁ : compBirthVert c = p.1 := (congrArg Prod.fst hpeq).symm
  have hpd₁ : (genericOrder K hfin θ₁)[(⟨k, hk_len1⟩ : Fin _)] = p.2 :=
    (congrArg Prod.snd hpeq).symm
  have hpb₂ : compBirthVert (step₂ (φ c)) = p.1 := by
    rw [hb_c.2, compBirthVert_prefixIsoLe (oneSkeleton K) h le_rfl]; exact hpb₁
  have hpd₂ : (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)] = p.2 := h.swap_k1.trans hpd₁
  have hset_c := compVertFinset_step_notMem hfin h.nodup₂ ⟨k, hk_len2⟩ (φ c) hnc
  have hset_old := compVertFinset_step_notMem hfin h.nodup₂ ⟨k, hk_len2⟩ (φ c_old) hnc_old
  have hslope_step : PrefixCompSlopeLt center θ₂ (step₂ (φ c)) (step₂ (φ c_old)) ↔
      PrefixCompSlopeLt center θ₂ (φ c) (φ c_old) := by
    rw [prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
    constructor
    · intro hlt' u₁ u₂ hu₁ hu₂
      have h1' := hlt' (prefixStepHom (oneSkeleton K) _ k u₁) (prefixStepHom (oneSkeleton K) _ k u₂)
        (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
      rwa [prefixStepHom_apply_val, prefixStepHom_apply_val] at h1'
    · intro hlt' u₁ u₂ hu₁ hu₂
      have hv₁ : u₁.1 ∈ compVertFinset hfin (φ c) := by
        rw [← hset_c, mem_compVertFinset_iff]; exact ⟨u₁.2, hu₁⟩
      have hv₂ : u₂.1 ∈ compVertFinset hfin (φ c_old) := by
        rw [← hset_old, mem_compVertFinset_iff]; exact ⟨u₂.2, hu₂⟩
      obtain ⟨h1k, h1mk⟩ := (mem_compVertFinset_iff hfin (φ c) u₁.1).mp hv₁
      obtain ⟨h2k, h2mk⟩ := (mem_compVertFinset_iff hfin (φ c_old) u₂.1).mp hv₂
      exact hlt' ⟨u₁.1, h1k⟩ ⟨u₂.1, h2k⟩ h1mk h2mk
  have hunwrap_k : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 := by
    intro x
    have hlt₀ : heightFn (unitVec θ₀) x.1.1 < heightFn (unitVec θ₀) center :=
      (prefixVerts_k_height_lt_crit hfin h10 hgen₁ h huniq x.2).trans hint
    exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos])
      (height_lt_center_left_of_crit_lt h10 hreg₁ hlt₀)
      (height_lt_center_right_of_crit_lt h02 hreg₂ hlt₀)
  have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
    rw [isRightState_iff_of_witness hfin hc hcold hmin₁ hpb₁ hpd₁,
      isRightState_iff_of_witness hfin
        ((mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr (Or.inr ⟨φ c, (hSu2_iff c).mpr hc,
          rfl⟩))
        ((mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr
          (Or.inr ⟨φ c_old, (hSu2_iff c_old).mpr hcold, rfl⟩))
        hmin₂ hpb₂ hpd₂, hslope_step]
    exact prefixCompSlopeLt_prefixIsoLe_iff hfin h hunwrap_k c c_old
  refine ⟨hstate_iff, ?_⟩
  have hp2_eq : p.2 = h.u := hpd₁.symm.trans h.u_eq.symm
  have hu_lt₀ : heightFn (unitVec θ₀) p.2.1 < heightFn (unitVec θ₀) center := hp2_eq ▸ hint
  have hp2_ne : p.2.1 ≠ center := fun hEq => by rw [hEq] at hu_lt₀; exact lt_irrefl _ hu_lt₀
  rw [pairAngle_eq_type1 hfin center θ₁ hp2_ne, pairAngle_eq_type1 hfin center θ₂ hp2_ne]
  exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos])
    (height_lt_center_left_of_crit_lt h10 hreg₁ hu_lt₀)
    (height_lt_center_right_of_crit_lt h02 hreg₂ hu_lt₀)

/-- **Interior Cases C, D, C', D', and E1**: when `S_u.Nonempty ∨ S_v.Nonempty`, `Disjoint S_u S_v`,
and `(S_u = ∅ ∨ S_v = ∅ ∨ ¬Adj u v)`, every surviving pair keeps exact `IsRightState` and
`pairAngle`. -/
theorem step_interior_C_D_E1 {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (hint : heightFn (unitVec θ₀) h.u.1 < heightFn (unitVec θ₀) center)
    (hne_uv : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
        ⟨k, by have := h.hk; omega⟩).Nonempty ∨ (adjV (oneSkeleton K) h).Nonempty)
    (hdisj : Disjoint (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
        ⟨k, by have := h.hk; omega⟩) (adjV (oneSkeleton K) h))
    (hnotE2 : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
        ⟨k, by have := h.hk; omega⟩ = ∅ ∨ adjV (oneSkeleton K) h = ∅ ∨
      ¬(oneSkeleton K).Adj h.u h.v) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hlt1_uv : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k, hk_len1⟩ ⟨k + 1, h.hk⟩).mp
      (by dsimp; omega)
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
      · have : m = ⟨k, hk_len1⟩ := Fin.ext hmk; rw [this] at hm
        obtain ⟨c₀, hc₀, _⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hm
        have hcase : adjV (oneSkeleton K) h = ∅ ∨ ¬(oneSkeleton K).Adj h.u h.v :=
          hnotE2.resolve_left (fun he => by rw [he] at hc₀; exact hc₀)
        exact interior_k_to_k1_inv hfin h10 h02 hgap hreg₁ hreg₂ h huniq hint ⟨c₀, hc₀⟩ hdisj
          hcase hm
      · by_cases hmk1 : m.1 = k + 1
        · have : m = ⟨k + 1, h.hk⟩ := Fin.ext hmk1; rw [this] at hm
          by_cases hSv_ne : (adjV (oneSkeleton K) h).Nonempty
          · have hcase : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = ∅ ∨
                ¬(oneSkeleton K).Adj h.u h.v := by
              rcases hnotE2 with h1' | h2' | h3'
              · exact Or.inl h1'
              · exact absurd h2' (Set.nonempty_iff_ne_empty.mp hSv_ne)
              · exact Or.inr h3'
            exact interior_k1_to_k_inv hfin h10 h02 hgap hreg₁ hreg₂ h heq_uv huniq hint hSv_ne
              hdisj hcase hne hm
          · -- `S_v = ∅` ⇒ `elderStepPairs ord₁ (k + 1) = []` (at most `mk u` is adjacent to `v`)!
            exfalso
            have hSv_empty : adjV (oneSkeleton K) h = ∅ := Set.not_nonempty_iff_eq_empty.mp hSv_ne
            obtain ⟨d, hd, ⟨d', hd', hlt'⟩, _⟩ :=
              (mem_elderStepPairs_iff (oneSkeleton K) _ _ p).mp hm
            rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d).mp hd with ⟨_, rfl⟩ | ⟨c, hc, _⟩
            · rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d').mp hd' with
                ⟨_, rfl⟩ | ⟨c', hc', _⟩
              · exact lt_irrefl _ hlt'
              · rw [hSv_empty] at hc'; exact hc'
            · rw [hSv_empty] at hc; exact hc
        · exact state_angle_unchanged_ge_of_not_AB hfin hcenter hstar (h10.trans h02)
            (by linarith [Real.pi_pos]) h1 h2 h hne_uv (by omega) hm
  by_cases hSu_empty : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩ = ∅
  · have hSv_ne : (adjV (oneSkeleton K) h).Nonempty :=
      hne_uv.resolve_left (fun hne' => Set.nonempty_iff_ne_empty.mp hne' hSu_empty)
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
          cases hp; exact (hother q (fun hEq => huv_nin₂ (hEq ▸ hq))).mpr hq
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
      have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
      have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
        have := h.len_eq; have := h.hk; omega
      have hi_eq : i.1 = k + 1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
        (show (genericOrder K hfin θ₂)[i] = (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)]
          from hi.trans (h.u_eq.trans h.swap_k1.symm)))
      have hj_eq : j.1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
        (show (genericOrder K hfin θ₂)[j] = (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)]
          from hj.trans (h.v_eq.trans h.swap_k.symm)))
      omega
  · have hSu_ne := Set.nonempty_iff_ne_empty.mpr hSu_empty
    by_cases hSv_empty : adjV (oneSkeleton K) h = ∅
    · by_cases hadj : (oneSkeleton K).Adj h.u h.v
      · obtain ⟨_, hvu_nin₁, hother⟩ :=
        transposition_case_D' (oneSkeleton K) h hSu_ne hSv_empty hadj
        have hne_uv : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
            p ≠ (h.u, h.v) := by
          intro p hp hEq; subst hEq
          have hmem₂ := (hother (h.u, h.v) (fun h1' => h.u_ne_v (congrArg Prod.fst h1'))).mp hp
          obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ hmem₂
          have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
          have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
            have := h.len_eq; have := h.hk; omega
          have hi_eq : i.1 = k + 1 :=
            congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
              (show (genericOrder K hfin θ₂)[i] =
                  (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)] from
                hi.trans (h.u_eq.trans h.swap_k1.symm)))
          have hj_eq : j.1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
            (show (genericOrder K hfin θ₂)[j] = (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)]
              from hj.trans (h.v_eq.trans h.swap_k.symm)))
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
          state_mono := fun p hp q hq hr => by
            cases hq; exact (hinv_surv p hp (hne_uv p hp)).1.mp hr
          angle_mono := fun p hp q hq _ => by
            cases hq; exact le_of_eq (hinv_surv p hp (hne_uv p hp)).2.symm
          switch_bounds := fun p hp q hq hnr hr => by
            cases hq; exact absurd ((hinv_surv p hp (hne_uv p hp)).1.mpr hr) hnr
          no_birth_and_death := Or.inl fun _ _ h => by cases h
        }⟩
      · have heq_D := transposition_case_C' (oneSkeleton K) h hSu_ne hSv_empty hadj
        refine mkIdTransitionStep hfin h10 hgen₁ h huniq heq_D fun p hp => hinv_surv p hp ?_
        intro hEq; subst hEq
        obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ ((heq_D _).mp hp)
        have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
        have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
          have := h.len_eq; have := h.hk; omega
        have hi_eq : i.1 = k + 1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
          (show (genericOrder K hfin θ₂)[i] = (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)]
            from hi.trans (h.u_eq.trans h.swap_k1.symm)))
        have hj_eq : j.1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
          (show (genericOrder K hfin θ₂)[j] = (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)]
            from hj.trans (h.v_eq.trans h.swap_k.symm)))
        omega
    · have hnadj : ¬(oneSkeleton K).Adj h.u h.v :=
        (hnotE2.resolve_left hSu_empty).resolve_left hSv_empty
      have heq_D := transposition_case_E1 (oneSkeleton K) h hSu_ne hdisj hnadj
      refine mkIdTransitionStep hfin h10 hgen₁ h huniq heq_D fun p hp => hinv_surv p hp ?_
      intro hEq; subst hEq
      obtain ⟨i, j, hij, hi, hj⟩ := dgm0AllVertexPairs_idx_lt (oneSkeleton K) _ ((heq_D _).mp hp)
      have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
      have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
        have := h.len_eq; have := h.hk; omega
      have hi_eq : i.1 = k + 1 := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
        (show (genericOrder K hfin θ₂)[i] = (genericOrder K hfin θ₂)[(⟨k + 1, hk1_len2⟩ : Fin _)]
          from hi.trans (h.u_eq.trans h.swap_k1.symm)))
      have hj_eq : j.1 = k := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₂)
        (show (genericOrder K hfin θ₂)[j] = (genericOrder K hfin θ₂)[(⟨k, hk_len2⟩ : Fin _)]
          from hj.trans (h.v_eq.trans h.swap_k.symm)))
      omega

/-! ## Interior Case E2 (`S_u ≠ ∅, S_v ≠ ∅, (S_u ∩ S_v).Nonempty ∨ Adj u v`) -/

/-- **Interior Case E2**: exact bijection between `D₁` and `D₂` powered by `transposition_case_E2`
and Lemma 6b (`starShaped_Su_le_Sv`), proving `R`-monotonicity and non-increasing `pairAngle` across
all four death-vertex transitions `(u, u)`, `(v, v)`, `(u, v)` (`L → R`), and `(v, u)` (strict
angle drop). -/
theorem step_interior_E2 {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ)
    {k : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (heq_uv : heightFn (unitVec θ₀) h.u.1 = heightFn (unitVec θ₀) h.v.1)
    (hp_pos : 0 < heightFn (perpVec θ₀) (h.u.1 - h.v.1))
    (huniq : ∀ x y : K.vertices, x ≠ y → heightFn (unitVec θ₀) x.1 = heightFn (unitVec θ₀) y.1 →
      ({x.1, y.1} : Finset Plane) = {h.u.1, h.v.1})
    (hint : heightFn (unitVec θ₀) h.u.1 < heightFn (unitVec θ₀) center)
    (hSu : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
      ⟨k, by have := h.hk; omega⟩).Nonempty)
    (hSv : (adjV (oneSkeleton K) h).Nonempty)
    (hconn : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
        ⟨k, by have := h.hk; omega⟩ ∩ adjV (oneSkeleton K) h).Nonempty ∨
      (oneSkeleton K).Adj h.u h.v) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  classical
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hk_len2 : k < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
  have hk1_len2 : k + 1 < (genericOrder K hfin θ₂).length := by
    have := h.len_eq; have := h.hk; omega
  have hkpos : 0 < k := by
    obtain ⟨c₀, _⟩ := hSu; obtain ⟨_, hlt, _⟩ := compBirthIdx_spec c₀; dsimp at hlt; omega
  have hlt1_uv : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k, hk_len1⟩ ⟨k + 1, h.hk⟩).mp
      (by dsimp; omega)
  have hu_lt₁ := height_lt_center_left_of_crit_lt h10 hreg₁ hint
  have hv_lt₁ := height_lt_center_left_of_crit_lt h10 hreg₁ (heq_uv ▸ hint)
  have hu_lt₂ := height_lt_center_right_of_crit_lt h02 hreg₂ hint
  have hv_lt₂ := height_lt_center_right_of_crit_lt h02 hreg₂ (heq_uv ▸ hint)
  have hu_ne_c : h.u.1 ≠ center := fun hEq => by rw [hEq] at hint; exact lt_irrefl _ hint
  have hv_ne_c : h.v.1 ≠ center := fun hEq => by
    rw [← hEq, ← heq_uv] at hint; exact lt_irrefl _ hint
  have huv_angle_lt : unwrappedAngle center θ₀ h.u.1 < unwrappedAngle center θ₀ h.v.1 :=
    (interior_swap_slope_lt heq_uv hint hp_pos).2
  have hu_unw1 : unwrappedAngle center θ₁ h.u.1 = unwrappedAngle center θ₀ h.u.1 :=
    unwrappedAngle_eq_of_endpoints h10 (by linarith [Real.pi_pos]) hu_lt₁ hint
  have hu_unw2 : unwrappedAngle center θ₂ h.u.1 = unwrappedAngle center θ₀ h.u.1 :=
    (unwrappedAngle_eq_of_endpoints h02 (by linarith [Real.pi_pos]) hint hu_lt₂).symm
  have hv_unw1 : unwrappedAngle center θ₁ h.v.1 = unwrappedAngle center θ₀ h.v.1 :=
    unwrappedAngle_eq_of_endpoints h10 (by linarith [Real.pi_pos]) hv_lt₁ (heq_uv ▸ hint)
  have hv_unw2 : unwrappedAngle center θ₂ h.v.1 = unwrappedAngle center θ₀ h.v.1 :=
    (unwrappedAngle_eq_of_endpoints h02 (by linarith [Real.pi_pos]) (heq_uv ▸ hint) hv_lt₂).symm
  -- Lemma 6b (`starShaped_Su_le_Sv`) lifted to `PrefixCompSlopeLt center θ₁` on `prefixGraph ord₁
  -- k`!
  obtain ⟨a₀, ha₀_lt, hiff₀, hgap₀⟩ :=
    exists_crit_threshold_prefix_k hfin h10 hgen₁ h heq_uv huniq hkpos
  have ha₀_c : a₀ < heightFn (unitVec θ₀) center := ha₀_lt.trans hint
  let e₀ := prefixSublevelIsoAtCrit hfin hiff₀
  have hSu_le_Sv : ∀ a ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩,
      ∀ b ∈ adjV (oneSkeleton K) h, a = b ∨ PrefixCompSlopeLt center θ₁ a b := by
    intro a ha b hb
    obtain ⟨y, hy, hadjy⟩ := (mem_adjPrevComps_iff (oneSkeleton K) _ _ a).mp ha
    obtain ⟨x, hx, hadjx⟩ := (mem_adjV_iff (oneSkeleton K) h b).mp hb
    have h6b := starShaped_Su_le_Sv hfin hstar ha₀_lt heq_uv hint hgap₀
      (interior_swap_slope_lt heq_uv hint hp_pos).1
      (y := e₀ y) (x := e₀ x) rfl rfl
      (by rw [prefixSublevelIsoAtCrit_apply_val, h.u_eq]; exact hadjy)
      (by rw [prefixSublevelIsoAtCrit_apply_val]; exact hadjx)
    have h1' : (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ₀) z.1) a₀).connectedComponentMk (e₀ y) =
        SimpleGraph.ConnectedComponent.map e₀.toHom a := by rw [← hy]; rfl
    have h2' : (sublevelGraph (oneSkeleton K)
        (fun z : K.vertices => heightFn (unitVec θ₀) z.1) a₀).connectedComponentMk (e₀ x) =
        SimpleGraph.ConnectedComponent.map e₀.toHom b := by rw [← hx]; rfl
    rw [h1', h2'] at h6b
    rcases h6b with hEq | hlt'
    · left
      have := congrArg (SimpleGraph.ConnectedComponent.map e₀.symm.toHom) hEq
      rwa [map_iso_symm_apply e₀, map_iso_symm_apply e₀] at this
    · right
      exact (prefixCompSlopeLt_iff_compSlopeLt_at_crit hfin h10 (by linarith [Real.pi_pos])
        hreg₁ ha₀_c hiff₀ a b).mpr hlt'
  -- Transfer `unwrappedAngle` on `prefixVerts ord₁ k` between `θ₁` and `θ₂`.
  have hunwrap_k : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) k},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 := by
    intro x
    have hlt₀ := (prefixVerts_k_height_lt_crit hfin h10 hgen₁ h huniq x.2).trans hint
    exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos])
      (height_lt_center_left_of_crit_lt h10 hreg₁ hlt₀)
      (height_lt_center_right_of_crit_lt h02 hreg₂ hlt₀)
  let ep := prefixIsoLe (oneSkeleton K) h le_rfl
  let φ := SimpleGraph.ConnectedComponent.map ep.toHom
  let ψ := SimpleGraph.ConnectedComponent.map ep.symm.toHom
  have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoLe_apply_symm (oneSkeleton K) h le_rfl
  have hslope_φ : ∀ c₁ c₂,
      PrefixCompSlopeLt center θ₁ c₁ c₂ ↔ PrefixCompSlopeLt center θ₂ (φ c₁) (φ c₂) :=
    prefixCompSlopeLt_prefixIsoLe_iff hfin h hunwrap_k
  obtain ⟨c_u, hcu, c_v, hcv, hcu_min, hcv_min, hother, hD1_uv, hD2_uv⟩ :=
    transposition_case_E2 (oneSkeleton K) h hSu hSv hconn
  let S_u := adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k, hk_len1⟩
  let S_v := adjV (oneSkeleton K) h
  let d₁ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent →
    K.vertices :=
    fun c => if c ∈ S_u ∧ c ≠ c_u then h.u else h.v
  let d₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent →
    K.vertices :=
    fun c => if c ∈ S_v ∧ c ≠ c_v then h.v else h.u
  have hbv_inj :
      ∀ c₁ c₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
      compBirthVert c₁ = compBirthVert c₂ → c₁ = c₂ := by
    intro c₁ c₂ hEq
    obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c₁; obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec c₂
    have h12 : (genericOrder K hfin θ₁)[(⟨compBirthIdx c₁, hj₁⟩ :
        Fin (genericOrder K hfin θ₁).length)] =
        (genericOrder K hfin θ₁)[(⟨compBirthIdx c₂, hj₂⟩ :
          Fin (genericOrder K hfin θ₁).length)] :=
      (compBirthVert_eq c₁).symm.trans (hEq.trans (compBirthVert_eq c₂))
    exact compBirthIdx_injective
      (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12))
  -- Exact `IsRightState` characterization at `θ₁` and `θ₂` for each `c` in `S_u ∪ S_v` with
  -- `compBirthIdx c_u < compBirthIdx c ∨ compBirthIdx c_v < compBirthIdx c`.
  let step₁ := SimpleGraph.ConnectedComponent.map
    (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k)
  let step₂ := SimpleGraph.ConnectedComponent.map
    (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k)
  have hSu2_iff : ∀ c, φ c ∈ adjV (oneSkeleton K) h.symm ↔ c ∈ S_u := by
    intro c; rw [mem_adjV_iff, mem_adjPrevComps_iff, h.symm_v, h.u_eq]
    constructor
    · rintro ⟨x, hx, hadj⟩
      refine ⟨ep.symm x, ?_, by rw [prefixIsoLe_symm_apply_val]; exact hadj⟩
      have := congrArg (SimpleGraph.ConnectedComponent.map ep.symm.toHom) hx
      rwa [map_prefixIsoLe_symm_apply] at this
    · rintro ⟨x, hx, hadj⟩
      exact ⟨ep x, by rw [← hx]; rfl, by rw [prefixIsoLe_apply_val]; exact hadj⟩
  -- Helper: trichotomy lifts `PrefixCompSlopeLt center θ₁ c₁ c₂` to `step₁ c₁, step₁ c₂` when
  -- `step₁ c₁ ≠ step₁ c₂`.
  have hstep1_slope : ∀ a b : (prefixGraph (oneSkeleton K)
      (genericOrder K hfin θ₁) k).ConnectedComponent,
      step₁ a ≠ step₁ b →
      (PrefixCompSlopeLt center θ₁ (step₁ a) (step₁ b) ↔ PrefixCompSlopeLt center θ₁ a b) := by
    intro a b hne
    have hlt_c1 : heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[k]'hk_len1).1 <
        heightFn (unitVec θ₁) center := by rw [← h.u_eq]; exact hu_lt₁
    constructor
    · intro hlt'
      rw [prefixCompSlopeLt_iff] at hlt' ⊢
      intro u₁ u₂ hu₁ hu₂
      have h1' := hlt' (prefixStepHom (oneSkeleton K) _ k u₁) (prefixStepHom (oneSkeleton K) _ k u₂)
        (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
      rwa [prefixStepHom_apply_val, prefixStepHom_apply_val] at h1'
    · intro hlt'
      rcases prefixCompSlopeLt_trichotomous hfin hstar h1.isGeneric (Nat.succ_pos k)
          (le_of_lt h.hk) hlt_c1 (step₁ a) (step₁ b) with h12 | hEq | h21
      · exact h12
      · exact absurd hEq hne
      · exfalso
        obtain ⟨u₁, hu₁⟩ := a.exists_rep; obtain ⟨u₂, hu₂⟩ := b.exists_rep
        have ha := (prefixCompSlopeLt_iff.mp hlt') u₁ u₂ hu₁ hu₂
        have hb := (prefixCompSlopeLt_iff.mp h21) (prefixStepHom (oneSkeleton K) _ k u₂)
          (prefixStepHom (oneSkeleton K) _ k u₁) (by rw [← hu₂]; rfl) (by rw [← hu₁]; rfl)
        rw [prefixStepHom_apply_val, prefixStepHom_apply_val] at hb
        linarith
  have hstep2_slope : ∀ a b : (prefixGraph (oneSkeleton K)
      (genericOrder K hfin θ₁) k).ConnectedComponent,
      step₂ (φ a) ≠ step₂ (φ b) →
      (PrefixCompSlopeLt center θ₂ (step₂ (φ a)) (step₂ (φ b)) ↔
        PrefixCompSlopeLt center θ₁ a b) := by
    intro a b hne
    have hlt_c2 : heightFn (unitVec θ₂) ((genericOrder K hfin θ₂)[k]'hk_len2).1 <
        heightFn (unitVec θ₂) center := by rw [h.swap_k, ← h.v_eq]; exact hv_lt₂
    rw [hslope_φ a b]
    constructor
    · intro hlt'
      rw [prefixCompSlopeLt_iff] at hlt' ⊢
      intro u₁ u₂ hu₁ hu₂
      have h1' := hlt' (prefixStepHom (oneSkeleton K) _ k u₁) (prefixStepHom (oneSkeleton K) _ k u₂)
        (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
      rwa [prefixStepHom_apply_val, prefixStepHom_apply_val] at h1'
    · intro hlt'
      rcases prefixCompSlopeLt_trichotomous hfin hstar h2.isGeneric (Nat.succ_pos k)
          (le_of_lt hk1_len2) hlt_c2 (step₂ (φ a)) (step₂ (φ b)) with h12 | hEq | h21
      · exact h12
      · exact absurd hEq hne
      · exfalso
        obtain ⟨u₁, hu₁⟩ := (φ a).exists_rep; obtain ⟨u₂, hu₂⟩ := (φ b).exists_rep
        have ha := (prefixCompSlopeLt_iff.mp hlt') u₁ u₂ hu₁ hu₂
        have hb := (prefixCompSlopeLt_iff.mp h21) (prefixStepHom (oneSkeleton K) _ k u₂)
          (prefixStepHom (oneSkeleton K) _ k u₁) (by rw [← hu₂]; rfl) (by rw [← hu₁]; rfl)
        rw [prefixStepHom_apply_val, prefixStepHom_apply_val] at hb
        linarith
  -- Witness `M_u ∈ adjPrevComps ord₁ (k + 1)` and `M_v ∈ adjPrevComps ord₂ (k + 1)`.
  have hMu_mem : step₁ c_u ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k +
    1, h.hk⟩ := by
    rcases hconn with ⟨c₀, hc₀u, hc₀v⟩ | hadj
    · have hEq : step₁ c_u = step₁ c₀ :=
        (prefixStep_merge_iff (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c_u c₀).mpr (Or.inr ⟨hcu, hc₀u⟩)
      rw [hEq]; exact (mem_adjPrevComps_k1_iff (oneSkeleton K) h _).mpr (Or.inr ⟨c₀, hc₀v, rfl⟩)
    · refine (mem_adjPrevComps_k1_iff (oneSkeleton K) h _).mpr (Or.inl ⟨hadj, ?_⟩)
      have h1' := step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len1⟩ hcu
      rw [show step₁ c_u = SimpleGraph.ConnectedComponent.map
        (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k) c_u from rfl, h1']
      congr 1; exact Subtype.ext h.u_eq.symm
  have hMv_mem : step₂ (φ c_v) ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂)
      ⟨k + 1, hk1_len2⟩ := by
    rcases hconn with ⟨c₀, hc₀u, hc₀v⟩ | hadj
    · have hEq : step₂ (φ c_v) = step₂ (φ c₀) :=
        (prefixStep_merge_iff (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ (φ c_v) (φ c₀)).mpr
          (Or.inr ⟨(adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv,
            (adjPrevComps_ord2_k_iff (oneSkeleton K) h c₀).mpr hc₀v⟩)
      rw [hEq]; exact (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr
        (Or.inr ⟨φ c₀, (hSu2_iff c₀).mpr hc₀u, rfl⟩)
    · refine (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr
        (Or.inl ⟨by rw [h.symm_u, h.symm_v]; exact hadj.symm, ?_⟩)
      have h1' := step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len2⟩
        ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv)
      rw [show step₂ (φ c_v) = SimpleGraph.ConnectedComponent.map
        (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k) (φ c_v) from rfl, h1']
      congr 1; exact Subtype.ext h.symm.u_eq.symm
  have hMu_birth := compBirthIdx_step_mem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ hcu hcu hcu_min
  have hMv_birth := compBirthIdx_step_mem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩
    ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv)
    ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv)
    (fun c' hc' => by
      rw [← hφψ c', compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
      exact hcv_min (ψ c') ((adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ c')).mp
        (by rw [map_prefixIsoLe_apply_symm]; exact hc')))
  -- Minimum-birth witnesses for `adjPrevComps ord₁ (k + 1)` and `adjPrevComps ord₂ (k + 1)`:
  have hmin1_k1_u : compBirthIdx c_u ≤ compBirthIdx c_v →
      ∀ d ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩,
        compBirthIdx (step₁ c_u) ≤ compBirthIdx d := by
    intro hle d hd
    rw [hMu_birth.1]
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d).mp hd with ⟨_, rfl⟩ | ⟨c, hc, rfl⟩
    · have h1' := step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len1⟩ hcu
      have hEq : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k + 1)).connectedComponentMk
          ⟨h.u, (mem_prefixVerts_iff _ (k + 1) _).mpr
            ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩ = step₁ c_u := by
        rw [show step₁ c_u = SimpleGraph.ConnectedComponent.map
          (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k) c_u from rfl, h1']
        congr 1; exact Subtype.ext h.u_eq
      rw [hEq, hMu_birth.1]
    · by_cases hcu' : c ∈ S_u
      · rw [(compBirthIdx_step_mem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ hcu' hcu hcu_min).1]
      · rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c hcu').1]
        exact hle.trans (hcv_min c hc)
  have hmin1_k1_v : compBirthIdx c_v < compBirthIdx c_u →
      c_v ∉ S_u ∧
      step₁ c_v ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩ ∧
      ∀ d ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k + 1, h.hk⟩,
        compBirthIdx (step₁ c_v) ≤ compBirthIdx d := by
    intro hlt
    have hcv_nu : c_v ∉ S_u := fun hc => not_lt_of_ge (hcu_min c_v hc) hlt
    have hbv := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c_v hcv_nu
    refine ⟨hcv_nu, (mem_adjPrevComps_k1_iff (oneSkeleton K) h _).mpr (Or.inr ⟨c_v, hcv, rfl⟩), ?_⟩
    intro d hd; rw [hbv.1]
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h d).mp hd with ⟨_, rfl⟩ | ⟨c, hc, rfl⟩
    · have h1' := step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len1⟩ hcu
      have hEq : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) (k + 1)).connectedComponentMk
          ⟨h.u, (mem_prefixVerts_iff _ (k + 1) _).mpr
            ⟨⟨k, hk_len1⟩, Nat.lt_succ_self k, h.u_eq.symm⟩⟩ = step₁ c_u := by
        rw [show step₁ c_u = SimpleGraph.ConnectedComponent.map
          (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₁) k) c_u from rfl, h1']
        congr 1; exact Subtype.ext h.u_eq
      rw [hEq, hMu_birth.1]; exact le_of_lt hlt
    · by_cases hcu' : c ∈ S_u
      · rw [(compBirthIdx_step_mem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ hcu' hcu hcu_min).1]
        exact le_of_lt hlt
      · rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c hcu').1]
        exact hcv_min c hc
  have hmin2_k1_v : compBirthIdx c_v ≤ compBirthIdx c_u →
      ∀ d ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩,
        compBirthIdx (step₂ (φ c_v)) ≤ compBirthIdx d := by
    intro hle d hd
    rw [hMv_birth.1, compBirthIdx_prefixIsoLe (oneSkeleton K) h le_rfl]
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm d).mp hd with
        ⟨_, rfl⟩ | ⟨c', hc', rfl⟩
    · have h1' := step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len2⟩
        ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv)
      have hEq : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) (k + 1)).connectedComponentMk
          ⟨h.symm.u, (mem_prefixVerts_iff _ (k + 1) _).mpr
            ⟨⟨k, hk_len2⟩, Nat.lt_succ_self k, h.symm.u_eq.symm⟩⟩ = step₂ (φ c_v) := by
        rw [show step₂ (φ c_v) = SimpleGraph.ConnectedComponent.map
          (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k) (φ c_v) from rfl, h1']
        congr 1; exact Subtype.ext h.symm.u_eq
      rw [hEq, hMv_birth.1, compBirthIdx_prefixIsoLe]
    · by_cases hcv' : ψ c' ∈ S_v
      · have hcv2' : c' ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ := by
          rw [← hφψ c', adjPrevComps_ord2_k_iff]; exact hcv'
        rw [(compBirthIdx_step_mem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ hcv2'
          ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv)
          (fun a ha => by
            rw [← hφψ a, compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
            exact hcv_min (ψ a) ((adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ a)).mp
              (by rw [map_prefixIsoLe_apply_symm]; exact ha)))).1, compBirthIdx_prefixIsoLe]
      · have hnc' : c' ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ :=
          fun ha => hcv' ((adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ c')).mp
            (by rw [map_prefixIsoLe_apply_symm]; exact ha))
        rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ c' hnc').1,
          ← hφψ c', compBirthIdx_prefixIsoLe]
        exact hle.trans (hcu_min (ψ c') ((hSu2_iff (ψ c')).mp (by rw [hφψ]; exact hc')))
  have hmin2_k1_u : compBirthIdx c_u < compBirthIdx c_v →
      c_u ∉ S_v ∧
      step₂ (φ c_u) ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩ ∧
      ∀ d ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k + 1, hk1_len2⟩,
        compBirthIdx (step₂ (φ c_u)) ≤ compBirthIdx d := by
    intro hlt
    have hcu_nv : c_u ∉ S_v := fun hc => not_lt_of_ge (hcv_min c_u hc) hlt
    have hncu : φ c_u ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ :=
      fun ha => hcu_nv ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_u).mp ha)
    have hbu := compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ (φ c_u) hncu
    refine ⟨hcu_nv, (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr
      (Or.inr ⟨φ c_u, (hSu2_iff c_u).mpr hcu, rfl⟩), ?_⟩
    intro d hd; rw [hbu.1, compBirthIdx_prefixIsoLe (oneSkeleton K) h le_rfl]
    rcases (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm d).mp hd with
        ⟨_, rfl⟩ | ⟨c', hc', rfl⟩
    · have h1' := step_eq_mk_k_of_adj (oneSkeleton K) _ ⟨k, hk_len2⟩
        ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv)
      have hEq : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) (k + 1)).connectedComponentMk
          ⟨h.symm.u, (mem_prefixVerts_iff _ (k + 1) _).mpr
            ⟨⟨k, hk_len2⟩, Nat.lt_succ_self k, h.symm.u_eq.symm⟩⟩ = step₂ (φ c_v) := by
        rw [show step₂ (φ c_v) = SimpleGraph.ConnectedComponent.map
          (prefixStepHom (oneSkeleton K) (genericOrder K hfin θ₂) k) (φ c_v) from rfl, h1']
        congr 1; exact Subtype.ext h.symm.u_eq
      rw [hEq, hMv_birth.1, compBirthIdx_prefixIsoLe]; exact le_of_lt hlt
    · by_cases hcv' : ψ c' ∈ S_v
      · have hcv2' : c' ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ := by
          rw [← hφψ c', adjPrevComps_ord2_k_iff]; exact hcv'
        rw [(compBirthIdx_step_mem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ hcv2'
          ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv)
          (fun a ha => by
            rw [← hφψ a, compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
            exact hcv_min (ψ a) ((adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ a)).mp
              (by rw [map_prefixIsoLe_apply_symm]; exact ha)))).1, compBirthIdx_prefixIsoLe]
        exact le_of_lt hlt
      · have hnc' : c' ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ :=
          fun ha => hcv' ((adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ c')).mp
            (by rw [map_prefixIsoLe_apply_symm]; exact ha))
        rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ c' hnc').1,
          ← hφψ c', compBirthIdx_prefixIsoLe]
        exact hcu_min (ψ c') ((hSu2_iff (ψ c')).mp (by rw [hφψ]; exact hc'))
  -- Core Lyapunov theorem for every component `c ∈ S_u ∪ S_v` with `c` non-minimal:
  have hE2_lyap : ∀ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
      c ∈ S_u ∪ S_v → (compBirthIdx c_u < compBirthIdx c ∨ compBirthIdx c_v < compBirthIdx c) →
      (IsRightState K hfin center θ₁ (compBirthVert c, d₁ c) →
        IsRightState K hfin center θ₂ (compBirthVert c, d₂ c)) ∧
      ((IsRightState K hfin center θ₁ (compBirthVert c, d₁ c) ↔
          IsRightState K hfin center θ₂ (compBirthVert c, d₂ c)) →
        pairAngle K hfin center θ₂ (compBirthVert c, d₂ c) ≤
          pairAngle K hfin center θ₁ (compBirthVert c, d₁ c)) := by
    intro c hcuv hlt_star
    -- Compute `IsRightState` at `θ₁`:
    have hr1_u : c ∈ S_u → c ≠ c_u →
        (IsRightState K hfin center θ₁ (compBirthVert c, h.u) ↔
          PrefixCompSlopeLt center θ₁ c c_u) := fun hcu' _ =>
      isRightState_iff_of_witness hfin hcu' hcu hcu_min rfl h.u_eq.symm
    have hr1_v : (c ∉ S_u ∨ c = c_u) →
        ((compBirthIdx c_u ≤ compBirthIdx c_v →
            ¬IsRightState K hfin center θ₁ (compBirthVert c, h.v)) ∧
          (compBirthIdx c_v < compBirthIdx c_u →
            (IsRightState K hfin center θ₁ (compBirthVert c, h.v) ↔
              PrefixCompSlopeLt center θ₁ c c_v))) := by
      intro hcase
      have hcb_mem : step₁ c ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) ⟨k +
        1, h.hk⟩ :=
        by
        rcases hcase with hncu | rfl
        · exact (mem_adjPrevComps_k1_iff (oneSkeleton K) h _).mpr
            (Or.inr ⟨c, hcuv.resolve_left hncu, rfl⟩)
        · exact hMu_mem
      have hcb_bv : compBirthVert (step₁ c) = compBirthVert c := by
        rcases hcase with hncu | rfl
        · exact (compBirthIdx_step_notMem (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c hncu).2
        · exact hMu_birth.2
      constructor
      · intro hle
        have hncu : c ∉ S_u := hcase.resolve_right fun hEq => by rw [hEq] at hlt_star; omega
        have hcv' : c ∈ S_v := hcuv.resolve_left hncu
        have hne_step : step₁ c ≠ step₁ c_u := fun hEq => by
          rcases (prefixStep_merge_iff (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c c_u).mp hEq with
            rfl | ⟨hc', _⟩
          · exact hncu hcu
          · exact hncu hc'
        rw [isRightState_iff_of_witness hfin hcb_mem hMu_mem (hmin1_k1_u hle) hcb_bv h.v_eq.symm,
          hstep1_slope c c_u hne_step]
        have hlt_uc : PrefixCompSlopeLt center θ₁ c_u c :=
          (hSu_le_Sv c_u hcu c hcv').resolve_left (fun hEq => hncu (hEq ▸ hcu))
        exact prefixCompSlopeLt_asymm hlt_uc
      · intro hlt
        obtain ⟨hcv_nu, hcv_mem, hmin_v1⟩ := hmin1_k1_v hlt
        have hc_ne_cv : c ≠ c_v := fun hEq => by rw [hEq] at hlt_star; omega
        have hne_step : step₁ c ≠ step₁ c_v := fun hEq => by
          rcases (prefixStep_merge_iff (oneSkeleton K) h.nodup₁ ⟨k, hk_len1⟩ c c_v).mp hEq with
            h1' | ⟨_, hc'⟩
          · exact hc_ne_cv h1'
          · exact hcv_nu hc'
        rw [isRightState_iff_of_witness hfin hcb_mem hcv_mem hmin_v1 hcb_bv h.v_eq.symm,
          hstep1_slope c c_v hne_step]
    -- Compute `IsRightState` at `θ₂`:
    have hr2_v : c ∈ S_v → c ≠ c_v →
        (IsRightState K hfin center θ₂ (compBirthVert c, h.v) ↔
          PrefixCompSlopeLt center θ₁ c c_v) := by
      intro hcv' _
      have hmin₂ : ∀ a ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩,
          compBirthIdx (φ c_v) ≤ compBirthIdx a := fun a ha => by
        rw [← hφψ a, compBirthIdx_prefixIsoLe, compBirthIdx_prefixIsoLe]
        exact hcv_min (ψ a)
          ((adjPrevComps_ord2_k_iff (oneSkeleton K) h (ψ a)).mp
            (by rw [map_prefixIsoLe_apply_symm]; exact ha))
      rw [isRightState_iff_of_witness hfin ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c).mpr hcv')
          ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_v).mpr hcv) hmin₂
          (compBirthVert_prefixIsoLe (oneSkeleton K) h le_rfl c) (h.swap_k.trans h.v_eq.symm),
        ← hslope_φ]
    have hr2_u : (c ∉ S_v ∨ c = c_v) →
        ((compBirthIdx c_v ≤ compBirthIdx c_u →
            IsRightState K hfin center θ₂ (compBirthVert c, h.u)) ∧
          (compBirthIdx c_u < compBirthIdx c_v →
            (IsRightState K hfin center θ₂ (compBirthVert c, h.u) ↔
              PrefixCompSlopeLt center θ₁ c c_u))) := by
      intro hcase
      have hcb_mem : step₂ (φ c) ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂)
          ⟨k + 1, hk1_len2⟩ := by
        rcases hcase with hncv | rfl
        · exact (mem_adjPrevComps_k1_iff (oneSkeleton K) h.symm _).mpr
            (Or.inr ⟨φ c, (hSu2_iff c).mpr (hcuv.resolve_right hncv), rfl⟩)
        · exact hMv_mem
      have hcb_bv : compBirthVert (step₂ (φ c)) = compBirthVert c := by
        rcases hcase with hncv | rfl
        · have hnc2 : φ c ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) ⟨k, hk_len2⟩ :=
            fun ha => hncv ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c).mp ha)
          rw [(compBirthIdx_step_notMem (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ (φ c) hnc2).2,
            compBirthVert_prefixIsoLe]
        · rw [hMv_birth.2, compBirthVert_prefixIsoLe]
      constructor
      · intro hle
        have hncv : c ∉ S_v := hcase.resolve_right fun hEq => by rw [hEq] at hlt_star; omega
        have hcu' : c ∈ S_u := hcuv.resolve_right hncv
        have hne_step : step₂ (φ c) ≠ step₂ (φ c_v) := fun hEq => by
          rcases (prefixStep_merge_iff (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ (φ c) (φ c_v)).mp hEq
            with h1' | ⟨hc', _⟩
          · exact hncv (map_prefixIsoLe_injective (oneSkeleton K) h le_rfl h1' ▸ hcv)
          · exact hncv ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c).mp hc')
        rw [isRightState_iff_of_witness hfin hcb_mem hMv_mem (hmin2_k1_v hle) hcb_bv
            (h.swap_k1.trans h.u_eq.symm), hstep2_slope c c_v hne_step]
        exact (hSu_le_Sv c hcu' c_v hcv).resolve_left (fun hEq => hncv (hEq ▸ hcv))
      · intro hlt
        obtain ⟨hcu_nv, hcu_mem, hmin_u2⟩ := hmin2_k1_u hlt
        have hc_ne_cu : c ≠ c_u := fun hEq => by rw [hEq] at hlt_star; omega
        have hne_step : step₂ (φ c) ≠ step₂ (φ c_u) := fun hEq => by
          rcases (prefixStep_merge_iff (oneSkeleton K) h.nodup₂ ⟨k, hk_len2⟩ (φ c) (φ c_u)).mp hEq
            with h1' | ⟨_, hc'⟩
          · exact hc_ne_cu (map_prefixIsoLe_injective (oneSkeleton K) h le_rfl h1')
          · exact hcu_nv ((adjPrevComps_ord2_k_iff (oneSkeleton K) h c_u).mp hc')
        rw [isRightState_iff_of_witness hfin hcb_mem hcu_mem hmin_u2 hcb_bv
            (h.swap_k1.trans h.u_eq.symm), hstep2_slope c c_u hne_step]
    -- Now check all 4 branches of `(d₁ c, d₂ c)`!
    by_cases hd1 : c ∈ S_u ∧ c ≠ c_u <;> by_cases hd2 : c ∈ S_v ∧ c ≠ c_v
    · -- `(u, v)`: strictly `L → R`!
      have hd1_eq : d₁ c = h.u := by
        simp only [d₁]; exact ite_eq_left_iff.mpr fun h' => absurd hd1 h'
      have hd2_eq : d₂ c = h.v := by
        simp only [d₂]; exact ite_eq_left_iff.mpr fun h' => absurd hd2 h'
      rw [hd1_eq, hd2_eq]
      have h1_lt : PrefixCompSlopeLt center θ₁ c_u c :=
        (hSu_le_Sv c_u hcu c hd2.1).resolve_left hd1.2.symm
      have h2_lt : PrefixCompSlopeLt center θ₁ c c_v :=
        (hSu_le_Sv c hd1.1 c_v hcv).resolve_left hd2.2
      have hnr₁ : ¬IsRightState K hfin center θ₁ (compBirthVert c, h.u) := by
        rw [hr1_u hd1.1 hd1.2]; exact prefixCompSlopeLt_asymm h1_lt
      have hr₂ : IsRightState K hfin center θ₂ (compBirthVert c, h.v) :=
        (hr2_v hd2.1 hd2.2).mpr h2_lt
      exact ⟨fun hr => absurd hr hnr₁, fun hiff => absurd (hiff.mpr hr₂) hnr₁⟩
    · -- `(u, u)`: `pairAngle` unchanged, `state_mono` holds!
      have hd1_eq : d₁ c = h.u := by
        simp only [d₁]; exact ite_eq_left_iff.mpr fun h' => absurd hd1 h'
      have hd2_eq : d₂ c = h.u := by
        simp only [d₂]; exact ite_eq_right_iff.mpr fun h' => absurd h' hd2
      rw [hd1_eq, hd2_eq]
      have hcase2 : c ∉ S_v ∨ c = c_v := (not_and_or.mp hd2).imp id not_not.mp
      have hang : pairAngle K hfin center θ₂ (compBirthVert c, h.u) =
          pairAngle K hfin center θ₁ (compBirthVert c, h.u) := by
        rw [pairAngle_eq_type1 hfin center θ₂ hu_ne_c, pairAngle_eq_type1 hfin center θ₁ hu_ne_c,
          hu_unw1, hu_unw2]
      refine ⟨?_, fun _ => le_of_eq hang⟩
      rcases le_or_gt (compBirthIdx c_v) (compBirthIdx c_u) with hle | hlt
      · exact fun _ => (hr2_u hcase2).1 hle
      · rw [hr1_u hd1.1 hd1.2, (hr2_u hcase2).2 hlt]; exact id
    · -- `(v, v)`: `pairAngle` unchanged, `state_mono` holds!
      have hd1_eq : d₁ c = h.v := by
        simp only [d₁]; exact ite_eq_right_iff.mpr fun h' => absurd h' hd1
      have hd2_eq : d₂ c = h.v := by
        simp only [d₂]; exact ite_eq_left_iff.mpr fun h' => absurd hd2 h'
      rw [hd1_eq, hd2_eq]
      have hcase1 : c ∉ S_u ∨ c = c_u := (not_and_or.mp hd1).imp id not_not.mp
      have hang : pairAngle K hfin center θ₂ (compBirthVert c, h.v) =
          pairAngle K hfin center θ₁ (compBirthVert c, h.v) := by
        rw [pairAngle_eq_type1 hfin center θ₂ hv_ne_c, pairAngle_eq_type1 hfin center θ₁ hv_ne_c,
          hv_unw1, hv_unw2]
      refine ⟨?_, fun _ => le_of_eq hang⟩
      rcases le_or_gt (compBirthIdx c_u) (compBirthIdx c_v) with hle | hlt
      · exact fun hr => absurd hr ((hr1_v hcase1).1 hle)
      · rw [(hr1_v hcase1).2 hlt, hr2_v hd2.1 hd2.2]; exact id
    · -- `(v, u)`: `c = c_u` (`R → R`) or `c = c_v` (`L → L`), and `pairAngle` drops strictly!
      have hd1_eq : d₁ c = h.v := by
        simp only [d₁]; exact ite_eq_right_iff.mpr fun h' => absurd h' hd1
      have hd2_eq : d₂ c = h.u := by
        simp only [d₂]; exact ite_eq_right_iff.mpr fun h' => absurd h' hd2
      rw [hd1_eq, hd2_eq]
      have hcase1 : c ∉ S_u ∨ c = c_u := (not_and_or.mp hd1).imp id not_not.mp
      have hcase2 : c ∉ S_v ∨ c = c_v := (not_and_or.mp hd2).imp id not_not.mp
      have hang : pairAngle K hfin center θ₂ (compBirthVert c, h.u) ≤
          pairAngle K hfin center θ₁ (compBirthVert c, h.v) := by
        rw [pairAngle_eq_type1 hfin center θ₂ hu_ne_c, pairAngle_eq_type1 hfin center θ₁ hv_ne_c,
          hu_unw2, hv_unw1]
        exact le_of_lt huv_angle_lt
      refine ⟨?_, fun _ => hang⟩
      rcases le_or_gt (compBirthIdx c_u) (compBirthIdx c_v) with hle | hlt
      · exact fun hr => absurd hr ((hr1_v hcase1).1 hle)
      · exact fun _ => (hr2_u hcase2).1 (le_of_lt hlt)
  -- Build `next` and `prev` cleanly using `d₁` / `d₂`!
  let nextFn : K.vertices × K.vertices → Option (K.vertices × K.vertices) := fun p =>
    if hcond : (p.2 = h.u ∨ p.2 = h.v) ∧
        ∃ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
          compBirthVert c = p.1 then
      some (p.1, d₂ (Classical.choose hcond.2))
    else some p
  let prevFn : K.vertices × K.vertices → Option (K.vertices × K.vertices) := fun q =>
    if hcond : (q.2 = h.u ∨ q.2 = h.v) ∧
        ∃ c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent,
          compBirthVert c = q.1 then
      some (q.1, d₁ (Classical.choose hcond.2))
    else some q
  have hnext_c : ∀ {p : K.vertices × K.vertices}
      (hp2 : p.2 = h.u ∨ p.2 = h.v)
      (c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent)
      (hcb : compBirthVert c = p.1),
      nextFn p = some (compBirthVert c, d₂ c) := by
    intro p hp2 c hcb
    have hcond : (p.2 = h.u ∨ p.2 = h.v) ∧ ∃ c', compBirthVert c' = p.1 := ⟨hp2, c, hcb⟩
    simp only [nextFn]
    split_ifs
    congr 1
    exact Prod.ext hcb.symm
      (congrArg d₂ (hbv_inj _ c ((Classical.choose_spec hcond.2).trans hcb.symm)))
  have hprev_c : ∀ {q : K.vertices × K.vertices}
      (hq2 : q.2 = h.u ∨ q.2 = h.v)
      (c : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) k).ConnectedComponent)
      (hcb : compBirthVert c = q.1),
      prevFn q = some (compBirthVert c, d₁ c) := by
    intro q hq2 c hcb
    have hcond : (q.2 = h.u ∨ q.2 = h.v) ∧ ∃ c', compBirthVert c' = q.1 := ⟨hq2, c, hcb⟩
    simp only [prevFn]
    split_ifs
    congr 1
    exact Prod.ext hcb.symm
      (congrArg d₁ (hbv_inj _ c ((Classical.choose_spec hcond.2).trans hcb.symm)))
  have hnext_other : ∀ {p : K.vertices × K.vertices}, ¬(p.2 = h.u ∨ p.2 = h.v) →
      nextFn p = some p := fun {p} hp2 => by
    simp only [nextFn]
    split_ifs with h'
    · exact absurd h'.1 hp2
    · rfl
  have hprev_other : ∀ {q : K.vertices × K.vertices}, ¬(q.2 = h.u ∨ q.2 = h.v) →
      prevFn q = some q := fun {q} hq2 => by
    simp only [prevFn]
    split_ifs with h'
    · exact absurd h'.1 hq2
    · rfl
  have hd1_uv : ∀ c, d₁ c = h.u ∨ d₁ c = h.v := fun c => by
    simp only [d₁]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hd2_uv : ∀ c, d₂ c = h.u ∨ d₂ c = h.v := fun c => by
    simp only [d₂]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hD1_eq : ∀ p, p.2 = h.u ∨ p.2 = h.v →
      (p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁) ↔
        ∃ c ∈ S_u ∪ S_v, (compBirthIdx c_u < compBirthIdx c ∨ compBirthIdx c_v < compBirthIdx c) ∧
          p = (compBirthVert c, d₁ c)) := by
    intro p hp2; rw [hD1_uv p hp2]
    constructor
    · rintro ⟨c, hcuv, hlt, ⟨h1', h2', rfl⟩ | ⟨hcase, rfl⟩⟩
      · exact ⟨c, hcuv, hlt, by
          simp only [d₁]; rw [ite_eq_left_iff.mpr fun h' => absurd ⟨h1', h2'⟩ h']⟩
      · exact ⟨c, hcuv, hlt, by
          have hnot : ¬(c ∈ S_u ∧ c ≠ c_u) := fun ⟨h1', h2'⟩ => hcase.elim (fun hn => hn h1') h2'
          simp only [d₁]; rw [ite_eq_right_iff.mpr fun h' => absurd h' hnot]⟩
    · rintro ⟨c, hcuv, hlt, rfl⟩
      by_cases hc : c ∈ S_u ∧ c ≠ c_u
      · exact ⟨c, hcuv, hlt, Or.inl ⟨hc.1, hc.2, by
          simp only [d₁]; rw [ite_eq_left_iff.mpr fun h' => absurd hc h']⟩⟩
      · exact ⟨c, hcuv, hlt, Or.inr ⟨(not_and_or.mp hc).imp id not_not.mp, by
          simp only [d₁]; rw [ite_eq_right_iff.mpr fun h' => absurd h' hc]⟩⟩
  have hD2_eq : ∀ q, q.2 = h.u ∨ q.2 = h.v →
      (q ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂) ↔
        ∃ c ∈ S_u ∪ S_v, (compBirthIdx c_u < compBirthIdx c ∨ compBirthIdx c_v < compBirthIdx c) ∧
          q = (compBirthVert c, d₂ c)) := by
    intro q hq2; rw [hD2_uv q hq2]
    constructor
    · rintro ⟨c, hcuv, hlt, ⟨h1', h2', rfl⟩ | ⟨hcase, rfl⟩⟩
      · exact ⟨c, hcuv, hlt, by
          simp only [d₂]; rw [ite_eq_left_iff.mpr fun h' => absurd ⟨h1', h2'⟩ h']⟩
      · exact ⟨c, hcuv, hlt, by
          have hnot : ¬(c ∈ S_v ∧ c ≠ c_v) := fun ⟨h1', h2'⟩ => hcase.elim (fun hn => hn h1') h2'
          simp only [d₂]; rw [ite_eq_right_iff.mpr fun h' => absurd h' hnot]⟩
    · rintro ⟨c, hcuv, hlt, rfl⟩
      by_cases hc : c ∈ S_v ∧ c ≠ c_v
      · exact ⟨c, hcuv, hlt, Or.inl ⟨hc.1, hc.2, by
          simp only [d₂]; rw [ite_eq_left_iff.mpr fun h' => absurd hc h']⟩⟩
      · exact ⟨c, hcuv, hlt, Or.inr ⟨(not_and_or.mp hc).imp id not_not.mp, by
          simp only [d₂]; rw [ite_eq_right_iff.mpr fun h' => absurd h' hc]⟩⟩
  have hinv_other : ∀ p ∈ dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁),
      p.2 ≠ h.u → p.2 ≠ h.v →
      (IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p) ∧
      pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ p := by
    intro p hp hnu hnv
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
    obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hm
    have hpd : (genericOrder K hfin θ₁)[m] = p.2 := (congrArg Prod.snd hpeq).symm
    have hne_k : m.1 ≠ k := fun hEq => hnu (by
      rw [← hpd, h.u_eq]; change (genericOrder K hfin θ₁)[m.1]'m.2 =
        (genericOrder K hfin θ₁)[k]'hk_len1
      simp only [hEq])
    have hne_k1 : m.1 ≠ k + 1 := fun hEq => hnv (by
      rw [← hpd, h.v_eq]; change (genericOrder K hfin θ₁)[m.1]'m.2 =
        (genericOrder K hfin θ₁)[k + 1]'h.hk
      simp only [hEq])
    by_cases hlt : m.1 < k
    · exact state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
        (by linarith [Real.pi_pos]) h1 h2 h hlt hm
    · exact state_angle_unchanged_ge_of_not_AB hfin hcenter hstar (h10.trans h02)
        (by linarith [Real.pi_pos]) h1 h2 h (Or.inl hSu) (by omega) hm
  exact ⟨{
    next := nextFn
    prev := prevFn
    next_mem := fun p hp q hq => by
      by_cases hp2 : p.2 = h.u ∨ p.2 = h.v
      · obtain ⟨c, hcuv, hlt, rfl⟩ := (hD1_eq p hp2).mp hp
        rw [hnext_c hp2 c rfl] at hq; cases hq
        exact (hD2_eq _ (hd2_uv c)).mpr ⟨c, hcuv, hlt, rfl⟩
      · rw [hnext_other hp2] at hq; cases hq
        push Not at hp2; exact (hother p hp2.1 hp2.2).mp hp
    prev_mem := fun q hq p hp => by
      by_cases hq2 : q.2 = h.u ∨ q.2 = h.v
      · obtain ⟨c, hcuv, hlt, rfl⟩ := (hD2_eq q hq2).mp hq
        rw [hprev_c hq2 c rfl] at hp; cases hp
        exact (hD1_eq _ (hd1_uv c)).mpr ⟨c, hcuv, hlt, rfl⟩
      · rw [hprev_other hq2] at hp; cases hp
        push Not at hq2; exact (hother q hq2.1 hq2.2).mpr hq
    prev_next := fun p hp q hq => by
      by_cases hp2 : p.2 = h.u ∨ p.2 = h.v
      · obtain ⟨c, _, _, rfl⟩ := (hD1_eq p hp2).mp hp
        rw [hnext_c hp2 c rfl] at hq; cases hq
        exact hprev_c (hd2_uv c) c rfl
      · rw [hnext_other hp2] at hq; cases hq; exact hprev_other hp2
    next_prev := fun q hq p hp => by
      by_cases hq2 : q.2 = h.u ∨ q.2 = h.v
      · obtain ⟨c, _, _, rfl⟩ := (hD2_eq q hq2).mp hq
        rw [hprev_c hq2 c rfl] at hp; cases hp
        exact hnext_c (hd1_uv c) c rfl
      · rw [hprev_other hq2] at hp; cases hp; exact hnext_other hq2
    cont_at := fun p hp q hq => by
      by_cases hp2 : p.2 = h.u ∨ p.2 = h.v
      · obtain ⟨c, _, _, rfl⟩ := (hD1_eq p hp2).mp hp
        rw [hnext_c hp2 c rfl] at hq; cases hq
        rcases hd1_uv c with h1' | h1' <;> rcases hd2_uv c with h2' | h2' <;>
          simp only [h1', h2', vertexPairCurve_eq, ← heightFn_unitVec, heq_uv]
      · rw [hnext_other hp2] at hq; cases hq; rfl
    surviving_off_diag := fun p hp _ _ => by
      refine off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp fun hEq => ?_
      subst hEq
      obtain ⟨c, _, _, hpeq⟩ := (hD1_eq (h.u, h.v) (Or.inr rfl)).mp hp
      obtain ⟨hj, hjk, _⟩ := compBirthIdx_spec c
      have h12 : (genericOrder K hfin θ₁)[(⟨compBirthIdx c, hj⟩ :
          Fin (genericOrder K hfin θ₁).length)] =
          (genericOrder K hfin θ₁)[(⟨k, hk_len1⟩ : Fin (genericOrder K hfin θ₁).length)] :=
        (compBirthVert_eq c).symm.trans ((congrArg Prod.fst hpeq).symm.trans h.u_eq)
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12)
      dsimp at this hjk; omega
    death_on_diag := fun p _ hnone => by simp only [nextFn] at hnone; split_ifs at hnone
    birth_on_diag := fun q _ hnone => by simp only [prevFn] at hnone; split_ifs at hnone
    birth_unique := fun q _ _ _ hnone => by simp only [prevFn] at hnone; split_ifs at hnone
    birth_local_min := fun q _ hnone => by simp only [prevFn] at hnone; split_ifs at hnone
    state_mono := fun p hp q hq hr => by
      by_cases hp2 : p.2 = h.u ∨ p.2 = h.v
      · obtain ⟨c, hcuv, hlt, rfl⟩ := (hD1_eq p hp2).mp hp
        rw [hnext_c hp2 c rfl] at hq; cases hq
        exact (hE2_lyap c hcuv hlt).1 hr
      · rw [hnext_other hp2] at hq; cases hq
        push Not at hp2; exact (hinv_other p hp hp2.1 hp2.2).1.mp hr
    angle_mono := fun p hp q hq hiff => by
      by_cases hp2 : p.2 = h.u ∨ p.2 = h.v
      · obtain ⟨c, hcuv, hlt, rfl⟩ := (hD1_eq p hp2).mp hp
        rw [hnext_c hp2 c rfl] at hq; cases hq
        exact (hE2_lyap c hcuv hlt).2 hiff
      · rw [hnext_other hp2] at hq; cases hq
        push Not at hp2; exact le_of_eq (hinv_other p hp hp2.1 hp2.2).2.symm
    switch_bounds := fun p hp q hq hnr hr => by
      by_cases hp2 : p.2 = h.u ∨ p.2 = h.v
      · obtain ⟨c, _, _, rfl⟩ := (hD1_eq p hp2).mp hp
        rw [hnext_c hp2 c rfl] at hq; cases hq
        constructor
        · rcases hd1_uv c with h1' | h1'
          · rw [h1', pairAngle_eq_type1 hfin center θ₁ hu_ne_c, hu_unw1]
            exact (unwrappedAngle_mem_Ioo center θ₀ h.u.1).1
          · rw [h1', pairAngle_eq_type1 hfin center θ₁ hv_ne_c, hv_unw1]
            exact (unwrappedAngle_mem_Ioo center θ₀ h.v.1).1
        · rcases hd2_uv c with h2' | h2'
          · rw [h2', pairAngle_eq_type1 hfin center θ₂ hu_ne_c, hu_unw2]
            exact (unwrappedAngle_mem_Ioo center θ₀ h.u.1).2
          · rw [h2', pairAngle_eq_type1 hfin center θ₂ hv_ne_c, hv_unw2]
            exact (unwrappedAngle_mem_Ioo center θ₀ h.v.1).2
      · rw [hnext_other hp2] at hq; cases hq
        push Not at hp2; exact absurd ((hinv_other p hp hp2.1 hp2.2).1.mpr hr) hnr
    no_birth_and_death := Or.inl fun p _ hnone => by simp only [nextFn] at hnone; split_ifs at hnone
  }⟩

/-! ## Unified Single-Step Transition Theorem -/

/-- **Main single-step transition theorem**: across any critical angle `θ₀` separating two regular
intervals `[θ₁, θ₀)` and `(θ₀, θ₂]` of total span `< π / 2` for a finite star-shaped planar
simplicial complex in general position, there exists a canonical `TransitionStep` witnessing
continuity, diagonal births/deaths, local-minimum births, and strict Lyapunov monotonicity. -/
theorem exists_starShaped_transitionStep {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) (hgp : InGeneralPosition K)
    {center : Plane} (hcenter : center ∈ K.space) (hstar : StarConvex ℝ center K.space)
    {θ₁ θ₀ θ₂ : ℝ} (h10 : θ₁ < θ₀) (h02 : θ₀ < θ₂) (hgap : θ₂ - θ₁ < Real.pi / 2)
    (hreg₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsRegularAngle K center θ)
    (hreg₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsRegularAngle K center θ) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  by_cases hgen₀ : IsGenericAngle K θ₀
  · exact step_const_order hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ hgen₀
  · have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
    have hgen₂ : ∀ θ ∈ Set.Ioc θ₀ θ₂, IsGenericAngle K θ := fun θ hθ => (hreg₂ θ hθ).isGeneric
    obtain ⟨k, h, heq_uv, hp_pos, huniq⟩ :=
      adjacentSwap_of_critical hfin hgp h10 h02 hgap hgen₁ hgen₂ hgen₀
    rcases le_or_gt (heightFn (unitVec θ₀) center) (heightFn (unitVec θ₀) h.u.1) with hge | hint
    · exact step_above_or_center hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h
        heq_uv hp_pos huniq hge
    · by_cases hSu : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
          ⟨k, by have := h.hk; omega⟩).Nonempty
      · by_cases hSv : (adjV (oneSkeleton K) h).Nonempty
        · by_cases hconn : (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
              ⟨k, by have := h.hk; omega⟩ ∩ adjV (oneSkeleton K) h).Nonempty ∨
            (oneSkeleton K).Adj h.u h.v
          · exact step_interior_E2 hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h
              heq_uv hp_pos huniq hint hSu hSv hconn
          · push Not at hconn
            have hdisj : Disjoint (adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
                ⟨k, by have := h.hk; omega⟩) (adjV (oneSkeleton K) h) :=
              Set.disjoint_iff_inter_eq_empty.mpr hconn.1
            exact step_interior_C_D_E1 hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h
              heq_uv huniq hint (Or.inl hSu) hdisj (Or.inr (Or.inr hconn.2))
        · have hSv_empty := Set.not_nonempty_iff_eq_empty.mp hSv
          exact step_interior_C_D_E1 hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h
            heq_uv huniq hint (Or.inl hSu) (by rw [hSv_empty]; exact disjoint_bot_right)
            (Or.inr (Or.inl hSv_empty))
      · have hSu_empty := Set.not_nonempty_iff_eq_empty.mp hSu
        by_cases hSv : (adjV (oneSkeleton K) h).Nonempty
        · exact step_interior_C_D_E1 hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h
            heq_uv huniq hint (Or.inr hSv) (by rw [hSu_empty]; exact disjoint_bot_left)
            (Or.inl hSu_empty)
        · exact step_interior_AB hfin hcenter hstar h10 h02 hgap hreg₁ hreg₂ h
            heq_uv hp_pos huniq hint hSu_empty (Set.not_nonempty_iff_eq_empty.mp hSv)

end Papers.arxiv_2505_04048

end
