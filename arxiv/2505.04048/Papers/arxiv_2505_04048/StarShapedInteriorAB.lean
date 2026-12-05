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

public import Papers.arxiv_2505_04048.StarShapedVertexCenter

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Interior Case A/B Critical Transitions for Star-Shaped PHTs

This module proves `PrefixCompSlopeLt` order properties, `prefixIsoGe` component-vertex transfer
lemmas, and `step_interior_AB` covering interior swaps with `S_u = ∅ ∧ S_v = ∅`.
-/

public section

namespace Papers.arxiv_2505_04048

open SimpleGraph

/-! ## Shared Interior-Swap Geometry Helpers -/

/-- At an interior swap `h_{θ₀}(h.u) = h_{θ₀}(h.v) < h_{θ₀}(center)` with
`0 < heightFn (perpVec θ₀) (h.u - h.v)`, we have
`radialSlope center θ₀ h.u < radialSlope center θ₀ h.v`
and `unwrappedAngle center θ₀ h.u < unwrappedAngle center θ₀ h.v`. -/
theorem interior_swap_slope_lt {center u v : Plane} {θ₀ : ℝ}
    (heq : heightFn (unitVec θ₀) u = heightFn (unitVec θ₀) v)
    (hlt_c : heightFn (unitVec θ₀) u < heightFn (unitVec θ₀) center)
    (hp_pos : 0 < heightFn (perpVec θ₀) (u - v)) :
    radialSlope center θ₀ u < radialSlope center θ₀ v ∧
    unwrappedAngle center θ₀ u < unwrappedAngle center θ₀ v := by
  have hsl : radialSlope center θ₀ u < radialSlope center θ₀ v := by
    rw [radialSlope_eq, radialSlope_eq, heightFn_sub, heightFn_sub, heightFn_sub, heightFn_sub,
      ← heq]
    have hden_neg : heightFn (unitVec θ₀) u - heightFn (unitVec θ₀) center < 0 := by linarith
    have hnum_gt : heightFn (perpVec θ₀) v - heightFn (perpVec θ₀) center <
        heightFn (perpVec θ₀) u - heightFn (perpVec θ₀) center := by
      rw [heightFn_sub] at hp_pos; linarith
    have := mul_lt_mul_of_neg_right hnum_gt (inv_lt_zero.mpr hden_neg)
    simpa only [div_eq_mul_inv] using this
  exact ⟨hsl, (unwrappedAngle_lt_iff center θ₀ u v).mpr hsl⟩

/-- Helper: `compVertFinset` is preserved under `prefixIsoGe`. -/
private theorem compVertFinset_prefixIsoGe {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {ord₁ ord₂ : List K.vertices} {k m : ℕ}
    (h : AdjacentSwap ord₁ ord₂ k) (hm : k + 2 ≤ m)
    (c : (prefixGraph (oneSkeleton K) ord₁ m).ConnectedComponent) :
    compVertFinset hfin
        (SimpleGraph.ConnectedComponent.map (prefixIsoGe (oneSkeleton K) h hm).toHom c) =
      compVertFinset hfin c := by
  let e := prefixIsoGe (oneSkeleton K) h hm
  ext v
  rw [mem_compVertFinset_iff, mem_compVertFinset_iff]
  constructor
  · rintro ⟨hv, hmk⟩
    have hv₁ : v ∈ prefixVerts ord₁ m := (prefixVerts_eq_of_ge h hm).symm ▸ hv
    have hEq : e.symm ⟨v, hv⟩ = ⟨v, hv₁⟩ := Subtype.ext (prefixIsoGe_symm_apply_val _ _ _ _)
    have h1' := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hmk
    rw [map_prefixIsoGe_symm_apply] at h1'
    have hmk₁ : (prefixGraph (oneSkeleton K) ord₁ m).connectedComponentMk ⟨v, hv₁⟩ = c := by
      rw [← hEq]; exact h1'
    exact ⟨hv₁, hmk₁⟩
  · rintro ⟨hv, hmk⟩
    have hv₂ : v ∈ prefixVerts ord₂ m := (prefixVerts_eq_of_ge h hm) ▸ hv
    have hEq : e ⟨v, hv⟩ = ⟨v, hv₂⟩ := Subtype.ext (prefixIsoGe_apply_val _ _ _ _)
    exact ⟨hv₂, by rw [← hEq, ← hmk]; rfl⟩

/-- Helper: `PrefixCompSlopeLt` transfers across `prefixIsoGe` when every vertex of
`prefixVerts ord₁ m` stays below `center` at both `θ₁` and `θ₂`. -/
private theorem prefixCompSlopeLt_prefixIsoGe_iff {K : Geometry.SimplicialComplex ℝ Plane}
    (hfin : K.faces.Finite) {center : Plane} {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂)
    (hgap : θ₂ - θ₁ < Real.pi)
    {k m : ℕ} (h : AdjacentSwap (genericOrder K hfin θ₁) (genericOrder K hfin θ₂) k)
    (hm : k + 2 ≤ m)
    (hlt₁ : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) m},
      heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) center)
    (hlt₂ : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) m},
      heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) center)
    (c₁ c₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) m).ConnectedComponent) :
    PrefixCompSlopeLt center θ₁ c₁ c₂ ↔
      PrefixCompSlopeLt center θ₂
        (SimpleGraph.ConnectedComponent.map (prefixIsoGe (oneSkeleton K) h hm).toHom c₁)
        (SimpleGraph.ConnectedComponent.map (prefixIsoGe (oneSkeleton K) h hm).toHom c₂) := by
  let e := prefixIsoGe (oneSkeleton K) h hm
  have hunwrap : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) m},
      unwrappedAngle center θ₁ x.1.1 = unwrappedAngle center θ₂ x.1.1 := fun x =>
    unwrappedAngle_eq_of_endpoints h12 hgap (hlt₁ x) (hlt₂ x)
  rw [prefixCompSlopeLt_iff, prefixCompSlopeLt_iff]
  constructor
  · intro hlt u₁ u₂ hu₁ hu₂
    have h1' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) m).connectedComponentMk
        (e.symm u₁) = c₁ := by
      have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hu₁
      rwa [map_prefixIsoGe_symm_apply] at this
    have h2' : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) m).connectedComponentMk
        (e.symm u₂) = c₂ := by
      have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hu₂
      rwa [map_prefixIsoGe_symm_apply] at this
    have hlt' := hlt (e.symm u₁) (e.symm u₂) h1' h2'
    rw [← unwrappedAngle_lt_iff center θ₁, hunwrap (e.symm u₁), hunwrap (e.symm u₂),
      unwrappedAngle_lt_iff center θ₂, prefixIsoGe_symm_apply_val,
      prefixIsoGe_symm_apply_val] at hlt'
    exact hlt'
  · intro hlt u₁ u₂ hu₁ hu₂
    have hlt' := hlt (e u₁) (e u₂) (by rw [← hu₁]; rfl) (by rw [← hu₂]; rfl)
    rw [prefixIsoGe_apply_val, prefixIsoGe_apply_val, ← unwrappedAngle_lt_iff center θ₂,
      ← hunwrap u₁, ← hunwrap u₂, unwrappedAngle_lt_iff center θ₁] at hlt'
    exact hlt'

/-- Helper: `PrefixCompSlopeLt` is transitive. -/
private theorem prefixCompSlopeLt_trans {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} {θ : ℝ} {ord : List K.vertices} {m : ℕ}
    {c₁ c₂ c₃ : (prefixGraph (oneSkeleton K) ord m).ConnectedComponent}
    (h12 : PrefixCompSlopeLt center θ c₁ c₂) (h23 : PrefixCompSlopeLt center θ c₂ c₃) :
    PrefixCompSlopeLt center θ c₁ c₃ := by
  rw [prefixCompSlopeLt_iff] at h12 h23 ⊢
  intro u₁ u₃ hu₁ hu₃
  obtain ⟨u₂, hu₂⟩ := c₂.exists_rep
  exact (h12 u₁ u₂ hu₁ hu₂).trans (h23 u₂ u₃ hu₂ hu₃)

/-- Helper: `PrefixCompSlopeLt` is asymmetric. -/
theorem prefixCompSlopeLt_asymm {K : Geometry.SimplicialComplex ℝ Plane}
    {center : Plane} {θ : ℝ} {ord : List K.vertices} {m : ℕ}
    {c₁ c₂ : (prefixGraph (oneSkeleton K) ord m).ConnectedComponent}
    (h12 : PrefixCompSlopeLt center θ c₁ c₂) : ¬PrefixCompSlopeLt center θ c₂ c₁ := by
  intro h21
  obtain ⟨u₁, hu₁⟩ := c₁.exists_rep
  obtain ⟨u₂, hu₂⟩ := c₂.exists_rep
  have ha := (prefixCompSlopeLt_iff.mp h12) u₁ u₂ hu₁ hu₂
  have hb := (prefixCompSlopeLt_iff.mp h21) u₂ u₁ hu₂ hu₁
  linarith

/-! ## Interior Cases A & B (`S_u = ∅ ∧ S_v = ∅`) -/

/-- Backward bijection check for Interior Cases A & B. -/
private theorem step_interior_AB_back {V : Type*} [Finite V] (G : SimpleGraph V)
    {ord₁ ord₂ : List V} {k : ℕ} (h : AdjacentSwap ord₁ ord₂ k)
    (hSu : adjPrevComps G ord₁ ⟨k, by have := h.hk; omega⟩ = ∅) (hSv : adjV G h = ∅)
    (nextFn prevFn : V × V → Option (V × V))
    (hnext₁ : ∀ p, p.1 = h.v → (h.u, p.2) ∈ dgm0AllVertexPairs G ord₂ →
      p ∉ dgm0AllVertexPairs G ord₂ → nextFn p = some (h.u, p.2))
    (hnext₂ : ∀ p, p.1 = h.u → (h.v, p.2) ∈ dgm0AllVertexPairs G ord₂ →
      p ∉ dgm0AllVertexPairs G ord₂ → nextFn p = some (h.v, p.2))
    (hnext₃ : ∀ p, p ∈ dgm0AllVertexPairs G ord₂ → nextFn p = some p)
    (hprev₁ : ∀ q, q.1 = h.u → (h.v, q.2) ∈ dgm0AllVertexPairs G ord₁ →
      q ∉ dgm0AllVertexPairs G ord₁ → prevFn q = some (h.v, q.2))
    (hprev₂ : ∀ q, q.1 = h.v → (h.u, q.2) ∈ dgm0AllVertexPairs G ord₁ →
      q ∉ dgm0AllVertexPairs G ord₁ → prevFn q = some (h.u, q.2))
    (hprev₃ : ∀ q, ¬(q.1 = h.u ∧ (h.v, q.2) ∈ dgm0AllVertexPairs G ord₁ ∧
        q ∉ dgm0AllVertexPairs G ord₁) →
      ¬(q.1 = h.v ∧ (h.u, q.2) ∈ dgm0AllVertexPairs G ord₁ ∧
        q ∉ dgm0AllVertexPairs G ord₁) → prevFn q = some q) :
    ∀ q ∈ dgm0AllVertexPairs G ord₂, ∀ p, prevFn q = some p →
      p ∈ dgm0AllVertexPairs G ord₁ ∧ nextFn p = some q := by
  obtain ⟨_, _, hk1_e2, hk2_e2⟩ := elderStepPairs_k_k1_empty_of_AB G h hSu hSv
  let D₁ := dgm0AllVertexPairs G ord₁
  let D₂ := dgm0AllVertexPairs G ord₂
  have hstep_unique₂ : ∀ {m : Fin ord₂.length} {q}, q ∈ elderStepPairs G ord₂ m →
      (q ∈ D₁ ↔ q ∈ elderStepPairs G ord₁ ⟨m.1, by have := h.len_eq; omega⟩) := by
    intro m q hq
    obtain ⟨_, _, _, hqeq⟩ := (mem_elderStepPairs_iff G _ m q).mp hq
    have hqd : ord₂[m] = q.2 := (congrArg Prod.snd hqeq).symm
    have hne_k : m.1 ≠ k := fun hEq => by
      have : m = ⟨k, by have := h.len_eq; omega⟩ := Fin.ext hEq; rw [this, hk1_e2] at hq; cases hq
    have hne_k1 : m.1 ≠ k + 1 := fun hEq => by
      have : m = ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hEq
      rw [this, hk2_e2] at hq; cases hq
    have hm1 : m.1 < ord₁.length := by have := h.len_eq; omega
    have hm_eq := h.eq_other m.1 hm1 hne_k hne_k1
    constructor
    · intro hq1
      obtain ⟨j, hj⟩ := (mem_dgm0AllVertexPairs_iff G _ q).mp hq1
      obtain ⟨_, _, _, hjeq⟩ := (mem_elderStepPairs_iff G _ j q).mp hj
      have hje : ord₁[j] = ord₁[(⟨m.1, hm1⟩ : Fin ord₁.length)] :=
        (congrArg Prod.snd hjeq).symm.trans (hqd.symm.trans hm_eq)
      have hj_eq : j = ⟨m.1, hm1⟩ := (List.nodup_iff_injective_getElem.mp h.nodup₁) hje
      rwa [← hj_eq]
    · intro hq1; exact (mem_dgm0AllVertexPairs_iff G _ q).mpr ⟨_, hq1⟩
  have htrich : ∀ {P Q R : Prop}, (P → R) → (Q → False) → (¬P → ¬Q → False) → R := by
    intro P Q R h1 h2 h3
    by_cases hP : P
    · exact h1 hP
    · by_cases hQ : Q
      · exact (h2 hQ).elim
      · exact (h3 hP hQ).elim
  intro q hq p hp
  by_cases h1' : q.1 = h.u ∧ (h.v, q.2) ∈ D₁ ∧ q ∉ D₁
  · have hp_eq : p = (h.v, q.2) :=
      (Option.some.inj ((hprev₁ q h1'.1 h1'.2.1 h1'.2.2).symm.trans hp)).symm
    subst p
    have hnv : (h.v, q.2) ∉ D₂ := by
      obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff G _ q).mp hq
      obtain ⟨_, _, _, hqeq⟩ := (mem_elderStepPairs_iff G _ m q).mp hm
      have hqd : ord₂[m] = q.2 := (congrArg Prod.snd hqeq).symm
      have hne_k : m.1 ≠ k := fun hEq => by
        have : m = ⟨k, by have := h.len_eq; omega⟩ := Fin.ext hEq; rw [this, hk1_e2] at hm; cases hm
      have hne_k1 : m.1 ≠ k + 1 := fun hEq => by
        have : m = ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hEq
        rw [this, hk2_e2] at hm; cases hm
      by_cases hmk : m.1 < k
      · exact absurd ((hstep_unique₂ hm).mpr
          ((elderStepPairs_eq_of_lt G h hmk q).mp hm)) h1'.2.2
      · have hm1 : m.1 < ord₁.length := by have := h.len_eq; omega
        let m₁ : Fin ord₁.length := ⟨m.1, hm1⟩
        have hm_eq := h.eq_other m.1 hm1 hne_k hne_k1
        have hAB := transposition_step_AB G h (by omega) hm1
        dsimp only at hAB
        have hq2_eq : q.2 = ord₁[m₁] := hqd.symm.trans hm_eq
        have hq_eq : q = (h.u, ord₁[m₁]) := Prod.ext h1'.1 hq2_eq
        have hq_in2 : (h.u, ord₁[m₁]) ∈ elderStepPairs G ord₂ m := hq_eq ▸ hm
        have hq_nin1 : (h.u, ord₁[m₁]) ∉ elderStepPairs G ord₁ m₁ :=
          fun hmem => h1'.2.2 (hq_eq ▸ (mem_dgm0AllVertexPairs_iff G _ _).mpr ⟨m₁, hmem⟩)
        intro hv_in2
        have hv_m2 : (h.v, ord₁[m₁]) ∈ elderStepPairs G ord₂ m := by
          obtain ⟨j, hj⟩ := (mem_dgm0AllVertexPairs_iff G _ _).mp hv_in2
          obtain ⟨_, _, _, hjeq⟩ := (mem_elderStepPairs_iff G _ j _).mp hj
          have hje : ord₂[j] = ord₂[m] := (congrArg Prod.snd hjeq).symm.trans hqd.symm
          have hj_eq : j = m := (List.nodup_iff_injective_getElem.mp h.nodup₂) hje
          rw [← hj_eq, ← hq2_eq]; exact hj
        exact htrich (fun h1 => (hAB.2.1 h1).2.2.2 hv_m2) (fun h2 => (hAB.2.2.1 h2).2.2.2 hq_in2)
          (fun hn1 hn2 => hq_nin1 ((hAB.2.2.2 hn1 hn2 (h.u, ord₁[m₁])).mpr hq_in2))
    have hq_eq : (h.u, q.2) = q := Prod.ext h1'.1.symm rfl
    exact ⟨h1'.2.1, (hnext₁ (h.v, q.2) rfl (hq_eq.symm ▸ hq) hnv).trans (congrArg some hq_eq)⟩
  · by_cases h2' : q.1 = h.v ∧ (h.u, q.2) ∈ D₁ ∧ q ∉ D₁
    · have hp_eq : p = (h.u, q.2) :=
        (Option.some.inj ((hprev₂ q h2'.1 h2'.2.1 h2'.2.2).symm.trans hp)).symm
      subst p
      have hnu : (h.u, q.2) ∉ D₂ := by
        obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff G _ q).mp hq
        obtain ⟨_, _, _, hqeq⟩ := (mem_elderStepPairs_iff G _ m q).mp hm
        have hqd : ord₂[m] = q.2 := (congrArg Prod.snd hqeq).symm
        have hne_k : m.1 ≠ k := fun hEq => by
          have : m = ⟨k, by have := h.len_eq; omega⟩ := Fin.ext hEq
          rw [this, hk1_e2] at hm; cases hm
        have hne_k1 : m.1 ≠ k + 1 := fun hEq => by
          have : m = ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hEq
          rw [this, hk2_e2] at hm; cases hm
        by_cases hmk : m.1 < k
        · exact absurd ((hstep_unique₂ hm).mpr
            ((elderStepPairs_eq_of_lt G h hmk q).mp hm)) h2'.2.2
        · have hm1 : m.1 < ord₁.length := by have := h.len_eq; omega
          let m₁ : Fin ord₁.length := ⟨m.1, hm1⟩
          have hm_eq := h.eq_other m.1 hm1 hne_k hne_k1
          have hAB := transposition_step_AB G h (by omega) hm1
          dsimp only at hAB
          have hq2_eq : q.2 = ord₁[m₁] := hqd.symm.trans hm_eq
          have hq_eq : q = (h.v, ord₁[m₁]) := Prod.ext h2'.1 hq2_eq
          have hq_in2 : (h.v, ord₁[m₁]) ∈ elderStepPairs G ord₂ m := hq_eq ▸ hm
          have hq_nin1 : (h.v, ord₁[m₁]) ∉ elderStepPairs G ord₁ m₁ :=
            fun hmem => h2'.2.2 (hq_eq ▸ (mem_dgm0AllVertexPairs_iff G _ _).mpr ⟨m₁, hmem⟩)
          intro hu_in2
          have hu_m2 : (h.u, ord₁[m₁]) ∈ elderStepPairs G ord₂ m := by
            obtain ⟨j, hj⟩ := (mem_dgm0AllVertexPairs_iff G _ _).mp hu_in2
            obtain ⟨_, _, _, hjeq⟩ := (mem_elderStepPairs_iff G _ j _).mp hj
            have hje : ord₂[j] = ord₂[m] := (congrArg Prod.snd hjeq).symm.trans hqd.symm
            have hj_eq : j = m := (List.nodup_iff_injective_getElem.mp h.nodup₂) hje
            rw [← hj_eq, ← hq2_eq]; exact hj
          exact htrich (fun h2 => (hAB.2.2.1 h2).2.2.2 hu_m2) (fun h1 => (hAB.2.1 h1).2.2.2 hq_in2)
            (fun hn2 hn1 => hq_nin1 ((hAB.2.2.2 hn1 hn2 (h.v, ord₁[m₁])).mpr hq_in2))
      have hq_eq : (h.v, q.2) = q := Prod.ext h2'.1.symm rfl
      exact ⟨h2'.2.1, (hnext₂ (h.u, q.2) rfl (hq_eq.symm ▸ hq) hnu).trans (congrArg some hq_eq)⟩
    · have hp_eq : p = q := (Option.some.inj ((hprev₃ q h1' h2').symm.trans hp)).symm
      subst p
      have hq₁ : q ∈ D₁ := by
        by_contra hq_n1
        obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff G _ q).mp hq
        obtain ⟨_, _, _, hqeq⟩ := (mem_elderStepPairs_iff G _ m q).mp hm
        have hqd : ord₂[m] = q.2 := (congrArg Prod.snd hqeq).symm
        have hne_k : m.1 ≠ k := fun hEq => by
          have : m = ⟨k, by have := h.len_eq; omega⟩ := Fin.ext hEq
          rw [this, hk1_e2] at hm; cases hm
        have hne_k1 : m.1 ≠ k + 1 := fun hEq => by
          have : m = ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hEq
          rw [this, hk2_e2] at hm; cases hm
        by_cases hmk : m.1 < k
        · exact hq_n1 ((hstep_unique₂ hm).mpr ((elderStepPairs_eq_of_lt G h hmk q).mp hm))
        · have hm1 : m.1 < ord₁.length := by have := h.len_eq; omega
          let m₁ : Fin ord₁.length := ⟨m.1, hm1⟩
          have hm_eq := h.eq_other m.1 hm1 hne_k hne_k1
          have hAB := transposition_step_AB G h (by omega) hm1
          dsimp only at hAB
          have hq2_eq : q.2 = ord₁[m₁] := hqd.symm.trans hm_eq
          have hq_nin1 : q ∉ elderStepPairs G ord₁ m₁ :=
            fun hmem => hq_n1 ((mem_dgm0AllVertexPairs_iff G _ q).mpr ⟨_, hmem⟩)
          by_cases hqu : q.1 = h.u
          · have hq_eq : q = (h.u, ord₁[m₁]) := Prod.ext hqu hq2_eq
            have hv1 := htrich (fun h1 => (hAB.2.1 h1).1)
              (fun h2 => (hAB.2.2.1 h2).2.2.2 (hq_eq ▸ hm))
              (fun hn1 hn2 => hq_nin1 ((hAB.2.2.2 hn1 hn2 q).mpr hm))
            have hv1_D₁ : (h.v, q.2) ∈ D₁ :=
              (mem_dgm0AllVertexPairs_iff G _ _).mpr ⟨m₁, hq2_eq.symm ▸ hv1⟩
            exact h1' ⟨hqu, hv1_D₁, hq_n1⟩
          · by_cases hqv : q.1 = h.v
            · have hq_eq : q = (h.v, ord₁[m₁]) := Prod.ext hqv hq2_eq
              have hu1 := htrich (fun h2 => (hAB.2.2.1 h2).1)
                (fun h1 => (hAB.2.1 h1).2.2.2 (hq_eq ▸ hm))
                (fun hn2 hn1 => hq_nin1 ((hAB.2.2.2 hn1 hn2 q).mpr hm))
              have hu1_D₁ : (h.u, q.2) ∈ D₁ :=
                (mem_dgm0AllVertexPairs_iff G _ _).mpr ⟨m₁, hq2_eq.symm ▸ hu1⟩
              exact h2' ⟨hqv, hu1_D₁, hq_n1⟩
            · exact hq_nin1 ((hAB.1 q hqu hqv).mpr hm)
      exact ⟨hq₁, hnext₃ q hq⟩

/-- **Interior Cases A & B (`S_u = ∅ ∧ S_v = ∅`, `h_{θ₀}(h.u) < h_{θ₀}(center)`)**: handles AB-1
(strict `L → R` transition `(v, w) → (u, w)` plus `R`-monotone state update for siblings at `w`),
AB-2 (state/angle-preserving `(u, w) → (v, w)`), and unchanged steps uniformly. -/
theorem step_interior_AB {K : Geometry.SimplicialComplex ℝ Plane} (hfin : K.faces.Finite)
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
    (hSu : adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁)
      ⟨k, by have := h.hk; omega⟩ = ∅)
    (hSv : adjV (oneSkeleton K) h = ∅) :
    Nonempty (TransitionStep K hfin center θ₁ θ₀ θ₂) := by
  classical
  let _ : Finite K.vertices := (finite_vertices_of_finite_faces K hfin).to_subtype
  have h1 := hreg₁ θ₁ ⟨le_rfl, h10⟩
  have h2 := hreg₂ θ₂ ⟨h02, le_rfl⟩
  have hgen₁ : ∀ θ ∈ Set.Ico θ₁ θ₀, IsGenericAngle K θ := fun θ hθ => (hreg₁ θ hθ).isGeneric
  have hk_len1 : k < (genericOrder K hfin θ₁).length := by have := h.hk; omega
  have hlt1_uv : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) h.v.1 := by
    rw [h.u_eq, h.v_eq]
    exact (genericOrder_strictMono_iff hfin h1.isGeneric ⟨k, hk_len1⟩ ⟨k + 1, h.hk⟩).mp
      (by dsimp; omega)
  have hu_lt₁ : heightFn (unitVec θ₁) h.u.1 < heightFn (unitVec θ₁) center :=
    height_lt_center_left_of_crit_lt h10 hreg₁ hint
  have hv_lt₁ : heightFn (unitVec θ₁) h.v.1 < heightFn (unitVec θ₁) center :=
    height_lt_center_left_of_crit_lt h10 hreg₁ (heq_uv ▸ hint)
  have hu_unw : unwrappedAngle center θ₁ h.u.1 = unwrappedAngle center θ₀ h.u.1 :=
    unwrappedAngle_eq_of_endpoints h10 (by linarith [Real.pi_pos]) hu_lt₁ hint
  have hv_unw : unwrappedAngle center θ₁ h.v.1 = unwrappedAngle center θ₀ h.v.1 :=
    unwrappedAngle_eq_of_endpoints h10 (by linarith [Real.pi_pos]) hv_lt₁ (heq_uv ▸ hint)
  have huv_slope₁ : radialSlope center θ₁ h.u.1 < radialSlope center θ₁ h.v.1 := by
    rw [← unwrappedAngle_lt_iff center θ₁, hu_unw, hv_unw]
    exact (interior_swap_slope_lt heq_uv hint hp_pos).2
  obtain ⟨hk1_e1, hk2_e1, hk1_e2, hk2_e2⟩ :=
    elderStepPairs_k_k1_empty_of_AB (oneSkeleton K) h hSu hSv
  let D₁ := dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₁)
  let D₂ := dgm0AllVertexPairs (oneSkeleton K) (genericOrder K hfin θ₂)
  -- Helper: unique death index for any pair in `D₁` or `D₂`.
  have hstep_unique₁ : ∀ {m : Fin (genericOrder K hfin θ₁).length} {p},
      p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m →
      (p ∈ D₂ ↔ p ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂)
        ⟨m.1, by have := h.len_eq; omega⟩) := by
    intro m p hp
    obtain ⟨_, _, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hp
    have hpd : (genericOrder K hfin θ₁)[m] = p.2 := (congrArg Prod.snd hpeq).symm
    have hne_k : m.1 ≠ k := fun hEq => by
      have : m = ⟨k, hk_len1⟩ := Fin.ext hEq; rw [this, hk1_e1] at hp; cases hp
    have hne_k1 : m.1 ≠ k + 1 := fun hEq => by
      have : m = ⟨k + 1, h.hk⟩ := Fin.ext hEq; rw [this, hk2_e1] at hp; cases hp
    have hm_eq := h.eq_other m.1 m.2 hne_k hne_k1
    constructor
    · intro hp2
      obtain ⟨j, hj⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp2
      obtain ⟨_, _, _, hjeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ j p).mp hj
      have hje : (genericOrder K hfin θ₂)[j] =
          (genericOrder K hfin θ₂)[(⟨m.1, by have := h.len_eq; omega⟩ :
            Fin (genericOrder K hfin θ₂).length)] :=
        (congrArg Prod.snd hjeq).symm.trans (hpd.symm.trans hm_eq.symm)
      have hj_eq : j = ⟨m.1, by have := h.len_eq; omega⟩ :=
        (List.nodup_iff_injective_getElem.mp h.nodup₂) hje
      rwa [← hj_eq]
    · intro hp2; exact (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mpr ⟨_, hp2⟩
  have hstep_unique₂ : ∀ {m : Fin (genericOrder K hfin θ₂).length} {q},
      q ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m →
      (q ∈ D₁ ↔ q ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁)
        ⟨m.1, by have := h.len_eq; omega⟩) := by
    intro m q hq
    obtain ⟨_, _, _, hqeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m q).mp hq
    have hqd : (genericOrder K hfin θ₂)[m] = q.2 := (congrArg Prod.snd hqeq).symm
    have hne_k : m.1 ≠ k := fun hEq => by
      have : m = ⟨k, by have := h.len_eq; omega⟩ := Fin.ext hEq; rw [this, hk1_e2] at hq; cases hq
    have hne_k1 : m.1 ≠ k + 1 := fun hEq => by
      have : m = ⟨k + 1, by have := h.len_eq; have := h.hk; omega⟩ := Fin.ext hEq
      rw [this, hk2_e2] at hq; cases hq
    have hm1 : m.1 < (genericOrder K hfin θ₁).length := by have := h.len_eq; omega
    have hm_eq := h.eq_other m.1 hm1 hne_k hne_k1
    constructor
    · intro hq1
      obtain ⟨j, hj⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ q).mp hq1
      obtain ⟨_, _, _, hjeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ j q).mp hj
      have hje : (genericOrder K hfin θ₁)[j] =
          (genericOrder K hfin θ₁)[(⟨m.1, hm1⟩ : Fin (genericOrder K hfin θ₁).length)] :=
        (congrArg Prod.snd hjeq).symm.trans (hqd.symm.trans hm_eq)
      have hj_eq : j = ⟨m.1, hm1⟩ := (List.nodup_iff_injective_getElem.mp h.nodup₁) hje
      rwa [← hj_eq]
    · intro hq1; exact (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ q).mpr ⟨_, hq1⟩
  let nextFn : K.vertices × K.vertices → Option (K.vertices × K.vertices) := fun p =>
    if p.1 = h.v ∧ (h.u, p.2) ∈ D₂ ∧ p ∉ D₂ then some (h.u, p.2)
    else if p.1 = h.u ∧ (h.v, p.2) ∈ D₂ ∧ p ∉ D₂ then some (h.v, p.2)
    else some p
  let prevFn : K.vertices × K.vertices → Option (K.vertices × K.vertices) := fun q =>
    if q.1 = h.u ∧ (h.v, q.2) ∈ D₁ ∧ q ∉ D₁ then some (h.v, q.2)
    else if q.1 = h.v ∧ (h.u, q.2) ∈ D₁ ∧ q ∉ D₁ then some (h.u, q.2)
    else some q
  -- Master per-step characterization for any `p ∈ D₁` dying at `m`:
  have hmain : ∀ p ∈ D₁, ∀ q, nextFn p = some q →
      q ∈ D₂ ∧ prevFn q = some p ∧
      vertexPairCurve p.1.1 p.2.1 θ₀ = vertexPairCurve q.1.1 q.2.1 θ₀ ∧
      heightFn (unitVec θ₀) p.1.1 < heightFn (unitVec θ₀) p.2.1 ∧
      (IsRightState K hfin center θ₁ p → IsRightState K hfin center θ₂ q) ∧
      ((IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ q) →
        pairAngle K hfin center θ₂ q ≤ pairAngle K hfin center θ₁ p) ∧
      (¬IsRightState K hfin center θ₁ p → IsRightState K hfin center θ₂ q →
        θ₀ + Real.pi / 2 < pairAngle K hfin center θ₁ p ∧
          pairAngle K hfin center θ₂ q < θ₀ + 3 * Real.pi / 2) := by
    intro p hp q hq
    obtain ⟨m, hm⟩ := (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ p).mp hp
    obtain ⟨c_b, hcb, _, hpeq⟩ := (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hm
    have hpb : compBirthVert c_b = p.1 := (congrArg Prod.fst hpeq).symm
    have hpd : (genericOrder K hfin θ₁)[m] = p.2 := (congrArg Prod.snd hpeq).symm
    have hne_uv : p ≠ (h.u, h.v) := fun hEq => by
      have hm_k1 : m = ⟨k + 1, h.hk⟩ := (List.nodup_iff_injective_getElem.mp h.nodup₁)
        (hpd.trans ((congrArg Prod.snd hEq).trans h.v_eq))
      rw [hm_k1, hk2_e1] at hm; cases hm
    have hoff : heightFn (unitVec θ₀) p.1.1 < heightFn (unitVec θ₀) p.2.1 :=
      off_diag_at_crit_of_ne_uv hfin h10 hgen₁ hlt1_uv huniq hp hne_uv
    by_cases hmk : m.1 < k
    · have hp₂ : p ∈ D₂ := (hstep_unique₁ hm).mpr
        ((elderStepPairs_eq_of_lt (oneSkeleton K) h hmk p).mpr hm)
      have hq_eq : q = p := by
        simp only [nextFn, hp₂, not_true_eq_false, and_false, ↓reduceIte, Option.some.injEq] at hq
        exact hq.symm
      subst q
      have hprev : prevFn p = some p := by simp [prevFn, hp]
      have hsa := state_angle_unchanged_lt_k hfin hcenter hstar (h10.trans h02)
        (by linarith [Real.pi_pos]) h1 h2 h hmk hm
      exact ⟨hp₂, hprev, rfl, hoff, hsa.1.mp, fun _ => le_of_eq hsa.2.symm,
        fun hnr hr => absurd (hsa.1.mpr hr) hnr⟩
    · have hne_k : m.1 ≠ k := fun hEq => by
        have : m = ⟨k, hk_len1⟩ := Fin.ext hEq; rw [this, hk1_e1] at hm; cases hm
      have hne_k1 : m.1 ≠ k + 1 := fun hEq => by
        have : m = ⟨k + 1, h.hk⟩ := Fin.ext hEq; rw [this, hk2_e1] at hm; cases hm
      have hm_ge : k + 2 ≤ m.1 := by omega
      have hm2_lt : m.1 < (genericOrder K hfin θ₂).length := by have := h.len_eq; omega
      let m₂ : Fin (genericOrder K hfin θ₂).length := ⟨m.1, hm2_lt⟩
      have hm_eq : (genericOrder K hfin θ₂)[m₂] = (genericOrder K hfin θ₁)[m] :=
        h.eq_other m.1 m.2 hne_k hne_k1
      have hAB := transposition_step_AB (oneSkeleton K) h hm_ge m.2
      dsimp only at hAB
      let e := prefixIsoGe (oneSkeleton K) h hm_ge
      let φ := SimpleGraph.ConnectedComponent.map e.toHom
      let ψ := SimpleGraph.ConnectedComponent.map e.symm.toHom
      have hφψ : ∀ c', φ (ψ c') = c' := map_prefixIsoGe_apply_symm (oneSkeleton K) h hm_ge
      have hadj_iff := adjPrevComps_prefixIsoGe_iff (oneSkeleton K) h hm_ge m.2
      let cu := (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) m.1).connectedComponentMk
        ⟨h.u, (mem_prefixVerts_iff _ m.1 _).mpr ⟨⟨k, hk_len1⟩, by dsimp; omega, h.u_eq.symm⟩⟩
      let cv := (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₁) m.1).connectedComponentMk
        ⟨h.v, (mem_prefixVerts_iff _ m.1 _).mpr ⟨⟨k + 1, h.hk⟩, by dsimp; omega, h.v_eq.symm⟩⟩
      have hdeath₁ := starShaped_death_le_center hfin hcenter hstar h1 hp
      have hlt_pref₁ : ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) m.1},
          heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) center := by
        intro x
        obtain ⟨j, hjm, hjeq⟩ := (mem_prefixVerts_iff _ m.1 x.1).mp x.2
        have hltp : heightFn (unitVec θ₁) x.1.1 < heightFn (unitVec θ₁) p.2.1 := by
          rw [← hjeq, ← hpd]; exact (genericOrder_strictMono_iff hfin h1.isGeneric j m).mp hjm
        rcases hdeath₁.1 with hlt' | heq'
        · exact hltp.trans hlt'
        · rwa [heq'] at hltp
      -- Helper to prove `hlt_pref₂` from any `q' ∈ D₂` with `q'.2 = p.2`.
      have mk_hlt_pref₂ : ∀ {q' : K.vertices × K.vertices}, q' ∈ D₂ → q'.2 = p.2 →
          ∀ x : {v : K.vertices // v ∈ prefixVerts (genericOrder K hfin θ₁) m.1},
            heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) center := by
        intro q' hq' hq'2 x
        have hdeath₂ := starShaped_death_le_center hfin hcenter hstar h2 hq'
        have hx₂ : x.1 ∈ prefixVerts (genericOrder K hfin θ₂) m.1 :=
          (prefixVerts_eq_of_ge h hm_ge) ▸ x.2
        obtain ⟨j₂, hj₂m, hj₂eq⟩ := (mem_prefixVerts_iff _ m.1 x.1).mp hx₂
        have hltp : heightFn (unitVec θ₂) x.1.1 < heightFn (unitVec θ₂) q'.2.1 := by
          rw [← hj₂eq, hq'2, ← hpd, ← hm_eq]
          exact (genericOrder_strictMono_iff hfin h2.isGeneric j₂ m₂).mp hj₂m
        rcases hdeath₂.1 with hlt' | heq'
        · exact hltp.trans hlt'
        · rwa [heq'] at hltp
      have mk_type2_angle_eq : ∀ {q' : K.vertices × K.vertices} (hq' : q' ∈ D₂) (hq'2 : q'.2 = p.2)
          {c₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) m.1).ConnectedComponent}
          (hc2 : c₂ = φ c_b) (hpb₂ : compBirthVert c₂ = q'.1)
          (hstate : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ q'),
          pairAngle K hfin center θ₁ p = pairAngle K hfin center θ₂ q' := by
        intro q' hq' hq'2 c₂ hc2 hpb₂ hstate
        have hlt_pref₂ := mk_hlt_pref₂ hq' hq'2
        by_cases hne : p.2.1 ≠ center
        · have hne' : q'.2.1 ≠ center := hq'2.symm ▸ hne
          rw [pairAngle_eq_type1 hfin center θ₁ hne, pairAngle_eq_type1 hfin center θ₂ hne', hq'2]
          exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos])
            (hdeath₁.1.resolve_right hne)
            (hq'2 ▸ (starShaped_death_le_center hfin hcenter hstar h2 hq').1.resolve_right hne')
        · push Not at hne
          have hne' : q'.2.1 = center := hq'2.symm ▸ hne
          have himg : (compVertFinset hfin c_b).image
                (fun v : K.vertices => unwrappedAngle center θ₁ v.1) =
              (compVertFinset hfin c₂).image
                (fun v : K.vertices => unwrappedAngle center θ₂ v.1) := by
            rw [hc2, compVertFinset_prefixIsoGe]
            refine Finset.image_congr fun v hv => ?_
            obtain ⟨hvm, _⟩ := (mem_compVertFinset_iff hfin c_b v).mp hv
            exact unwrappedAngle_eq_of_endpoints (h10.trans h02) (by linarith [Real.pi_pos])
              (hlt_pref₁ ⟨v, hvm⟩) (hlt_pref₂ ⟨v, hvm⟩)
          rw [pairAngle_eq_type2 hfin center θ₁ hne hpb hpd,
            pairAngle_eq_type2 hfin center θ₂ hne' hpb₂ (hm_eq.trans (hpd.trans hq'2.symm))]
          by_cases hr : IsRightState K hfin center θ₁ p
          · have hr₂ := hstate.mp hr; simp only [hr, hr₂, ↓reduceIte, himg]
          · have hr₂ := mt hstate.mpr hr; simp only [hr, hr₂, ↓reduceIte, himg]
      have mk_crit_window : ∀ {q' : K.vertices × K.vertices} (hq' : q' ∈ D₂) (hq'2 : q'.2 = p.2)
          {c₂ : (prefixGraph (oneSkeleton K) (genericOrder K hfin θ₂) m.1).ConnectedComponent}
          (hpb₂ : compBirthVert c₂ = q'.1),
          θ₀ + Real.pi / 2 < pairAngle K hfin center θ₁ p ∧
            pairAngle K hfin center θ₂ q' < θ₀ + 3 * Real.pi / 2 := by
        intro q' hq' hq'2 c₂ hpb₂
        have hlt_pref₂ := mk_hlt_pref₂ hq' hq'2
        by_cases hne : p.2.1 ≠ center
        · have hne' : q'.2.1 ≠ center := hq'2.symm ▸ hne
          rw [pairAngle_eq_type1 hfin center θ₁ hne, pairAngle_eq_type1 hfin center θ₂ hne', hq'2]
          have hw := unwrappedAngle_mem_Ioo_of_endpoints h10 h02 (by linarith [Real.pi_pos])
            (hdeath₁.1.resolve_right hne)
            (hq'2 ▸ (starShaped_death_le_center hfin hcenter hstar h2 hq').1.resolve_right hne')
          exact ⟨hw.1.1, hw.2.2⟩
        · push Not at hne
          have hne' : q'.2.1 = center := hq'2.symm ▸ hne
          rw [pairAngle_eq_type2 hfin center θ₁ hne hpb hpd,
            pairAngle_eq_type2 hfin center θ₂ hne' hpb₂ (hm_eq.trans (hpd.trans hq'2.symm))]
          constructor
          · split_ifs
            · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.max'_mem
                ((compVertFinset hfin c_b).image
                  (fun v : K.vertices => unwrappedAngle center θ₁ v.1))
                ((compVertFinset_nonempty hfin c_b).image _))
              obtain ⟨hvm, _⟩ := (mem_compVertFinset_iff hfin c_b v).mp hv
              rw [← hveq]
              exact (unwrappedAngle_mem_Ioo_of_endpoints h10 h02 (by linarith [Real.pi_pos])
                (hlt_pref₁ ⟨v, hvm⟩) (hlt_pref₂ ⟨v, hvm⟩)).1.1
            · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem
                ((compVertFinset hfin c_b).image
                  (fun v : K.vertices => unwrappedAngle center θ₁ v.1))
                ((compVertFinset_nonempty hfin c_b).image _))
              obtain ⟨hvm, _⟩ := (mem_compVertFinset_iff hfin c_b v).mp hv
              rw [← hveq]
              exact (unwrappedAngle_mem_Ioo_of_endpoints h10 h02 (by linarith [Real.pi_pos])
                (hlt_pref₁ ⟨v, hvm⟩) (hlt_pref₂ ⟨v, hvm⟩)).1.1
          · split_ifs
            · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.max'_mem
                ((compVertFinset hfin c₂).image
                  (fun v : K.vertices => unwrappedAngle center θ₂ v.1))
                ((compVertFinset_nonempty hfin c₂).image _))
              obtain ⟨hvm₂, _⟩ := (mem_compVertFinset_iff hfin c₂ v).mp hv
              have hvm : v ∈ prefixVerts (genericOrder K hfin θ₁) m.1 :=
                (prefixVerts_eq_of_ge h hm_ge) ▸ hvm₂
              rw [← hveq]
              exact (unwrappedAngle_mem_Ioo_of_endpoints h10 h02 (by linarith [Real.pi_pos])
                (hlt_pref₁ ⟨v, hvm⟩) (hlt_pref₂ ⟨v, hvm⟩)).2.2
            · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp (Finset.min'_mem
                ((compVertFinset hfin c₂).image
                  (fun v : K.vertices => unwrappedAngle center θ₂ v.1))
                ((compVertFinset_nonempty hfin c₂).image _))
              obtain ⟨hvm₂, _⟩ := (mem_compVertFinset_iff hfin c₂ v).mp hv
              have hvm : v ∈ prefixVerts (genericOrder K hfin θ₁) m.1 :=
                (prefixVerts_eq_of_ge h hm_ge) ▸ hvm₂
              rw [← hveq]
              exact (unwrappedAngle_mem_Ioo_of_endpoints h10 h02 (by linarith [Real.pi_pos])
                (hlt_pref₁ ⟨v, hvm⟩) (hlt_pref₂ ⟨v, hvm⟩)).2.2
      by_cases hAB1 : compBirthIdx cu = k ∧ compBirthIdx cv = k + 1 ∧
          cu ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m ∧
          cv ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m ∧
          ∀ c₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m, k ≤ compBirthIdx c₀
      · obtain ⟨hcu_k, hcv_k1, hcu_adj, hcv_adj, hge_k⟩ := hAB1
        obtain ⟨hv1, hu1_n, hu2, hv2_n⟩ := hAB.2.1 ⟨hcu_k, hcv_k1, hcu_adj, hcv_adj, hge_k⟩
        have hcuv_ne : cu ≠ cv := fun hEq => by rw [hEq] at hcu_k; omega
        have hcu_bv : compBirthVert cu = h.u := by
          rw [compBirthVert_eq, h.u_eq]; obtain ⟨hj, _, _⟩ := compBirthIdx_spec cu
          change (genericOrder K hfin θ₁)[compBirthIdx cu]'hj =
            (genericOrder K hfin θ₁)[k]'hk_len1
          simp only [hcu_k]
        have hcv_bv : compBirthVert cv = h.v := by
          rw [compBirthVert_eq, h.v_eq]; obtain ⟨hj, _, _⟩ := compBirthIdx_spec cv
          change (genericOrder K hfin θ₁)[compBirthIdx cv]'hj =
            (genericOrder K hfin θ₁)[k + 1]'h.hk
          simp only [hcv_k1]
        have hcu' := (compBirth_prefixIsoGe_eq_k (oneSkeleton K) h hm_ge cu hcu_k).2 hcuv_ne.symm
        have hcv' := compBirth_prefixIsoGe_eq_k1 (oneSkeleton K) h hm_ge cv hcv_k1
        have hmin₁ : ∀ c ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m,
            compBirthIdx cu ≤ compBirthIdx c := fun c hc => by rw [hcu_k]; exact hge_k c hc
        have hmin₂ : ∀ c' ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) m₂,
            compBirthIdx (φ cv) ≤ compBirthIdx c' := by
          intro c' hc'
          have h1' := (hadj_iff (ψ c')).mp (by rw [map_prefixIsoGe_apply_symm]; exact hc')
          rw [hcv'.1, ← hφψ c']
          have hge' := hge_k (ψ c') h1'
          by_cases hck : compBirthIdx (ψ c') = k
          · have hce : ψ c' = cu := by
              obtain ⟨hj, _, hsp⟩ := compBirthIdx_spec (ψ c')
              rw [← hsp]; congr 1; apply Subtype.ext
              change (genericOrder K hfin θ₁)[compBirthIdx (ψ c')]'hj = h.u
              rw [h.u_eq]; simp only [hck]
            rw [hce, hcu'.1]; omega
          · by_cases hck1 : compBirthIdx (ψ c') = k + 1
            · have hce : ψ c' = cv := by
                obtain ⟨hj, _, hsp⟩ := compBirthIdx_spec (ψ c')
                rw [← hsp]; congr 1; apply Subtype.ext
                change (genericOrder K hfin θ₁)[compBirthIdx (ψ c')]'hj = h.v
                rw [h.v_eq]; simp only [hck1]
              rw [hce, hcv'.1]
            · rw [(compBirth_prefixIsoGe_gt (oneSkeleton K) h hm_ge (ψ c') (by omega)).1]; omega
        -- `PrefixCompSlopeLt center θ₁ cu cv` by trichotomy at `(ord₁, m)`!
        have hcu_lt_cv : PrefixCompSlopeLt center θ₁ cu cv := by
          have hm0 : 0 < m.1 := by omega
          have hlt_c1 : heightFn (unitVec θ₁) ((genericOrder K hfin θ₁)[m.1 - 1]'(by omega)).1 <
              heightFn (unitVec θ₁) center :=
            hlt_pref₁ ⟨_, (mem_prefixVerts_iff _ m.1 _).mpr
              ⟨⟨m.1 - 1, by omega⟩, by dsimp; omega, rfl⟩⟩
          rcases prefixCompSlopeLt_trichotomous hfin hstar h1.isGeneric hm0 (le_of_lt m.2)
              hlt_c1 cu cv with h12 | hEq | h21
          · exact h12
          · exact absurd hEq hcuv_ne
          · exfalso
            have hvu := (prefixCompSlopeLt_iff.mp h21)
              ⟨h.v, (mem_prefixVerts_iff _ m.1 _).mpr ⟨⟨k + 1, h.hk⟩, by dsimp; omega, h.v_eq.symm⟩⟩
              ⟨h.u, (mem_prefixVerts_iff _ m.1 _).mpr ⟨⟨k, hk_len1⟩, by dsimp; omega, h.u_eq.symm⟩⟩
              rfl rfl
            linarith
        have hv1' : (h.v, p.2) ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m :=
          hpd ▸ hv1
        have hu1_n' : (h.u, p.2) ∉ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m :=
          hpd ▸ hu1_n
        have hu2' : (h.u, p.2) ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m₂ :=
          hpd ▸ hu2
        have hv2_n' : (h.v, p.2) ∉ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m₂ :=
          hpd ▸ hv2_n
        have hu2_D₂ : (h.u, p.2) ∈ D₂ :=
          (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ _).mpr ⟨m₂, hu2'⟩
        have hv2_nD₂ : (h.v, p.2) ∉ D₂ := fun hmem => hv2_n' ((hstep_unique₁ hv1').mp hmem)
        by_cases hpv : p = (h.v, p.2)
        · -- `p = (h.v, p.2) → q = (h.u, p.2)`: strictly `L → R`!
          have hq_eq : q = (h.u, p.2) := by
            have hcond : p.1 = h.v ∧ (h.u, p.2) ∈ D₂ ∧ p ∉ D₂ :=
              ⟨congrArg Prod.fst hpv, hu2_D₂, hpv.symm ▸ hv2_nD₂⟩
            dsimp only [nextFn] at hq; split_ifs at hq; exact (Option.some.inj hq).symm
          subst q
          have hu1_nD₁ : (h.u, p.2) ∉ D₁ := fun hmem => hu1_n' ((hstep_unique₂ hu2').mp hmem)
          have hprev : prevFn (h.u, p.2) = some p := by
            have hcond : (h.u, p.2).1 = h.u ∧ (h.v, p.2) ∈ D₁ ∧ (h.u, p.2) ∉ D₁ :=
              ⟨rfl, hpv ▸ hp, hu1_nD₁⟩
            dsimp only [prevFn]
            split_ifs with hc₁
            · exact congrArg some hpv.symm
            · exact absurd hcond hc₁
          have hcont : vertexPairCurve p.1.1 p.2.1 θ₀ = vertexPairCurve h.u.1 p.2.1 θ₀ := by
            rw [congrArg Prod.fst hpv]
            simp only [vertexPairCurve_eq, ← heightFn_unitVec, heq_uv]
          have hcb_cv : c_b = cv := by
            obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c_b
            obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec cv
            have h12 : (genericOrder K hfin θ₁)[(⟨compBirthIdx c_b, hj₁⟩ :
                Fin (genericOrder K hfin θ₁).length)] =
                (genericOrder K hfin θ₁)[(⟨compBirthIdx cv, hj₂⟩ :
                  Fin (genericOrder K hfin θ₁).length)] :=
              (compBirthVert_eq c_b).symm.trans (hpb.trans ((congrArg Prod.fst hpv).trans
                (hcv_bv.symm.trans (compBirthVert_eq cv))))
            exact compBirthIdx_injective
              (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12))
          have hnr₁ : ¬IsRightState K hfin center θ₁ p := by
            rw [isRightState_iff_of_witness hfin hcb hcu_adj hmin₁ hpb hpd, hcb_cv]
            exact prefixCompSlopeLt_asymm hcu_lt_cv
          have hr₂ : IsRightState K hfin center θ₂ (h.u, p.2) := by
            rw [isRightState_iff_of_witness (p := (h.u, p.2)) hfin ((hadj_iff cu).mpr hcu_adj)
              ((hadj_iff cv).mpr hcv_adj) hmin₂ hcu'.2 (hm_eq.trans hpd)]
            exact (prefixCompSlopeLt_prefixIsoGe_iff hfin (h10.trans h02)
              (by linarith [Real.pi_pos]) h hm_ge hlt_pref₁ (mk_hlt_pref₂ hu2_D₂ rfl) cu cv).mp
              hcu_lt_cv
          exact ⟨hu2_D₂, hprev, hcont, hoff, fun hr => absurd hr hnr₁,
            fun hiff => absurd (hiff.mpr hr₂) hnr₁,
            fun _ _ => mk_crit_window hu2_D₂ rfl hcu'.2⟩
        · -- `p ≠ (h.v, p.2)` and `p ≠ (h.u, p.2)`: `p ∈ D₁ ∩ D₂`, `q = p`, `c_old: cu → φ cv`!
          have hp_nu : p.1 ≠ h.u := fun h1' =>
            hu1_n ((show p = (h.u, (genericOrder K hfin θ₁)[m]) from Prod.ext h1' hpd.symm) ▸ hm)
          have hp_nv : p.1 ≠ h.v := fun h1' => hpv (Prod.ext h1' rfl)
          have hp₂ : p ∈ D₂ := (hstep_unique₁ hm).mpr ((hAB.1 p hp_nu hp_nv).mp hm)
          have hq_eq : q = p := by
            simp only [nextFn, hp₂, not_true_eq_false, and_false, ↓reduceIte,
              Option.some.injEq] at hq
            exact hq.symm
          subst q
          have hprev : prevFn p = some p := by simp [prevFn, hp]
          have hcb_bv : compBirthVert (φ c_b) = p.1 := by
            have hcb_ne_u : c_b ≠ cu := fun hEq => hp_nu (hpb.symm.trans (hEq ▸ hcu_bv))
            have hcb_ne_v : c_b ≠ cv := fun hEq => hp_nv (hpb.symm.trans (hEq ▸ hcv_bv))
            have hgt' : k + 1 < compBirthIdx c_b := by
              have hge' := hge_k c_b hcb
              have hnk : compBirthIdx c_b ≠ k := fun hEq =>
                hcb_ne_u (compBirthIdx_injective (hEq.trans hcu_k.symm))
              have hnk1 : compBirthIdx c_b ≠ k + 1 := fun hEq =>
                hcb_ne_v (compBirthIdx_injective (hEq.trans hcv_k1.symm))
              omega
            rw [(compBirth_prefixIsoGe_gt (oneSkeleton K) h hm_ge c_b hgt').2]; exact hpb
          have hmono : IsRightState K hfin center θ₁ p → IsRightState K hfin center θ₂ p := by
            rw [isRightState_iff_of_witness hfin hcb hcu_adj hmin₁ hpb hpd,
              isRightState_iff_of_witness hfin ((hadj_iff c_b).mpr hcb)
                ((hadj_iff cv).mpr hcv_adj) hmin₂ hcb_bv (hm_eq.trans hpd),
              ← prefixCompSlopeLt_prefixIsoGe_iff hfin (h10.trans h02) (by linarith [Real.pi_pos])
                h hm_ge hlt_pref₁ (mk_hlt_pref₂ hp₂ rfl) c_b cv]
            exact fun hlt' => prefixCompSlopeLt_trans hlt' hcu_lt_cv
          exact ⟨hp₂, hprev, rfl, hoff, hmono, fun hiff =>
            le_of_eq (mk_type2_angle_eq hp₂ rfl rfl hcb_bv hiff).symm,
            fun _ _ => mk_crit_window hp₂ rfl hcb_bv⟩
      · -- `¬AB-1`: `c_old' = φ c_old` ALWAYS!
        obtain ⟨c_old, hcold, hmin₁⟩ := exists_min_compBirthIdx (oneSkeleton K) _ m.1 ⟨c_b, hcb⟩
        have hmin₂ : ∀ c' ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₂) m₂,
            compBirthIdx (φ c_old) ≤ compBirthIdx c' := by
          intro c' hc'
          have hc1 := (hadj_iff (ψ c')).mp (by rw [map_prefixIsoGe_apply_symm]; exact hc')
          rw [← hφψ c']
          have hle := hmin₁ (ψ c') hc1
          rcases eq_or_lt_of_le hle with hEq | hlt'
          · rw [compBirthIdx_injective hEq]
          · by_cases hless : compBirthIdx cu < k ∨ compBirthIdx cv < k
            · -- When `compBirthIdx cu < k ∨ compBirthIdx cv < k`, at least one of `{k, k + 1}` is
              -- absent from `range compBirthIdx`, so `φ` strictly preserves `compBirthIdx` order!
              have hmap_bd : ∀ d : (prefixGraph (oneSkeleton K)
                  (genericOrder K hfin θ₁) m.1).ConnectedComponent,
                  (compBirthIdx d < k → compBirthIdx (φ d) = compBirthIdx d) ∧
                  (k + 1 < compBirthIdx d → compBirthIdx (φ d) = compBirthIdx d) ∧
                  (compBirthIdx d = k → compBirthIdx (φ d) = k ∨ compBirthIdx (φ d) = k + 1) ∧
                  (compBirthIdx d = k + 1 → compBirthIdx (φ d) = k) := by
                intro d
                refine ⟨fun h1' => (compBirth_prefixIsoGe_lt (oneSkeleton K) h hm_ge d h1').1,
                  fun h1' => (compBirth_prefixIsoGe_gt (oneSkeleton K) h hm_ge d h1').1,
                  fun h1' => ?_,
                  fun h1' => (compBirth_prefixIsoGe_eq_k1 (oneSkeleton K) h hm_ge d h1').1⟩
                by_cases hdv : d = cv
                · left
                  exact ((compBirth_prefixIsoGe_eq_k (oneSkeleton K) h hm_ge d h1').1 hdv.symm).1
                · right; exact ((compBirth_prefixIsoGe_eq_k (oneSkeleton K) h hm_ge d h1').2
                    (Ne.symm hdv)).1
              have hno_both : ∀ d₁ d₂ : (prefixGraph (oneSkeleton K)
                  (genericOrder K hfin θ₁) m.1).ConnectedComponent,
                  ¬(compBirthIdx d₁ = k ∧ compBirthIdx d₂ = k + 1) := by
                rintro d₁ d₂ ⟨h1', h2'⟩
                have hd1 : d₁ = cu := by
                  obtain ⟨hj, _, hsp⟩ := compBirthIdx_spec d₁
                  rw [← hsp]; congr 1; apply Subtype.ext
                  change (genericOrder K hfin θ₁)[compBirthIdx d₁]'hj = h.u
                  rw [h.u_eq]; simp only [h1']
                have hd2 : d₂ = cv := by
                  obtain ⟨hj, _, hsp⟩ := compBirthIdx_spec d₂
                  rw [← hsp]; congr 1; apply Subtype.ext
                  change (genericOrder K hfin θ₁)[compBirthIdx d₂]'hj = h.v
                  rw [h.v_eq]; simp only [h2']
                rw [hd1] at h1'; rw [hd2] at h2'
                rcases hless with hlt_u | hlt_v <;> omega
              have h1 := hmap_bd c_old; have h2 := hmap_bd (ψ c')
              have hnb := hno_both c_old (ψ c')
              by_cases ha : compBirthIdx c_old < k
              · rw [h1.1 ha]
                by_cases hb : compBirthIdx (ψ c') < k
                · rw [h2.1 hb]; omega
                · by_cases hb1 : compBirthIdx (ψ c') = k
                  · rcases h2.2.2.1 hb1 with hr | hr <;> rw [hr] <;> omega
                  · by_cases hb2 : compBirthIdx (ψ c') = k + 1
                    · rw [h2.2.2.2 hb2]; omega
                    · rw [h2.2.1 (by omega)]; omega
              · by_cases ha1 : compBirthIdx c_old = k
                · have hb2 : compBirthIdx (ψ c') ≠ k + 1 := fun he => hnb ⟨ha1, he⟩
                  rw [h2.2.1 (by omega)]
                  rcases h1.2.2.1 ha1 with hr | hr <;> rw [hr] <;> omega
                · by_cases ha2 : compBirthIdx c_old = k + 1
                  · rw [h1.2.2.2 ha2, h2.2.1 (by omega)]; omega
                  · rw [h1.2.1 (by omega), h2.2.1 (by omega)]; omega
            · push Not at hless
              have hcu_le : compBirthIdx cu ≤ k :=
                compBirthIdx_le (j := ⟨k, hk_len1⟩) (by dsimp; omega)
                  (by congr 1; exact Subtype.ext h.u_eq.symm)
              have hcv_le : compBirthIdx cv ≤ k + 1 :=
                compBirthIdx_le (j := ⟨k + 1, h.hk⟩) (by dsimp; omega)
                  (by congr 1; exact Subtype.ext h.v_eq.symm)
              have hcu_k : compBirthIdx cu = k := by omega
              by_cases huv : cu = cv
              · have hcu' := (compBirth_prefixIsoGe_eq_k (oneSkeleton K) h hm_ge cu hcu_k).1
                  huv.symm
                have hidx : ∀ d : (prefixGraph (oneSkeleton K)
                    (genericOrder K hfin θ₁) m.1).ConnectedComponent,
                    compBirthIdx (φ d) = compBirthIdx d := by
                  intro d
                  by_cases hdk : compBirthIdx d = k
                  · have hde : d = cu := compBirthIdx_injective (hdk.trans hcu_k.symm)
                    rw [hde, hcu'.1, hcu_k]
                  · have hdk1 : compBirthIdx d ≠ k + 1 := fun hEq => by
                      have hde : d = cv := by
                        obtain ⟨hj, _, hsp⟩ := compBirthIdx_spec d
                        rw [← hsp]; congr 1; apply Subtype.ext
                        change (genericOrder K hfin θ₁)[compBirthIdx d]'hj = h.v
                        rw [h.v_eq]; simp only [hEq]
                      rw [hde, ← huv, hcu_k] at hEq; omega
                    rcases lt_or_gt_of_ne hdk with hl | hg
                    · exact (compBirth_prefixIsoGe_lt (oneSkeleton K) h hm_ge d hl).1
                    · exact (compBirth_prefixIsoGe_gt (oneSkeleton K) h hm_ge d (by omega)).1
                rw [hidx c_old, hidx (ψ c')]; exact le_of_lt hlt'
              · have hcv_k1 : compBirthIdx cv = k + 1 := by
                  have hne : compBirthIdx cv ≠ k := fun hEq =>
                    huv (compBirthIdx_injective (hcu_k.trans hEq.symm))
                  omega
                have hcu' := (compBirth_prefixIsoGe_eq_k (oneSkeleton K) h hm_ge cu hcu_k).2
                  (Ne.symm huv)
                have hcv' := compBirth_prefixIsoGe_eq_k1 (oneSkeleton K) h hm_ge cv hcv_k1
                have hidx_other : ∀ d, compBirthIdx d ≠ k → compBirthIdx d ≠ k + 1 →
                    compBirthIdx (φ d) = compBirthIdx d := fun d h1' h2' => by
                  rcases lt_or_gt_of_ne h1' with hl | hg
                  · exact (compBirth_prefixIsoGe_lt (oneSkeleton K) h hm_ge d hl).1
                  · exact (compBirth_prefixIsoGe_gt (oneSkeleton K) h hm_ge d (by omega)).1
                by_cases hco_lt : compBirthIdx c_old < k
                · rw [(compBirth_prefixIsoGe_lt (oneSkeleton K) h hm_ge c_old hco_lt).1]
                  by_cases hck : compBirthIdx (ψ c') = k
                  · have hde : ψ c' = cu := compBirthIdx_injective (hck.trans hcu_k.symm)
                    rw [hde, hcu'.1]; omega
                  · by_cases hck1 : compBirthIdx (ψ c') = k + 1
                    · have hde : ψ c' = cv := compBirthIdx_injective (hck1.trans hcv_k1.symm)
                      rw [hde, hcv'.1]; omega
                    · rw [hidx_other (ψ c') hck hck1]; exact le_of_lt hlt'
                · -- `k ≤ compBirthIdx c_old`, so `∀ c₀ ∈ adjPrevComps m, k ≤ compBirthIdx c₀`;
                  -- since `¬AB-1`, not both `cu, cv` are in `adjPrevComps m`!
                  have hge_k : ∀ c₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m,
                      k ≤ compBirthIdx c₀ := fun c₀ hc₀ => le_trans (by omega) (hmin₁ c₀ hc₀)
                  have hnot_both : ¬(cu ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m ∧
                      cv ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m) :=
                    fun ⟨hu, hv⟩ => hAB1 ⟨hcu_k, hcv_k1, hu, hv, hge_k⟩
                  by_cases hco_k : compBirthIdx c_old = k
                  · have hco_cu : c_old = cu := compBirthIdx_injective (hco_k.trans hcu_k.symm)
                    have hcv_n : cv ∉ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m :=
                      fun hv => hnot_both ⟨hco_cu ▸ hcold, hv⟩
                    have hck1 : compBirthIdx (ψ c') ≠ k + 1 := fun hEq =>
                      hcv_n (compBirthIdx_injective (hEq.trans hcv_k1.symm) ▸ hc1)
                    rw [hco_cu, hcu'.1, hidx_other (ψ c') (by omega) hck1]; omega
                  · by_cases hco_k1 : compBirthIdx c_old = k + 1
                    · have hco_cv : c_old = cv := compBirthIdx_injective (hco_k1.trans hcv_k1.symm)
                      rw [hco_cv, hcv'.1, hidx_other (ψ c') (by omega) (by omega)]; omega
                    · rw [hidx_other c_old hco_k hco_k1,
                        hidx_other (ψ c') (by omega) (by omega)]
                      exact le_of_lt hlt'
        by_cases hAB2 : cu = cv ∧ compBirthIdx cu = k ∧
            cu ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m ∧
            ∃ c₀ ∈ adjPrevComps (oneSkeleton K) (genericOrder K hfin θ₁) m, compBirthIdx c₀ < k
        · obtain ⟨huv, hcu_k, hcu_adj, hex_lt⟩ := hAB2
          obtain ⟨hu1, hv1_n, hv2, hu2_n⟩ := hAB.2.2.1 ⟨huv, hcu_k, hcu_adj, hex_lt⟩
          have hcu' := (compBirth_prefixIsoGe_eq_k (oneSkeleton K) h hm_ge cu hcu_k).1 huv.symm
          have hcu_bv : compBirthVert cu = h.u := by
            rw [compBirthVert_eq, h.u_eq]; obtain ⟨hj, _, _⟩ := compBirthIdx_spec cu
            change (genericOrder K hfin θ₁)[compBirthIdx cu]'hj =
              (genericOrder K hfin θ₁)[k]'hk_len1
            simp only [hcu_k]
          have hu1' : (h.u, p.2) ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m :=
            hpd ▸ hu1
          have hv1_n' : (h.v, p.2) ∉ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₁) m :=
            hpd ▸ hv1_n
          have hv2' : (h.v, p.2) ∈ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m₂ :=
            hpd ▸ hv2
          have hu2_n' : (h.u, p.2) ∉ elderStepPairs (oneSkeleton K) (genericOrder K hfin θ₂) m₂ :=
            hpd ▸ hu2_n
          have hv2_D₂ : (h.v, p.2) ∈ D₂ :=
            (mem_dgm0AllVertexPairs_iff (oneSkeleton K) _ _).mpr ⟨m₂, hv2'⟩
          have hu2_nD₂ : (h.u, p.2) ∉ D₂ := fun hmem => hu2_n' ((hstep_unique₁ hu1').mp hmem)
          by_cases hpu : p = (h.u, p.2)
          · have hq_eq : q = (h.v, p.2) := by
              have h1' : ¬(p.1 = h.v ∧ (h.u, p.2) ∈ D₂ ∧ p ∉ D₂) :=
                fun ⟨h1'', _, _⟩ => h.u_ne_v ((congrArg Prod.fst hpu).symm.trans h1'')
              have h2' : p.1 = h.u ∧ (h.v, p.2) ∈ D₂ ∧ p ∉ D₂ :=
                ⟨congrArg Prod.fst hpu, hv2_D₂, hpu.symm ▸ hu2_nD₂⟩
              dsimp only [nextFn] at hq; split_ifs at hq; exact (Option.some.inj hq).symm
            subst q
            have hv1_nD₁ : (h.v, p.2) ∉ D₁ :=
              fun hmem => hv1_n' ((hstep_unique₂ hv2').mp hmem)
            have hprev : prevFn (h.v, p.2) = some p := by
              have h1' : ¬((h.v, p.2).1 = h.u ∧ (h.v, p.2) ∈ D₁ ∧ (h.v, p.2) ∉ D₁) :=
                fun ⟨h1'', _, _⟩ => h.u_ne_v h1''.symm
              have h2' : (h.v, p.2).1 = h.v ∧ (h.u, p.2) ∈ D₁ ∧ (h.v, p.2) ∉ D₁ :=
                ⟨rfl, hpu ▸ hp, hv1_nD₁⟩
              dsimp only [prevFn]
              split_ifs with hc₁
              · exact absurd hc₁ h1'
              · exact congrArg some hpu.symm
            have hcont : vertexPairCurve p.1.1 p.2.1 θ₀ = vertexPairCurve h.v.1 p.2.1 θ₀ := by
              rw [congrArg Prod.fst hpu]
              simp only [vertexPairCurve_eq, ← heightFn_unitVec, heq_uv]
            have hcb_cu : c_b = cu := by
              obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c_b
              obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec cu
              have h12 : (genericOrder K hfin θ₁)[(⟨compBirthIdx c_b, hj₁⟩ :
                  Fin (genericOrder K hfin θ₁).length)] =
                  (genericOrder K hfin θ₁)[(⟨compBirthIdx cu, hj₂⟩ :
                    Fin (genericOrder K hfin θ₁).length)] :=
                (compBirthVert_eq c_b).symm.trans (hpb.trans ((congrArg Prod.fst hpu).trans
                  (hcu_bv.symm.trans (compBirthVert_eq cu))))
              exact compBirthIdx_injective
                (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12))
            have hcb_bv : compBirthVert (φ c_b) = h.v := by rw [hcb_cu]; exact hcu'.2
            have hstate_iff : IsRightState K hfin center θ₁ p ↔
                IsRightState K hfin center θ₂ (h.v, p.2) := by
              rw [isRightState_iff_of_witness hfin hcb hcold hmin₁ hpb hpd,
                isRightState_iff_of_witness (p := (h.v, p.2)) hfin ((hadj_iff c_b).mpr hcb)
                  ((hadj_iff c_old).mpr hcold) hmin₂ hcb_bv (hm_eq.trans hpd)]
              exact prefixCompSlopeLt_prefixIsoGe_iff hfin (h10.trans h02)
                (by linarith [Real.pi_pos]) h hm_ge hlt_pref₁ (mk_hlt_pref₂ hv2_D₂ rfl) c_b c_old
            exact ⟨hv2_D₂, hprev, hcont, hoff, hstate_iff.mp, fun _ =>
              le_of_eq (mk_type2_angle_eq hv2_D₂ rfl rfl hcb_bv hstate_iff).symm,
              fun hnr hr => absurd (hstate_iff.mpr hr) hnr⟩
          · have hp_nu : p.1 ≠ h.u := fun h1' => hpu (Prod.ext h1' rfl)
            have hp_nv : p.1 ≠ h.v := fun h1' =>
              hv1_n ((show p = (h.v, (genericOrder K hfin θ₁)[m]) from Prod.ext h1' hpd.symm) ▸ hm)
            have hp₂ : p ∈ D₂ := (hstep_unique₁ hm).mpr ((hAB.1 p hp_nu hp_nv).mp hm)
            have hq_eq : q = p := by
              simp only [nextFn, hp₂, not_true_eq_false, and_false, ↓reduceIte,
                Option.some.injEq] at hq
              exact hq.symm
            subst q
            have hprev : prevFn p = some p := by simp [prevFn, hp]
            have hcb_ne_u : c_b ≠ cu := fun hEq => hp_nu (hpb.symm.trans (hEq ▸ hcu_bv))
            have hcb_bv : compBirthVert (φ c_b) = p.1 := by
              have hnk : compBirthIdx c_b ≠ k := fun hEq =>
                hcb_ne_u (compBirthIdx_injective (hEq.trans hcu_k.symm))
              have hnk1 : compBirthIdx c_b ≠ k + 1 := fun hEq => by
                have hce : c_b = cv := by
                  obtain ⟨hj, _, hsp⟩ := compBirthIdx_spec c_b
                  rw [← hsp]; congr 1; apply Subtype.ext
                  change (genericOrder K hfin θ₁)[compBirthIdx c_b]'hj = h.v
                  rw [h.v_eq]; simp only [hEq]
                exact hcb_ne_u (hce.trans huv.symm)
              rcases lt_or_gt_of_ne hnk with hl | hg
              · rw [(compBirth_prefixIsoGe_lt (oneSkeleton K) h hm_ge c_b hl).2]; exact hpb
              · rw [(compBirth_prefixIsoGe_gt (oneSkeleton K) h hm_ge c_b (by omega)).2]; exact hpb
            have hstate_iff : IsRightState K hfin center θ₁ p ↔
              IsRightState K hfin center θ₂ p := by
              rw [isRightState_iff_of_witness hfin hcb hcold hmin₁ hpb hpd,
                isRightState_iff_of_witness hfin ((hadj_iff c_b).mpr hcb)
                  ((hadj_iff c_old).mpr hcold) hmin₂ hcb_bv (hm_eq.trans hpd)]
              exact prefixCompSlopeLt_prefixIsoGe_iff hfin (h10.trans h02)
                (by linarith [Real.pi_pos]) h hm_ge hlt_pref₁ (mk_hlt_pref₂ hp₂ rfl) c_b c_old
            exact ⟨hp₂, hprev, rfl, hoff, hstate_iff.mp, fun _ =>
              le_of_eq (mk_type2_angle_eq hp₂ rfl rfl hcb_bv hstate_iff).symm,
              fun hnr hr => absurd (hstate_iff.mpr hr) hnr⟩
        · -- Neither AB-1 nor AB-2: `E₁ = E₂` and `compBirthVert (φ c_b) = p.1`!
          have heq_E := hAB.2.2.2 hAB1 hAB2
          have hp₂ : p ∈ D₂ := (hstep_unique₁ hm).mpr ((heq_E p).mp hm)
          have hq_eq : q = p := by
            simp only [nextFn, hp₂, not_true_eq_false, and_false, ↓reduceIte,
              Option.some.injEq] at hq
            exact hq.symm
          subst q
          have hprev : prevFn p = some p := by simp [prevFn, hp]
          have hcb_bv : compBirthVert (φ c_b) = p.1 := by
            by_cases hnk : compBirthIdx c_b = k
            · have hcb_cu : c_b = cu := by
                obtain ⟨hj, _, hsp⟩ := compBirthIdx_spec c_b
                rw [← hsp]; congr 1; apply Subtype.ext
                change (genericOrder K hfin θ₁)[compBirthIdx c_b]'hj = h.u
                rw [h.u_eq]; simp only [hnk]
              have hcuv : cu ≠ cv := fun hEq => by
                obtain ⟨c_b', _, ⟨c₀, hc₀, hlt₀⟩, hpeq'⟩ :=
                  (mem_elderStepPairs_iff (oneSkeleton K) _ m p).mp hm
                have hcb_eq : c_b' = c_b := by
                  obtain ⟨hj₁, _, _⟩ := compBirthIdx_spec c_b'
                  obtain ⟨hj₂, _, _⟩ := compBirthIdx_spec c_b
                  have h12 : (genericOrder K hfin θ₁)[(⟨compBirthIdx c_b', hj₁⟩ :
                      Fin (genericOrder K hfin θ₁).length)] =
                      (genericOrder K hfin θ₁)[(⟨compBirthIdx c_b, hj₂⟩ :
                        Fin (genericOrder K hfin θ₁).length)] :=
                    (compBirthVert_eq c_b').symm.trans ((congrArg Prod.fst hpeq').symm.trans
                      (hpb.symm.trans (compBirthVert_eq c_b)))
                  exact compBirthIdx_injective
                    (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp h.nodup₁) h12))
                rw [hcb_eq, hnk] at hlt₀
                exact hAB2 ⟨hEq, hcb_cu ▸ hnk, hcb_cu ▸ hcb, c₀, hc₀, hlt₀⟩
              rw [hcb_cu, ((compBirth_prefixIsoGe_eq_k (oneSkeleton K) h hm_ge cu
                (hcb_cu ▸ hnk)).2 hcuv.symm).2, ← hpb, hcb_cu, compBirthVert_eq, h.u_eq]
              obtain ⟨hj, _, _⟩ := compBirthIdx_spec cu
              change (genericOrder K hfin θ₁)[k]'hk_len1 =
                (genericOrder K hfin θ₁)[compBirthIdx cu]'hj
              simp only [← hcb_cu, hnk]
            · by_cases hnk1 : compBirthIdx c_b = k + 1
              · rw [(compBirth_prefixIsoGe_eq_k1 (oneSkeleton K) h hm_ge c_b hnk1).2]
                rw [← hpb, compBirthVert_eq, h.v_eq]
                obtain ⟨hj, _, _⟩ := compBirthIdx_spec c_b
                change (genericOrder K hfin θ₁)[k + 1]'h.hk =
                  (genericOrder K hfin θ₁)[compBirthIdx c_b]'hj
                simp only [hnk1]
              · rcases lt_or_gt_of_ne hnk with hl | hg
                · rw [(compBirth_prefixIsoGe_lt (oneSkeleton K) h hm_ge c_b hl).2]; exact hpb
                · rw [(compBirth_prefixIsoGe_gt (oneSkeleton K) h hm_ge c_b (by omega)).2]
                  exact hpb
          have hstate_iff : IsRightState K hfin center θ₁ p ↔ IsRightState K hfin center θ₂ p := by
            rw [isRightState_iff_of_witness hfin hcb hcold hmin₁ hpb hpd,
              isRightState_iff_of_witness hfin ((hadj_iff c_b).mpr hcb)
                ((hadj_iff c_old).mpr hcold) hmin₂ hcb_bv (hm_eq.trans hpd)]
            exact prefixCompSlopeLt_prefixIsoGe_iff hfin (h10.trans h02)
              (by linarith [Real.pi_pos]) h hm_ge hlt_pref₁ (mk_hlt_pref₂ hp₂ rfl) c_b c_old
          exact ⟨hp₂, hprev, rfl, hoff, hstate_iff.mp, fun _ =>
            le_of_eq (mk_type2_angle_eq hp₂ rfl rfl hcb_bv hstate_iff).symm,
            fun hnr hr => absurd (hstate_iff.mpr hr) hnr⟩
  have hback : ∀ q ∈ D₂, ∀ p, prevFn q = some p → p ∈ D₁ ∧ nextFn p = some q :=
    step_interior_AB_back (oneSkeleton K) h hSu hSv nextFn prevFn
      (fun p h1' h2' h3' => by
        simp only [nextFn]; exact ite_eq_left_iff.mpr fun hc => absurd ⟨h1', h2', h3'⟩ hc)
      (fun p h1' h2' h3' => by
        simp only [nextFn]
        rw [ite_eq_right_iff.mpr fun hc => absurd (h1'.symm.trans hc.1) h.u_ne_v]
        exact ite_eq_left_iff.mpr fun hc => absurd ⟨h1', h2', h3'⟩ hc)
      (fun p hp' => by
        simp only [nextFn]
        rw [ite_eq_right_iff.mpr fun hc => absurd hp' hc.2.2]
        exact ite_eq_right_iff.mpr fun hc => absurd hp' hc.2.2)
      (fun q h1' h2' h3' => by
        simp only [prevFn]; exact ite_eq_left_iff.mpr fun hc => absurd ⟨h1', h2', h3'⟩ hc)
      (fun q h1' h2' h3' => by
        simp only [prevFn]
        rw [ite_eq_right_iff.mpr fun hc => absurd (hc.1.symm.trans h1') h.u_ne_v]
        exact ite_eq_left_iff.mpr fun hc => absurd ⟨h1', h2', h3'⟩ hc)
      (fun q h1' h2' => by
        simp only [prevFn]
        rw [ite_eq_right_iff.mpr fun hc => absurd hc h1']
        exact ite_eq_right_iff.mpr fun hc => absurd hc h2')
  exact ⟨{
    next := nextFn
    prev := prevFn
    next_mem := fun p hp q hq => (hmain p hp q hq).1
    prev_mem := fun q hq p hp => (hback q hq p hp).1
    prev_next := fun p hp q hq => (hmain p hp q hq).2.1
    next_prev := fun q hq p hp => (hback q hq p hp).2
    cont_at := fun p hp q hq => (hmain p hp q hq).2.2.1
    surviving_off_diag := fun p hp q hq => (hmain p hp q hq).2.2.2.1
    death_on_diag := fun p _ hnone => by simp only [nextFn] at hnone; split_ifs at hnone
    birth_on_diag := fun q _ hnone => by simp only [prevFn] at hnone; split_ifs at hnone
    birth_unique := fun q _ _ _ hnone => by simp only [prevFn] at hnone; split_ifs at hnone
    birth_local_min := fun q _ hnone => by simp only [prevFn] at hnone; split_ifs at hnone
    state_mono := fun p hp q hq hr => (hmain p hp q hq).2.2.2.2.1 hr
    angle_mono := fun p hp q hq hiff => (hmain p hp q hq).2.2.2.2.2.1 hiff
    switch_bounds := fun p hp q hq hnr hr => (hmain p hp q hq).2.2.2.2.2.2 hnr hr
    no_birth_and_death := Or.inl fun p _ hnone => by simp only [nextFn] at hnone; split_ifs at hnone
  }⟩

end Papers.arxiv_2505_04048

end
