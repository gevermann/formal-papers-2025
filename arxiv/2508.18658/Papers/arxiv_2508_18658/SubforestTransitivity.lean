module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_18658.InducedSubforests

/-!
# Transitivity and Decoration Preservation for Induced Subforests

This module formalizes in Lean with standard axioms that `subforestVertexEmb F I` preserves
depth-first pre-order vertex decorations (`forestVertexDecor_inducedSubforest`) and that taking an
induced subforest of an induced subforest satisfies $(F_I)_J = F_{\iota_I(J)}$
(`inducedSubforest_inducedSubforest`).

## Main declarations

- `Papers.«arxiv-2508.18658».forestVertexDecor_inducedSubforest`: preservation of `X ⊕ Ω` vertex
  decorations along `subforestVertexEmb F I`.
- `Papers.«arxiv-2508.18658».inducedSubforest_inducedSubforest`: transitivity law
  $(F_I)_J = F_{\iota_I(J)}$ for iterated induced subforests.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.4 & Section 2.5 vertex-embedding properties (lines 1052–1058, 1685–1698):
    `forestVertexDecor_inducedSubforest`, `inducedSubforest_inducedSubforest`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_18658

section SubforestTransitivity

variable {X Ω : Type*}

/-- Decoration preservation along `subforestVertexEmb`: the `u`-th vertex of $F_I$ carries the same
decoration in `X ⊕ Ω` as vertex `subforestVertexEmb F I u` in `F`. -/
@[simp, grind =]
theorem forestVertexDecor_inducedSubforest (F : DecoratedForest X Ω)
    (I : Finset (Fin F.weight)) (u : Fin (inducedSubforest F I).weight) :
    forestVertexDecor (inducedSubforest F I) u =
      forestVertexDecor F (subforestVertexEmb F I u) := by
  induction F using DecoratedForest.operated_induction with
  | one =>
    exfalso
    have h0 : (inducedSubforest (1 : DecoratedForest X Ω) I).weight = 0 := by
      rw [inducedSubforest_one, DecoratedForest.weight_one]
    have hu := u.2; omega
  | leafX x =>
    by_cases h0 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈ I
    · have heq := inducedSubforest_leafXForest_pos x I h0
      rcases u with ⟨uval, hu⟩
      have h1 : forestVertexDecor (inducedSubforest (leafXForest (Ω := Ω) x) I) ⟨uval, hu⟩ =
          .inl x := by
        revert hu
        rw [heq]
        intro hu''
        exact forestVertexDecor_leafXForest x ⟨uval, hu''⟩
      rw [h1, forestVertexDecor_leafXForest]
    · have heq := inducedSubforest_leafXForest_neg x I h0
      have hu := u.2
      have h0_w : (inducedSubforest (leafXForest (Ω := Ω) x) I).weight = 0 := by
        rw [heq, DecoratedForest.weight_one]
      omega
  | graft ω G ih =>
    let I' : Finset (Fin G.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin (graftForest ω G).weight) ∈ I
    by_cases h0 : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈ I
    · have heq := inducedSubforest_graftForest_pos ω G I h0
      have hw : (inducedSubforest (graftForest ω G) I).weight =
          (inducedSubforest G I').weight + 1 := by
        rw [heq, DecoratedForest.weight_graftForest]
      rcases u with ⟨k, hk⟩
      cases k with
      | zero =>
        have hemb := subforestVertexEmb_graft_mem_zero ω G I h0
        rw [hemb, forestVertexDecor_graftForest_zero]
        revert hk
        rw [heq]
        intro hk'
        exact forestVertexDecor_graftForest_zero ω (inducedSubforest G I')
      | succ k =>
        have hk' : k < (inducedSubforest G I').weight := by omega
        have hemb := subforestVertexEmb_graft_mem_succ ω G I h0 ⟨k, hk'⟩
        rw [hemb]
        change forestVertexDecor (inducedSubforest (graftForest ω G) I) ⟨k + 1, hk⟩ =
          forestVertexDecor (graftForest ω G)
            ⟨(subforestVertexEmb G I' ⟨k, hk'⟩).1 + 1, by simp⟩
        rw [forestVertexDecor_graftForest_succ, ← ih I' ⟨k, hk'⟩]
        revert hk
        rw [heq]
        intro hk''
        exact forestVertexDecor_graftForest_succ ω (inducedSubforest G I') ⟨k, hk'⟩
    · have heq := inducedSubforest_graftForest_neg ω G I h0
      have hw : (inducedSubforest (graftForest ω G) I).weight =
          (inducedSubforest G I').weight := congrArg DecoratedForest.weight heq
      have hemb := subforestVertexEmb_graft_notMem ω G I h0 (Fin.cast hw u)
      have hcast : Fin.cast hw.symm (Fin.cast hw u) = u := by ext; rfl
      rw [hcast] at hemb
      rw [hemb]
      change _ = forestVertexDecor (graftForest ω G)
        ⟨(subforestVertexEmb G I' (Fin.cast hw u)).1 + 1, by simp⟩
      rw [forestVertexDecor_graftForest_succ, ← ih I' (Fin.cast hw u)]
      rcases u with ⟨k, hk⟩
      have heq_w : ∀ {F' : DecoratedForest X Ω} (hF : inducedSubforest (graftForest ω G) I = F')
          (hk' : k < F'.weight),
          forestVertexDecor (inducedSubforest (graftForest ω G) I) ⟨k, hk⟩ =
            forestVertexDecor F' ⟨k, hk'⟩ := by
        rintro F' rfl _; rfl
      exact heq_w heq _
  | mul F₁ F₂ ih₁ ih₂ =>
    let I₁ : Finset (Fin F₁.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1, by simp; omega⟩ : Fin (F₁ * F₂).weight) ∈ I
    let I₂ : Finset (Fin F₂.weight) :=
      Finset.univ.filter fun v ↦ (⟨F₁.weight + v.1, by simp⟩ : Fin (F₁ * F₂).weight) ∈ I
    have heq : inducedSubforest (F₁ * F₂) I =
        inducedSubforest F₁ I₁ * inducedSubforest F₂ I₂ := inducedSubforest_mul F₁ F₂ I
    obtain ⟨hemb₁, hemb₂⟩ := subforestVertexEmb_mul_left F₁ F₂ I
    rcases u with ⟨k, hk⟩
    have hk_sum : k < (inducedSubforest F₁ I₁).weight + (inducedSubforest F₂ I₂).weight := by
      rw [heq, DecoratedForest.weight_mul] at hk; exact hk
    by_cases hk₁ : k < (inducedSubforest F₁ I₁).weight
    · rw [hemb₁ ⟨k, hk₁⟩]
      change _ = forestVertexDecor (F₁ * F₂) ⟨(subforestVertexEmb F₁ I₁ ⟨k, hk₁⟩).1, _⟩
      rw [forestVertexDecor_mul_left, ← ih₁ I₁ ⟨k, hk₁⟩]
      revert hk
      rw [heq]
      intro hk'
      exact forestVertexDecor_mul_left (inducedSubforest F₁ I₁) (inducedSubforest F₂ I₂) ⟨k, hk₁⟩
    · have hk₂ : k - (inducedSubforest F₁ I₁).weight < (inducedSubforest F₂ I₂).weight := by omega
      have hu_eq : (⟨k, hk⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
          ⟨(inducedSubforest F₁ I₁).weight + (k - (inducedSubforest F₁ I₁).weight),
            by rw [heq, DecoratedForest.weight_mul]; omega⟩ :=
        Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk₁)).symm
      rw [hu_eq, hemb₂ ⟨k - (inducedSubforest F₁ I₁).weight, hk₂⟩]
      change _ = forestVertexDecor (F₁ * F₂)
        ⟨F₁.weight + (subforestVertexEmb F₂ I₂ ⟨k - (inducedSubforest F₁ I₁).weight, hk₂⟩).1,
          by simp⟩
      rw [forestVertexDecor_mul_right, ← ih₂ I₂ ⟨k - (inducedSubforest F₁ I₁).weight, hk₂⟩]
      have heq_w : ∀ {F' : DecoratedForest X Ω} (hF : inducedSubforest (F₁ * F₂) I = F')
          (hk' : (inducedSubforest F₁ I₁).weight + (k - (inducedSubforest F₁ I₁).weight) <
            F'.weight),
          forestVertexDecor (inducedSubforest (F₁ * F₂) I)
            ⟨(inducedSubforest F₁ I₁).weight + (k - (inducedSubforest F₁ I₁).weight),
              by rw [heq, DecoratedForest.weight_mul]; omega⟩ =
            forestVertexDecor F'
              ⟨(inducedSubforest F₁ I₁).weight + (k - (inducedSubforest F₁ I₁).weight), hk'⟩ := by
        rintro F' rfl _; rfl
      rw [heq_w heq (by rw [DecoratedForest.weight_mul]; omega)]
      exact forestVertexDecor_mul_right (inducedSubforest F₁ I₁) (inducedSubforest F₂ I₂)
        ⟨k - (inducedSubforest F₁ I₁).weight, hk₂⟩

/-- Transitivity of induced subforests: for any $I \subseteq V(F)$ and $J \subseteq V(F_I)$, the
iterated induced subforest $(F_I)_J$ coincides with $F_{\iota_I(J)}$, where
$\iota_I = \mathrm{subforestVertexEmb}\,F\,I$. -/
theorem inducedSubforest_inducedSubforest (F : DecoratedForest X Ω)
    (I : Finset (Fin F.weight)) (J : Finset (Fin (inducedSubforest F I).weight)) :
    inducedSubforest (inducedSubforest F I) J =
      inducedSubforest F (J.map (subforestVertexEmb F I).toEmbedding) := by
  induction F using DecoratedForest.operated_induction with
  | one =>
    have h1 : ∀ {F' : DecoratedForest X Ω} (hF : F' = 1) (J' : Finset (Fin F'.weight)),
        inducedSubforest F' J' = 1 := by rintro F' rfl J'; exact inducedSubforest_one J'
    have hJ : J.map (subforestVertexEmb (1 : DecoratedForest X Ω) I).toEmbedding = ∅ := by
      ext v; exact Fin.elim0 v
    rw [hJ, inducedSubforest_empty]
    exact h1 (inducedSubforest_one I) J
  | leafX x =>
    by_cases h0 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈ I
    · have heq := inducedSubforest_leafXForest_pos x I h0
      have hw : (inducedSubforest (leafXForest (Ω := Ω) x) I).weight = 1 := by
        rw [heq, DecoratedForest.weight_leafXForest]
      let u0 : Fin (inducedSubforest (leafXForest (Ω := Ω) x) I).weight := ⟨0, by omega⟩
      have hemb0 : subforestVertexEmb (leafXForest (Ω := Ω) x) I u0 = ⟨0, by simp⟩ := by
        ext
        have hlt := (subforestVertexEmb (leafXForest (Ω := Ω) x) I u0).2
        have hw1 : (leafXForest (Ω := Ω) x).weight = 1 := DecoratedForest.weight_leafXForest x
        omega
      have hmem_iff : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈
          J.map (subforestVertexEmb (leafXForest (Ω := Ω) x) I).toEmbedding ↔ u0 ∈ J := by
        rw [Finset.mem_map]
        refine ⟨?_, fun hu ↦ ⟨u0, hu, hemb0⟩⟩
        rintro ⟨w, hw', _⟩
        have hw0 : w = u0 := Fin.ext (by
          have hw_lt : w.1 < (inducedSubforest (leafXForest (Ω := Ω) x) I).weight := w.2
          have hu0_val : u0.1 = 0 := rfl
          omega)
        exact hw0 ▸ hw'
      have hlhs_leaf : ∀ {F' : DecoratedForest X Ω} (hF : F' = leafXForest x)
          (J' : Finset (Fin F'.weight)),
          inducedSubforest F' J' =
            inducedSubforest (leafXForest (Ω := Ω) x)
              (J'.map ⟨Fin.cast (congrArg DecoratedForest.weight hF),
                Fin.cast_injective (congrArg DecoratedForest.weight hF)⟩) := by
        rintro F' rfl J'
        congr 1; ext a; simp
      have hrhs_leaf : inducedSubforest (leafXForest (Ω := Ω) x)
          (J.map (subforestVertexEmb (leafXForest (Ω := Ω) x) I).toEmbedding) =
          if u0 ∈ J then leafXForest x else 1 := by
        rw [inducedSubforest_leafXForest]
        by_cases hu0 : u0 ∈ J
        · have hm := hmem_iff.mpr hu0
          simp [hu0, hm]
        · have hm := mt hmem_iff.mp hu0
          simp [hu0, hm]
      have hc_mem : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈
          J.map ⟨Fin.cast (congrArg DecoratedForest.weight heq),
            Fin.cast_injective (congrArg DecoratedForest.weight heq)⟩ ↔ u0 ∈ J := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨w, hw', _⟩
          have hw0' : w = u0 := Fin.ext (by
            have hw_lt : w.1 < (inducedSubforest (leafXForest (Ω := Ω) x) I).weight := w.2
            have hu0_val : u0.1 = 0 := rfl
            omega)
          exact hw0' ▸ hw'
        · intro hu
          exact ⟨u0, hu, Fin.ext rfl⟩
      rw [hlhs_leaf heq J, inducedSubforest_leafXForest, hrhs_leaf]
      by_cases hu0 : u0 ∈ J
      · have hm := hc_mem.mpr hu0
        simp [hu0, hm]
      · have hm := mt hc_mem.mp hu0
        simp [hu0, hm]
    · have heq := inducedSubforest_leafXForest_neg x I h0
      have hw : (inducedSubforest (leafXForest (Ω := Ω) x) I).weight = 0 := by
        rw [heq, DecoratedForest.weight_one]
      have hJ : J.map (subforestVertexEmb (leafXForest (Ω := Ω) x) I).toEmbedding = ∅ := by
        ext v
        simp only [Finset.mem_map, Finset.notMem_empty, iff_false]
        rintro ⟨u, _, _⟩
        have hu := u.2; omega
      rw [hJ, inducedSubforest_empty]
      have hsub_one : ∀ {F' : DecoratedForest X Ω} (hF : F' = 1) (J' : Finset (Fin F'.weight)),
          inducedSubforest F' J' = 1 := by
        rintro F' rfl J'; exact inducedSubforest_one J'
      exact hsub_one heq J
  | graft ω G ih =>
    let I' : Finset (Fin G.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin (graftForest ω G).weight) ∈ I
    by_cases h0 : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈ I
    · have heq := inducedSubforest_graftForest_pos ω G I h0
      have hw : (inducedSubforest (graftForest ω G) I).weight =
          (inducedSubforest G I').weight + 1 := by
        rw [heq, DecoratedForest.weight_graftForest]
      let u0 : Fin (inducedSubforest (graftForest ω G) I).weight := ⟨0, by omega⟩
      have hemb0 := subforestVertexEmb_graft_mem_zero ω G I h0
      have hemb_succ := subforestVertexEmb_graft_mem_succ ω G I h0
      let J' : Finset (Fin (inducedSubforest G I').weight) :=
        Finset.univ.filter fun u ↦
          (⟨u.1 + 1, by omega⟩ : Fin (inducedSubforest (graftForest ω G) I).weight) ∈ J
      have hlhs : inducedSubforest (inducedSubforest (graftForest ω G) I) J =
          if u0 ∈ J then graftForest ω (inducedSubforest (inducedSubforest G I') J')
          else inducedSubforest (inducedSubforest G I') J' := by
        have hstep : ∀ {F' : DecoratedForest X Ω}
            (hF : F' = graftForest ω (inducedSubforest G I'))
            (J₀ : Finset (Fin F'.weight))
            (u₀ : Fin F'.weight) (hu₀ : u₀.1 = 0)
            (J₀' : Finset (Fin (inducedSubforest G I').weight))
            (hJ₀' : J₀' = Finset.univ.filter fun u ↦
              (⟨u.1 + 1, by
                rw [hF, DecoratedForest.weight_graftForest]; exact Nat.succ_lt_succ u.2⟩ :
                Fin F'.weight) ∈ J₀),
            inducedSubforest F' J₀ =
              if u₀ ∈ J₀ then graftForest ω (inducedSubforest (inducedSubforest G I') J₀')
              else inducedSubforest (inducedSubforest G I') J₀' := by
          rintro F' rfl J₀ u₀ hu₀ J₀' rfl
          have hu_eq : u₀ = ⟨0, by simp⟩ := Fin.ext hu₀
          rw [hu_eq, inducedSubforest_graftForest]
        exact hstep heq J u0 rfl J' rfl
      have h0_map : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈
          J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding ↔ u0 ∈ J := by
        rw [Finset.mem_map]
        refine ⟨?_, fun hu ↦ ⟨u0, hu, hemb0⟩⟩
        rintro ⟨w, hw', hw0⟩
        have hwu : w = u0 :=
          (subforestVertexEmb (graftForest ω G) I).injective (hw0.trans hemb0.symm)
        exact hwu ▸ hw'
      have hfilter_map :
          (Finset.univ.filter fun v : Fin G.weight ↦
            (⟨v.1 + 1, by simp [v.2]⟩ : Fin (graftForest ω G).weight) ∈
              J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding) =
            J'.map (subforestVertexEmb G I').toEmbedding := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨⟨k, hk⟩, hkJ, hvk⟩
          cases k with
          | zero =>
            have h0eq : subforestVertexEmb (graftForest ω G) I ⟨0, hk⟩ = ⟨0, by simp⟩ := hemb0
            rw [h0eq] at hvk
            exact False.elim (Nat.succ_ne_zero v.1 (congrArg Fin.val hvk).symm)
          | succ k =>
            have hk' : k < (inducedSubforest G I').weight := by omega
            refine ⟨⟨k, hk'⟩, ?_, ?_⟩
            · simp only [J', Finset.mem_filter, Finset.mem_univ, true_and]; exact hkJ
            · have hs := hemb_succ ⟨k, hk'⟩
              change subforestVertexEmb (graftForest ω G) I ⟨k + 1, _⟩ = _ at hs
              rw [hs] at hvk
              exact Fin.ext (Nat.succ.inj (congrArg Fin.val hvk))
        · rintro ⟨u, huJ', rfl⟩
          have huJ : (⟨u.1 + 1, by omega⟩ :
              Fin (inducedSubforest (graftForest ω G) I).weight) ∈ J :=
            (Finset.mem_filter.mp huJ').2
          exact ⟨⟨u.1 + 1, by omega⟩, huJ, hemb_succ u⟩
      have hgraft : inducedSubforest (graftForest ω G)
          (J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding) =
          if (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈
              J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding then
            graftForest ω (inducedSubforest G
              (Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin _) ∈
                J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding))
          else
            inducedSubforest G
              (Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin _) ∈
                J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding) :=
        inducedSubforest_graftForest ω G _
      rw [hlhs, ih I' J', hgraft, hfilter_map]
      by_cases hu0 : u0 ∈ J
      · have hm : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈
            J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding := h0_map.mpr hu0
        simp [hu0, hm]
      · have hm : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∉
            J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding := mt h0_map.mp hu0
        simp [hu0, hm]
    · have heq := inducedSubforest_graftForest_neg ω G I h0
      have hw : (inducedSubforest (graftForest ω G) I).weight =
          (inducedSubforest G I').weight := congrArg DecoratedForest.weight heq
      have hemb := subforestVertexEmb_graft_notMem ω G I h0
      let J' : Finset (Fin (inducedSubforest G I').weight) :=
        J.map ⟨Fin.cast hw, Fin.cast_injective hw⟩
      have hlhs : inducedSubforest (inducedSubforest (graftForest ω G) I) J =
          inducedSubforest (inducedSubforest G I') J' := by
        have hstep : ∀ {F' : DecoratedForest X Ω} (hF : F' = inducedSubforest G I')
            (J₀ : Finset (Fin F'.weight))
            (hw' : F'.weight = (inducedSubforest G I').weight),
            inducedSubforest F' J₀ =
              inducedSubforest (inducedSubforest G I')
                (J₀.map ⟨Fin.cast hw', Fin.cast_injective hw'⟩) := by
          rintro F' rfl J₀ _
          congr 1
          ext u
          simp
        exact hstep heq J hw
      have h0_notMem : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∉
          J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding := by
        rw [Finset.mem_map]
        rintro ⟨u, _, hu0⟩
        exact h0 (hu0 ▸ subforestVertexEmb_mem (graftForest ω G) I u)
      have hfilter_map :
          (Finset.univ.filter fun v : Fin G.weight ↦
            (⟨v.1 + 1, by simp [v.2]⟩ : Fin (graftForest ω G).weight) ∈
              J.map (subforestVertexEmb (graftForest ω G) I).toEmbedding) =
            J'.map (subforestVertexEmb G I').toEmbedding := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          RelEmbedding.coe_toEmbedding, J', Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨u, huJ, huv⟩
          have hs := hemb (Fin.cast hw u)
          have hcast : Fin.cast hw.symm (Fin.cast hw u) = u := by ext; rfl
          rw [hcast] at hs
          rw [hs] at huv
          exact ⟨Fin.cast hw u, ⟨u, huJ, rfl⟩,
            Fin.ext (Nat.succ.inj (congrArg Fin.val huv))⟩
        · rintro ⟨u', ⟨u, huJ, rfl⟩, rfl⟩
          have hs := hemb (Fin.cast hw u)
          have hcast : Fin.cast hw.symm (Fin.cast hw u) = u := by ext; rfl
          rw [hcast] at hs
          exact ⟨u, huJ, hs⟩
      rw [hlhs, ih I' J', inducedSubforest_graftForest_neg ω G _ h0_notMem, hfilter_map]
  | mul F₁ F₂ ih₁ ih₂ =>
    let I₁ : Finset (Fin F₁.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1, by simp; omega⟩ : Fin (F₁ * F₂).weight) ∈ I
    let I₂ : Finset (Fin F₂.weight) :=
      Finset.univ.filter fun v ↦ (⟨F₁.weight + v.1, by simp⟩ : Fin (F₁ * F₂).weight) ∈ I
    have heq : inducedSubforest (F₁ * F₂) I =
        inducedSubforest F₁ I₁ * inducedSubforest F₂ I₂ := inducedSubforest_mul F₁ F₂ I
    have hw : (inducedSubforest (F₁ * F₂) I).weight =
        (inducedSubforest F₁ I₁).weight + (inducedSubforest F₂ I₂).weight := by
      rw [heq, DecoratedForest.weight_mul]
    obtain ⟨hemb₁, hemb₂⟩ := subforestVertexEmb_mul_left F₁ F₂ I
    let J₁ : Finset (Fin (inducedSubforest F₁ I₁).weight) :=
      Finset.univ.filter fun u ↦
        (⟨u.1, by omega⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) ∈ J
    let J₂ : Finset (Fin (inducedSubforest F₂ I₂).weight) :=
      Finset.univ.filter fun v ↦
        (⟨(inducedSubforest F₁ I₁).weight + v.1, by omega⟩ :
          Fin (inducedSubforest (F₁ * F₂) I).weight) ∈ J
    have hlhs : inducedSubforest (inducedSubforest (F₁ * F₂) I) J =
        inducedSubforest (inducedSubforest F₁ I₁) J₁ *
          inducedSubforest (inducedSubforest F₂ I₂) J₂ := by
      have hstep : ∀ {F' : DecoratedForest X Ω}
          (hF : F' = inducedSubforest F₁ I₁ * inducedSubforest F₂ I₂)
          (J₀ : Finset (Fin F'.weight))
          (J₁' : Finset (Fin (inducedSubforest F₁ I₁).weight))
          (hJ₁' : J₁' = Finset.univ.filter fun u ↦
            (⟨u.1, by rw [hF, DecoratedForest.weight_mul]; omega⟩ : Fin F'.weight) ∈ J₀)
          (J₂' : Finset (Fin (inducedSubforest F₂ I₂).weight))
          (hJ₂' : J₂' = Finset.univ.filter fun v ↦
            (⟨(inducedSubforest F₁ I₁).weight + v.1,
              by rw [hF, DecoratedForest.weight_mul]; omega⟩ : Fin F'.weight) ∈ J₀),
          inducedSubforest F' J₀ =
            inducedSubforest (inducedSubforest F₁ I₁) J₁' *
              inducedSubforest (inducedSubforest F₂ I₂) J₂' := by
        rintro F' rfl J₀ J₁' rfl J₂' rfl
        exact inducedSubforest_mul (inducedSubforest F₁ I₁) (inducedSubforest F₂ I₂) J₀
      exact hstep heq J J₁ rfl J₂ rfl
    have hmap₁ :
        (Finset.univ.filter fun v : Fin F₁.weight ↦
          (⟨v.1, by simp; omega⟩ : Fin (F₁ * F₂).weight) ∈
            J.map (subforestVertexEmb (F₁ * F₂) I).toEmbedding) =
          J₁.map (subforestVertexEmb F₁ I₁).toEmbedding := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨⟨k, hk⟩, hkJ, hvk⟩
        by_cases hk₁ : k < (inducedSubforest F₁ I₁).weight
        · refine ⟨⟨k, hk₁⟩, ?_, ?_⟩
          · simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkJ
          · have hs := hemb₁ ⟨k, hk₁⟩
            rw [hs] at hvk
            exact Fin.ext (congrArg (Fin.val : Fin (F₁ * F₂).weight → ℕ) hvk)
        · have hk₂ : k - (inducedSubforest F₁ I₁).weight < (inducedSubforest F₂ I₂).weight := by
            omega
          have hu_eq : (⟨k, hk⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
              ⟨(inducedSubforest F₁ I₁).weight + (k - (inducedSubforest F₁ I₁).weight),
                by omega⟩ :=
            Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk₁)).symm
          rw [hu_eq, hemb₂ ⟨k - (inducedSubforest F₁ I₁).weight, hk₂⟩] at hvk
          have hval : F₁.weight + _ = v.1 := congrArg Fin.val hvk
          have hv2 := v.2; omega
      · rintro ⟨u, huJ₁, rfl⟩
        have huJ : (⟨u.1, by omega⟩ :
            Fin (inducedSubforest (F₁ * F₂) I).weight) ∈ J := (Finset.mem_filter.mp huJ₁).2
        exact ⟨⟨u.1, by omega⟩, huJ, hemb₁ u⟩
    have hmap₂ :
        (Finset.univ.filter fun v : Fin F₂.weight ↦
          (⟨F₁.weight + v.1, by simp⟩ : Fin (F₁ * F₂).weight) ∈
            J.map (subforestVertexEmb (F₁ * F₂) I).toEmbedding) =
          J₂.map (subforestVertexEmb F₂ I₂).toEmbedding := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        RelEmbedding.coe_toEmbedding]
      constructor
      · rintro ⟨⟨k, hk⟩, hkJ, hvk⟩
        by_cases hk₁ : k < (inducedSubforest F₁ I₁).weight
        · have hs := hemb₁ ⟨k, hk₁⟩
          rw [hs] at hvk
          have hval : (subforestVertexEmb F₁ I₁ ⟨k, hk₁⟩).1 = F₁.weight + v.1 :=
            congrArg Fin.val hvk
          have hu2 := (subforestVertexEmb F₁ I₁ ⟨k, hk₁⟩).2; omega
        · have hk₂ : k - (inducedSubforest F₁ I₁).weight < (inducedSubforest F₂ I₂).weight := by
            omega
          have hu_eq : (⟨k, hk⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
              ⟨(inducedSubforest F₁ I₁).weight + (k - (inducedSubforest F₁ I₁).weight),
                by omega⟩ :=
            Fin.ext (Nat.add_sub_of_le (le_of_not_gt hk₁)).symm
          refine ⟨⟨k - (inducedSubforest F₁ I₁).weight, hk₂⟩, ?_, ?_⟩
          · simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hu_eq ▸ hkJ
          · rw [hu_eq, hemb₂ ⟨k - (inducedSubforest F₁ I₁).weight, hk₂⟩] at hvk
            exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hvk))
      · rintro ⟨u, huJ₂, rfl⟩
        have huJ : (⟨(inducedSubforest F₁ I₁).weight + u.1,
            by omega⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) ∈ J :=
          (Finset.mem_filter.mp huJ₂).2
        exact ⟨⟨(inducedSubforest F₁ I₁).weight + u.1, by omega⟩, huJ, hemb₂ u⟩
    rw [hlhs, ih₁ I₁ J₁, ih₂ I₂ J₂, inducedSubforest_mul, hmap₁, hmap₂]

end SubforestTransitivity

end Papers.arxiv_2508_18658
