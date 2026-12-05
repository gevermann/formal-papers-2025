module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Turán's Theorem", arXiv:2504.02806,
   https://arxiv.org/abs/2504.02806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_02806.TuranExtensionCase
public import Papers.arxiv_2504_02806.CasesTwoThree
public import Papers.arxiv_2504_02806.WeakLocalization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Vertex-Based Localization Theorem and Recovery of Floor-Turán

This module assembles the full proof of the main theorem of
*Vertex-Based Localization of Turán's Theorem* (`arXiv:2504.02806`), combines it with the
sufficiency proof (`if_extremal`) and the Section 2.2.3 case analysis (`TuranExtensionCase` and
`CasesTwoThree`), establishes the strict containment relations among regular Turán graphs,
`IsFloorTuranGraph`, all Turán graphs, and `IsFloorTuranGraph ∪ {X, Y}`, and recovers the
floor-Turán theorem directly from `\label{th:main}` (Section 2.1), proved
under standard Lean axioms.

## Main declarations

- `exists_isFloorTuranGraph_not_isRegularTuranGraph`: `turanGraph 3 2` belongs to
  `IsFloorTuranGraph` (`𝒮`) but not to `IsRegularTuranGraph` (Section 1 strictness).
- `exists_turanGraph_not_isFloorTuranGraph`: `turanGraph 12 9` is a Turán graph not belonging to
  `IsFloorTuranGraph` (`𝒮`), confirming `𝒮` is a proper subset of all Turán graphs (Section 1).
- `isFloorTuranGraph_or_paraglider_or_pathThreeCompl_of_extremal`: the necessity ("only if")
  characterization of vertex-localized extremal graphs.
- `vertex_localized_turan_eq_iff`, `vertex_localized_turan_theorem`: the main theorem, proving
  `|E(G)| ≤ ⌊(n / 2) ∑_{v ∈ V(G)} (c(v) - 1) / c(v)⌋` with equality
  if and only if `IsFloorTuranGraph G ∨ IsParagliderGraph G ∨ IsPathThreeComplGraph G`.
- `recover_floor_turan_from_vertex_localization`: recovery of `\label{fturan}` from
  `vertex_localized_turan_theorem` (Section 2.1).
- `turanGraph_five_three_extremal_check`, `pathGraph_four_not_extremal`: positive and negative
  non-vacuity checks on genuine non-complete graphs.

## Source correspondence

- Section 1 (`\label{fturan_rem}`, `\label{wturan}` strictness):
  `exists_isFloorTuranGraph_not_isRegularTuranGraph`, `exists_turanGraph_not_isFloorTuranGraph`.
- Section 2, Theorem `\label{th:main}` and Section 2.2.3:
  `isFloorTuranGraph_or_paraglider_or_pathThreeCompl_of_extremal`,
  `vertex_localized_turan_eq_iff`, `vertex_localized_turan_theorem`.
- Section 2.1: `recover_floor_turan_from_vertex_localization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_02806

open Finset Fintype SimpleGraph

/-! ### 1. Strict Containment Relations Among Extremal Classes -/

/-- `turanGraph 3 2` belongs to `IsFloorTuranGraph` (`𝒮`) but is not a regular Turán graph,
showing `IsFloorTuranGraph` strictly contains `IsRegularTuranGraph`. -/
theorem exists_isFloorTuranGraph_not_isRegularTuranGraph :
    IsFloorTuranGraph (turanGraph 3 2) ∧ ¬ IsRegularTuranGraph (turanGraph 3 2) := by
  refine ⟨isFloorTuranGraph_of_iso_turanGraph (n := 3) (r := 2) Iso.refl ⟨by decide, by decide⟩,
    ?_⟩
  rintro ⟨r, hr, hdvd, ⟨e⟩⟩
  have hr_cases : r = 1 ∨ r = 3 := by
    have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl rfl
    · simp at hdvd
    · exact Or.inr rfl
  have hedge := e.card_edgeFinset_eq
  rw [Fintype.card_fin] at e hedge
  have h2 : #(turanGraph 3 2).edgeFinset = 2 := by decide
  rcases hr_cases with rfl | rfl
  · have h0 : #(turanGraph 3 1).edgeFinset = 0 := by decide
    omega
  · have h3 : #(turanGraph 3 3).edgeFinset = 3 := by decide
    omega

/-- `turanGraph 12 9` is a Turán graph not belonging to `IsFloorTuranGraph` (`𝒮`), showing `𝒮`
is a proper subset of all Turán graphs (`12 % 9 = 3` and `3 * (9 - 3) = 18 ≥ 2 * 9`). -/
theorem exists_turanGraph_not_isFloorTuranGraph :
    ¬ IsFloorTuranGraph (turanGraph 12 9) := by
  intro hFTG
  obtain ⟨r, hr1, hr12, ⟨e⟩, hp⟩ := isFloorTuranGraph_iff_exists_le.mp hFTG
  have hr_eq : r = 9 := by
    have hv := vertexCliqueWeight_congr e 0
    rw [vertexCliqueWeight_turanGraph hr1 hr12,
      vertexCliqueWeight_turanGraph (by decide : 1 ≤ 9) (by decide : 9 ≤ 12)] at hv
    exact hv
  subst hr_eq
  have hp' : (12 % 9) * (9 - 12 % 9) < 2 * 9 := hp.2
  omega

/-! ### 2. Main Vertex-Based Localization Theorem -/

/-- Necessity ("only if") direction of the vertex-based localization theorem: every
vertex-localized extremal finite simple graph belongs to `𝒮 ∪ {X, Y}`. -/
theorem isFloorTuranGraph_or_paraglider_or_pathThreeCompl_of_extremal
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hExt : IsVertexLocalizedExtremal G) :
    IsFloorTuranGraph G ∨ IsParagliderGraph G ∨ IsPathThreeComplGraph G := by
  classical
  have h_ind :
      ∀ (n : ℕ) (W : Type _) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W = n → IsVertexLocalizedExtremal H →
          IsFloorTuranGraph H ∨ IsParagliderGraph H ∨ IsPathThreeComplGraph H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H _ hcard hH_ext
      classical
      by_cases htop : H = ⊤
      · exact Or.inl (remark_notclique H htop).2
      · have hW_ne : Nonempty W := by
          by_contra hEmpty
          rw [not_nonempty_iff] at hEmpty
          apply htop
          ext x
          exact isEmptyElim x
        obtain ⟨C, hC⟩ := H.exists_isNClique_cliqueNum
        have hcn_pos : 0 < H.cliqueNum := by
          obtain ⟨w⟩ := hW_ne
          exact (one_le_vertexCliqueWeight H w).trans (vertexCliqueWeight_le_cliqueNum H w)
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (hC.card_eq.symm ▸ hcn_pos)
        let S := (C : Set W)ᶜ
        let H' := H.induce S
        have hS_lt : Fintype.card S < n := by
          have hsub : Fintype.card S = Fintype.card W - #C := by
            change Fintype.card {x // x ∉ C} = Fintype.card W - #C
            rw [Fintype.card_subtype_compl (fun x ↦ x ∈ C), Fintype.card_coe]
          have hpos : 0 < #C := Finset.card_pos.mpr ⟨u, hu⟩
          have hle : #C ≤ Fintype.card W := C.card_le_univ
          omega
        have hH'_ext : IsVertexLocalizedExtremal H' := extremal_induce_extremal hH_ext hC hu
        rcases ih (Fintype.card S) hS_lt S H' rfl hH'_ext with hFTG' | hX' | hY'
        · exact case_one_induce_isFloorTuranGraph hH_ext htop hC hu hFTG'
        · exact False.elim (not_extremal_of_induce_isParagliderGraph hH_ext hC hu hX')
        · exact False.elim (not_extremal_of_induce_isPathThreeComplGraph hH_ext hC hu hY')
  exact h_ind (Fintype.card V) V G rfl hExt

/-- Sharp characterization of equality in `vertex_localized_turan_le`: a finite simple graph `G`
attains equality in the vertex-localized Turán bound if and only if `G` belongs to `𝒮 ∪ {X, Y}`. -/
theorem vertex_localized_turan_eq_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℤ) = Int.floor (vertexLocalizedBound G) ↔
      IsFloorTuranGraph G ∨ IsParagliderGraph G ∨ IsPathThreeComplGraph G :=
  ⟨fun h ↦ isFloorTuranGraph_or_paraglider_or_pathThreeCompl_of_extremal G h, if_extremal⟩

/-- **Vertex-based localization of Turán's theorem**: for every finite simple graph `G` on `n`
vertices, `|E(G)| ≤ ⌊(n / 2) ∑_{v ∈ V(G)} (c(v) - 1) / c(v)⌋`, with equality if and only if
`IsFloorTuranGraph G ∨ IsParagliderGraph G ∨ IsPathThreeComplGraph G`. -/
theorem vertex_localized_turan_theorem {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (#G.edgeFinset : ℤ) ≤ Int.floor (vertexLocalizedBound G) ∧
      ((#G.edgeFinset : ℤ) = Int.floor (vertexLocalizedBound G) ↔
        IsFloorTuranGraph G ∨ IsParagliderGraph G ∨ IsPathThreeComplGraph G) :=
  ⟨vertex_localized_turan_le G, vertex_localized_turan_eq_iff G⟩

/-! ### 3. Recovering the Floor-Turán Theorem (`\label{fturan}`, Section 2.1) -/

private lemma turanNumber_strictMono_of_lt {n r' r : ℕ}
    (hr' : 1 ≤ r') (hrr' : r' < r) (hr'n : r' < n) :
    turanNumber n r' < turanNumber n r := by
  classical
  let u₀ : Fin n := ⟨0, Nat.zero_lt_of_lt hr'n⟩
  let v₀ : Fin n := ⟨r', hr'n⟩
  have huv : u₀ ≠ v₀ := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = r' at hv
    omega
  have hnadj : ¬ (turanGraph n r').Adj u₀ v₀ := by
    rw [turanGraph_adj]
    change ¬ (0 % r' ≠ r' % r')
    rw [Nat.zero_mod, Nat.mod_self]
    exact not_not.mpr rfl
  let H : SimpleGraph (Fin n) :=
    { Adj := fun a b ↦ (turanGraph n r').Adj a b ∨ (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀)
      symm := ⟨fun a b hab ↦ by
        rcases hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun a ha ↦ by
        rcases ha with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact (turanGraph n r').loopless.irrefl a h
        · exact huv h
        · exact huv h.symm⟩ }
  have hle : turanGraph n r' ≤ H := fun a b hab ↦ Or.inl hab
  have hlt : #(turanGraph n r').edgeFinset < #H.edgeFinset := by
    refine Finset.card_lt_card ⟨fun e he ↦ ?_, fun hsub ↦ ?_⟩
    · rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b => exact hle he
    · have hmem : s(u₀, v₀) ∈ H.edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet]
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      have hmemT := hsub hmem
      rw [mem_edgeFinset, mem_edgeSet] at hmemT
      exact hnadj hmemT
  have hcf : H.CliqueFree (r + 1) := by
    intro K hK
    by_cases hboth : u₀ ∈ K ∧ v₀ ∈ K
    · have hK' : (turanGraph n r').IsClique ((K.erase u₀ : Finset (Fin n)) : Set (Fin n)) := by
        intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_erase] at ha hb
        rcases hK.isClique ha.2 hb.2 hab with h | ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact h
        · exact False.elim (ha.1 rfl)
        · exact False.elim (hb.1 rfl)
      have hcard' : #(K.erase u₀) ≤ r' := by
        have := hK'.card_le_cliqueNum
        rwa [turanGraph_cliqueNum_eq hr' hr'n.le] at this
      have hcard_erase : #(K.erase u₀) = #K - 1 := by
        rw [Finset.card_erase_of_mem hboth.1]
      have hK_eq : #K = r + 1 := hK.card_eq
      omega
    · have hK' : (turanGraph n r').IsClique (K : Set (Fin n)) := by
        intro a ha b hb hab
        rcases hK.isClique ha hb hab with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact False.elim (hboth ⟨ha, hb⟩)
        · exact False.elim (hboth ⟨hb, ha⟩)
      have hcard' : #K ≤ r' := by
        have := hK'.card_le_cliqueNum
        rwa [turanGraph_cliqueNum_eq hr' hr'n.le] at this
      have hK_eq : #K = r + 1 := hK.card_eq
      omega
  have hH_le : #H.edgeFinset ≤ turanNumber n r := by
    have h : #H.edgeFinset ≤ turanNumber (Fintype.card (Fin n)) r := hcf.card_edgeFinset_le
    rwa [Fintype.card_fin] at h
  have hT_eq : #(turanGraph n r').edgeFinset = turanNumber n r' := by simp [turanNumber]
  omega

/-- Recovery of the floor-Turán theorem directly from `vertex_localized_turan_theorem`: every
`K_{r+1}`-free finite simple graph `G` (`r > 0`) on `n` vertices satisfies
`|E(G)| ≤ ⌊n^2 * (r - 1) / (2 * r)⌋`, with equality if and only if `G ≃g turanGraph n r` and
`IsFloorTuranPair n r`. -/
theorem recover_floor_turan_from_vertex_localization {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ}
    (hr : 0 < r) (hcf : G.CliqueFree (r + 1)) :
    #G.edgeFinset ≤ Fintype.card V ^ 2 * (r - 1) / (2 * r) ∧
      (#G.edgeFinset = Fintype.card V ^ 2 * (r - 1) / (2 * r) ↔
        Nonempty (G ≃g turanGraph (Fintype.card V) r) ∧
          IsFloorTuranPair (Fintype.card V) r) := by
  set n := Fintype.card V
  obtain ⟨hloc_le, hloc_eq⟩ := vertex_localized_turan_theorem G
  have hvlb_le : vertexLocalizedBound G ≤
      ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by
    rw [vertexLocalizedBound_def]
    have hsum_le :
        (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) ≤
          (n : ℝ) * (((r : ℝ) - 1) / (r : ℝ)) := by
      have hle :
          (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ)) ≤
            ∑ _v : V, (((r : ℝ) - 1) / (r : ℝ)) :=
        Finset.sum_le_sum fun v _ ↦ sub_one_div_mono (one_le_vertexCliqueWeight G v)
          (vertexCliqueWeight_le_of_cliqueFree hcf v)
      simpa [n, nsmul_eq_mul] using hle
    calc
      (n : ℝ) / 2 *
          (∑ v : V, ((vertexCliqueWeight G v : ℝ) - 1) / (vertexCliqueWeight G v : ℝ))
        ≤ (n : ℝ) / 2 * ((n : ℝ) * (((r : ℝ) - 1) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by ring
  have hfloor_le :
      Int.floor (vertexLocalizedBound G) ≤
        ((n ^ 2 * (r - 1) / (2 * r) : ℕ) : ℤ) := by
    rw [← floor_mul_sq_sub_one_div_two_mul_eq hr]
    exact Int.floor_mono hvlb_le
  have hbound : #G.edgeFinset ≤ n ^ 2 * (r - 1) / (2 * r) := by
    have : (#G.edgeFinset : ℤ) ≤ ((n ^ 2 * (r - 1) / (2 * r) : ℕ) : ℤ) := hloc_le.trans hfloor_le
    exact_mod_cast this
  refine ⟨hbound, ?_⟩
  constructor
  · intro heq
    have hExt_eq : (#G.edgeFinset : ℤ) = Int.floor (vertexLocalizedBound G) := by
      have heq_z : (#G.edgeFinset : ℤ) = ((n ^ 2 * (r - 1) / (2 * r) : ℕ) : ℤ) := by
        exact_mod_cast heq
      omega
    rcases hloc_eq.mp hExt_eq with hFTG | hX | hY
    · rcases isEmpty_or_nonempty V with hV | hV
      · have hn0 : n = 0 := Fintype.card_eq_zero
        have hempty_fin : IsEmpty (Fin n) := Fintype.card_eq_zero_iff.mp (by simpa using hn0)
        refine ⟨⟨Equiv.equivOfIsEmpty V (Fin n), fun {x} ↦ isEmptyElim x⟩, hr, ?_⟩
        rw [hn0]
        simpa using Nat.mul_pos (by decide : 0 < 2) hr
      · obtain ⟨r', hr'1, hr'n, ⟨e'⟩, -⟩ := isFloorTuranGraph_iff_exists_le.mp hFTG
        have hcf_T : (turanGraph n r').CliqueFree (r + 1) := by
          classical
          intro t ht
          let t' : Finset V := t.image e'.symm
          have ht'_cl : G.IsClique (t' : Set V) := by
            intro x hx y hy hxy
            simp only [t', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
            rcases hx with ⟨a, ha, rfl⟩
            rcases hy with ⟨b, hb, rfl⟩
            exact e'.symm.map_rel_iff.mpr (ht.isClique ha hb fun h ↦ hxy (congrArg e'.symm h))
          have hcard_t' : #t' = r + 1 := by
            rw [Finset.card_image_of_injective t e'.symm.injective, ht.card_eq]
          exact hcf t' ⟨ht'_cl, hcard_t'⟩
        have hr'_le_r : r' ≤ r := by
          by_contra! hlt
          obtain ⟨s, hs⟩ := (turanGraph n r').exists_isNClique_cliqueNum
          have hcard : r + 1 ≤ #s := by
            rw [hs.card_eq, turanGraph_cliqueNum_eq hr'1 hr'n]
            exact hlt
          obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hcard
          exact hcf_T t ⟨hs.isClique.subset ht_sub, ht_card⟩
        by_cases hrr' : r' = r
        · subst hrr'
          have htn_eq : turanNumber n r' = n ^ 2 * (r' - 1) / (2 * r') := by
            have hedge_t : #G.edgeFinset = turanNumber n r' := by
              simpa [turanNumber] using e'.card_edgeFinset_eq
            omega
          exact ⟨⟨e'⟩, (turanNumber_eq_floor_iff hr).mp htn_eq⟩
        · have hr'_lt_r : r' < r := lt_of_le_of_ne hr'_le_r hrr'
          by_cases hr'n_eq : r' = n
          · have hnr : n ≤ r := hr'n_eq ▸ hr'_le_r
            have htop1 : turanGraph n r' = ⊤ := turanGraph_eq_top.mpr (Or.inr hr'n_eq.symm.le)
            have htop2 : turanGraph n r = ⊤ := turanGraph_eq_top.mpr (Or.inr hnr)
            let iso : G ≃g turanGraph n r :=
              ⟨e'.toEquiv, fun {a b} ↦ by
                have h1 : (turanGraph n r').Adj (e' a) (e' b) ↔ G.Adj a b := e'.map_rel_iff
                have h2 : (turanGraph n r').Adj (e' a) (e' b) ↔ e' a ≠ e' b := by
                  have h := congrFun₂ (congrArg SimpleGraph.Adj htop1) (e' a) (e' b)
                  simpa using h
                have h3 : (turanGraph n r).Adj (e' a) (e' b) ↔ e' a ≠ e' b := by
                  have h := congrFun₂ (congrArg SimpleGraph.Adj htop2) (e' a) (e' b)
                  simpa using h
                exact h3.trans (h2.symm.trans h1)⟩
            have htn_eq : turanNumber n r = n ^ 2 * (r - 1) / (2 * r) := by
              have hedge_t : #G.edgeFinset = turanNumber n r := by
                simpa [turanNumber] using iso.card_edgeFinset_eq
              omega
            exact ⟨⟨iso⟩, (turanNumber_eq_floor_iff hr).mp htn_eq⟩
          · have hr'_lt_n : r' < n := lt_of_le_of_ne hr'n hr'n_eq
            have hlt_tn := turanNumber_strictMono_of_lt hr'1 hr'_lt_r hr'_lt_n
            have hle_fl := turanNumber_le_floor_nat (n := n) hr
            have hedge_t : #G.edgeFinset = turanNumber n r' := by
              simpa [turanNumber] using e'.card_edgeFinset_eq
            omega
    · exfalso
      have hn5 : n = 5 := hX.card_eq
      have hedge7 : #G.edgeFinset = 7 := hX.card_edgeFinset_eq
      rcases hX with ⟨eX⟩
      let u₀ : V := eX.symm (Sum.inl 0)
      have hcu : vertexCliqueWeight G u₀ = 3 := by
        rw [← vertexCliqueWeight_congr eX u₀]
        simp [u₀, vertexCliqueWeight_paragliderGraph_inl]
      have hr_ge3 : 3 ≤ r := hcu ▸ vertexCliqueWeight_le_of_cliqueFree hcf u₀
      have h8_le : 8 ≤ 25 * (r - 1) / (2 * r) := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        omega
      rw [hn5] at heq
      norm_num at heq
      omega
    · exfalso
      have hn3 : n = 3 := hY.card_eq
      have hedge1 : #G.edgeFinset = 1 := hY.card_edgeFinset_eq
      rcases hY with ⟨eY⟩
      let u₀ : V := eY.symm 0
      have hcu : vertexCliqueWeight G u₀ = 2 := by
        rw [← vertexCliqueWeight_congr eY u₀]
        simp [u₀, vertexCliqueWeight_pathThreeComplGraph_zero]
      have hr_ge2 : 2 ≤ r := hcu ▸ vertexCliqueWeight_le_of_cliqueFree hcf u₀
      have h2_le : 2 ≤ 9 * (r - 1) / (2 * r) := by
        rw [Nat.le_div_iff_mul_le (by positivity)]
        omega
      rw [hn3] at heq
      norm_num at heq
      omega
  · rintro ⟨⟨e⟩, hp⟩
    have hFTG : IsFloorTuranGraph G := ⟨r, hr, ⟨e⟩, hp⟩
    have hExt := hloc_eq.mpr (Or.inl hFTG)
    by_cases hrn : r ≤ n
    · have hVLB_eq : vertexLocalizedBound G =
          ((n : ℝ) ^ 2 * ((r : ℝ) - 1)) / (2 * (r : ℝ)) := by
        rw [vertexLocalizedBound_congr e.symm, vertexLocalizedBound_turanGraph hr hrn]
      rw [hVLB_eq, floor_mul_sq_sub_one_div_two_mul_eq hr] at hExt
      exact_mod_cast hExt
    · have htn_eq : turanNumber n r = n ^ 2 * (r - 1) / (2 * r) :=
        (turanNumber_eq_floor_iff hr).mpr hp
      have hedge_t : #G.edgeFinset = turanNumber n r := by
        simpa [turanNumber] using e.card_edgeFinset_eq
      exact hedge_t.trans htn_eq

/-! ### 4. Non-Vacuity Checks on Concrete Intended-Domain Graphs -/

/-- Positive non-vacuity check: `turanGraph 5 3` is a non-complete, non-regular Turán graph
with `8` edges that attains equality in `vertex_localized_turan_theorem`. -/
theorem turanGraph_five_three_extremal_check :
    IsFloorTuranGraph (turanGraph 5 3) ∧
      ¬ IsRegularTuranGraph (turanGraph 5 3) ∧
      IsVertexLocalizedExtremal (turanGraph 5 3) ∧
      #(turanGraph 5 3).edgeFinset = 8 := by
  have hFTG : IsFloorTuranGraph (turanGraph 5 3) :=
    isFloorTuranGraph_of_iso_turanGraph (n := 5) (r := 3) Iso.refl ⟨by decide, by decide⟩
  have hnot_reg : ¬ IsRegularTuranGraph (turanGraph 5 3) := by
    rintro ⟨r, hr, hdvd, ⟨e⟩⟩
    have hr_cases : r = 1 ∨ r = 5 := by
      have hle : r ≤ 5 := Nat.le_of_dvd (by decide) hdvd
      have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · simp at hdvd
      · simp at hdvd
      · simp at hdvd
      · exact Or.inr rfl
    have hedge := e.card_edgeFinset_eq
    rw [Fintype.card_fin] at e hedge
    have h8 : #(turanGraph 5 3).edgeFinset = 8 := by decide
    rcases hr_cases with rfl | rfl
    · have h0 : #(turanGraph 5 1).edgeFinset = 0 := by decide
      omega
    · have h10 : #(turanGraph 5 5).edgeFinset = 10 := by decide
      omega
  have hExt : IsVertexLocalizedExtremal (turanGraph 5 3) :=
    (vertex_localized_turan_theorem (turanGraph 5 3)).2.mpr (Or.inl hFTG)
  exact ⟨hFTG, hnot_reg, hExt, by decide⟩

/-- Negative benchmark check: `pathGraph 4` has `3 < 4 = ⌊(4 / 2) ∑ 1/2⌋` edges and is not
vertex-localized extremal. -/
theorem pathGraph_four_not_extremal :
    #(pathGraph 4).edgeFinset = 3 ∧
      ¬ IsVertexLocalizedExtremal (pathGraph 4) := by
  have hedge : #(pathGraph 4).edgeFinset = 3 := by decide
  have hExt : ¬ IsVertexLocalizedExtremal (pathGraph 4) := by
    intro h
    rcases (vertex_localized_turan_theorem (pathGraph 4)).2.mp h with hFTG | hX | hY
    · obtain ⟨r, hr1, hr4, ⟨e⟩, -⟩ := isFloorTuranGraph_iff_exists_le.mp hFTG
      have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
      rw [hcard] at hr4 e
      have h4_le : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      have he_edges := e.card_edgeFinset_eq
      rw [hedge] at he_edges
      rcases h4_le with rfl | rfl | rfl | rfl
      · have h0 : #(turanGraph 4 1).edgeFinset = 0 := by decide
        omega
      · have h4 : #(turanGraph 4 2).edgeFinset = 4 := by decide
        omega
      · have h5 : #(turanGraph 4 3).edgeFinset = 5 := by decide
        omega
      · have h6 : #(turanGraph 4 4).edgeFinset = 6 := by decide
        omega
    · have h5 : Fintype.card (Fin 4) = 5 := hX.card_eq
      simp at h5
    · have h3 : Fintype.card (Fin 4) = 3 := hY.card_eq
      simp at h3
  exact ⟨hedge, hExt⟩

end Papers.arxiv_2504_02806
