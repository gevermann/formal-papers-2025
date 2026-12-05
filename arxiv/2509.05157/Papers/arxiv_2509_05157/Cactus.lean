module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.CactusDefs
public import Papers.arxiv_2509_05157.Sparsifier
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Dynamic Cactus Representation of All Minimum Cuts (`theorem:cactus`)

This module formalizes Section 5.1 of `main.tex`
(lines 119–134 and 573–591):

* **Three-case Kawarabayashi–Thorup cactus lifting** (`starCactus_represents`,
  `cactus_of_minDegree_zero`, `cactus_lift_of_nmcSparsifier`, `main.tex:583–586`): unconditionally
  lifts any cactus representation `(R, φ̂)` of an NMC sparsifier `Ĝ` of a simple graph `G`
  (minimum degree `δ ≥ 1`) to a cactus representation of all minimum cuts of `G` across all three
  cases (`λ < δ`, `δ < λ` / `|U| = 1`, and `λ = δ` with original-fiber enrichment), plus
  disconnected graphs (`δ = 0`) and single minimum-cut recovery (`single_minCut_of_nmcSparsifier`,
  `main.tex:589–590`).
* **Concrete 6-vertex witness** (`cactus_lift_G6_witness`): verifies the `λ = δ = 2` enrichment
  case on a 6-vertex simple graph where trivial and non-trivial minimum cuts coexist.
* **Theorem `theorem:cactus`** (`theorem_cactus`, `main.tex:123–133, 580–586`): combines
  `theorem_main` with any near-linear static cactus solver (`StaticCactusSolver`) across all three
  dynamic regimes (worst-case `n^{o(1)}`/`n^{1+o(1)}`, amortized `Õ(1)`/`Õ(n)`, and oblivious
  worst-case `Õ(1)`/`Õ(n)`).
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.WeightedCut Cslib.Probability Cslib.DataStructure

/-! ### Three-case Kawarabayashi–Thorup cactus lifting (`main.tex:583–590`) -/

section CactusLifting

/-- Star cactus representation for any simple graph with positive minimum cut whose minimum cuts
are all trivial (`main.tex:585`, Case `δ < λ` or `|U| = 1`): central hub `Unit` connected by
weight-`2` bridges to each degree-`δ` vertex. -/
theorem starCactus_represents {n δ : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hδ : 1 ≤ δ) (hδ_eq : G.minDegree = δ) (hmc_eq : minCut (adjWeight G) = δ)
    (htriv : ∀ S : Finset (Fin n), IsMinCut (adjWeight G) S → IsTrivialMinCut (adjWeight G) S) :
    let L := { v : Fin n // G.degree v = δ }
    let R_star := attachLeaves (fun _ _ : Unit => (0 : ℕ)) (fun _ : L => ())
    let φ_star : Fin n → Unit ⊕ L := fun v =>
      if h : G.degree v = δ then Sum.inr ⟨v, h⟩ else Sum.inl ()
    IsCactusRepresentation (adjWeight G) R_star φ_star := by
  intro L R_star φ_star
  have hGcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hL_nonempty : Nonempty L := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    exact ⟨⟨v, hv.symm.trans hδ_eq⟩⟩
  have hKL : 2 ≤ Fintype.card (Unit ⊕ L) := by
    rw [Fintype.card_sum, Fintype.card_unique]
    have h1 : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr hL_nonempty
    omega
  have hR_dkl : IsDKLCactus R_star := attachLeaves_isDKLCactus isDKLCactus_unit _
  have hpb_leaf : ∀ ℓ : L, pullbackCut φ_star {Sum.inr ℓ} = {ℓ.1} := by
    intro ℓ
    ext v
    simp only [mem_pullbackCut, Finset.mem_singleton, φ_star]
    split_ifs with hv
    · exact ⟨fun h => congrArg Subtype.val (Sum.inr.inj h), fun h => by subst h; rfl⟩
    · exact ⟨(fun h => nomatch h), fun h => absurd (h ▸ ℓ.2) hv⟩
  refine ⟨Or.inl ⟨by omega, hR_dkl⟩, ?_, ?_⟩
  · intro T' hT'
    have hiff := isMinCut_attachLeaves_iff isDKLCactus_unit (fun _ : L => ()) hKL T'
    dsimp only at hiff
    rw [hiff] at hT'
    rcases hT' with ⟨ℓ, rfl | rfl⟩ | ⟨hUnit, _⟩
    · rw [hpb_leaf ℓ]
      refine isMinCut_iff.mpr ⟨isNonTrivialCut_singleton hGcard ℓ.1, ?_⟩
      rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, ℓ.2, hmc_eq]
    · rw [pullbackCut_compl, hpb_leaf ℓ]
      have hsing : IsMinCut (adjWeight G) {ℓ.1} :=
        isMinCut_iff.mpr ⟨isNonTrivialCut_singleton hGcard ℓ.1, by
          rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, ℓ.2, hmc_eq]⟩
      have hsing' := isMinCut_iff.mp hsing
      exact isMinCut_iff.mpr ⟨isNonTrivialCut_compl hsing'.1,
        (cutWeight_compl (isMultigraph_adjWeight G) _).trans hsing'.2⟩
    · exfalso
      have hcard := (isNonTrivialCut_iff_card _).mp (isMinCut_iff.mp hUnit).1
      rw [Fintype.card_unique] at hcard
      omega
  · intro S hS
    rcases (isTrivialMinCut_iff.mp (htriv S hS)).2 with hS1 | hSc1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS1
      have hv : G.degree v = δ := by
        have hcw := (isMinCut_iff.mp hS).2
        rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, hmc_eq] at hcw
        exact hcw
      let ℓ : L := ⟨v, hv⟩
      refine ⟨{Sum.inr ℓ}, (isMinCut_attachLeaves_iff isDKLCactus_unit _ hKL _).mpr
        (Or.inl ⟨ℓ, Or.inl rfl⟩), hpb_leaf ℓ⟩
    · obtain ⟨v, hvc⟩ := Finset.card_eq_one.mp hSc1
      have hS_eq : S = Finset.univ \ {v} := by
        rw [← hvc]; ext x; simp
      have hv : G.degree v = δ := by
        have hcw := (isMinCut_iff.mp hS).2
        rw [hS_eq, cutWeight_compl (isMultigraph_adjWeight G),
          cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, hmc_eq] at hcw
        exact hcw
      let ℓ : L := ⟨v, hv⟩
      refine ⟨Finset.univ \ {Sum.inr ℓ},
        (isMinCut_attachLeaves_iff isDKLCactus_unit _ hKL _).mpr (Or.inl ⟨ℓ, Or.inr rfl⟩), ?_⟩
      rw [pullbackCut_compl, hpb_leaf ℓ, hS_eq]

/-- **Disconnected (`δ = 0`) cactus representation**: when `G` on `Fin n` (`n ≥ 2`) has an isolated
vertex (`G.minDegree = 0`), the edgeless graph on its connected components represents all minimum
cuts of `G` (every cut of weight `0`). -/
theorem cactus_of_minDegree_zero {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hδ0 : G.minDegree = 0) :
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : Fin n → K),
      IsCactusRepresentation (adjWeight G) R φ ∧ Fintype.card K ≤ n := by
  classical
  let K := Quotient (joinsSetoid id (G.edgeFinset : Set (Sym2 (Fin n))))
  let φ : Fin n → K := contractMap id (G.edgeFinset : Set (Sym2 (Fin n)))
  have hGcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  have hv₀_deg : G.degree v₀ = 0 := hv₀.symm.trans hδ0
  have hv₀_iso : ∀ w : Fin n, ¬G.Adj v₀ w := by
    intro w hadj
    have hmem : w ∈ G.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset G v₀ w).mpr hadj
    have hpos : 0 < G.degree v₀ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, hmem⟩
    omega
  have hmc0 : minCut (adjWeight G) = 0 := by
    have hle := minCut_le_cutWeight (adjWeight G) (isNonTrivialCut_singleton hGcard v₀)
    rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, hv₀_deg] at hle
    omega
  have hK2 : 2 ≤ Fintype.card K := by
    obtain ⟨v₁, hv₁_ne⟩ : ∃ v₁ : Fin n, v₁ ≠ v₀ := by
      obtain ⟨a, b, hab⟩ :=
        Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card (Fin n))
      by_cases h : a = v₀
      · exact ⟨b, fun heq => hab (h.trans heq.symm)⟩
      · exact ⟨a, h⟩
    have hφ_ne : φ v₀ ≠ φ v₁ := by
      intro heq
      have hj : Joins id (G.edgeFinset : Set (Sym2 (Fin n))) v₀ v₁ :=
        (contractMap_eq_iff id _).mp heq
      have hsame :
          ∀ a b, Joins id (G.edgeFinset : Set (Sym2 (Fin n))) a b → a = v₀ → b = v₀ := by
        intro a b hj'
        induction hj' with
        | refl => intro ha; exact ha
        | @tail x y _ hstep ih =>
          intro ha
          have hx : x = v₀ := ih ha
          obtain ⟨e, he, hxy⟩ := hstep
          have he' : s(x, y) ∈ G.edgeFinset := by
            have h1 : e = s(x, y) := hxy
            exact h1 ▸ Finset.mem_coe.mp he
          have hadj : G.Adj v₀ y := SimpleGraph.mem_edgeFinset.mp (hx ▸ he')
          exact absurd hadj (hv₀_iso y)
      exact hv₁_ne (hsame v₀ v₁ hj rfl)
    have hsub : ({φ v₀, φ v₁} : Finset K) ⊆ Finset.univ := Finset.subset_univ _
    calc 2 = ({φ v₀, φ v₁} : Finset K).card := (Finset.card_pair hφ_ne).symm
      _ ≤ Fintype.card K := Finset.card_le_card hsub
  have hK_le : Fintype.card K ≤ n := by
    have hle := Fintype.card_le_of_surjective φ (contractMap_surjective id _)
    rwa [Fintype.card_fin] at hle
  refine ⟨K, inferInstance, inferInstance, 0, φ, ⟨Or.inr ⟨hmc0, rfl, hK2⟩, ?_, ?_⟩, hK_le⟩
  · intro T hT
    have hTnt : IsNonTrivialCut T := (isMinCut_zero_iff hK2 T).mp hT
    refine isMinCut_iff.mpr ⟨isNonTrivialCut_pullbackCut (contractMap_surjective id _) hTnt, ?_⟩
    rw [hmc0, ← card_simpleEdgeCut_eq_cutWeight, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hadj, huv | huv⟩ := (mem_simpleEdgeCut_iff G).mp he
      · have hφeq : φ u = φ v := (contractMap_eq_iff id _).mpr
          (Joins.of_mem (Finset.mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr hadj)) rfl)
        exact huv.2 (by simpa [mem_pullbackCut, hφeq] using huv.1)
      · have hφeq : φ u = φ v := (contractMap_eq_iff id _).mpr
          (Joins.of_mem (Finset.mem_coe.mpr (SimpleGraph.mem_edgeFinset.mpr hadj)) rfl)
        exact huv.2 (by simpa [mem_pullbackCut, ← hφeq] using huv.1)
  · intro S hS
    obtain ⟨hS_nt, hS_cw⟩ := isMinCut_iff.mp hS
    have hzero : cutWeight (adjWeight G) S = 0 := hS_cw.trans hmc0
    have hno_cross : ∀ u v : Fin n, G.Adj u v → (u ∈ S ↔ v ∈ S) := by
      intro u v hadj
      have hcard0 : (simpleEdgeCut G S).card = 0 := by
        rw [card_simpleEdgeCut_eq_cutWeight]; exact hzero
      have hnot : s(u, v) ∉ simpleEdgeCut G S := by
        rw [Finset.card_eq_zero.mp hcard0]; exact Finset.notMem_empty _
      rw [mem_simpleEdgeCut_iff G] at hnot
      tauto
    let T : Finset K := S.image φ
    have hpb : pullbackCut φ T = S := by
      ext v
      simp only [mem_pullbackCut, T, Finset.mem_image]
      constructor
      · rintro ⟨u, huS, huv⟩
        have hj := (contractMap_eq_iff id _).mp huv
        clear huv
        induction hj with
        | refl => exact huS
        | @tail a b _ hstep ih =>
          obtain ⟨e, he, hab⟩ := hstep
          have he' : s(a, b) ∈ G.edgeFinset := by
            have h1 : e = s(a, b) := hab
            exact h1 ▸ Finset.mem_coe.mp he
          have hadj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
          exact (hno_cross a b hadj).mp ih
      · intro hvS; exact ⟨v, hvS, rfl⟩
    have hTnt : IsNonTrivialCut T := isNonTrivialCut_of_pullbackCut φ (hpb ▸ hS_nt)
    exact ⟨T, (isMinCut_zero_iff hK2 T).mpr hTnt, hpb⟩

/-- **Three-case Kawarabayashi–Thorup cactus lifting theorem (`main.tex:583–586`)**:
Given a simple graph `G` on `Fin n` (`n ≥ 2`, `G.minDegree = δ ≥ 1`) and any NMC sparsifier
`(π, Ĝ)` of `G` on `U`:
* If `|U| = 1` or `δ < minCut Ĝ`, the star cactus on `Unit ⊕ {v // G.degree v = δ}` represents all
  minimum cuts of `G` (with `≤ n + 1` nodes).
* If `|U| ≥ 2` and `(R, φ̂)` is a cactus representation of `Ĝ`:
  - when `minCut Ĝ < δ`, `(R, φ̂ ∘ π)` represents all minimum cuts of `G`;
  - when `minCut Ĝ = δ`, enriching `R` by attaching weight-`2` leaves for every degree-`δ` vertex
    whose **original** `(φ̂ ∘ π)`-fiber has size `> 1` yields a cactus representation `(R', φ')` of
    all minimum cuts of `G` with `|K'| ≤ |K| + n`. -/
theorem cactus_lift_of_nmcSparsifier {n δ : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hδ : 1 ≤ δ) (hδ_eq : G.minDegree = δ)
    {U : Type*} [Fintype U] [DecidableEq U]
    {π : Fin n → U} {W_hat : U → U → ℕ}
    (hnmc : IsNMCSparsifier (adjWeight G) π W_hat)
    (hrep : 2 ≤ Fintype.card U →
      ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ_hat : U → K),
        IsCactusRepresentation W_hat R φ_hat ∧ Fintype.card K ≤ 2 * Fintype.card U) :
    ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (R' : K' → K' → ℕ) (φ' : Fin n → K'),
      IsCactusRepresentation (adjWeight G) R' φ' ∧
      Fintype.card K' ≤ 2 * Fintype.card U + n + 1 := by
  classical
  have hGcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have hmcG_le_δ : minCut (adjWeight G) ≤ δ := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
    have hle := minCut_le_rowDeg hGcard (isMultigraph_adjWeight G) v₀
    rw [rowDeg_adjWeight, hv₀.symm.trans hδ_eq] at hle
    exact hle
  have htriv_ge_δ : ∀ S : Finset (Fin n), IsNonTrivialCut S →
      (S.card = 1 ∨ (Finset.univ \ S).card = 1) → δ ≤ cutWeight (adjWeight G) S := by
    intro S _ hside
    rcases hside with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight]
      exact hδ_eq ▸ G.minDegree_le_degree v
    · obtain ⟨v, hvc⟩ := Finset.card_eq_one.mp h2
      have hS_eq : S = Finset.univ \ {v} := by rw [← hvc]; ext x; simp
      rw [hS_eq, cutWeight_compl (isMultigraph_adjWeight G),
        cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight]
      exact hδ_eq ▸ G.minDegree_le_degree v
  by_cases hU2 : 2 ≤ Fintype.card U
  · have hmcG_le_hat : minCut (adjWeight G) ≤ minCut W_hat :=
      minCut_le_of_isContractionOf hU2 hnmc.isContraction
    obtain ⟨K, _, _, R, φ_hat, hcac, hK_card⟩ := hrep hU2
    rcases lt_trichotomy (minCut W_hat) δ with hlt | heq | hgt
    · -- Case 1: `λ' < δ`. Every min cut of `G` is non-trivial, so `(R, φ_hat ∘ π)` represents `G`.
      have hmc_eq : minCut (adjWeight G) = minCut W_hat := by
        apply le_antisymm hmcG_le_hat
        obtain ⟨S₀, hS₀_nt, hS₀_cw⟩ := exists_minCut_achiever hGcard (adjWeight G)
        have hS₀_min : IsMinCut (adjWeight G) S₀ := isMinCut_iff.mpr ⟨hS₀_nt, hS₀_cw⟩
        rcases isMinCut_iff_trivial_or_nonTrivial.mp hS₀_min with htriv | hnt
        · have hge := htriv_ge_δ S₀ hS₀_nt (isTrivialMinCut_iff.mp htriv).2
          omega
        · obtain ⟨B, hB_nt, _, hB_cw⟩ := hnmc.exists_cutWeight_eq hnt
          rw [← hS₀_cw, ← hB_cw]
          exact minCut_le_cutWeight W_hat hB_nt
      refine ⟨K, inferInstance, inferInstance, R, φ_hat ∘ π,
        ⟨hmc_eq.symm ▸ hcac.isCactus, ?_, ?_⟩, by omega⟩
      · intro T hT
        obtain ⟨hB_nt, hB_cw⟩ := isMinCut_iff.mp (hcac.pullback_isMinCut T hT)
        have hpb_eq : pullbackCut (φ_hat ∘ π) T = pullbackCut π (pullbackCut φ_hat T) := by
          ext v; simp [mem_pullbackCut]
        rw [hpb_eq]
        exact isMinCut_iff.mpr ⟨isNonTrivialCut_pullbackCut hnmc.isContraction.surj hB_nt,
          (cutWeight_pullbackCut hnmc.isContraction _).trans (hB_cw.trans hmc_eq.symm)⟩
      · intro S hS
        obtain ⟨hS_nt, hS_cw⟩ := isMinCut_iff.mp hS
        rcases isMinCut_iff_trivial_or_nonTrivial.mp hS with htriv | hnt
        · exfalso
          have hge := htriv_ge_δ S hS_nt (isTrivialMinCut_iff.mp htriv).2
          omega
        · obtain ⟨B, hB_nt, hB_pb, hB_cw⟩ := hnmc.exists_cutWeight_eq hnt
          have hB_min : IsMinCut W_hat B :=
            isMinCut_iff.mpr ⟨hB_nt, hB_cw.trans (hS_cw.trans hmc_eq)⟩
          obtain ⟨T, hT_min, hT_pb⟩ := hcac.surj_minCut B hB_min
          refine ⟨T, hT_min, ?_⟩
          ext v
          rw [mem_pullbackCut, Function.comp_apply, ← mem_pullbackCut (part := φ_hat), hT_pb,
            ← mem_pullbackCut (part := π), hB_pb]
    · -- Case 3: `λ' = δ`. Enrich `R` with weight-2 leaves for degree-`δ` vertices whose original
      -- `(φ_hat ∘ π)`-fiber has cardinality `> 1` (`main.tex:585`).
      have hmcG_eq : minCut (adjWeight G) = δ := by
        apply le_antisymm hmcG_le_δ
        obtain ⟨S₀, hS₀_nt, hS₀_cw⟩ := exists_minCut_achiever hGcard (adjWeight G)
        rcases isMinCut_iff_trivial_or_nonTrivial.mp
            (isMinCut_iff.mpr ⟨hS₀_nt, hS₀_cw⟩) with htriv | hnt
        · rw [← hS₀_cw]; exact htriv_ge_δ S₀ hS₀_nt (isTrivialMinCut_iff.mp htriv).2
        · obtain ⟨B, hB_nt, _, hB_cw⟩ := hnmc.exists_cutWeight_eq hnt
          rw [← hS₀_cw, ← hB_cw, ← heq]
          exact minCut_le_cutWeight W_hat hB_nt
      have hR_dkl : IsDKLCactus R := by
        rcases hcac.isCactus with ⟨_, hdkl⟩ | ⟨hmc0, _, _⟩
        · exact hdkl
        · omega
      let ψ : Fin n → K := φ_hat ∘ π
      let L := { v : Fin n // G.degree v = δ ∧ 1 < (Finset.univ.filter fun w => ψ w = ψ v).card }
      let attach : L → K := fun ℓ => ψ ℓ.1
      let R' := attachLeaves R attach
      let φ' : Fin n → K ⊕ L := fun v =>
        if h : G.degree v = δ ∧ 1 < (Finset.univ.filter fun w => ψ w = ψ v).card then
          Sum.inr ⟨v, h⟩
        else Sum.inl (ψ v)
      have hK_ge2 : 2 ≤ Fintype.card K := by
        obtain ⟨B₀, hB₀_nt, hB₀_cw⟩ := exists_minCut_achiever hU2 W_hat
        obtain ⟨T₀, hT₀_min, _⟩ := hcac.surj_minCut B₀ (isMinCut_iff.mpr ⟨hB₀_nt, hB₀_cw⟩)
        have := (isNonTrivialCut_iff_card T₀).mp (isMinCut_iff.mp hT₀_min).1
        omega
      have hKL : 2 ≤ Fintype.card (K ⊕ L) := by
        rw [Fintype.card_sum]; omega
      have hR'_dkl : IsDKLCactus R' := attachLeaves_isDKLCactus hR_dkl attach
      have hpb_leaf : ∀ ℓ : L, pullbackCut φ' {Sum.inr ℓ} = {ℓ.1} := by
        intro ℓ
        ext v
        simp only [mem_pullbackCut, Finset.mem_singleton, φ']
        split_ifs with hv
        · exact ⟨fun h => congrArg Subtype.val (Sum.inr.inj h), fun h => by subst h; rfl⟩
        · exact ⟨(fun h => nomatch h), fun h => absurd (h ▸ ℓ.2) hv⟩
      have hcard_K' : Fintype.card (K ⊕ L) ≤ 2 * Fintype.card U + n + 1 := by
        rw [Fintype.card_sum]
        have hL_le : Fintype.card L ≤ n := by
          calc Fintype.card L ≤ Fintype.card (Fin n) := Fintype.card_subtype_le _
            _ = n := Fintype.card_fin n
        omega
      refine ⟨K ⊕ L, inferInstance, inferInstance, R', φ',
        ⟨Or.inl ⟨by omega, hR'_dkl⟩, ?_, ?_⟩, hcard_K'⟩
      · intro T' hT'
        have hiff := isMinCut_attachLeaves_iff hR_dkl attach hKL T'
        dsimp only at hiff
        rw [hiff] at hT'
        rcases hT' with ⟨ℓ, rfl | rfl⟩ | ⟨hTmin, hmatch⟩
        · rw [hpb_leaf ℓ]
          refine isMinCut_iff.mpr ⟨isNonTrivialCut_singleton hGcard ℓ.1, ?_⟩
          rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, ℓ.2.1, hmcG_eq]
        · rw [pullbackCut_compl, hpb_leaf ℓ]
          have hsing : IsMinCut (adjWeight G) {ℓ.1} :=
            isMinCut_iff.mpr ⟨isNonTrivialCut_singleton hGcard ℓ.1, by
              rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, ℓ.2.1, hmcG_eq]⟩
          have hsing' := isMinCut_iff.mp hsing
          exact isMinCut_iff.mpr ⟨isNonTrivialCut_compl hsing'.1,
            (cutWeight_compl (isMultigraph_adjWeight G) _).trans hsing'.2⟩
        · let T : Finset K := Finset.univ.filter fun x => Sum.inl x ∈ T'
          have hpb_eq : pullbackCut φ' T' = pullbackCut π (pullbackCut φ_hat T) := by
            ext v
            simp only [mem_pullbackCut, T, Finset.mem_filter, Finset.mem_univ, true_and, φ']
            split_ifs with hv
            · exact hmatch ⟨v, hv⟩
            · rfl
          rw [hpb_eq]
          obtain ⟨hB_nt, hB_cw⟩ := isMinCut_iff.mp (hcac.pullback_isMinCut T hTmin)
          exact isMinCut_iff.mpr ⟨isNonTrivialCut_pullbackCut hnmc.isContraction.surj hB_nt,
            (cutWeight_pullbackCut hnmc.isContraction _).trans
              (hB_cw.trans (heq.trans hmcG_eq.symm))⟩
      · intro S hS
        obtain ⟨_, hS_cw⟩ := isMinCut_iff.mp hS
        have hlift_T : ∀ T : Finset K, IsMinCut R T → pullbackCut ψ T = S →
            ∃ T' : Finset (K ⊕ L), IsMinCut R' T' ∧ pullbackCut φ' T' = S := by
          intro T hTmin hTpb
          let T' : Finset (K ⊕ L) := Finset.univ.filter fun z =>
            match z with
            | Sum.inl x => x ∈ T
            | Sum.inr ℓ => ψ ℓ.1 ∈ T
          have hT_eq : (Finset.univ.filter fun x : K => Sum.inl x ∈ T') = T := by
            ext x; simp [T']
          have hmatch : ∀ ℓ : L, Sum.inr ℓ ∈ T' ↔ Sum.inl (attach ℓ) ∈ T' := fun ℓ => by
            simp [T', attach]
          refine ⟨T', (isMinCut_attachLeaves_iff hR_dkl attach hKL T').mpr
            (Or.inr ⟨hT_eq.symm ▸ hTmin, hmatch⟩), ?_⟩
          rw [← hTpb]
          ext v
          simp only [mem_pullbackCut, φ', T', Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs <;> rfl
        rcases isMinCut_iff_trivial_or_nonTrivial.mp hS with htriv | hnt
        · rcases (isTrivialMinCut_iff.mp htriv).2 with hS1 | hSc1
          · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS1
            have hv_deg : G.degree v = δ := by
              have hcw := hS_cw
              rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, hmcG_eq] at hcw
              exact hcw
            by_cases hfib : 1 < (Finset.univ.filter fun w => ψ w = ψ v).card
            · let ℓ : L := ⟨v, hv_deg, hfib⟩
              exact ⟨{Sum.inr ℓ}, (isMinCut_attachLeaves_iff hR_dkl attach hKL _).mpr
                (Or.inl ⟨ℓ, Or.inl rfl⟩), hpb_leaf ℓ⟩
            · have hfib_eq : ∀ w : Fin n, ψ w = ψ v → w = v := by
                intro w hw
                by_contra hne
                have hsub :
                    ({w, v} : Finset (Fin n)) ⊆ Finset.univ.filter fun u => ψ u = ψ v := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
                  · rw [Finset.mem_singleton.mp hu']
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
                have h2 : 2 ≤ (Finset.univ.filter fun u => ψ u = ψ v).card := by
                  calc 2 = ({w, v} : Finset (Fin n)).card := (Finset.card_pair hne).symm
                    _ ≤ _ := Finset.card_le_card hsub
                omega
              have hpb_π : pullbackCut π {π v} = {v} := by
                ext w
                simp only [mem_pullbackCut, Finset.mem_singleton]
                exact ⟨fun h => hfib_eq w (congrArg φ_hat h), fun h => h ▸ rfl⟩
              have hB_min : IsMinCut W_hat {π v} :=
                isMinCut_iff.mpr ⟨isNonTrivialCut_singleton hU2 (π v), by
                  rw [← cutWeight_pullbackCut hnmc.isContraction {π v}, hpb_π,
                    cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, hv_deg, heq]⟩
              obtain ⟨T, hT_min, hT_pb⟩ := hcac.surj_minCut {π v} hB_min
              refine hlift_T T hT_min ?_
              ext w
              rw [mem_pullbackCut, show ψ w = φ_hat (π w) from rfl,
                ← mem_pullbackCut (part := φ_hat), hT_pb, ← mem_pullbackCut (part := π), hpb_π]
          · obtain ⟨v, hvc⟩ := Finset.card_eq_one.mp hSc1
            have hS_eq : S = Finset.univ \ {v} := by rw [← hvc]; ext x; simp
            have hv_deg : G.degree v = δ := by
              have hcw := hS_cw
              rw [hS_eq, cutWeight_compl (isMultigraph_adjWeight G),
                cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, hmcG_eq] at hcw
              exact hcw
            by_cases hfib : 1 < (Finset.univ.filter fun w => ψ w = ψ v).card
            · let ℓ : L := ⟨v, hv_deg, hfib⟩
              refine ⟨Finset.univ \ {Sum.inr ℓ},
                (isMinCut_attachLeaves_iff hR_dkl attach hKL _).mpr (Or.inl ⟨ℓ, Or.inr rfl⟩), ?_⟩
              rw [pullbackCut_compl, hpb_leaf ℓ, hS_eq]
            · have hfib_eq : ∀ w : Fin n, ψ w = ψ v → w = v := by
                intro w hw
                by_contra hne
                have hsub :
                    ({w, v} : Finset (Fin n)) ⊆ Finset.univ.filter fun u => ψ u = ψ v := by
                  intro u hu
                  rcases Finset.mem_insert.mp hu with rfl | hu'
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
                  · rw [Finset.mem_singleton.mp hu']
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
                have h2 : 2 ≤ (Finset.univ.filter fun u => ψ u = ψ v).card := by
                  calc 2 = ({w, v} : Finset (Fin n)).card := (Finset.card_pair hne).symm
                    _ ≤ _ := Finset.card_le_card hsub
                omega
              have hpb_π : pullbackCut π (Finset.univ \ {π v}) = Finset.univ \ {v} := by
                rw [pullbackCut_compl]
                congr 1
                ext w
                simp only [mem_pullbackCut, Finset.mem_singleton]
                exact ⟨fun h => hfib_eq w (congrArg φ_hat h), fun h => h ▸ rfl⟩
              have hB_min : IsMinCut W_hat (Finset.univ \ {π v}) :=
                isMinCut_iff.mpr ⟨isNonTrivialCut_compl (isNonTrivialCut_singleton hU2 (π v)), by
                  rw [← cutWeight_pullbackCut hnmc.isContraction _, hpb_π,
                    cutWeight_compl (isMultigraph_adjWeight G),
                    cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, hv_deg, heq]⟩
              obtain ⟨T, hT_min, hT_pb⟩ := hcac.surj_minCut _ hB_min
              refine hlift_T T hT_min ?_
              rw [hS_eq]
              ext w
              rw [mem_pullbackCut, show ψ w = φ_hat (π w) from rfl,
                ← mem_pullbackCut (part := φ_hat), hT_pb, ← mem_pullbackCut (part := π), hpb_π]
        · obtain ⟨B, hB_nt, hB_pb, hB_cw⟩ := hnmc.exists_cutWeight_eq hnt
          have hB_min : IsMinCut W_hat B :=
            isMinCut_iff.mpr ⟨hB_nt, hB_cw.trans (hS_cw.trans (hmcG_eq.trans heq.symm))⟩
          obtain ⟨T, hT_min, hT_pb⟩ := hcac.surj_minCut B hB_min
          refine hlift_T T hT_min ?_
          ext w
          rw [mem_pullbackCut, show ψ w = φ_hat (π w) from rfl,
            ← mem_pullbackCut (part := φ_hat), hT_pb, ← mem_pullbackCut (part := π), hB_pb]
    · -- Case 2: `δ < λ'`. All minimum cuts of `G` are trivial -> star cactus.
      have hmcG_eq : minCut (adjWeight G) = δ := by
        apply le_antisymm hmcG_le_δ
        obtain ⟨S₀, hS₀_nt, hS₀_cw⟩ := exists_minCut_achiever hGcard (adjWeight G)
        rcases isMinCut_iff_trivial_or_nonTrivial.mp
            (isMinCut_iff.mpr ⟨hS₀_nt, hS₀_cw⟩) with htriv | hnt
        · rw [← hS₀_cw]; exact htriv_ge_δ S₀ hS₀_nt (isTrivialMinCut_iff.mp htriv).2
        · obtain ⟨B, hB_nt, _, hB_cw⟩ := hnmc.exists_cutWeight_eq hnt
          have := minCut_le_cutWeight W_hat hB_nt
          omega
      have htriv_all : ∀ S, IsMinCut (adjWeight G) S → IsTrivialMinCut (adjWeight G) S := by
        intro S hS
        rcases isMinCut_iff_trivial_or_nonTrivial.mp hS with htriv | hnt
        · exact htriv
        · exfalso
          obtain ⟨B, hB_nt, _, hB_cw⟩ := hnmc.exists_cutWeight_eq hnt
          have := minCut_le_cutWeight W_hat hB_nt
          have := (isMinCut_iff.mp hS).2
          omega
      let L := { v : Fin n // G.degree v = δ }
      refine ⟨Unit ⊕ L, inferInstance, inferInstance, _, _,
        starCactus_represents hn hδ hδ_eq hmcG_eq htriv_all, ?_⟩
      rw [Fintype.card_sum, Fintype.card_unique]
      have hL_le : Fintype.card L ≤ n :=
        (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
      omega
  · -- `|U| = 1`: `Ĝ` has no proper cuts, so `G` has no non-trivial minimum cuts -> star cactus.
    have htriv_all : ∀ S, IsMinCut (adjWeight G) S → IsTrivialMinCut (adjWeight G) S := by
      intro S hS
      rcases isMinCut_iff_trivial_or_nonTrivial.mp hS with htriv | hnt
      · exact htriv
      · exfalso
        obtain ⟨B, hB_nt, _, _⟩ := hnmc.exists_cutWeight_eq hnt
        have := (isNonTrivialCut_iff_card B).mp hB_nt
        omega
    have hmcG_eq : minCut (adjWeight G) = δ := by
      apply le_antisymm hmcG_le_δ
      obtain ⟨S₀, hS₀_nt, hS₀_cw⟩ := exists_minCut_achiever hGcard (adjWeight G)
      rw [← hS₀_cw]
      exact htriv_ge_δ S₀ hS₀_nt
        (isTrivialMinCut_iff.mp (htriv_all S₀ (isMinCut_iff.mpr ⟨hS₀_nt, hS₀_cw⟩))).2
    let L := { v : Fin n // G.degree v = δ }
    refine ⟨Unit ⊕ L, inferInstance, inferInstance, _, _,
      starCactus_represents hn hδ hδ_eq hmcG_eq htriv_all, ?_⟩
    rw [Fintype.card_sum, Fintype.card_unique]
    have hL_le : Fintype.card L ≤ n :=
      (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
    omega

/-- **Single minimum cut recovery (`main.tex:589–590`)**:
Given an NMC sparsifier `(π, Ĝ)` of a simple graph `G` (`n ≥ 2`, `G.minDegree = δ`) and a minimum
cut `C` of `Ĝ` (when `|U| ≥ 2`): if `cutWeight Ĝ C ≤ δ`, then `pullbackCut π C` is a minimum cut
of `G`; otherwise `{v₀}` for any minimum-degree vertex `v₀` is a minimum cut of `G`. -/
theorem single_minCut_of_nmcSparsifier {n δ : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hδ_eq : G.minDegree = δ)
    {U : Type*} [Fintype U] [DecidableEq U] (hU2 : 2 ≤ Fintype.card U)
    {π : Fin n → U} {W_hat : U → U → ℕ}
    (hnmc : IsNMCSparsifier (adjWeight G) π W_hat)
    {C : Finset U} (hC : IsMinCut W_hat C)
    {v₀ : Fin n} (hv₀ : G.degree v₀ = δ) :
    IsMinCut (adjWeight G) (if cutWeight W_hat C ≤ δ then pullbackCut π C else {v₀}) := by
  have hGcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn
  have htriv_ge : ∀ S : Finset (Fin n), IsNonTrivialCut S →
      (S.card = 1 ∨ (Finset.univ \ S).card = 1) → δ ≤ cutWeight (adjWeight G) S := by
    intro S _ hside
    rcases hside with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight]
      exact hδ_eq ▸ G.minDegree_le_degree v
    · obtain ⟨v, hvc⟩ := Finset.card_eq_one.mp h2
      have hS_eq : S = Finset.univ \ {v} := by rw [← hvc]; ext x; simp
      rw [hS_eq, cutWeight_compl (isMultigraph_adjWeight G),
        cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight]
      exact hδ_eq ▸ G.minDegree_le_degree v
  have hmcG_le_δ : minCut (adjWeight G) ≤ δ := by
    have hle := minCut_le_rowDeg hGcard (isMultigraph_adjWeight G) v₀
    rw [rowDeg_adjWeight, hv₀] at hle
    exact hle
  have hmcG_le_hat : minCut (adjWeight G) ≤ minCut W_hat :=
    minCut_le_of_isContractionOf hU2 hnmc.isContraction
  have hmcG_eq_min : minCut (adjWeight G) = min (minCut W_hat) δ := by
    apply le_antisymm (le_min hmcG_le_hat hmcG_le_δ)
    obtain ⟨S₀, hS₀_nt, hS₀_cw⟩ := exists_minCut_achiever hGcard (adjWeight G)
    rcases isMinCut_iff_trivial_or_nonTrivial.mp
        (isMinCut_iff.mpr ⟨hS₀_nt, hS₀_cw⟩) with htriv | hnt
    · rw [← hS₀_cw]
      exact (min_le_right _ _).trans (htriv_ge S₀ hS₀_nt (isTrivialMinCut_iff.mp htriv).2)
    · obtain ⟨B, hB_nt, _, hB_cw⟩ := hnmc.exists_cutWeight_eq hnt
      rw [← hS₀_cw, ← hB_cw]
      exact (min_le_left _ _).trans (minCut_le_cutWeight W_hat hB_nt)
  obtain ⟨hC_nt, hC_cw⟩ := isMinCut_iff.mp hC
  split_ifs with hle
  · refine isMinCut_iff.mpr ⟨isNonTrivialCut_pullbackCut hnmc.isContraction.surj hC_nt, ?_⟩
    rw [cutWeight_pullbackCut hnmc.isContraction C, hC_cw, hmcG_eq_min,
      min_eq_left (hC_cw ▸ hle)]
  · refine isMinCut_iff.mpr ⟨isNonTrivialCut_singleton hGcard v₀, ?_⟩
    rw [cutWeight_singleton (isMultigraph_adjWeight G), rowDeg_adjWeight, hv₀, hmcG_eq_min,
      min_eq_right (by omega)]

/-- Concrete 6-vertex simple graph `G₆` witnessing Case 3 (`λ' = δ = 2`) of
`cactus_lift_of_nmcSparsifier`: a 4-cycle on `{2, 3, 4, 5}` with degree-`2` vertices `0` (adjacent
to `2, 3`) and `1` (adjacent to `4, 5`), having both trivial min-cuts (`{0}`, `{1}`) and a
non-trivial min-cut (`{0, 2, 3}`). -/
private def witnessG6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (v = 1 ∧ (u = 4 ∨ u = 5)) ∨
    (u = 2 ∧ (v = 3 ∨ v = 5)) ∨ (v = 2 ∧ (u = 3 ∨ u = 5)) ∨
    (u = 4 ∧ (v = 3 ∨ v = 5)) ∨ (v = 4 ∧ (u = 3 ∨ u = 5))
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

private instance instDecidableRelWitnessG6 : DecidableRel witnessG6.Adj := fun u v => by
  unfold witnessG6; dsimp; infer_instance

/-- Concrete witness for `cactus_lift_of_nmcSparsifier` in the `λ' = δ = 2` enrichment case:
there exists a 6-vertex simple graph `G` with `G.minDegree = 2` admitting a 2-vertex NMC sparsifier
`Ĝ` (`W_hat 0 1 = 2`, `minCut Ĝ = 2 = G.minDegree`), and `cactus_lift_of_nmcSparsifier` lifts its
2-node bridge cactus to a genuine cactus representation of all minimum cuts of `G` (including
both trivial min-cuts `{0}`, `{1}` and the non-trivial min-cut `{0, 2, 3}`). -/
theorem cactus_lift_G6_witness :
    ∃ (G : SimpleGraph (Fin 6)) (_ : DecidableRel G.Adj)
      (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (R' : K' → K' → ℕ) (φ' : Fin 6 → K'),
      G.minDegree = 2 ∧
      IsCactusRepresentation (adjWeight G) R' φ' ∧
      Fintype.card K' ≤ 11 := by
  let π : Fin 6 → Fin 2 := fun v => if v.val = 0 ∨ v.val = 2 ∨ v.val = 3 then 0 else 1
  let W_hat : Fin 2 → Fin 2 → ℕ := fun a b => if a = b then 0 else 2
  have hadjW : adjWeight witnessG6 = fun u v => if witnessG6.Adj u v then 1 else 0 := by
    funext u v
    by_cases h : witnessG6.Adj u v
    · simp only [h, ↓reduceIte]; exact adjWeight_of_adj h
    · simp only [h, ↓reduceIte]; exact adjWeight_of_not_adj h
  have hδ_eq : witnessG6.minDegree = 2 := by
    apply le_antisymm
    · have h0 : witnessG6.degree 0 = 2 := by decide
      exact h0 ▸ witnessG6.minDegree_le_degree 0
    · obtain ⟨v, hv⟩ := witnessG6.exists_minimal_degree_vertex
      rw [hv]
      fin_cases v <;> decide
  have hcon : IsContractionOf (adjWeight witnessG6) π W_hat := by
    refine ⟨fun b => ?_, ⟨fun a b => by fin_cases a <;> fin_cases b <;> rfl,
      fun a => by fin_cases a <;> rfl⟩, fun a b hab => ?_⟩
    · fin_cases b
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rw [hadjW]
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hmcG : minCut (adjWeight witnessG6) = 2 := by
    have h6 : 2 ≤ Fintype.card (Fin 6) := by decide
    apply le_antisymm
    · have h0 : cutWeight (adjWeight witnessG6) {0} = 2 := by rw [hadjW]; decide
      exact h0 ▸ minCut_le_cutWeight (adjWeight witnessG6) (isNonTrivialCut_singleton h6 0)
    · rw [le_minCut_iff h6]
      intro S hS
      rw [hadjW]
      have hcheck : ∀ T : Finset (Fin 6), T.Nonempty → T ≠ Finset.univ →
          2 ≤ cutWeight (fun u v => if witnessG6.Adj u v then 1 else 0) T := by decide
      exact hcheck S hS.1 hS.2
  have hnmc : IsNMCSparsifier (adjWeight witnessG6) π W_hat := by
    refine ⟨hcon, fun S hS => ?_⟩
    obtain ⟨hS_vc, hS_cw⟩ := isNonTrivialMinCut_iff.mp hS
    obtain ⟨hS_c1, hS_c2⟩ := isNonTrivialVertexCut_iff.mp hS_vc
    have hcw : cutWeight (fun u v => if witnessG6.Adj u v then 1 else 0) S = 2 := by
      rw [← hadjW]; exact hS_cw.trans hmcG
    have hS_eq : S = {0, 2, 3} ∨ S = {1, 4, 5} := by
      have hall : ∀ T : Finset (Fin 6), 2 ≤ T.card → 2 ≤ (Finset.univ \ T).card →
          cutWeight (fun u v => if witnessG6.Adj u v then 1 else 0) T = 2 →
          T = {0, 2, 3} ∨ T = {1, 4, 5} := by decide
      exact hall S hS_c1 hS_c2 hcw
    rcases hS_eq with rfl | rfl
    · exact ⟨{0}, by decide⟩
    · exact ⟨{1}, by decide⟩
  have hR_dkl : IsDKLCactus W_hat := by
    have hm : IsMultigraph W_hat := hcon.multigraph
    refine ⟨hm, fun a b => by fin_cases a <;> fin_cases b <;> decide, ?_, ?_, ?_⟩
    · refine SimpleGraph.Connected.mk fun a b => ?_
      fin_cases a <;> fin_cases b
      · exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable ((underlyingGraph_adj_iff hm 0 1).mpr (by decide))
      · exact SimpleGraph.Adj.reachable ((underlyingGraph_adj_iff hm 1 0).mpr (by decide))
      · exact SimpleGraph.Reachable.refl 1
    · intro a b hab
      rw [SimpleGraph.isBridge_iff]
      intro ⟨p⟩
      cases p with
      | nil => fin_cases a <;> simp [W_hat] at hab
      | @cons _ c _ hstep _ =>
        rw [SimpleGraph.deleteEdges_adj] at hstep
        have hpos := (underlyingGraph_adj_iff hm a c).mp hstep.1
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [W_hat] at hab hpos
        all_goals exact hstep.2 (by simp)
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp [W_hat] at hab
  have hmc_hat : minCut W_hat = 2 := hR_dkl.minCut_eq_two (by decide)
  have hrep_hat : IsCactusRepresentation W_hat W_hat id :=
    ⟨Or.inl ⟨by omega, hR_dkl⟩, fun T hT => by simpa [pullbackCut] using hT,
      fun S hS => ⟨S, hS, by ext x; simp [mem_pullbackCut]⟩⟩
  obtain ⟨K', _, _, R', φ', hcac', hcard'⟩ :=
    cactus_lift_of_nmcSparsifier (n := 6) (δ := 2) (by omega) (by omega) hδ_eq hnmc
      (fun _ => ⟨Fin 2, inferInstance, inferInstance, W_hat, id, hrep_hat, by decide⟩)
  exact ⟨witnessG6, inferInstance, K', inferInstance, inferInstance, R', φ', hδ_eq, hcac',
    by simpa using hcard'⟩

end CactusLifting

/-! ### Dynamic Cactus Theorem (`theorem:cactus`, `main.tex:123–133, 580–586`) -/

section DynamicCactus

/-- Typed family of static cactus-representation algorithms (such as Karger–Panigrahi SODA 2009,
Lo–Schmidt–Thorup DAM 2021, or He–Huang–Saranurak SODA 2024) computing a cactus representation of
any finite multigraph `(U, W)` (`|U| ≥ 2`) with `m` edges in time `T_fac m * (m + 1)` (`Õ(m)`). -/
structure StaticCactusSolver (T_fac : ℕ → ℕ) where
  /-- Given a multigraph `W` on `U` (`|U| ≥ 2`, `m = totalDoubledWeight W / 2`), produces a cactus
  representation `(R, φ)` of `W` on `≤ 2 * |U|` nodes in `≤ T_fac m * (m + 1)` steps. -/
  solve : ∀ {U : Type} [Fintype U] [DecidableEq U] (W : U → U → ℕ),
    IsMultigraph W → 2 ≤ Fintype.card U →
    ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (R : K → K → ℕ) (φ : U → K) (cost : ℕ),
      IsCactusRepresentation W R φ ∧
      Fintype.card K ≤ 2 * Fintype.card U ∧
      cost ≤ T_fac (totalDoubledWeight W / 2) * (totalDoubledWeight W / 2 + 1)

/-- Query-correctness predicate for a worst-case fully dynamic cactus representation data structure
(`theorem:cactus`): at every reachable state `c_cur` representing a simple graph `G` (`n ≥ 2`),
w.h.p. (`≥ 1 - 1 / n ^ c`) a query outputs a cactus representation `(R', φ')` of all minimum cuts
of `G` with `O(n)` nodes in cost `≤ Q_budget`, restoring the dynamic state. -/
def SupportsCactusQueryWorstCase {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c Q_budget : ℕ) : Prop :=
  ∀ {G : DynamicGraphState n} {c_cur : C},
    R.rep G c_cur →
    (G.toSimpleGraph.minDegree = 0 →
      ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (R' : K' → K' → ℕ)
        (φ' : Fin n → K') (cost : ℕ),
        IsCactusRepresentation (adjWeight G.toSimpleGraph) R' φ' ∧
        Fintype.card K' ≤ n ∧ cost ≤ Q_budget) ∧
    (∀ {δ : ℕ} (hδ : 1 ≤ δ) (hδ_eq : G.toSimpleGraph.minDegree = δ),
      let hmin : ∀ v : Fin n, δ ≤ G.toSimpleGraph.degree v :=
        fun v => hδ_eq ▸ G.toSimpleGraph.minDegree_le_degree v
      (PMF.iid (twoOutPMF G.toSimpleGraph hδ hmin)
          (votingNumSamples n c)).toOuterMeasure
          {ω | ¬VotingSparsifierGood G.toSimpleGraph δ c ω} ≤
        (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
      (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G.toSimpleGraph,
        VotingSparsifierGood G.toSimpleGraph δ c ω →
        ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (R' : K' → K' → ℕ)
          (φ' : Fin n → K') (c' : C) (cost : ℕ),
          R.rep G c' ∧
          IsCactusRepresentation (adjWeight G.toSimpleGraph) R' φ' ∧
          Fintype.card K' ≤ 3 * n + 1 ∧
          cost ≤ Q_budget))

/-- Amortized counterpart of `SupportsCactusQueryWorstCase`. -/
def SupportsCactusQueryAmortized {n : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec)
    (Φ : DynamicGraphState n → C → ℕ) (c Q_budget : ℕ) : Prop :=
  ∀ {G : DynamicGraphState n} {c_cur : C},
    R.rep G c_cur →
    (G.toSimpleGraph.minDegree = 0 →
      ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (R' : K' → K' → ℕ)
        (φ' : Fin n → K') (cost : ℕ),
        IsCactusRepresentation (adjWeight G.toSimpleGraph) R' φ' ∧
        Fintype.card K' ≤ n ∧ cost + Φ G c_cur ≤ Q_budget + Φ G c_cur) ∧
    (∀ {δ : ℕ} (hδ : 1 ≤ δ) (hδ_eq : G.toSimpleGraph.minDegree = δ),
      let hmin : ∀ v : Fin n, δ ≤ G.toSimpleGraph.degree v :=
        fun v => hδ_eq ▸ G.toSimpleGraph.minDegree_le_degree v
      (PMF.iid (twoOutPMF G.toSimpleGraph hδ hmin)
          (votingNumSamples n c)).toOuterMeasure
          {ω | ¬VotingSparsifierGood G.toSimpleGraph δ c ω} ≤
        (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) ∧
      (∀ ω : Fin (votingNumSamples n c) → TwoOutChoice G.toSimpleGraph,
        VotingSparsifierGood G.toSimpleGraph δ c ω →
        ∃ (K' : Type) (_ : Fintype K') (_ : DecidableEq K') (R' : K' → K' → ℕ)
          (φ' : Fin n → K') (c' : C) (cost : ℕ),
          R.rep G c' ∧
          IsCactusRepresentation (adjWeight G.toSimpleGraph) R' φ' ∧
          Fintype.card K' ≤ 3 * n + 1 ∧
          cost + Φ G c' ≤ Q_budget + Φ G c_cur))

/-- The multigraph edge count `totalDoubledWeight W / 2` of a contracted graph is at most the
number of preserved edges. -/
theorem totalDoubledWeight_contracted_le_card {n : ℕ}
    {E_all : Finset (Sym2 (Fin n))} {E_con : Set (Sym2 (Fin n))}
    [Fintype (Quotient (joinsSetoid id E_con))]
    [DecidableEq (Quotient (joinsSetoid id E_con))] :
    totalDoubledWeight (contractedWeight id E_all E_con) / 2 ≤
      (preservedEdges id E_all E_con).card := by
  rw [totalDoubledWeight_contractedWeight]
  omega

/-- **Theorem `theorem:cactus` (`main.tex`, lines 123–133 and
580–586)**:
For any fully dynamic simple graph on `Fin n` (`n ≥ 2`), given polylogarithmic Sleator–Tarjan and
Euler-tour tree families (`T_ST`, `T_ET`) and any near-linear static cactus solver
(`StaticCactusSolver T_cac` with `IsPolyLog T_cac`, e.g. Karger–Panigrahi SODA 2009), the dynamic
NMC sparsifier data structure answers queries for a cactus representation of **all** minimum cuts
of `G` w.h.p. (`≥ 1 - 1 / n ^ c`) across all three regimes:
1. Worst-case `n^{o(1)}` (`IsSubPoly`) update and `n^{1+o(1)}` query (adaptive adversary);
2. Amortized `Õ(1)` (`IsPolyLog`) update and `Õ(n)` query (adaptive adversary, native `Amortized`);
3. Worst-case `Õ(1)` (`IsPolyLog`) update and `Õ(n)` query (oblivious adversary). -/
theorem theorem_cactus {U_Tree T_cac : ℕ → ℕ}
    (hTreeLog : IsPolyLog U_Tree) (hCacLog : IsPolyLog T_cac)
    (T_ST : DynamicTreeFamily U_Tree) (T_ET : EulerTourFamily U_Tree)
    (S_cac : StaticCactusSolver T_cac) {c : ℕ} (hc : 1 ≤ c) :
    -- (1) Worst-case `n^{o(1)}` update and `n^{1+o(1)}` query
    (∀ {U_MSF : ℕ → ℕ}, IsSubPoly U_MSF → DynamicMSFWorstCaseFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsSubPoly U_upd ∧ IsSubPoly Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Bound R w (fun _ _ => U_upd n) ∧
            SupportsCactusQueryWorstCase R c (Q_fac n * n)) ∧
    -- (2) Amortized `Õ(1)` update and `Õ(n)` query
    (∀ {U_MSF : ℕ → ℕ}, IsPolyLog U_MSF → DynamicMSFAmortizedFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsPolyLog U_upd ∧ IsPolyLog Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ)
            (Φ : DynamicGraphState n → C → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Φ (DynamicGraphState.empty n) c₀ = 0 ∧
            Amortized R w Φ (fun _ _ => U_upd n) ∧
            SupportsCactusQueryAmortized R Φ c (Q_fac n * n)) ∧
    -- (3) Worst-case `Õ(1)` update and `Õ(n)` query
    (∀ {U_MSF : ℕ → ℕ}, IsPolyLog U_MSF → DynamicMSFWorstCaseFamily U_MSF →
      ∃ U_upd Q_fac : ℕ → ℕ, IsPolyLog U_upd ∧ IsPolyLog Q_fac ∧
        ∀ {n : ℕ}, 2 ≤ n →
          ∃ (C τ : Type) (exec : Execution (dynamicGraphSpec n) C τ)
            (R : StateTransitionImpl (dynamicGraphSpec n) exec) (c₀ : C) (w : τ → ℕ),
            R.rep (DynamicGraphState.empty n) c₀ ∧
            Bound R w (fun _ _ => U_upd n) ∧
            SupportsCactusQueryWorstCase R c (Q_fac n * n)) := by
  classical
  obtain ⟨C_cac, d_cac, hCac_bd⟩ := isPolyLog_iff.mp hCacLog
  let K_c : ℕ := 1024 * (1045 + 2 * c)
  let T_cac_n : ℕ → ℕ := fun n => C_cac * (Nat.log 2 K_c + 1 + (Nat.log 2 n + 1)) ^ d_cac
  have hT_cac_pl : IsPolyLog T_cac_n := by
    have hbase : IsPolyLog (fun n => Nat.log 2 K_c + 1 + (Nat.log 2 n + 1)) :=
      (isPolyLog_const (Nat.log 2 K_c + 1)).add isPolyLog_log
    have hpow : ∀ d, IsPolyLog (fun n => (Nat.log 2 K_c + 1 + (Nat.log 2 n + 1)) ^ d) := by
      intro d
      induction d with
      | zero => simpa using isPolyLog_const 1
      | succ d ih =>
        simpa [pow_succ] using ih.mul hbase
    exact (isPolyLog_const C_cac).mul (hpow d_cac)
  have hT_cac_mono : ∀ {n m : ℕ}, 2 ≤ n → m ≤ K_c * n → T_cac m ≤ T_cac_n n := by
    intro n m _ hm
    have hlog_m : Nat.log 2 m + 1 ≤ Nat.log 2 K_c + 1 + (Nat.log 2 n + 1) := by
      have h2 : K_c < 2 ^ (Nat.log 2 K_c + 1) := Nat.lt_pow_succ_log_self (by norm_num) K_c
      have h3 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have h4 : m < 2 ^ (Nat.log 2 K_c + 1 + (Nat.log 2 n + 1)) := by
        rw [pow_add]
        exact lt_of_le_of_lt hm (Nat.mul_lt_mul'' h2 h3)
      have h5 : Nat.log 2 m < Nat.log 2 K_c + 1 + (Nat.log 2 n + 1) := by
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · exact Nat.log_lt_of_lt_pow hm0 h4
      omega
    exact (hCac_bd m).trans (Nat.mul_le_mul_left C_cac (Nat.pow_le_pow_left hlog_m d_cac))
  let cacAdd : ℕ → ℕ := fun n => T_cac_n n * (K_c + 1) + 4
  have hcacAdd_pl : IsPolyLog cacAdd :=
    (hT_cac_pl.mul (isPolyLog_const (K_c + 1))).add (isPolyLog_const 4)
  have hlift_wc : ∀ {n Q : ℕ} {C τ : Type} {exec : Execution (dynamicGraphSpec n) C τ}
      {R : StateTransitionImpl (dynamicGraphSpec n) exec},
      2 ≤ n → SupportsNMCQueryWorstCase R c (Q * n) →
      SupportsCactusQueryWorstCase R c ((Q + cacAdd n) * n) := by
    intro n Q C τ exec R hn hsup G c_cur hr
    constructor
    · intro hδ0
      obtain ⟨K', _, _, R', φ', hcac, hK'⟩ := cactus_of_minDegree_zero hn hδ0
      exact ⟨K', inferInstance, inferInstance, R', φ', n, hcac, hK', by
        have : 4 ≤ cacAdd n := by dsimp only [cacAdd]; omega
        nlinarith⟩
    · intro δ hδ hδ_eq
      obtain ⟨hprob, hdet⟩ := hsup.query hr hδ hδ_eq
      refine ⟨hprob, fun ω hgood => ?_⟩
      obtain ⟨E_con, E_out, c', cost_sp, _, hout, hr', hsp, hcost_sp⟩ :=
        hdet ω hgood
      let U := Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n))))
      let π : Fin n → U := contractMap id (E_con : Set (Sym2 (Fin n)))
      let W_hat : U → U → ℕ := contractedWeight id G.edges (E_con : Set (Sym2 (Fin n)))
      have hnmc_W : IsNMCSparsifier (adjWeight G.toSimpleGraph) π W_hat := by
        have h := hsp.isNMCSparsifier
        rwa [G.toSimpleGraph_edgeFinset] at h
      have hU_le_n : Fintype.card U ≤ n := by
        have := Fintype.card_le_of_surjective π (contractMap_surjective id _)
        rwa [Fintype.card_fin] at this
      have hm_le : totalDoubledWeight W_hat / 2 ≤ K_c * n := by
        have h1 := totalDoubledWeight_contracted_le_card
          (E_all := G.edges) (E_con := (E_con : Set (Sym2 (Fin n))))
        rw [← hout] at h1
        exact h1.trans hsp.card_edges_le
      have hcac_lift := cactus_lift_of_nmcSparsifier hn hδ hδ_eq hnmc_W (fun hU2 => by
        obtain ⟨K, _, _, R_c, φ_c, _, hc_rep, hK_bd, _⟩ :=
          S_cac.solve W_hat hnmc_W.isContraction.multigraph hU2
        exact ⟨K, inferInstance, inferInstance, R_c, φ_c, hc_rep, hK_bd⟩)
      obtain ⟨K', _, _, R', φ', hcac', hK'_bd⟩ := hcac_lift
      have hcac_cost : ∃ cost_c : ℕ, cost_c ≤ T_cac_n n * (K_c + 1) * n := by
        by_cases hU2 : 2 ≤ Fintype.card U
        · obtain ⟨_, _, _, _, _, cost_c, _, _, hc_le⟩ :=
            S_cac.solve W_hat hnmc_W.isContraction.multigraph hU2
          refine ⟨cost_c, hc_le.trans ?_⟩
          have hTle := hT_cac_mono hn hm_le
          have hm1 : totalDoubledWeight W_hat / 2 + 1 ≤ (K_c + 1) * n := by nlinarith
          calc T_cac (totalDoubledWeight W_hat / 2) * (totalDoubledWeight W_hat / 2 + 1)
              ≤ T_cac_n n * ((K_c + 1) * n) := Nat.mul_le_mul hTle hm1
            _ = T_cac_n n * (K_c + 1) * n := by ring
        · exact ⟨0, Nat.zero_le _⟩
      obtain ⟨cost_c, hcost_c⟩ := hcac_cost
      refine ⟨K', inferInstance, inferInstance, R', φ', c', cost_sp + cost_c + n, hr', hcac',
        by dsimp only [U] at hU_le_n hK'_bd; omega, ?_⟩
      have htot : (Q + cacAdd n) * n = Q * n + T_cac_n n * (K_c + 1) * n + 4 * n := by
        dsimp only [cacAdd]; ring
      omega
  have hlift_am : ∀ {n Q : ℕ} {C τ : Type} {exec : Execution (dynamicGraphSpec n) C τ}
      {R : StateTransitionImpl (dynamicGraphSpec n) exec} {Φ : DynamicGraphState n → C → ℕ},
      2 ≤ n → SupportsNMCQueryAmortized R Φ c (Q * n) →
      SupportsCactusQueryAmortized R Φ c ((Q + cacAdd n) * n) := by
    intro n Q C τ exec R Φ hn hsup G c_cur hr
    constructor
    · intro hδ0
      obtain ⟨K', _, _, R', φ', hcac, hK'⟩ := cactus_of_minDegree_zero hn hδ0
      exact ⟨K', inferInstance, inferInstance, R', φ', n, hcac, hK', by
        have : 4 ≤ cacAdd n := by dsimp only [cacAdd]; omega
        nlinarith⟩
    · intro δ hδ hδ_eq
      obtain ⟨hprob, hdet⟩ := hsup.query hr hδ hδ_eq
      refine ⟨hprob, fun ω hgood => ?_⟩
      obtain ⟨E_con, E_out, c', cost_sp, _, hout, hr', hsp, hcost_sp⟩ :=
        hdet ω hgood
      let U := Quotient (joinsSetoid id (E_con : Set (Sym2 (Fin n))))
      let π : Fin n → U := contractMap id (E_con : Set (Sym2 (Fin n)))
      let W_hat : U → U → ℕ := contractedWeight id G.edges (E_con : Set (Sym2 (Fin n)))
      have hnmc_W : IsNMCSparsifier (adjWeight G.toSimpleGraph) π W_hat := by
        have h := hsp.isNMCSparsifier
        rwa [G.toSimpleGraph_edgeFinset] at h
      have hU_le_n : Fintype.card U ≤ n := by
        have := Fintype.card_le_of_surjective π (contractMap_surjective id _)
        rwa [Fintype.card_fin] at this
      have hm_le : totalDoubledWeight W_hat / 2 ≤ K_c * n := by
        have h1 := totalDoubledWeight_contracted_le_card
          (E_all := G.edges) (E_con := (E_con : Set (Sym2 (Fin n))))
        rw [← hout] at h1
        exact h1.trans hsp.card_edges_le
      have hcac_lift := cactus_lift_of_nmcSparsifier hn hδ hδ_eq hnmc_W (fun hU2 => by
        obtain ⟨K, _, _, R_c, φ_c, _, hc_rep, hK_bd, _⟩ :=
          S_cac.solve W_hat hnmc_W.isContraction.multigraph hU2
        exact ⟨K, inferInstance, inferInstance, R_c, φ_c, hc_rep, hK_bd⟩)
      obtain ⟨K', _, _, R', φ', hcac', hK'_bd⟩ := hcac_lift
      have hcac_cost : ∃ cost_c : ℕ, cost_c ≤ T_cac_n n * (K_c + 1) * n := by
        by_cases hU2 : 2 ≤ Fintype.card U
        · obtain ⟨_, _, _, _, _, cost_c, _, _, hc_le⟩ :=
            S_cac.solve W_hat hnmc_W.isContraction.multigraph hU2
          refine ⟨cost_c, hc_le.trans ?_⟩
          have hTle := hT_cac_mono hn hm_le
          have hm1 : totalDoubledWeight W_hat / 2 + 1 ≤ (K_c + 1) * n := by nlinarith
          calc T_cac (totalDoubledWeight W_hat / 2) * (totalDoubledWeight W_hat / 2 + 1)
              ≤ T_cac_n n * ((K_c + 1) * n) := Nat.mul_le_mul hTle hm1
            _ = T_cac_n n * (K_c + 1) * n := by ring
        · exact ⟨0, Nat.zero_le _⟩
      obtain ⟨cost_c, hcost_c⟩ := hcac_cost
      refine ⟨K', inferInstance, inferInstance, R', φ', c', cost_sp + cost_c + n, hr', hcac',
        by dsimp only [U] at hU_le_n hK'_bd; omega, ?_⟩
      have htot : (Q + cacAdd n) * n = Q * n + T_cac_n n * (K_c + 1) * n + 4 * n := by
        dsimp only [cacAdd]; ring
      omega
  obtain ⟨hM1, hM2, hM3⟩ := theorem_main hTreeLog T_ST T_ET hc
  refine ⟨?_, ?_, ?_⟩
  · intro U_MSF hsub M
    obtain ⟨U_upd, Q_fac, hU, hQ, hinst⟩ := hM1 hsub M
    refine ⟨U_upd, fun n => Q_fac n + cacAdd n, hU, hQ.add hcacAdd_pl.isSubPoly, fun hn => ?_⟩
    obtain ⟨C, τ, exec, R, c₀, w, hr₀, B, hsup⟩ := hinst hn
    exact ⟨C, τ, exec, R, c₀, w, hr₀, B, hlift_wc hn hsup⟩
  · intro U_MSF hpl M
    obtain ⟨U_upd, Q_fac, hU, hQ, hinst⟩ := hM2 hpl M
    refine ⟨U_upd, fun n => Q_fac n + cacAdd n, hU, hQ.add hcacAdd_pl, fun hn => ?_⟩
    obtain ⟨C, τ, exec, R, c₀, w, Φ, hr₀, hΦ₀, A, hsup⟩ := hinst hn
    exact ⟨C, τ, exec, R, c₀, w, Φ, hr₀, hΦ₀, A, hlift_am hn hsup⟩
  · intro U_MSF hpl M
    obtain ⟨U_upd, Q_fac, hU, hQ, hinst⟩ := hM3 hpl M
    refine ⟨U_upd, fun n => Q_fac n + cacAdd n, hU, hQ.add hcacAdd_pl, fun hn => ?_⟩
    obtain ⟨C, τ, exec, R, c₀, w, hr₀, B, hsup⟩ := hinst hn
    exact ⟨C, τ, exec, R, c₀, w, hr₀, B, hlift_wc hn hsup⟩

end DynamicCactus

end Papers.arxiv_2509_05157
