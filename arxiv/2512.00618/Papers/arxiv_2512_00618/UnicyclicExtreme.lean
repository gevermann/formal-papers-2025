module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kinkar Chandra Das, Akbar Ali, "On the
   Augmented Sombor Index of Graphs", arXiv:2512.00618 (v1), https://arxiv.org/abs/2512.00618.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00618.Basic
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

/-!
# Extremal Unicyclic Graph $S'_n$ and Maximum Augmented Sombor Bound

This module defines the sharp upper bound `Papers.arxiv_2512_00618.unicyclicMaxAsoBound` for the
augmented Sombor (ASO) index (`SimpleGraph.augmentedSomborIndex`) of finite unicyclic graphs and
establishes the extremal properties and isomorphism characterization of
`SimpleGraph.starPlusEdgeGraph` ($S'_n$, the star plus a single edge) for every order $n \ge 3$.

## Main declarations

- **Extremal bound**:
  - `Papers.arxiv_2512_00618.unicyclicMaxAsoBound`,
    `Papers.arxiv_2512_00618.unicyclicMaxAsoBound_def`,
    `Papers.arxiv_2512_00618.unicyclicMaxAsoBound_pos`.
- **Properties and characterization of $S'_n$ (`SimpleGraph.starPlusEdgeGraph`)**:
  - `Papers.arxiv_2512_00618.isUnicyclic_starPlusEdgeGraph`,
    `Papers.arxiv_2512_00618.maxDegree_starPlusEdgeGraph`,
    `Papers.arxiv_2512_00618.augmentedSomborIndex_starPlusEdgeGraph`,
    `Papers.arxiv_2512_00618.IsUnicyclic.nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq`,
    and
`Papers.arxiv_2512_00618.IsUnicyclic.maxDegree_eq_card_sub_one_iff_nonempty_iso_starPlusEdgeGraph`
    (characterization equivalence).

## Source correspondence

Corresponds to `arXiv_version.tex` (`arXiv:2512.00618v1`, Section 2,
lines 218–227):
- Lines 218–223: `Papers.arxiv_2512_00618.unicyclicMaxAsoBound`.
- Lines 225–227: `Papers.arxiv_2512_00618.isUnicyclic_starPlusEdgeGraph`,
  `Papers.arxiv_2512_00618.maxDegree_starPlusEdgeGraph`,
  `Papers.arxiv_2512_00618.augmentedSomborIndex_starPlusEdgeGraph`,
  `Papers.arxiv_2512_00618.IsUnicyclic.nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq`, and
`Papers.arxiv_2512_00618.IsUnicyclic.maxDegree_eq_card_sub_one_iff_nonempty_iso_starPlusEdgeGraph`
  (characterization equivalence).
-/

public section

open scoped Finset

namespace Papers.arxiv_2512_00618

open SimpleGraph

/-! ### 1. Extremal Bound -/

section Bound

/-- The sharp upper bound for the augmented Sombor index (`SimpleGraph.augmentedSomborIndex`) of
an `n`-vertex unicyclic graph:
`(n - 3) * √(n + 2 / (n - 2)) + 2 * √(n - 1 + 4 / (n - 1)) + 2`. -/
@[expose] noncomputable def unicyclicMaxAsoBound (n : ℕ) : ℝ :=
  ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) +
    2 * Real.sqrt ((n : ℝ) - 1 + 4 / ((n : ℝ) - 1)) + 2

theorem unicyclicMaxAsoBound_def (n : ℕ) :
    unicyclicMaxAsoBound n =
      ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) +
        2 * Real.sqrt ((n : ℝ) - 1 + 4 / ((n : ℝ) - 1)) + 2 := rfl

/-- Strict positivity of `unicyclicMaxAsoBound n` for `3 ≤ n`. -/
theorem unicyclicMaxAsoBound_pos {n : ℕ} (hn : 3 ≤ n) : 0 < unicyclicMaxAsoBound n := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 ≤ ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have h2 : 0 ≤ 2 * Real.sqrt ((n : ℝ) - 1 + 4 / ((n : ℝ) - 1)) :=
    mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  rw [unicyclicMaxAsoBound_def]
  linarith

end Bound

/-! ### 2. Properties and Characterization of `starPlusEdgeGraph` (`S'_n`) -/

section StarPlusEdgeProps

/-- For `3 ≤ n`, `starPlusEdgeGraph n` is unicyclic. -/
theorem isUnicyclic_starPlusEdgeGraph {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).IsUnicyclic := by
  rw [isUnicyclic_iff, Fintype.card_fin]
  exact ⟨connected_starPlusEdgeGraph (by omega), card_edgeFinset_starPlusEdgeGraph hn⟩

/-- For `3 ≤ n`, `starPlusEdgeGraph n` has maximum degree `n - 1`. -/
theorem maxDegree_starPlusEdgeGraph {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).maxDegree = n - 1 := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · have hlt := (starPlusEdgeGraph n).maxDegree_lt_card_verts
    rw [Fintype.card_fin] at hlt
    omega
  · rw [← degree_starPlusEdgeGraph_zero (by omega)]
    exact (starPlusEdgeGraph n).degree_le_maxDegree ⟨0, by omega⟩

private lemma starPlusEdgeGraph_edgeFinset_eq {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).edgeFinset =
      insert s(⟨1, by omega⟩, ⟨2, by omega⟩)
        (insert s(⟨0, by omega⟩, ⟨1, by omega⟩)
          (insert s(⟨0, by omega⟩, ⟨2, by omega⟩)
            ((({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n))ᶜ).image
              (fun v ↦ s(⟨0, by omega⟩, v))))) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, starPlusEdgeGraph_adj]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_compl, Finset.mem_singleton,
      Sym2.eq_iff, Fin.ext_iff, not_or]
    constructor
    · rintro ⟨hne, hu | hv | ⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩
      · by_cases hv1 : v.val = 1
        · right; left; left; exact ⟨hu, hv1⟩
        · by_cases hv2 : v.val = 2
          · right; right; left; left; exact ⟨hu, hv2⟩
          · right; right; right
            refine ⟨v, ⟨fun h ↦ hne (Fin.ext (hu.trans h.symm)), hv1, hv2⟩,
              Or.inl ⟨hu.symm, rfl⟩⟩
      · by_cases hu1 : u.val = 1
        · right; left; right; exact ⟨hu1, hv⟩
        · by_cases hu2 : u.val = 2
          · right; right; left; right; exact ⟨hu2, hv⟩
          · right; right; right
            refine ⟨u, ⟨fun h ↦ hne (Fin.ext (h.trans hv.symm)), hu1, hu2⟩,
              Or.inr ⟨hv.symm, rfl⟩⟩
      · left; left; exact ⟨hu1, hv2⟩
      · left; right; exact ⟨hu2, hv1⟩
    · rintro (⟨⟨hu1, hv2⟩ | ⟨hu2, hv1⟩⟩ |
        (⟨hu0, hv1⟩ | ⟨hu1, hv0⟩) |
        (⟨hu0, hv2⟩ | ⟨hu2, hv0⟩) |
        ⟨w, ⟨hw0, hw1, hw2⟩, ⟨hu0, hwv⟩ | ⟨hv0, hwu⟩⟩)
      · exact ⟨by intro h; cases h; omega, Or.inr (Or.inr (Or.inl ⟨hu1, hv2⟩))⟩
      · exact ⟨by intro h; cases h; omega, Or.inr (Or.inr (Or.inr ⟨hu2, hv1⟩))⟩
      · exact ⟨by intro h; cases h; omega, Or.inl hu0⟩
      · exact ⟨by intro h; cases h; omega, Or.inr (Or.inl hv0)⟩
      · exact ⟨by intro h; cases h; omega, Or.inl hu0⟩
      · exact ⟨by intro h; cases h; omega, Or.inr (Or.inl hv0)⟩
      · refine ⟨fun h ↦ hw0 (hwv ▸ (congrArg Fin.val h.symm).trans hu0.symm), Or.inl hu0.symm⟩
      · refine ⟨fun h ↦ hw0 (hwu ▸ (congrArg Fin.val h).trans hv0.symm),
          Or.inr (Or.inl hv0.symm)⟩

/-- Exact augmented Sombor index (`SimpleGraph.augmentedSomborIndex`) of `starPlusEdgeGraph n` for
`3 ≤ n`. -/
theorem augmentedSomborIndex_starPlusEdgeGraph {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).augmentedSomborIndex = unicyclicMaxAsoBound n := by
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let leafVerts : Finset (Fin n) := ({v0, v1, v2} : Finset (Fin n))ᶜ
  let leafEdges : Finset (Sym2 (Fin n)) := leafVerts.image (fun v ↦ s(v0, v))
  let f : Sym2 (Fin n) → ℝ :=
    Sym2.lift ⟨fun u v ↦ augmentedSomborWeight ((starPlusEdgeGraph n).degree u)
      ((starPlusEdgeGraph n).degree v), fun _ _ ↦ augmentedSomborWeight_comm _ _⟩
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast3 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have h01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
  have h02 : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
  have h12 : v1 ≠ v2 := by simp [v1, v2, Fin.ext_iff]
  have hnot_02 : s(v0, v2) ∉ leafEdges := by
    simp only [leafEdges, leafVerts, Finset.mem_image, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff, not_or, v0, v2]
    rintro ⟨w, ⟨hw0, hw1, hw2⟩, ⟨_, h⟩ | ⟨h, _⟩⟩ <;> omega
  have hnot_01 : s(v0, v1) ∉ insert s(v0, v2) leafEdges := by
    simp only [Finset.mem_insert, Sym2.eq_iff, Fin.ext_iff, not_or, v0, v1, v2, leafEdges,
      leafVerts, Finset.mem_image, Finset.mem_compl, Finset.mem_singleton, not_exists]
    refine ⟨by omega, fun w ↦ by omega⟩
  have hnot_12 : s(v1, v2) ∉ insert s(v0, v1) (insert s(v0, v2) leafEdges) := by
    simp only [Finset.mem_insert, Sym2.eq_iff, Fin.ext_iff, not_or, v0, v1, v2, leafEdges,
      leafVerts, Finset.mem_image, Finset.mem_compl, Finset.mem_singleton, not_exists]
    refine ⟨by omega, ⟨by omega, fun w ↦ by omega⟩⟩
  have hinj : ∀ a ∈ leafVerts, ∀ b ∈ leafVerts, s(v0, a) = s(v0, b) → a = b := by
    intro a ha b hb hab
    simp only [leafVerts, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨h1, _⟩
    · rfl
    · exfalso; exact hb (Or.inl h1.symm)
  have hleaf_card : leafVerts.card = n - 3 := by
    have hcard_s : ({v0, v1, v2} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    rw [Finset.card_compl, hcard_s, Fintype.card_fin]
  have hleaf_sum : ∑ e ∈ leafEdges, f e =
      ((n : ℝ) - 3) * Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) := by
    rw [Finset.sum_image hinj]
    have hterm : ∀ v ∈ leafVerts, f s(v0, v) =
        Real.sqrt ((n : ℝ) + 2 / ((n : ℝ) - 2)) := by
      intro v hv
      simp only [leafVerts, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, not_or, v0, v1, v2] at hv
      have hv3 : 3 ≤ v.val := by omega
      change augmentedSomborWeight ((starPlusEdgeGraph n).degree v0)
        ((starPlusEdgeGraph n).degree v) = _
      rw [degree_starPlusEdgeGraph_zero (by omega), degree_starPlusEdgeGraph_of_three_le hv3,
        augmentedSomborWeight_def, Nat.cast_one, hcast1,
        augmentedSomborRatio_sub_one_one (by linarith)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hleaf_card, hcast3]
  have hf12 : f s(v1, v2) = 2 := by
    change augmentedSomborWeight ((starPlusEdgeGraph n).degree v1)
      ((starPlusEdgeGraph n).degree v2) = 2
    rw [degree_starPlusEdgeGraph_one hn, degree_starPlusEdgeGraph_two hn]
    exact augmentedSomborWeight_two_two
  have hf01 : f s(v0, v1) = Real.sqrt ((n : ℝ) - 1 + 4 / ((n : ℝ) - 1)) := by
    change augmentedSomborWeight ((starPlusEdgeGraph n).degree v0)
      ((starPlusEdgeGraph n).degree v1) = _
    rw [degree_starPlusEdgeGraph_zero (by omega), degree_starPlusEdgeGraph_one hn,
      augmentedSomborWeight_def, hcast1, Nat.cast_ofNat,
      augmentedSomborRatio_sub_one_two (by linarith)]
  have hf02 : f s(v0, v2) = Real.sqrt ((n : ℝ) - 1 + 4 / ((n : ℝ) - 1)) := by
    change augmentedSomborWeight ((starPlusEdgeGraph n).degree v0)
      ((starPlusEdgeGraph n).degree v2) = _
    rw [degree_starPlusEdgeGraph_zero (by omega), degree_starPlusEdgeGraph_two hn,
      augmentedSomborWeight_def, hcast1, Nat.cast_ofNat,
      augmentedSomborRatio_sub_one_two (by linarith)]
  rw [augmentedSomborIndex_eq_sum_edgeFinset]
  change ∑ e ∈ (starPlusEdgeGraph n).edgeFinset, f e = _
  rw [starPlusEdgeGraph_edgeFinset_eq hn, Finset.sum_insert hnot_12, Finset.sum_insert hnot_01,
    Finset.sum_insert hnot_02, hf12, hf01, hf02, hleaf_sum, unicyclicMaxAsoBound_def]
  ring

private noncomputable def equivFinThreeOfTriple {V : Type*} [DecidableEq V]
    {v0 v1 v2 : V} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2) :
    {x : V // x ∈ ({v0, v1, v2} : Finset V)} ≃ Fin 3 where
  toFun x := if x.1 = v0 then 0 else if x.1 = v1 then 1 else 2
  invFun
    | 0 => ⟨v0, by simp⟩
    | 1 => ⟨v1, by simp⟩
    | 2 => ⟨v2, by simp⟩
  left_inv := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · simp [h01.symm]
    · simp [h02.symm, h12.symm]
  right_inv := by
    intro i
    fin_cases i <;> simp [h01.symm, h02.symm, h12.symm]

private noncomputable def equivFinOfTriple {V : Type*} [Fintype V] [DecidableEq V]
    {v0 v1 v2 : V} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h12 : v1 ≠ v2)
    (hn3 : 3 ≤ Fintype.card V) :
    {σ : V ≃ Fin (Fintype.card V) //
      σ v0 = ⟨0, by omega⟩ ∧ σ v1 = ⟨1, by omega⟩ ∧ σ v2 = ⟨2, by omega⟩} := by
  let n := Fintype.card V
  let S : Finset V := {v0, v1, v2}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let T : Finset (Fin n) := {i0, i1, i2}
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hi02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have hi12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hi01, hi02]),
      Finset.card_insert_of_notMem (by simp [hi12]), Finset.card_singleton]
  have hrest_card : Fintype.card {x : V // x ∉ S} = Fintype.card {i : Fin n // i ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hS_card, hT_card, Fintype.card_fin]
  let eS := equivFinThreeOfTriple h01 h02 h12
  let eT := equivFinThreeOfTriple hi01 hi02 hi12
  let eRest : {x : V // x ∉ S} ≃ {i : Fin n // i ∉ T} := Fintype.equivOfCardEq hrest_card
  let σ : V ≃ Fin n :=
    (Equiv.sumCompl (· ∈ S)).symm.trans
      ((Equiv.sumCongr (eS.trans eT.symm) eRest).trans (Equiv.sumCompl (· ∈ T)))
  have hσ0 : σ v0 = i0 := by
    have hm : v0 ∈ S := by simp [S]
    simp [σ, hm, eS, eT, equivFinThreeOfTriple]
  have hσ1 : σ v1 = i1 := by
    have hm : v1 ∈ S := by simp [S]
    simp [σ, hm, eS, eT, equivFinThreeOfTriple, h01.symm]
  have hσ2 : σ v2 = i2 := by
    have hm : v2 ∈ S := by simp [S]
    simp [σ, hm, eS, eT, equivFinThreeOfTriple, h02.symm, h12.symm]
  exact ⟨σ, hσ0, hσ1, hσ2⟩

/-- Any finite unicyclic graph of maximum degree `|V| - 1` is isomorphic to
`starPlusEdgeGraph (Fintype.card V)`. -/
theorem IsUnicyclic.nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hmax : G.maxDegree = Fintype.card V - 1) :
    Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) := by
  classical
  have h3 : 3 ≤ Fintype.card V := IsUnicyclic.three_le_card hG
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v0, hv0_deg⟩ := G.exists_maximal_degree_vertex
  have hv0_eq : G.degree v0 = Fintype.card V - 1 := hv0_deg.symm.trans hmax
  have hv0_nf : G.neighborFinset v0 = ({v0} : Finset V)ᶜ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro w hw
      simp only [Finset.mem_compl, Finset.mem_singleton]
      exact (G.ne_of_adj ((G.mem_neighborFinset v0 w).mp hw)).symm
    · rw [card_neighborFinset_eq_degree, hv0_eq, Finset.card_compl, Finset.card_singleton]
  have hv0_adj : ∀ {w : V}, w ≠ v0 → G.Adj v0 w := fun hw ↦
    (G.mem_neighborFinset v0 _).mp
      (hv0_nf ▸ Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hw))
  let starEdges : Finset (Sym2 V) := (({v0} : Finset V)ᶜ).image (fun w ↦ s(v0, w))
  have hstar_sub : starEdges ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_compl, Finset.mem_singleton] at hw
    exact (G.mem_edgeFinset).mpr (hv0_adj hw)
  have hstar_card : starEdges.card = Fintype.card V - 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_compl, Finset.card_singleton]
    · intro a ha b hb hab
      simp only [Finset.coe_compl, Finset.coe_singleton, Set.mem_compl_iff,
        Set.mem_singleton_iff] at ha hb
      rcases Sym2.eq_iff.mp hab with ⟨_, rfl⟩ | ⟨h1, _⟩
      · rfl
      · exact absurd h1.symm hb
  have hdiff_card : (G.edgeFinset \ starEdges).card = 1 := by
    have hadd := Finset.card_sdiff_add_card_eq_card hstar_sub
    rw [hstar_card, hG.2] at hadd
    omega
  obtain ⟨e0, he0_eq⟩ := Finset.card_eq_one.mp hdiff_card
  induction e0 using Sym2.ind with
  | _ v1 v2 =>
    have he0_mem : s(v1, v2) ∈ G.edgeFinset \ starEdges := by rw [he0_eq]; simp
    rw [Finset.mem_sdiff] at he0_mem
    have h12 : G.Adj v1 v2 := (G.mem_edgeFinset).mp he0_mem.1
    have hv1_ne_v2 : v1 ≠ v2 := h12.ne
    have hv1_ne_v0 : v1 ≠ v0 := by
      intro h; subst h
      apply he0_mem.2
      refine Finset.mem_image.mpr ⟨v2, ?_, rfl⟩
      simp [hv1_ne_v2.symm]
    have hv2_ne_v0 : v2 ≠ v0 := by
      intro h; subst h
      apply he0_mem.2
      refine Finset.mem_image.mpr ⟨v1, ?_, Sym2.eq_swap⟩
      simp [hv1_ne_v2]
    have hadj_iff : ∀ x y : V,
        G.Adj x y ↔ x ≠ y ∧ (x = v0 ∨ y = v0 ∨ (x = v1 ∧ y = v2) ∨ (x = v2 ∧ y = v1)) := by
      intro x y
      constructor
      · intro hxy
        refine ⟨hxy.ne, ?_⟩
        have hmem : s(x, y) ∈ G.edgeFinset := (G.mem_edgeFinset).mpr hxy
        by_cases hs : s(x, y) ∈ starEdges
        · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hs
          rcases Sym2.eq_iff.mp hw with ⟨hx0, _⟩ | ⟨hy0, _⟩
          · exact Or.inl hx0.symm
          · exact Or.inr (Or.inl hy0.symm)
        · have hdiff : s(x, y) ∈ G.edgeFinset \ starEdges := Finset.mem_sdiff.mpr ⟨hmem, hs⟩
          rw [he0_eq, Finset.mem_singleton, Sym2.eq_iff] at hdiff
          exact Or.inr (Or.inr hdiff)
      · rintro ⟨hne, rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hv0_adj hne.symm
        · exact (hv0_adj hne).symm
        · exact h12
        · exact h12.symm
    obtain ⟨σ, hσ0, hσ1, hσ2⟩ :=
      equivFinOfTriple hv1_ne_v0.symm hv2_ne_v0.symm hv1_ne_v2 h3
    have hval0 : ∀ x : V, (σ x).val = 0 ↔ x = v0 := fun x ↦ by
      rw [← σ.injective.eq_iff (a := x) (b := v0), Fin.ext_iff, hσ0]
    have hval1 : ∀ x : V, (σ x).val = 1 ↔ x = v1 := fun x ↦ by
      rw [← σ.injective.eq_iff (a := x) (b := v1), Fin.ext_iff, hσ1]
    have hval2 : ∀ x : V, (σ x).val = 2 ↔ x = v2 := fun x ↦ by
      rw [← σ.injective.eq_iff (a := x) (b := v2), Fin.ext_iff, hσ2]
    refine ⟨⟨σ, ?_⟩⟩
    intro x y
    rw [starPlusEdgeGraph_adj, hadj_iff, σ.injective.ne_iff, hval0 x, hval0 y, hval1 x, hval2 y,
      hval2 x, hval1 y]

/-- A finite unicyclic graph has maximum degree `|V| - 1` if and only if it is isomorphic to
`starPlusEdgeGraph (Fintype.card V)`. -/
theorem IsUnicyclic.maxDegree_eq_card_sub_one_iff_nonempty_iso_starPlusEdgeGraph
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    G.maxDegree = Fintype.card V - 1 ↔ Nonempty (G ≃g starPlusEdgeGraph (Fintype.card V)) := by
  refine ⟨IsUnicyclic.nonempty_iso_starPlusEdgeGraph_of_maxDegree_eq hG, ?_⟩
  rintro ⟨e⟩
  rw [e.maxDegree_eq, maxDegree_starPlusEdgeGraph (IsUnicyclic.three_le_card hG)]

end StarPlusEdgeProps

end Papers.arxiv_2512_00618
