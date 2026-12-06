module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lele Liu, Bo Ning, "A new spectral Turán
   theorem for weighted graphs and consequences", arXiv:2510.26410,
   https://arxiv.org/abs/2510.26410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalClique
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Tactic.FinCases
import Papers.arxiv_2510_26410.Defs

/-!
# Complete Multipartite Partition Predicates and Extremal Carriers (`arXiv:2510.26410`)

Shared complete multipartite partition predicates (`IsCompleteMultipartiteOn`,
`IsRegularCompleteMultipartite`), characteristic part projections (`partVec`, `complPartVec`),
the weighted Turán equality predicate (`IsWeightedTuranExtremal`), and bridge lemmas connecting
partitions on `G.support` to `SimpleGraph.IsCompleteMultipartite`,
`SimpleGraph.IsCompleteBipartite`, `SimpleGraph.completeEquipartiteGraph`, and local clique
numbers for Liu and Ning (`arXiv:2510.26410`).

## Main declarations

- `Papers.arxiv_2510_26410.IsCompleteMultipartiteOn`
- `Papers.arxiv_2510_26410.IsRegularCompleteMultipartite`
- `Papers.arxiv_2510_26410.partVec`, `Papers.arxiv_2510_26410.complPartVec`
- `Papers.arxiv_2510_26410.IsWeightedTuranExtremal`
- `Papers.arxiv_2510_26410.isCompleteMultipartiteOn_induce`
- `Papers.arxiv_2510_26410.isCompleteMultipartiteOn_two_iff_isCompleteBipartite`
- `Papers.arxiv_2510_26410.localCliqueNum_eq_of_isCompleteMultipartiteOn_support`
- `Papers.arxiv_2510_26410.cliqueNum_eq_of_isCompleteMultipartiteOn_support`
- `Papers.arxiv_2510_26410.exists_isCompleteMultipartiteOn_support_of_induce`
- `Papers.arxiv_2510_26410.isRegularCompleteMultipartite_induce_of_equal_parts`

## Source correspondence

Corresponds to multipartite partition notation and equality conditions in Section 1 and Section 3
of `arXiv:2510.26410`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_26410

open scoped Finset Matrix Matrix.Norms.Frobenius

section MultipartitePredicates

variable {V : Type*}

/-- `P : Fin r → Finset V` partitions `S` into `r` nonempty pairwise disjoint independent sets
that are pairwise completely joined in `G`. -/
@[expose, nolint defsWithUnderscore]
def IsCompleteMultipartiteOn (G : SimpleGraph V) (S : Set V) {r : ℕ}
    (P : Fin r → Finset V) : Prop :=
  (∀ i, (P i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
    (⋃ i, (P i : Set V)) = S ∧
    (∀ i, G.IsIndepSet (P i : Set V)) ∧
    Pairwise (fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V))

@[simp]
theorem isCompleteMultipartiteOn_iff (G : SimpleGraph V) (S : Set V) {r : ℕ}
    (P : Fin r → Finset V) :
    IsCompleteMultipartiteOn G S P ↔
      (∀ i, (P i).Nonempty) ∧
        Pairwise (fun i j ↦ Disjoint (P i) (P j)) ∧
        (⋃ i, (P i : Set V)) = S ∧
        (∀ i, G.IsIndepSet (P i : Set V)) ∧
        Pairwise (fun i j ↦ G.IsCompleteBetween (P i : Set V) (P j : Set V)) :=
  Iff.rfl

/-- `G` is a regular complete `r`-partite graph (`r ≥ 2`, common part size `t ≥ 1`). -/
@[expose, nolint defsWithUnderscore]
def IsRegularCompleteMultipartite (G : SimpleGraph V) : Prop :=
  ∃ r t : ℕ, 2 ≤ r ∧ 1 ≤ t ∧ Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r t)

@[simp]
theorem isRegularCompleteMultipartite_iff (G : SimpleGraph V) :
    IsRegularCompleteMultipartite G ↔
      ∃ r t : ℕ, 2 ≤ r ∧ 1 ≤ t ∧ Nonempty (G ≃g SimpleGraph.completeEquipartiteGraph r t) :=
  Iff.rfl

/-- Characteristic projection `1_S ∘ u` of `u : V → ℝ` onto `S : Finset V`. -/
@[expose, nolint defsWithUnderscore]
def partVec [DecidableEq V] (S : Finset V) (u : V → ℝ) : V → ℝ :=
  fun v ↦ if v ∈ S then u v else 0

@[simp]
theorem partVec_apply [DecidableEq V] (S : Finset V) (u : V → ℝ) (v : V) :
    partVec S u v = if v ∈ S then u v else 0 :=
  rfl

/-- Complement projection `(1 - 1_S) ∘ u` of `u : V → ℝ` off `S : Finset V`. -/
@[expose, nolint defsWithUnderscore]
def complPartVec [DecidableEq V] (S : Finset V) (u : V → ℝ) : V → ℝ :=
  fun v ↦ if v ∈ S then 0 else u v

@[simp]
theorem complPartVec_apply [DecidableEq V] (S : Finset V) (u : V → ℝ) (v : V) :
    complPartVec S u v = if v ∈ S then 0 else u v :=
  rfl

/-- Extremal equality condition (`thm:main`) for a graph `G` with at least one edge. -/
@[expose, nolint defsWithUnderscore]
def IsWeightedTuranExtremal [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) : Prop :=
  ∃ (r : ℕ) (P : Fin r → Finset V) (u : V → ℝ) (σ : ℝ),
    2 ≤ r ∧
    IsCompleteMultipartiteOn G G.support P ∧
    (σ = 1 ∨ σ = -1) ∧
    G.edgeWeightedAdjMatrix w =
      σ • ∑ i : Fin r, Matrix.vecMulVec (partVec (P i) u) (complPartVec (P i) u) ∧
    ∀ i : Fin r,
      partVec (P i) u ⬝ᵥ partVec (P i) u =
        u ⬝ᵥ u - Real.sqrt (1 - 1 / (r : ℝ)) * ‖G.edgeWeightedAdjMatrix w‖

/-- Entrywise evaluation of `∑ i, vecMulVec (partVec (P i) u) (complPartVec (P i) u)`
for pairwise disjoint parts `P i`. -/
theorem sum_vecMulVec_partVec_complPartVec_apply [DecidableEq V] {r : ℕ}
    {P : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (u : V → ℝ) (x y : V) :
    (∑ i : Fin r, Matrix.vecMulVec (partVec (P i) u) (complPartVec (P i) u)) x y =
      if ∃ i : Fin r, x ∈ P i ∧ y ∉ P i then u x * u y else 0 := by
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, partVec_apply, complPartVec_apply]
  by_cases h : ∃ i : Fin r, x ∈ P i ∧ y ∉ P i
  · simp only [h, ↓reduceIte]
    rcases h with ⟨i₀, hx₀, hy₀⟩
    have huniq : ∀ j : Fin r, j ≠ i₀ → x ∉ P j := fun j hj hxj ↦
      Finset.disjoint_left.mp (hdisj hj) hxj hx₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hterm : (if x ∈ P i₀ then u x else 0) * (if y ∈ P i₀ then 0 else u y) = u x * u y := by
      simp [hx₀, hy₀]
    have hrest :
        ∑ j ∈ Finset.univ.erase i₀,
            (if x ∈ P j then u x else 0) * (if y ∈ P j then 0 else u y) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [huniq j (Finset.ne_of_mem_erase hj)]
    rw [hterm, hrest, add_zero]
  · simp only [h, ↓reduceIte]
    push Not at h
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hx : x ∈ P i
    · have hy : y ∈ P i := h i hx
      simp [hx, hy]
    · simp [hx]

/-- Sum of `partVec (P i) u` equals `u` whenever `u` is supported on `⋃ i, P i`. -/
theorem sum_partVec_eq_self [DecidableEq V] {r : ℕ} {P : Fin r → Finset V}
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    {u : V → ℝ} (hsupp : ∀ v, (∀ i, v ∉ P i) → u v = 0) :
    ∑ i : Fin r, partVec (P i) u = u := by
  ext v
  simp only [Finset.sum_apply, partVec_apply]
  by_cases hv : ∃ i, v ∈ P i
  · rcases hv with ⟨i₀, hi₀⟩
    have huniq : ∀ j ≠ i₀, v ∉ P j := fun j hj hxj ↦
      Finset.disjoint_left.mp (hdisj hj) hxj hi₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [hi₀, ↓reduceIte]
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [huniq j (Finset.ne_of_mem_erase hj)], add_zero]
  · push Not at hv
    rw [hsupp v hv]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hv i]

/-- Dot product of `partVec (P i) u` and `complPartVec (P j) u` vanishes if `i = j` and
equals `partVec (P j) u ⬝ᵥ partVec (P j) u` if `i ≠ j` (when `P` is pairwise disjoint). -/
theorem dotProduct_complPartVec_partVec [Fintype V] [DecidableEq V] {r : ℕ}
    {P : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (u : V → ℝ) (i j : Fin r) :
    complPartVec (P i) u ⬝ᵥ partVec (P j) u =
      if i = j then 0 else partVec (P j) u ⬝ᵥ partVec (P j) u := by
  split_ifs with hij
  · subst hij
    simp only [dotProduct, complPartVec_apply, partVec_apply]
    exact Finset.sum_eq_zero fun v _ ↦ by by_cases hv : v ∈ P i <;> simp [hv]
  · simp only [dotProduct, complPartVec_apply, partVec_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvj : v ∈ P j
    · have hvi : v ∉ P i := Finset.disjoint_left.mp (hdisj (Ne.symm hij)) hvj
      simp [hvj, hvi]
    · simp [hvj]

/-- Norm squared decomposition `u ⬝ᵥ u = ∑ i, partVec (P i) u ⬝ᵥ partVec (P i) u`
when `u` vanishes off `⋃ i, P i`. -/
theorem dotProduct_self_eq_sum_partVec [Fintype V] [DecidableEq V] {r : ℕ}
    {P : Fin r → Finset V} (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    {u : V → ℝ} (hsupp : ∀ v, (∀ i, v ∉ P i) → u v = 0) :
    u ⬝ᵥ u = ∑ i : Fin r, partVec (P i) u ⬝ᵥ partVec (P i) u := by
  simp only [dotProduct, partVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : ∃ i, v ∈ P i
  · rcases hv with ⟨i₀, hi₀⟩
    have huniq : ∀ j ≠ i₀, v ∉ P j := fun j hj hxj ↦
      Finset.disjoint_left.mp (hdisj hj) hxj hi₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [hi₀, ↓reduceIte]
    rw [Finset.sum_eq_zero fun j hj ↦ by simp [huniq j (Finset.ne_of_mem_erase hj)], add_zero]
  · push Not at hv
    rw [hsupp v hv, zero_mul]
    exact (Finset.sum_eq_zero fun i _ ↦ by simp [hv i]).symm

private noncomputable def isoCompleteMultipartiteGraphFinOfParts
    {G : SimpleGraph V} {S : Set V} {r : ℕ} {P : Fin r → Finset V}
    (hP : IsCompleteMultipartiteOn G S P) :
    G.induce S ≃g SimpleGraph.completeMultipartiteGraphFin (fun i ↦ #(P i)) := by
  classical
  rcases hP with ⟨_, hdisj, huniv, hindep, hcomp⟩
  have hmem : ∀ v : S, ∃ i : Fin r, v.1 ∈ P i := fun v ↦ by
    have hv : v.1 ∈ ⋃ i, (P i : Set V) := huniv.symm ▸ v.2
    simpa using hv
  have huniq : ∀ {v : V} {i j : Fin r}, v ∈ P i → v ∈ P j → i = j := fun hi hj ↦ by
    by_contra hij
    exact Finset.disjoint_left.mp (hdisj hij) hi hj
  let ePart : ∀ i : Fin r, {v : V // v ∈ P i} ≃ Fin #(P i) := fun i ↦
    Fintype.equivFinOfCardEq (by simp)
  let idx : S → Fin r := fun v ↦ (hmem v).choose
  have hidx : ∀ v : S, v.1 ∈ P (idx v) := fun v ↦ (hmem v).choose_spec
  let toF : S → Σ i : Fin r, Fin #(P i) := fun v ↦ ⟨idx v, ePart (idx v) ⟨v.1, hidx v⟩⟩
  let invF : (Σ i : Fin r, Fin #(P i)) → S := fun ⟨i, a⟩ ↦
    ⟨((ePart i).symm a).1, huniv ▸ Set.mem_iUnion.mpr ⟨i, ((ePart i).symm a).2⟩⟩
  refine
    { toFun := toF
      invFun := invF
      left_inv := fun v ↦ ?_
      right_inv := fun x ↦ ?_
      map_rel_iff' := fun {u v} ↦ ?_ }
  · apply Subtype.ext; simp [toF, invF]
  · rcases x with ⟨i, a⟩
    have h : ∀ (j : Fin r) (hj : (invF ⟨i, a⟩).1 ∈ P j),
        (⟨j, ePart j ⟨(invF ⟨i, a⟩).1, hj⟩⟩ : Σ k, Fin #(P k)) = ⟨i, a⟩ := by
      intro j hj
      cases huniq hj ((ePart i).symm a).2
      simp [invF]
    exact h (idx (invF ⟨i, a⟩)) (hidx _)
  · change idx u ≠ idx v ↔ G.Adj u.1 v.1
    exact ⟨fun hne ↦ hcomp hne (hidx u) (hidx v),
      fun hadj hEq ↦ hindep (idx u) (hidx u) (hEq ▸ hidx v) hadj.ne hadj⟩

/-- Bridge from `IsCompleteMultipartiteOn G S P` to `(G.induce S).IsCompleteMultipartite`
and `(G.induce S).cliqueNum = r`. -/
theorem isCompleteMultipartiteOn_induce [Finite V] {G : SimpleGraph V} {S : Set V} {r : ℕ}
    {P : Fin r → Finset V} (hP : IsCompleteMultipartiteOn G S P) :
    (G.induce S).IsCompleteMultipartite ∧ (G.induce S).cliqueNum = r := by
  classical
  rcases (isCompleteMultipartiteOn_iff G S P).mp hP with
    ⟨hP_ne, hP_disj, hP_supp, _, hP_comp⟩
  have ⟨e⟩ : Nonempty (G.induce S ≃g
      SimpleGraph.completeMultipartiteGraphFin (fun i ↦ #(P i))) :=
    ⟨isoCompleteMultipartiteGraphFinOfParts hP⟩
  have hne : ∀ i : Fin r, Nonempty (Fin #(P i)) := fun i ↦
    Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr (hP_ne i))
  have hcomp_cm :
      (SimpleGraph.completeMultipartiteGraphFin (fun i ↦ #(P i))).IsCompleteMultipartite :=
    SimpleGraph.completeMultipartiteGraph.isCompleteMultipartite _
  have hcomp : (G.induce S).IsCompleteMultipartite := by
    rw [SimpleGraph.isCompleteMultipartite_iff_forall]
    intro u v w huv hvw
    have huw : ¬ (SimpleGraph.completeMultipartiteGraphFin (fun i ↦ #(P i))).Adj (e u) (e w) :=
      (SimpleGraph.isCompleteMultipartite_iff_forall _).mp hcomp_cm
        ((e.map_rel_iff.not).mpr huv) ((e.map_rel_iff.not).mpr hvw)
    exact (e.map_rel_iff.not).mp huw
  have hω : (G.induce S).cliqueNum = r := by
    have hle : (SimpleGraph.completeMultipartiteGraphFin (fun i ↦ #(P i))).CliqueFree (r + 1) := by
      intro K hK
      let f : K → Fin r := fun x ↦ x.1.1
      have hinj : Function.Injective f := fun x y hxy ↦ by
        by_contra hne_xy
        have hne_val : x.1 ≠ y.1 := fun h ↦ hne_xy (Subtype.ext h)
        have hadj := hK.isClique x.2 y.2 hne_val
        exact hadj hxy
      have hcard := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_coe, hK.card_eq, Fintype.card_fin] at hcard
      omega
    have hfree : (G.induce S).CliqueFree (r + 1) := by
      intro K hK
      apply hle (K.map e.toEquiv.toEmbedding)
      refine ⟨fun x hx y hy hxy ↦ ?_, by simp [hK.card_eq]⟩
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact e.map_rel_iff.mpr (hK.isClique ha hb (fun h ↦ hxy (congrArg e h)))
    have hcliq_ge : ∃ K : Finset S, (G.induce S).IsNClique r K := by
      let pick : Fin r → S := fun i ↦
        ⟨(hP_ne i).choose, hP_supp ▸ Set.mem_iUnion.mpr ⟨i, (hP_ne i).choose_spec⟩⟩
      have hinj : Function.Injective pick := fun i j hij ↦ by
        by_contra hne_ij
        have hval : (hP_ne i).choose = (hP_ne j).choose := congrArg Subtype.val hij
        exact Finset.disjoint_left.mp (hP_disj hne_ij) (hP_ne i).choose_spec
          (hval ▸ (hP_ne j).choose_spec)
      refine ⟨Finset.univ.image pick, fun x hx y hy hxy ↦ ?_, ?_⟩
      · simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
        rcases hx with ⟨i, rfl⟩; rcases hy with ⟨j, rfl⟩
        have hij : i ≠ j := fun h ↦ hxy (h ▸ rfl)
        exact hP_comp hij (hP_ne i).choose_spec (hP_ne j).choose_spec
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hle_ω : r ≤ (G.induce S).cliqueNum := by
      obtain ⟨K, hK⟩ := hcliq_ge
      exact hK.card_eq ▸ hK.isClique.card_le_cliqueNum
    have hge_ω : (G.induce S).cliqueNum ≤ r := by
      by_contra! hgt
      obtain ⟨K, hK⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G.induce S)
      obtain ⟨T, hTK, hTcard⟩ :=
        Finset.exists_subset_card_eq (show r + 1 ≤ #K by rw [hK.card_eq]; omega)
      exact hfree T ⟨hK.isClique.subset (Finset.coe_subset.mpr hTK), hTcard⟩
    omega
  exact ⟨hcomp, hω⟩

/-- Equivalence between `IsCompleteMultipartiteOn G S 2 P` and
`(G.induce S).IsCompleteBipartite`. -/
theorem isCompleteMultipartiteOn_two_iff_isCompleteBipartite [Finite V] (G : SimpleGraph V)
    (S : Set V) :
    (∃ P : Fin 2 → Finset V, IsCompleteMultipartiteOn G S P) ↔
      (G.induce S).IsCompleteBipartite := by
  classical
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨P, hP⟩
    let A : Set S := {v : S | v.1 ∈ P 0}
    let B : Set S := {v : S | v.1 ∈ P 1}
    refine ⟨A, B, ?_, ?_, ?_, ?_, fun u v ↦ ⟨fun huv ↦ ?_, fun huv ↦ ?_⟩⟩
    · obtain ⟨a, ha⟩ := hP.1 0
      exact ⟨⟨a, hP.2.2.1 ▸ Set.mem_iUnion.mpr ⟨0, ha⟩⟩, ha⟩
    · obtain ⟨b, hb⟩ := hP.1 1
      exact ⟨⟨b, hP.2.2.1 ▸ Set.mem_iUnion.mpr ⟨1, hb⟩⟩, hb⟩
    · rw [Set.disjoint_left]
      intro v hvA hvB
      exact Finset.disjoint_left.mp (hP.2.1 (by decide : (0 : Fin 2) ≠ 1)) hvA hvB
    · ext v
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      have hv : v.1 ∈ ⋃ i : Fin 2, (P i : Set V) := hP.2.2.1.symm ▸ v.2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · have hu : u.1 ∈ ⋃ i : Fin 2, (P i : Set V) := hP.2.2.1.symm ▸ u.2
      have hv : v.1 ∈ ⋃ i : Fin 2, (P i : Set V) := hP.2.2.1.symm ▸ v.2
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
      have hne_val : u.1 ≠ v.1 := fun h ↦ huv.ne (Subtype.ext h)
      fin_cases i <;> fin_cases j
      · exact absurd huv (hP.2.2.2.1 0 hi hj hne_val)
      · exact Or.inl ⟨hi, hj⟩
      · exact Or.inr ⟨hi, hj⟩
      · exact absurd huv (hP.2.2.2.1 1 hi hj hne_val)
    · rcases huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact hP.2.2.2.2 (by decide : (0 : Fin 2) ≠ 1) huA hvB
      · exact hP.2.2.2.2 (by decide : (1 : Fin 2) ≠ 0) huB hvA
  · rintro ⟨A, B, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, hdisj, hunion, hadj⟩
    let Af : Finset V := Finset.univ.filter fun v ↦ ∃ hv : v ∈ S, ⟨v, hv⟩ ∈ A
    let Bf : Finset V := Finset.univ.filter fun v ↦ ∃ hv : v ∈ S, ⟨v, hv⟩ ∈ B
    let P : Fin 2 → Finset V := fun i ↦ if i = 0 then Af else Bf
    have hP0 : P 0 = Af := by simp [P]
    have hP1 : P 1 = Bf := by simp [P]
    refine ⟨P, fun i ↦ ?_, fun i j hij ↦ ?_, Set.ext fun v ↦ ?_, fun i ↦ ?_,
      fun i j hij u hu v hv ↦ ?_⟩
    · fin_cases i
      · simp only [P]
        exact ⟨a₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₀.2, ha₀⟩⟩
      · simp only [P, Fin.isValue]
        exact ⟨b₀.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₀.2, hb₀⟩⟩
    · fin_cases i <;> fin_cases j <;> try contradiction
      · simp only [P, Fin.isValue, Finset.disjoint_left]
        rintro v hvA hvB
        obtain ⟨hvS, hvA'⟩ := (Finset.mem_filter.mp hvA).2
        obtain ⟨_, hvB'⟩ := (Finset.mem_filter.mp hvB).2
        exact Set.disjoint_left.mp hdisj hvA' hvB'
      · simp only [P, Fin.isValue, Finset.disjoint_left]
        rintro v hvB hvA
        obtain ⟨hvS, hvB'⟩ := (Finset.mem_filter.mp hvB).2
        obtain ⟨_, hvA'⟩ := (Finset.mem_filter.mp hvA).2
        exact Set.disjoint_left.mp hdisj hvA' hvB'
    · simp only [Set.mem_iUnion, Finset.mem_coe]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · simp only [P] at hi; exact (Finset.mem_filter.mp hi).2.1
        · simp only [P, Fin.isValue] at hi
          exact (Finset.mem_filter.mp hi).2.1
      · intro hvS
        have hvAB : (⟨v, hvS⟩ : S) ∈ A ∪ B := hunion.symm ▸ Set.mem_univ _
        rcases hvAB with hvA | hvB
        · exact ⟨0, hP0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hvA⟩⟩
        · exact ⟨1, hP1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, hvB⟩⟩
    · fin_cases i
      · simp only [P]; rintro u hu v hv huv hadj_uv
        obtain ⟨huS, huA⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨hvS, hvA⟩ := (Finset.mem_filter.mp hv).2
        rcases (hadj ⟨u, huS⟩ ⟨v, hvS⟩).mp hadj_uv with ⟨_, hvB⟩ | ⟨huB, _⟩
        · exact Set.disjoint_left.mp hdisj hvA hvB
        · exact Set.disjoint_left.mp hdisj huA huB
      · simp only [P, Fin.isValue]; rintro u hu v hv huv hadj_uv
        obtain ⟨huS, huB⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨hvS, hvB⟩ := (Finset.mem_filter.mp hv).2
        rcases (hadj ⟨u, huS⟩ ⟨v, hvS⟩).mp hadj_uv with ⟨huA, _⟩ | ⟨_, hvA⟩
        · exact Set.disjoint_left.mp hdisj huA huB
        · exact Set.disjoint_left.mp hdisj hvA hvB
    · fin_cases i <;> fin_cases j <;> try contradiction
      · simp only [P, Fin.isValue] at hu hv
        obtain ⟨huS, huA⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨hvS, hvB⟩ := (Finset.mem_filter.mp hv).2
        exact (hadj ⟨u, huS⟩ ⟨v, hvS⟩).mpr (Or.inl ⟨huA, hvB⟩)
      · simp only [P, Fin.isValue] at hu hv
        obtain ⟨huS, huB⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨hvS, hvA⟩ := (Finset.mem_filter.mp hv).2
        exact (hadj ⟨u, huS⟩ ⟨v, hvS⟩).mpr (Or.inr ⟨huB, hvA⟩)

/-- Local vertex/edge clique numbers agree with `r` on a complete `r`-partite partition of
`G.support` (`r ≥ 2`). -/
theorem localCliqueNum_eq_of_isCompleteMultipartiteOn_support [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hr : 2 ≤ r) {P : Fin r → Finset V} (hP : IsCompleteMultipartiteOn G G.support P) :
    (∀ v ∈ G.support, G.vertexCliqueNum v = r) ∧
      (∀ u v, G.Adj u v → G.edgeCliqueNum s(u, v) = r) :=
  SimpleGraph.localCliqueNum_eq_of_partition_support hr hP.1 hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2

/-- When `G.support` is partitioned as a complete `r`-partite graph with `2 ≤ r`,
`G.cliqueNum = r`. -/
theorem cliqueNum_eq_of_isCompleteMultipartiteOn_support [Finite V] {G : SimpleGraph V}
    {r : ℕ} (hr : 2 ≤ r) {P : Fin r → Finset V} (hP : IsCompleteMultipartiteOn G G.support P) :
    G.cliqueNum = r := by
  have ⟨i₀⟩ := Fin.pos_iff_nonempty.mp (by omega : 0 < r)
  obtain ⟨v₀, hv₀⟩ := hP.1 i₀
  have hv₀_supp : v₀ ∈ G.support := hP.2.2.1 ▸ Set.mem_iUnion.mpr ⟨i₀, hv₀⟩
  have hv_cl := (localCliqueNum_eq_of_isCompleteMultipartiteOn_support hr hP).1 v₀ hv₀_supp
  refine le_antisymm ?_ (hv_cl ▸ G.vertexCliqueNum_le_cliqueNum v₀)
  by_contra! hgt
  obtain ⟨K, hK⟩ := SimpleGraph.exists_isNClique_cliqueNum (G := G)
  have hK2 : 2 ≤ #K := by rw [hK.card_eq]; omega
  have hK_supp : (K : Set V) ⊆ G.support := fun v hv ↦ by
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne hK2 v
    exact ⟨w, hK.isClique hv hw hwv.symm⟩
  have hpick : ∀ v ∈ K, ∃ i : Fin r, v ∈ P i := fun v hv ↦ by
    have : v ∈ ⋃ i, (P i : Set V) := hP.2.2.1.symm ▸ hK_supp hv
    simpa using this
  let f : K → Fin r := fun v ↦ (hpick v.1 v.2).choose
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    exact hP.2.2.2.1 (f x) (hpick x.1 x.2).choose_spec (hxy ▸ (hpick y.1 y.2).choose_spec)
      hne' (hK.isClique x.2 y.2 hne')
  have hle := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_coe, hK.card_eq, Fintype.card_fin] at hle
  omega

/-- If `G.induce G.support` is complete multipartite and `G.edgeFinset.Nonempty`, then
`2 ≤ G.cliqueNum` and `G.support` admits a `Fin G.cliqueNum → Finset V` complete multipartite
partition. -/
theorem exists_isCompleteMultipartiteOn_support_of_induce [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    (hcm : (G.induce G.support).IsCompleteMultipartite) :
    2 ≤ G.cliqueNum ∧
      ∃ P : Fin G.cliqueNum → Finset V, IsCompleteMultipartiteOn G G.support P := by
  classical
  obtain ⟨e₀, he₀⟩ := hE
  have hsupp_ne : G.support.Nonempty := by
    induction e₀ using Sym2.ind with
    | _ u v => exact ⟨u, (G.mem_edgeFinset.mp he₀).mem_support_left⟩
  have h2 : 2 ≤ G.cliqueNum := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      exact (G.two_le_edgeCliqueNum_of_adj (G.mem_edgeFinset.mp he₀)).trans
        (G.edgeCliqueNum_le_cliqueNum _)
  obtain ⟨r, p, hp, ⟨iso⟩⟩ :=
    (SimpleGraph.isCompleteMultipartite_iff_exists_iso_completeMultipartiteGraphFin
      (G.induce G.support)).mp hcm
  let P : Fin r → Finset V := fun i ↦
    Finset.univ.filter fun v ↦ ∃ hv : v ∈ G.support, (iso ⟨v, hv⟩).1 = i
  have hP : IsCompleteMultipartiteOn G G.support P := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, Set.ext fun v ↦ ?_, fun i u hu v hv huv hadj ↦ ?_,
      fun i j hij u hu v hv ↦ ?_⟩
    · let z := iso.symm ⟨i, ⟨0, hp i⟩⟩
      exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, by simp [z]⟩⟩
    · dsimp only [P]
      rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨hvS, hi⟩ := (Finset.mem_filter.mp hvi).2
      obtain ⟨_, hj⟩ := (Finset.mem_filter.mp hvj).2
      exact hij (hi.symm.trans hj)
    · simp only [P, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h, _⟩ ↦ h, fun hv ↦ ⟨(iso ⟨v, hv⟩).1, hv, rfl⟩⟩
    · obtain ⟨huS, hui⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hvS, hvi⟩ := (Finset.mem_filter.mp hv).2
      have hadj' : (G.induce G.support).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
      rw [← iso.map_rel_iff] at hadj'
      exact hadj' (hui.trans hvi.symm)
    · obtain ⟨huS, hui⟩ := (Finset.mem_filter.mp hu).2
      obtain ⟨hvS, hvi⟩ := (Finset.mem_filter.mp hv).2
      change (G.induce G.support).Adj ⟨u, huS⟩ ⟨v, hvS⟩
      rw [← iso.map_rel_iff]
      change (iso ⟨u, huS⟩).1 ≠ (iso ⟨v, hvS⟩).1
      rwa [hui, hvi]
  have hr2 : 2 ≤ r := by
    obtain ⟨u, v, huv⟩ : ∃ u v : G.support, (G.induce G.support).Adj u v := by
      induction e₀ using Sym2.ind with
      | _ u v =>
        have h := G.mem_edgeFinset.mp he₀
        exact ⟨⟨u, h.mem_support_left⟩, ⟨v, h.mem_support_right⟩, h⟩
    have hne_i : (iso u).1 ≠ (iso v).1 := (iso.map_rel_iff.mpr huv)
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨(iso u).1⟩).ne'
    by_contra! hlt
    have hr_eq : r = 1 := by omega
    subst hr_eq
    exact hne_i (Subsingleton.elim _ _)
  have hr_eq : r = G.cliqueNum :=
    (cliqueNum_eq_of_isCompleteMultipartiteOn_support hr2 hP).symm
  subst hr_eq
  exact ⟨h2, P, hP⟩

/-- For any finite graph `G` with `G.support` partitioned as a complete `r`-partite graph with
equal part sizes (`∀ i, #(P i) = t`), `G.induce G.support` is isomorphic to
`completeEquipartiteGraph r t`. -/
theorem isRegularCompleteMultipartite_induce_of_equal_parts [Finite V] {G : SimpleGraph V}
    {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t) {P : Fin r → Finset V}
    (hP : IsCompleteMultipartiteOn G G.support P) (hcard : ∀ i, #(P i) = t) :
    IsRegularCompleteMultipartite (G.induce G.support) := by
  classical
  have := Fintype.ofFinite V
  have ⟨iso⟩ : Nonempty (G.induce G.support ≃g
      SimpleGraph.completeMultipartiteGraphFin (fun i ↦ #(P i))) :=
    ⟨isoCompleteMultipartiteGraphFinOfParts hP⟩
  let iso2 : SimpleGraph.completeMultipartiteGraphFin (fun i ↦ #(P i)) ≃g
      SimpleGraph.completeEquipartiteGraph r t :=
    { toFun := fun ⟨i, x⟩ ↦ (i, finCongr (hcard i) x)
      invFun := fun ⟨i, x⟩ ↦ ⟨i, (finCongr (hcard i)).symm x⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ by simp
      map_rel_iff' := Iff.rfl }
  exact ⟨r, t, hr, ht, ⟨iso.trans iso2⟩⟩

end MultipartitePredicates

end Papers.arxiv_2510_26410
