module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Allen, Julia Böttcher, Jasmin Katz,
   "Bounds for Hypergraph Universality", arXiv:2511.23341, https://arxiv.org/abs/2511.23341.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23341.EmbeddingStrategy
public import Papers.arxiv_2511_23341.PseudorandomLemma

import Mathlib.Tactic.Positivity

/-!
# Main Universality Upper Bound (`arXiv:2511.23341`)

Combines **Proposition 4.2(c)** (`modelprops_c_repaired`), **Lemma 4.5** (`lem_pseudorandom`),
and the deterministic embedding theorem (`isUniversalFor_of_isPseudorandom`) to establish
**Theorem 1.1** (`thm:main`, `main.tex:113-116`) of Allen, Böttcher, and Katz, *Bounds for
Hypergraph Universality* (`arXiv:2511.23341`), using only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2511_23341

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

private lemma exists_mem_inter_of_measureReal_gt_half {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {A B : Set α}
    (hB_meas : MeasurableSet B)
    (hA : (1 / 2 : ℝ) < μ.real A) (hB : (1 / 2 : ℝ) < μ.real B) :
    (A ∩ B).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint A B := Set.disjoint_iff_inter_eq_empty.mpr hne
  have hunion : μ.real (A ∪ B) = μ.real A + μ.real B :=
    measureReal_union hdisj hB_meas
  have hle : μ.real (A ∪ B) ≤ 1 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := μ) (s := A ∪ B))
  linarith

private lemma measurableSet_of_uniformHypergraph {r : ℕ} {V : Type*} [Finite V]
    (S : Set (TauCeti.UniformHypergraph r V)) : MeasurableSet S := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Finite (TauCeti.UniformHypergraph r V) :=
    Finite.of_injective TauCeti.UniformHypergraph.edges
      fun _ _ h => TauCeti.UniformHypergraph.ext h
  have hsingleton : ∀ Γ : TauCeti.UniformHypergraph r V,
      MeasurableSet ({Γ} : Set (TauCeti.UniformHypergraph r V)) := by
    intro Γ
    have heq : ({Γ} : Set (TauCeti.UniformHypergraph r V)) =
        (⋂ e ∈ Γ.edges, {H | e ∈ H.edges}) ∩
          ⋂ e ∈ (Finset.univ.filter fun s : Finset V => s.card = r) \ Γ.edges,
            {H | e ∉ H.edges} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      constructor
      · rintro rfl
        exact ⟨fun _ he => he, fun _ h => h.2⟩
      · rintro ⟨h1, h2⟩
        apply TauCeti.UniformHypergraph.ext
        ext e
        refine ⟨fun heH => ?_, fun heΓ => h1 e heΓ⟩
        by_contra heΓ
        exact h2 e ⟨H.edge_card e heH, heΓ⟩ heH
    rw [heq]
    refine MeasurableSet.inter
      (MeasurableSet.biInter Γ.edges.countable_toSet fun e _ => measurableSet_mem_edges e)
      (MeasurableSet.biInter (Finset.countable_toSet _) fun e _ =>
        (measurableSet_mem_edges e).compl)
  rw [← Set.biUnion_of_singleton S]
  exact MeasurableSet.biUnion (Set.toFinite S).countable fun Γ _ => hsingleton Γ

/-- **Theorem 1.1** (`thm:main`, `main.tex:113-116`): for any integers `D, r ≥ 2`, there exists a
positive constant `C = C(D, r)` such that for all sufficiently large `n`, there exists an
`ℋ^{(r)}(n, D)`-universal `r`-uniform hypergraph with at most
`C * n^(r - 1/D) * (log₂ n)^(2/D) * (log₂ log₂ n)^(2r + 1)` edges. -/
theorem thm_main {D r : ℕ} (hD : 2 ≤ D) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
        (Γ : TauCeti.UniformHypergraph r V),
        IsUniversalFor (DegenerateClass r n D) Γ ∧
        (Γ.edges.card : ℝ) ≤
          C * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) *
            (log2 (n : ℝ)) ^ (2 / (D : ℝ)) *
            (log2 (log2 (n : ℝ))) ^ (2 * r + 1) := by
  let C : ℝ := 2 * (400 * (3 : ℝ) ^ D * (r : ℝ)) ^ r
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ?_⟩
  have hEdge := (modelprops_c_repaired hr hD).2.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by
    norm_num))
  have hPseudo := (lem_pseudorandom hr hD).eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by
    norm_num))
  have hEmbed := isUniversalFor_of_isPseudorandom hr hD
  filter_upwards [hEdge, hPseudo, hEmbed] with n hEdge_n hPseudo_n hEmbed_n
  set B : ℝ := C * (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
    (log2 (n : ℝ)) ^ (2 / (D : ℝ)) * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ))
  have hEdge_eq :
      {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | (Γ.edges.card : ℝ) ≤ B} =
      {Γ | (Γ.edges.card : ℝ) ≤
        2 * (400 * (3 : ℝ) ^ D * (r : ℝ)) ^ r *
          (log2 (log2 (n : ℝ))) ^ (2 * r + 1) *
          (log2 (n : ℝ)) ^ (2 / (D : ℝ)) *
          (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ))} := rfl
  have hPseudo_eq :
      {Γ : TauCeti.UniformHypergraph r (BlockVertex r n D) | IsPseudorandom r n D Γ} =
      {Γ | ∀ (t : ℕ), 1 ≤ t → t ≤ n →
        ∀ (ℬ : Fin t → Finset (Finset (BlockVertex r n D))), IsWellBehaved r n D ℬ →
          ∀ (k : Fin (numBlocks n D)) (j : Fin (numSubBlocks n)),
            min (1 / 16 : ℝ)
              ((t : ℝ) / 4 * (log2 (n : ℝ)) ^ 2 * (log2 (log2 (n : ℝ))) ^ D *
                (n : ℝ) ^ ((D : ℝ) ^ (-(k.1 : ℤ)) - 1)) *
              ((subBlockSet r n D k j).card : ℝ) ≤
            (((subBlockSet r n D k j).filter fun u => ∃ i : Fin t, ℬ i ⊆ link Γ u).card : ℝ)} := by
    ext Γ
    simp only [Set.mem_ofPred_eq, isPseudorandom_def]
  obtain ⟨Γ, hΓ_edge, hΓ_pseudo⟩ := exists_mem_inter_of_measureReal_gt_half
    (measurableSet_of_uniformHypergraph _)
    (hEdge_eq ▸ hEdge_n) (hPseudo_eq ▸ hPseudo_n)
  refine ⟨BlockVertex r n D, inferInstance, inferInstance, Γ, hEmbed_n Γ hΓ_pseudo, ?_⟩
  have hB_rearr : B =
      C * (n : ℝ) ^ ((r : ℝ) - 1 / (D : ℝ)) *
        (log2 (n : ℝ)) ^ (2 / (D : ℝ)) *
        (log2 (log2 (n : ℝ))) ^ (2 * r + 1) := by
    dsimp only [B]; ring
  exact hB_rearr ▸ hΓ_edge

end Papers.arxiv_2511_23341
