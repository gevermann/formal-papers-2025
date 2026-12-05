module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Stargalla, Friedrich Wagner,
   "Optimized Qubit Routing for Commuting Gates via Integer Programming", arXiv:2507.12199 (v1),
   https://arxiv.org/abs/2507.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2507_12199.ImplicationPolytope

/-!
# Two-Outcome Bipartite Implication Polytopes and $1$-Block Coverings

This module formalizes the two-outcome ($\gamma = 2$, modeled on `Fin 2`) specialization of the
bipartite implication polytope $BIP(M)$, its facet and linear descriptions via inclusion-maximal
$1$-blocks, the sharp implicit-equality characterization with an explicit counterexample to the
unguarded fiber-product claim, and the $1$-block covering integer-point equivalence and lifted
neighborhood-dominance blocks from Appendix B.2 and B.2.1 of `arXiv:2507.12199v1`.

Given finite index types `α`, `β`, `γ` and maps `M : α × β → γ` (specializing to `γ = Fin 2` and
graph adjacency maps `M_H : V × V → Fin 2`), we establish:
- $1$-blocks `IsOneBlock`, inclusion-maximal $1$-blocks `IsMaximalOneBlock`, validity of $1$-block
  inequalities on `bipartiteImplicationPolytope M`, induced exposed faces `oneBlockFace`, and the
  sharp $1$-block implicit-equality criterion `oneBlock_eq_on_bipartiteImplicationPolytope_iff`,
- exact decomposition of every $n$-block inequality for `M : α × β → Fin 2` into valid $1$-block
  and simplex-bound summands, yielding the $\gamma = 2$ facet classification
  `isFacet_bipartiteImplicationPolytope_fin_two` and unconditional linear H-description
  `mem_bipartiteImplicationPolytope_fin_two_iff_maximal_oneBlock`,
- the sharp $\gamma = 2$ implicit-equality characterizations
  `nBlock_eq_on_bipartiteImplicationPolytope_fin_two` and
  `exists_nontrivial_affineEq_bipartiteImplicationPolytope_fin_two_iff`, together with the explicit
  `Fin 2 × Fin 2 → Fin 2` counterexample `counterexampleMapGamma2`,
- $1$-block coverings `IsOneBlockFamilyCover`, the covering relaxation `oneBlockCoverPolytope`,
  integer-point equivalence `oneBlockCoverPolytope_int_eq`, and neighborhood-dominance expanded
  $1$-block coverings `isOneBlockFamilyCover_expandedGraphBlocks` and
  `isOneBlockFamilyCover_symmetricExpandedGraphBlocks` for any simple graph `H : SimpleGraph V`.

## Main declarations

- `Papers.arxiv_2507_12199.IsOneBlock`, `IsMaximalOneBlock`, `oneBlockFace`: $1$-block predicates
  and induced faces of $BIP(M)$.
- `Papers.arxiv_2507_12199.isFacet_bipartiteImplicationPolytope_fin_two`,
  `mem_bipartiteImplicationPolytope_fin_two_iff_maximal_oneBlock`: $\gamma = 2$ facet classification
  and full linear inequality description of $BIP(M)$.
- `Papers.arxiv_2507_12199.oneBlock_eq_on_bipartiteImplicationPolytope_iff`,
  `nBlock_eq_on_bipartiteImplicationPolytope_fin_two`,
  `exists_nontrivial_affineEq_bipartiteImplicationPolytope_fin_two_iff`: sharp implicit-equality
  characterizations requiring `I = Finset.univ ∨ J = Finset.univ`.
- `Papers.arxiv_2507_12199.counterexampleMapGamma2`,
  `counterexampleMapGamma2_not_eq_at_one_one`,
  `counterexampleMapGamma2_every_affineEq_trivial`: explicit counterexample refuting the unguarded
  $\gamma = 2$ implicit-equality claim.
- `Papers.arxiv_2507_12199.IsOneBlockFamilyCover`, `oneBlockCoverPolytope`,
  `oneBlockCoverPolytope_int_eq`, `graphImplicationMap`, `expandedEdgeBlock`,
  `expandedNonEdgeBlock`, `expandedGraphBlocks`, `symmetricExpandedGraphBlocks`: $1$-block covering
  relaxations and lifted graph neighborhood-dominance coverings.

## Source correspondence

- `ifthen:gamma2case` (`content.tex` lines 1481–1515): `IsMaximalOneBlock`,
  `isFacet_bipartiteImplicationPolytope_fin_two`,
  `mem_bipartiteImplicationPolytope_fin_two_iff_maximal_oneBlock`,
  `oneBlock_eq_on_bipartiteImplicationPolytope_iff`,
  `nBlock_eq_on_bipartiteImplicationPolytope_fin_two`,
  `exists_nontrivial_affineEq_bipartiteImplicationPolytope_fin_two_iff`.
- `sec:few_constraints` and `model:2model_z_1block1_1`–`model:2model_z_1block0_2` (`content.tex`
  lines 744–747 and 1559–1597): `IsOneBlockFamilyCover`, `oneBlockCoverPolytope`,
  `oneBlockCoverPolytope_int_eq`, `isOneBlockFamilyCover_expandedGraphBlocks`,
  `isOneBlockFamilyCover_symmetricExpandedGraphBlocks`.

## Formalization Notes

In `arXiv:2507.12199v1` (`content.tex` lines 1495–1500 and 1514), the implicit-equality analysis
for $\gamma = 2$ states that $x(I) + y(J) = 1 + z_1$ holds on $BIP(M)$ (and that $BIP(M)$ admits an
additional linearly independent valid equation) whenever $M^{-1}(1) = I \times J$. When
$I \neq [\alpha]$ and $J \neq [\beta]$, any pair $(i_0, j_0) \in ([\alpha] \setminus I) \times
([\beta] \setminus J)$ satisfies $M(i_0, j_0) \neq 1$, so the vertex corresponding to $(i_0, j_0)$
yields $x(I) + y(J) = 0 \neq 1 = 1 + z_1$, as witnessed by `counterexampleMapGamma2`. The sharp
necessary and sufficient condition additionally requires $I = [\alpha]$ or $J = [\beta]$
(`oneBlock_eq_on_bipartiteImplicationPolytope_iff` and
`exists_nontrivial_affineEq_bipartiteImplicationPolytope_fin_two_iff`). All declarations in this
module are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_12199

private lemma exists_mem_of_subset_of_ne {ι : Type*} {s t : Finset ι}
    (hsub : s ⊆ t) (hne : s ≠ t) : ∃ x ∈ t, x ∉ s := by
  by_contra hall
  push Not at hall
  exact hne (Finset.Subset.antisymm hsub hall)

/-! ### $1$-Block Inequalities and Inclusion-Maximal $1$-Blocks -/

section OneBlockAPI

variable {α β γ : Type*}

/-- Predicate that `I × J` is a **$1$-block** of `M` for outcome `l : γ`, i.e., every pair
`(i, j) ∈ I × J` maps to `l` under `M`. -/
def IsOneBlock (M : α × β → γ) (l : γ) (I : Finset α) (J : Finset β) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, M (i, j) = l

theorem isOneBlock_def (M : α × β → γ) (l : γ) (I : Finset α) (J : Finset β) :
    IsOneBlock M l I J = (∀ i ∈ I, ∀ j ∈ J, M (i, j) = l) := by rfl

@[simp, grind =]
theorem isOneBlock_iff {M : α × β → γ} {l : γ} {I : Finset α} {J : Finset β} :
    IsOneBlock M l I J ↔ ∀ i ∈ I, ∀ j ∈ J, M (i, j) = l := by rfl

/-- Predicate that `I × J` is an **inclusion-maximal $1$-block** of `M` for outcome `l : γ`:
`I × J` is contained in `M⁻¹(l)` and no $1$-block `I' × J'` contained in `M⁻¹(l)` strictly
contains `I × J`. -/
def IsMaximalOneBlock (M : α × β → γ) (l : γ) (I : Finset α) (J : Finset β) : Prop :=
  IsOneBlock M l I J ∧
    ∀ (I' : Finset α) (J' : Finset β),
      IsOneBlock M l I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J

theorem isMaximalOneBlock_def (M : α × β → γ) (l : γ) (I : Finset α) (J : Finset β) :
    IsMaximalOneBlock M l I J =
      (IsOneBlock M l I J ∧ ∀ (I' : Finset α) (J' : Finset β),
        IsOneBlock M l I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J) := by rfl

@[simp, grind =]
theorem isMaximalOneBlock_iff {M : α × β → γ} {l : γ} {I : Finset α} {J : Finset β} :
    IsMaximalOneBlock M l I J ↔
      IsOneBlock M l I J ∧ ∀ (I' : Finset α) (J' : Finset β),
        IsOneBlock M l I' J' → I ×ˢ J ⊆ I' ×ˢ J' → I' ×ˢ J' = I ×ˢ J := by rfl

private lemma subset_of_product_subset {I I' : Finset α} {J J' : Finset β}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hsub : I ×ˢ J ⊆ I' ×ˢ J') :
    I ⊆ I' ∧ J ⊆ J' := by
  rcases hI with ⟨i₀, hi₀⟩
  rcases hJ with ⟨j₀, hj₀⟩
  refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hmem : (i, j₀) ∈ I' ×ˢ J' := hsub (Finset.mem_product.mpr ⟨hi, hj₀⟩)
    exact (Finset.mem_product.mp hmem).1
  · have hmem : (i₀, j) ∈ I' ×ˢ J' := hsub (Finset.mem_product.mpr ⟨hi₀, hj⟩)
    exact (Finset.mem_product.mp hmem).2

/-- Every $1$-block of `M` on finite index sets is contained in an inclusion-maximal $1$-block. -/
theorem exists_isMaximalOneBlock_superset [Finite α] [Finite β]
    {M : α × β → γ} {l : γ} {I : Finset α} {J : Finset β} (h : IsOneBlock M l I J) :
    ∃ (I' : Finset α) (J' : Finset β),
      IsMaximalOneBlock M l I' J' ∧ I ×ˢ J ⊆ I' ×ˢ J' := by
  classical
  cases nonempty_fintype α
  cases nonempty_fintype β
  let S : Finset (Finset α × Finset β) :=
    Finset.univ.filter fun PJ ↦ IsOneBlock M l PJ.1 PJ.2 ∧ I ×ˢ J ⊆ PJ.1 ×ˢ PJ.2
  have hS_ne : S.Nonempty :=
    ⟨(I, J), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, Finset.Subset.rfl⟩⟩
  obtain ⟨⟨I', J'⟩, hmem, hmax⟩ :=
    Finset.exists_max_image S (fun PJ ↦ (PJ.1 ×ˢ PJ.2).card) hS_ne
  rcases (Finset.mem_filter.mp hmem).2 with ⟨h1, hsub⟩
  refine ⟨I', J', ⟨h1, fun I'' J'' h1'' hsub'' ↦ ?_⟩, hsub⟩
  have hmem'' : (I'', J'') ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'', hsub.trans hsub''⟩
  exact (Finset.eq_of_subset_of_card_le hsub'' (hmax (I'', J'') hmem'')).symm

section PolytopeAPI

variable [Fintype α] [Fintype β] [Fintype γ]

/-- Face of $BIP(M)$ induced by the $1$-block inequality
`(∑ i ∈ I, x_i) + (∑ j ∈ J, y_j) ≤ 1 + z_l`. -/
def oneBlockFace (M : α × β → γ) (l : γ) (I : Finset α) (J : Finset β) :
    Set ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
  {p ∈ bipartiteImplicationPolytope M |
    (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2 l}

theorem oneBlockFace_def (M : α × β → γ) (l : γ) (I : Finset α) (J : Finset β) :
    oneBlockFace M l I J =
      {p ∈ bipartiteImplicationPolytope M |
        (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2 l} := by rfl

@[simp, grind =]
theorem mem_oneBlockFace_iff {M : α × β → γ} {l : γ} {I : Finset α} {J : Finset β}
    {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} :
    p ∈ oneBlockFace M l I J ↔
      p ∈ bipartiteImplicationPolytope M ∧
        (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2 l := by rfl

omit [Fintype γ] in
private lemma oneBlock_sum_weights (M : α × β → γ) (l : γ) (I : Finset α) (J : Finset β)
    (w : α × β → ℝ) :
    (∑ i ∈ I, (∑ ij : α × β, w ij • bipVertex M ij).1 i) +
        (∑ j ∈ J, (∑ ij : α × β, w ij • bipVertex M ij).2.1 j) =
      ∑ ij : α × β,
        w ij * ((∑ i ∈ I, (bipVertex M ij).1 i) + (∑ j ∈ J, (bipVertex M ij).2.1 j)) ∧
    (∑ ij : α × β, w ij • bipVertex M ij).2.2 l =
      ∑ ij : α × β, w ij * (bipVertex M ij).2.2 l := by
  have hf1 : ∑ i ∈ I, (∑ ij : α × β, w ij • bipVertex M ij).1 i =
      ∑ ij : α × β, w ij * ∑ i ∈ I, (bipVertex M ij).1 i := by
    simp_rw [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_comm
  have hf2 : ∑ j ∈ J, (∑ ij : α × β, w ij • bipVertex M ij).2.1 j =
      ∑ ij : α × β, w ij * ∑ j ∈ J, (bipVertex M ij).2.1 j := by
    simp_rw [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  refine ⟨?_, by simp [Prod.snd_sum]⟩
  rw [hf1, hf2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ij _ ↦ by ring

omit [Fintype α] [Fintype β] [Fintype γ] in
private lemma oneBlock_bipVertex_le {M : α × β → γ} {l : γ} {I : Finset α} {J : Finset β}
    (h : IsOneBlock M l I J) (ij : α × β) :
    (∑ i ∈ I, (bipVertex M ij).1 i) + (∑ j ∈ J, (bipVertex M ij).2.1 j) ≤
      1 + (bipVertex M ij).2.2 l := by
  classical
  rcases ij with ⟨i₀, j₀⟩
  simp only [bipVertex_fst_apply, bipVertex_snd_fst_apply, bipVertex_snd_snd_apply,
    Finset.sum_ite_eq']
  by_cases hi : i₀ ∈ I <;> by_cases hj : j₀ ∈ J
  · simp [hi, hj, (h i₀ hi j₀ hj).symm]
  · by_cases hM : l = M (i₀, j₀) <;> simp [hi, hj, hM]
  · by_cases hM : l = M (i₀, j₀) <;> simp [hi, hj, hM]
  · by_cases hM : l = M (i₀, j₀) <;> simp [hi, hj, hM]

/-- Validity of any $1$-block inequality `(∑ i ∈ I, x_i) + (∑ j ∈ J, y_j) ≤ 1 + z_l` on the
bipartite implication polytope $BIP(M)$. -/
theorem oneBlock_le_of_mem_bipartiteImplicationPolytope
    {M : α × β → γ} {l : γ} {I : Finset α} {J : Finset β} (h : IsOneBlock M l I J)
    {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} (hp : p ∈ bipartiteImplicationPolytope M) :
    (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 1 + p.2.2 l := by
  obtain ⟨w, hw_nn, hw_sum, rfl⟩ := mem_bipartiteImplicationPolytope_iff_exists_weights.mp hp
  rcases oneBlock_sum_weights M l I J w with ⟨h12, h3⟩
  rw [h12, h3]
  calc
    ∑ ij : α × β, w ij * ((∑ i ∈ I, (bipVertex M ij).1 i) + (∑ j ∈ J, (bipVertex M ij).2.1 j))
      ≤ ∑ ij : α × β, w ij * (1 + (bipVertex M ij).2.2 l) :=
        Finset.sum_le_sum fun ij _ ↦
          mul_le_mul_of_nonneg_left (oneBlock_bipVertex_le h ij) (hw_nn ij)
    _ = 1 + ∑ ij : α × β, w ij * (bipVertex M ij).2.2 l := by
        simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hw_sum]

/-- **Sharp $1$-Block Implicit-Equality Characterization**: a $1$-block equation
`(∑ i ∈ I, x_i) + (∑ j ∈ J, y_j) = 1 + z_l` holds throughout $BIP(M)$ if and only if
`M⁻¹(l) = I × J` and either `I = Finset.univ` or `J = Finset.univ`. -/
theorem oneBlock_eq_on_bipartiteImplicationPolytope_iff [DecidableEq γ]
    {M : α × β → γ} {l : γ} {I : Finset α} {J : Finset β} :
    (∀ p ∈ bipartiteImplicationPolytope M,
      (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) = 1 + p.2.2 l) ↔
      (Finset.univ.filter fun ij : α × β ↦ M ij = l) = I ×ˢ J ∧
        (I = Finset.univ ∨ J = Finset.univ) := by
  classical
  constructor
  · intro hall
    have hvert : ∀ (i₀ : α) (j₀ : β),
        (if i₀ ∈ I then (1 : ℝ) else 0) + (if j₀ ∈ J then 1 else 0) =
          1 + if l = M (i₀, j₀) then 1 else 0 := fun i₀ j₀ ↦ by
      have hv := hall (bipVertex M (i₀, j₀)) (bipVertex_mem_bipartiteImplicationPolytope M (i₀, j₀))
      simpa [Finset.sum_ite_eq'] using hv
    refine ⟨?_, ?_⟩
    · ext ⟨i₀, j₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      have hv := hvert i₀ j₀
      constructor
      · intro hM
        simp only [hM, ↓reduceIte] at hv
        by_cases hi : i₀ ∈ I <;> by_cases hj : j₀ ∈ J <;> simp [hi, hj] at hv
        · exact ⟨hi, hj⟩
        · norm_num at hv
      · rintro ⟨hi, hj⟩
        simp only [hi, hj, ↓reduceIte] at hv
        by_cases hM : l = M (i₀, j₀)
        · exact hM.symm
        · simp [hM] at hv
    · by_contra hnot
      push Not at hnot
      obtain ⟨i₀, _, hi₀⟩ := exists_mem_of_subset_of_ne (Finset.subset_univ I) hnot.1
      obtain ⟨j₀, _, hj₀⟩ := exists_mem_of_subset_of_ne (Finset.subset_univ J) hnot.2
      have hv := hvert i₀ j₀
      simp only [hi₀, hj₀, ↓reduceIte, add_zero] at hv
      by_cases hM : l = M (i₀, j₀) <;> simp [hM] at hv; linarith
  · rintro ⟨hfib, hfull⟩ p hp
    have hvert_eq : ∀ ij : α × β,
        (∑ i ∈ I, (bipVertex M ij).1 i) + (∑ j ∈ J, (bipVertex M ij).2.1 j) =
          1 + (bipVertex M ij).2.2 l := by
      rintro ⟨i₀, j₀⟩
      have hiff : M (i₀, j₀) = l ↔ i₀ ∈ I ∧ j₀ ∈ J := by
        simpa [Finset.mem_filter, Finset.mem_product] using Finset.ext_iff.mp hfib (i₀, j₀)
      simp only [bipVertex_fst_apply, bipVertex_snd_fst_apply, bipVertex_snd_snd_apply,
        Finset.sum_ite_eq']
      rcases hfull with rfl | rfl
      · simp only [Finset.mem_univ, true_and] at hiff ⊢
        by_cases hj : j₀ ∈ J
        · simp [hj, (hiff.mpr hj).symm]
        · simp [hj, show l ≠ M (i₀, j₀) from fun heq ↦ hj (hiff.mp heq.symm)]
      · simp only [Finset.mem_univ, and_true] at hiff ⊢
        by_cases hi : i₀ ∈ I
        · simp [hi, (hiff.mpr hi).symm]
        · simp [hi, show l ≠ M (i₀, j₀) from fun heq ↦ hi (hiff.mp heq.symm)]
    obtain ⟨w, _, hw_sum, rfl⟩ := mem_bipartiteImplicationPolytope_iff_exists_weights.mp hp
    rcases oneBlock_sum_weights M l I J w with ⟨h12, h3⟩
    rw [h12, h3]
    calc
      ∑ ij : α × β, w ij * ((∑ i ∈ I, (bipVertex M ij).1 i) + (∑ j ∈ J, (bipVertex M ij).2.1 j))
        = ∑ ij : α × β, w ij * (1 + (bipVertex M ij).2.2 l) :=
          Finset.sum_congr rfl fun ij _ ↦ by rw [hvert_eq ij]
      _ = 1 + ∑ ij : α × β, w ij * (bipVertex M ij).2.2 l := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hw_sum]

private noncomputable def gammaLinearFunctional
    (a : α → ℝ) (b : β → ℝ) (c : γ → ℝ) :
    StrongDual ℝ ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (∑ i, a i * p.1 i) + (∑ j, b j * p.2.1 j) + (∑ l, c l * p.2.2 l)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun r p ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [← mul_assoc, mul_comm _ r, mul_assoc, ← Finset.mul_sum]
        ring }

@[simp]
private lemma gammaLinearFunctional_apply
    (a : α → ℝ) (b : β → ℝ) (c : γ → ℝ) (p : (α → ℝ) × (β → ℝ) × (γ → ℝ)) :
    gammaLinearFunctional a b c p =
      (∑ i, a i * p.1 i) + (∑ j, b j * p.2.1 j) + (∑ l, c l * p.2.2 l) := rfl

private lemma isExposed_eq_of_le {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} (φ : StrongDual ℝ E) (δ : ℝ) (hle : ∀ p ∈ P, φ p ≤ δ) :
    IsExposed ℝ P {p ∈ P | φ p = δ} := by
  rintro ⟨x₀, hx₀P, hx₀eq⟩
  refine ⟨φ, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxP, hxeq⟩
    exact ⟨hxP, fun y hyP ↦ (hle y hyP).trans hxeq.symm.le⟩
  · rintro x ⟨hxP, hmax⟩
    exact ⟨hxP, le_antisymm (hle x hxP) (hx₀eq ▸ hmax x₀ hx₀P)⟩

private lemma isExposed_coord_fst_eq_zero (M : α × β → γ) (i₀ : α) :
    IsExposed ℝ (bipartiteImplicationPolytope M)
      {p ∈ bipartiteImplicationPolytope M | p.1 i₀ = 0} := by
  classical
  let φ := gammaLinearFunctional (fun i ↦ if i = i₀ then (-1 : ℝ) else 0) (0 : β → ℝ) (0 : γ → ℝ)
  have heq : {p ∈ bipartiteImplicationPolytope M | p.1 i₀ = 0} =
      {p ∈ bipartiteImplicationPolytope M | φ p = 0} := by
    ext p; simp [φ, gammaLinearFunctional_apply]
  rw [heq]
  refine isExposed_eq_of_le φ 0 fun p hp ↦ ?_
  have hnn := (coords_of_mem_bipartiteImplicationPolytope hp).1 i₀
  simp only [φ, gammaLinearFunctional_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

private lemma isExposed_coord_snd_fst_eq_zero (M : α × β → γ) (j₀ : β) :
    IsExposed ℝ (bipartiteImplicationPolytope M)
      {p ∈ bipartiteImplicationPolytope M | p.2.1 j₀ = 0} := by
  classical
  let φ := gammaLinearFunctional (0 : α → ℝ) (fun j ↦ if j = j₀ then (-1 : ℝ) else 0) (0 : γ → ℝ)
  have heq : {p ∈ bipartiteImplicationPolytope M | p.2.1 j₀ = 0} =
      {p ∈ bipartiteImplicationPolytope M | φ p = 0} := by
    ext p; simp [φ, gammaLinearFunctional_apply]
  rw [heq]
  refine isExposed_eq_of_le φ 0 fun p hp ↦ ?_
  have hnn := (coords_of_mem_bipartiteImplicationPolytope hp).2.1 j₀
  simp only [φ, gammaLinearFunctional_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  linarith

private lemma eq_coord_fst_face_of_subset [Nonempty β] {M : α × β → γ}
    {F : Set ((α → ℝ) × (β → ℝ) × (γ → ℝ))}
    (hmax : ∀ G, IsExposed ℝ (bipartiteImplicationPolytope M) G →
      F ⊆ G → G ≠ bipartiteImplicationPolytope M → G = F)
    (i₀ : α) (hsub : ∀ p ∈ F, p ∈ bipartiteImplicationPolytope M ∧ p.1 i₀ = 0) :
    F = {p ∈ bipartiteImplicationPolytope M | p.1 i₀ = 0} := by
  classical
  let G := {p ∈ bipartiteImplicationPolytope M | p.1 i₀ = 0}
  have hGP : G ≠ bipartiteImplicationPolytope M := fun heq ↦ by
    have hmem : bipVertex M (i₀, Classical.arbitrary β) ∈ G :=
      heq ▸ bipVertex_mem_bipartiteImplicationPolytope M _
    have h0 : (bipVertex M (i₀, Classical.arbitrary β)).1 i₀ = 0 := hmem.2
    simp at h0
  exact (hmax G (isExposed_coord_fst_eq_zero M i₀) hsub hGP).symm

private lemma eq_coord_snd_fst_face_of_subset [Nonempty α] {M : α × β → γ}
    {F : Set ((α → ℝ) × (β → ℝ) × (γ → ℝ))}
    (hmax : ∀ G, IsExposed ℝ (bipartiteImplicationPolytope M) G →
      F ⊆ G → G ≠ bipartiteImplicationPolytope M → G = F)
    (j₀ : β) (hsub : ∀ p ∈ F, p ∈ bipartiteImplicationPolytope M ∧ p.2.1 j₀ = 0) :
    F = {p ∈ bipartiteImplicationPolytope M | p.2.1 j₀ = 0} := by
  classical
  let G := {p ∈ bipartiteImplicationPolytope M | p.2.1 j₀ = 0}
  have hGP : G ≠ bipartiteImplicationPolytope M := fun heq ↦ by
    have hmem : bipVertex M (Classical.arbitrary α, j₀) ∈ G :=
      heq ▸ bipVertex_mem_bipartiteImplicationPolytope M _
    have h0 : (bipVertex M (Classical.arbitrary α, j₀)).2.1 j₀ = 0 := hmem.2
    simp at h0
  exact (hmax G (isExposed_coord_snd_fst_eq_zero M j₀) hsub hGP).symm

/-- Every valid $1$-block inequality induces an exposed face of $BIP(M)$. -/
theorem isExposed_oneBlockFace {M : α × β → γ} {l : γ} {I : Finset α} {J : Finset β}
    (h : IsOneBlock M l I J) :
    IsExposed ℝ (bipartiteImplicationPolytope M) (oneBlockFace M l I J) := by
  classical
  let φ := gammaLinearFunctional
    (fun i ↦ if i ∈ I then (1 : ℝ) else 0)
    (fun j ↦ if j ∈ J then (1 : ℝ) else 0)
    (fun l' ↦ if l' = l then (-1 : ℝ) else 0)
  have hφ : ∀ p : (α → ℝ) × (β → ℝ) × (γ → ℝ),
      φ p = (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) - p.2.2 l := fun p ↦ by
    simp only [φ, gammaLinearFunctional_apply, ite_mul, one_mul, zero_mul, neg_mul,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hface : oneBlockFace M l I J = {p ∈ bipartiteImplicationPolytope M | φ p = 1} := by
    ext p
    simp only [mem_oneBlockFace_iff, Set.mem_ofPred_eq, hφ p]
    constructor <;> intro ⟨hp, heq⟩ <;> exact ⟨hp, by linarith⟩
  rw [hface]
  refine isExposed_eq_of_le φ 1 fun p hp ↦ ?_
  linarith [hφ p, oneBlock_le_of_mem_bipartiteImplicationPolytope h hp]

end PolytopeAPI

end OneBlockAPI

/-! ### Two-Outcome ($\gamma = 2$) Facets, Linear Description, and Implicit Equalities -/

section GammaTwo

variable {α β : Type*}

private lemma fin_two_other_ne (l₀ : Fin 2) : 1 - l₀ ≠ l₀ := by
  fin_cases l₀ <;> decide

private lemma fin_two_eq_other_of_ne {k l₀ : Fin 2} (hne : k ≠ l₀) : k = 1 - l₀ := by
  fin_cases l₀ <;> fin_cases k <;> simp at hne ⊢

private lemma fin_two_sum_pair (f : Fin 2 → ℝ) (l₀ : Fin 2) :
    ∑ k : Fin 2, f k = f l₀ + f (1 - l₀) := by
  fin_cases l₀ <;> simp [Fin.sum_univ_two, add_comm]

private lemma degenerate_block_le_one [Fintype α] [Fintype β]
    {I : Finset α} {J : Finset β} (hdeg : ¬ (I.Nonempty ∧ J.Nonempty))
    {x : α → ℝ} {y : β → ℝ} (hx_nn : ∀ i, 0 ≤ x i) (hy_nn : ∀ j, 0 ≤ y j)
    (hx_sum : ∑ i, x i = 1) (hy_sum : ∑ j, y j = 1) :
    (∑ i ∈ I, x i) + (∑ j ∈ J, y j) ≤ 1 := by
  rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hdeg
  rcases hdeg with rfl | rfl
  · simp only [Finset.sum_empty, zero_add, ← hy_sum]
    exact Finset.sum_le_univ_sum_of_nonneg hy_nn
  · simp only [Finset.sum_empty, add_zero, ← hx_sum]
    exact Finset.sum_le_univ_sum_of_nonneg hx_nn

/-- Exact combinatorial and algebraic reduction of any $n$-block configuration `B : NBlockData M`
when `γ = Fin 2`: for an outcome `l : Fin 2` complementary to a zero-overlap outcome `l₀`, every
block `(B.I m, B.J m)` is a $1$-block for `l`, `B.c l` equals the count of nonempty blocks, and
`nBlockLHS B p - nBlockRHS B p` decomposes into $1$-block slacks and degenerate simplex slacks. -/
private lemma nBlockData_fin_two_decomposition [Fintype α] [Fintype β]
    {M : α × β → Fin 2} (B : NBlockData M) :
    ∃ (l : Fin 2),
      let S : Finset (Fin B.n) :=
        Finset.univ.filter fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty
      (∀ m : Fin B.n, IsOneBlock M l (B.I m) (B.J m)) ∧
      B.c l = S.card ∧
      ∀ p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ),
        nBlockLHS B p - nBlockRHS B p =
          (∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l))) +
            ∑ m ∈ Finset.univ \ S,
              ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) := by
  classical
  obtain ⟨l₀, hl₀⟩ := B.hmin
  let l : Fin 2 := 1 - l₀
  let S : Finset (Fin B.n) :=
    Finset.univ.filter fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty
  have h1block : ∀ m : Fin B.n, IsOneBlock M l (B.I m) (B.J m) := by
    intro m i hi j hj
    apply fin_two_eq_other_of_ne
    intro hMl₀
    have hij_mem : (i, j) ∈ Finset.univ.filter (fun ij : α × β ↦ M ij = l₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMl₀⟩
    have hle : (Finset.univ.filter fun k : Fin B.n ↦ i ∈ B.I k ∧ j ∈ B.J k).card ≤
        nBlockCoeff M B.I B.J l₀ := by
      rw [nBlockCoeff_apply]
      exact Finset.le_sup (f := fun ij : α × β ↦
        (Finset.univ.filter fun k : Fin B.n ↦ ij.1 ∈ B.I k ∧ ij.2 ∈ B.J k).card) hij_mem
    rw [hl₀, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hle
    exact hle (Finset.mem_univ m) ⟨hi, hj⟩
  have hcl : B.c l = S.card := by
    rw [NBlockData.c_apply, nBlockCoeff_apply]
    apply le_antisymm
    · refine Finset.sup_le fun ij _ ↦ Finset.card_le_card fun m hm ↦ ?_
      rcases (Finset.mem_filter.mp hm).2 with ⟨hi, hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, ⟨ij.1, hi⟩, ⟨ij.2, hj⟩⟩
    · by_cases hS : S.Nonempty
      · let m_min := S.min' hS
        obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2.1
        obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2.2
        have hi_all : ∀ m ∈ S, i₀ ∈ B.I m := fun m hm ↦ B.hI (Finset.le_max' S m hm) hi₀
        have hj_all : ∀ m ∈ S, j₀ ∈ B.J m := fun m hm ↦ B.hJ (Finset.min'_le S m hm) hj₀
        have hM_eq : M (i₀, j₀) = l :=
          h1block m_min i₀ (hi_all m_min (Finset.min'_mem S hS)) j₀ hj₀
        have hij_mem : (i₀, j₀) ∈ Finset.univ.filter (fun ij : α × β ↦ M ij = l) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_eq⟩
        have hS_sub : S ⊆ Finset.univ.filter (fun k : Fin B.n ↦ i₀ ∈ B.I k ∧ j₀ ∈ B.J k) :=
          fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ m, hi_all m hm, hj_all m hm⟩
        exact (Finset.card_le_card hS_sub).trans (Finset.le_sup
          (f := fun ij : α × β ↦
            (Finset.univ.filter fun k : Fin B.n ↦ ij.1 ∈ B.I k ∧ ij.2 ∈ B.J k).card) hij_mem)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
        exact Nat.zero_le _
  refine ⟨l, h1block, hcl, fun p ↦ ?_⟩
  have hRHS : nBlockRHS B p = (S.card : ℝ) * p.2.2 l + (B.n : ℝ) := by
    rw [nBlockRHS_apply, fin_two_sum_pair _ l₀]
    change (B.c l₀ : ℝ) * p.2.2 l₀ + (B.c l : ℝ) * p.2.2 l + (B.n : ℝ) = _
    rw [NBlockData.c_apply, hl₀, Nat.cast_zero, zero_mul, zero_add, hcl]
  have hsplit_LHS : nBlockLHS B p =
      (∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j))) +
        ∑ m ∈ Finset.univ \ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j)) := by
    rw [nBlockLHS_apply, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hcard_tot : (S.card : ℝ) + ((Finset.univ \ S).card : ℝ) = (B.n : ℝ) := by
    exact_mod_cast (by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      simpa [add_comm] using this)
  rw [hsplit_LHS, hRHS]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  linarith

private lemma nBlock_fin_two_summands_tight [Fintype α] [Fintype β]
    {M : α × β → Fin 2} {B : NBlockData M} {l : Fin 2}
    (h1block : ∀ m : Fin B.n, IsOneBlock M l (B.I m) (B.J m))
    (hdecomp : ∀ p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ),
      nBlockLHS B p - nBlockRHS B p =
        (∑ m ∈ Finset.univ.filter (fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty),
          ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l))) +
        ∑ m ∈ Finset.univ \
            Finset.univ.filter (fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty),
          ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1))
    {p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ)} (hpP : p ∈ bipartiteImplicationPolytope M)
    (hpeq : nBlockLHS B p = nBlockRHS B p) :
    let S := Finset.univ.filter (fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty)
    (∀ m ∈ S, (∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) = 1 + p.2.2 l) ∧
      (∀ m ∈ Finset.univ \ S, (∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) = 1) := by
  let S := Finset.univ.filter (fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty)
  have hS_nn : ∀ m ∈ S,
      0 ≤ (1 + p.2.2 l) - ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j)) := fun m _ ↦
    sub_nonneg.mpr (oneBlock_le_of_mem_bipartiteImplicationPolytope (h1block m) hpP)
  have hSc_nn : ∀ m ∈ Finset.univ \ S,
      0 ≤ 1 - ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j)) := fun m hm ↦ by
    rcases coords_of_mem_bipartiteImplicationPolytope hpP with ⟨hx, hy, _, hxs, hys, _⟩
    have hmS : m ∉ S := (Finset.mem_sdiff.mp hm).2
    have hdeg : ¬ ((B.I m).Nonempty ∧ (B.J m).Nonempty) := fun h ↦
      hmS (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
    exact sub_nonneg.mpr (degenerate_block_le_one hdeg hx hy hxs hys)
  have hd := hdecomp p
  have hS_sum_nn := Finset.sum_nonneg hS_nn
  have hSc_sum_nn := Finset.sum_nonneg hSc_nn
  have h1 : ∑ m ∈ S, ((1 + p.2.2 l) - ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j))) = 0 := by
    simp only [S, Finset.sum_sub_distrib] at hd hS_sum_nn hSc_sum_nn ⊢
    linarith
  have h2 : ∑ m ∈ Finset.univ \ S,
      (1 - ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j))) = 0 := by
    simp only [S, Finset.sum_sub_distrib] at hd hS_sum_nn hSc_sum_nn ⊢
    linarith
  exact ⟨fun m hm ↦ by linarith [(Finset.sum_eq_zero_iff_of_nonneg hS_nn).mp h1 m hm],
    fun m hm ↦ by linarith [(Finset.sum_eq_zero_iff_of_nonneg hSc_nn).mp h2 m hm]⟩

/-- **Facet Classification for $BIP(M)$ when $\gamma = 2$**: for nonempty finite index sets and
surjective `M : α × β → Fin 2`, every facet of `bipartiteImplicationPolytope M` is induced either
by a coordinate lower bound (`x_i = 0`, `y_j = 0`, or `z_l = 0`) or by an inclusion-maximal
$1$-block inequality. -/
theorem isFacet_bipartiteImplicationPolytope_fin_two
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {M : α × β → Fin 2} (hM : Function.Surjective M)
    {F : Set ((α → ℝ) × (β → ℝ) × (Fin 2 → ℝ))}
    (hF : Convex.IsFacet (bipartiteImplicationPolytope M) F) :
    (∃ i : α, F = {p ∈ bipartiteImplicationPolytope M | p.1 i = 0}) ∨
      (∃ j : β, F = {p ∈ bipartiteImplicationPolytope M | p.2.1 j = 0}) ∨
      (∃ l : Fin 2, F = {p ∈ bipartiteImplicationPolytope M | p.2.2 l = 0}) ∨
      (∃ (l : Fin 2) (I : Finset α) (J : Finset β),
        IsMaximalOneBlock M l I J ∧ F = oneBlockFace M l I J) := by
  classical
  rcases isFacet_bipartiteImplicationPolytope hM hF with hi | hj | hl | ⟨B, rfl⟩
  · exact Or.inl hi
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr (Or.inl hl))
  rcases (isFacet_bipartiteImplicationPolytope_iff_maximal_isExposed M (nBlockFace B)).mp hF with
    ⟨_, _, hFP, hmax⟩
  obtain ⟨l, h1block, _, hdecomp⟩ := nBlockData_fin_two_decomposition B
  let S : Finset (Fin B.n) :=
    Finset.univ.filter fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty
  have htight : ∀ p ∈ nBlockFace B,
      (∀ m ∈ S, (∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) = 1 + p.2.2 l) ∧
      (∀ m ∈ Finset.univ \ S, (∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) = 1) := fun p hp ↦
    nBlock_fin_two_summands_tight h1block hdecomp (mem_nBlockFace_iff.mp hp).1
      (mem_nBlockFace_iff.mp hp).2
  by_cases hSc_nontriv : ∃ m ∈ Finset.univ \ S,
      ∃ q ∈ bipartiteImplicationPolytope M,
        (∑ i ∈ B.I m, q.1 i) + (∑ j ∈ B.J m, q.2.1 j) ≠ 1
  · obtain ⟨m, hm, q, hqP, hqne⟩ := hSc_nontriv
    rcases coords_of_mem_bipartiteImplicationPolytope hqP with ⟨_, _, _, hqxs, hqys, _⟩
    have hmS : m ∉ S := (Finset.mem_sdiff.mp hm).2
    have hdeg : ¬ ((B.I m).Nonempty ∧ (B.J m).Nonempty) := fun h ↦
      hmS (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
    rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hdeg
    rcases hdeg with hI0 | hJ0
    · have hJ_ne : B.J m ≠ Finset.univ := fun heq ↦ hqne (by simp [hI0, heq, hqys])
      obtain ⟨j₀, _, hj₀⟩ := exists_mem_of_subset_of_ne (Finset.subset_univ (B.J m)) hJ_ne
      refine Or.inr (Or.inl ⟨j₀, eq_coord_snd_fst_face_of_subset hmax j₀ fun p hp ↦ ?_⟩)
      have hpP := (mem_nBlockFace_iff.mp hp).1
      rcases coords_of_mem_bipartiteImplicationPolytope hpP with ⟨_, hy, _, _, hys, _⟩
      have ht := (htight p hp).2 m hm
      rw [hI0, Finset.sum_empty, zero_add] at ht
      have hsdiff : ∑ j ∈ Finset.univ \ B.J m, p.2.1 j = 0 := by
        have := Finset.sum_sdiff (Finset.subset_univ (B.J m)) (f := p.2.1)
        linarith
      exact ⟨hpP, (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy j).mp hsdiff j₀
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀⟩)⟩
    · have hI_ne : B.I m ≠ Finset.univ := fun heq ↦ hqne (by simp [hJ0, heq, hqxs])
      obtain ⟨i₀, _, hi₀⟩ := exists_mem_of_subset_of_ne (Finset.subset_univ (B.I m)) hI_ne
      refine Or.inl ⟨i₀, eq_coord_fst_face_of_subset hmax i₀ fun p hp ↦ ?_⟩
      have hpP := (mem_nBlockFace_iff.mp hp).1
      rcases coords_of_mem_bipartiteImplicationPolytope hpP with ⟨hx, _, _, hxs, _, _⟩
      have ht := (htight p hp).2 m hm
      rw [hJ0, Finset.sum_empty, add_zero] at ht
      have hsdiff : ∑ i ∈ Finset.univ \ B.I m, p.1 i = 0 := by
        have := Finset.sum_sdiff (Finset.subset_univ (B.I m)) (f := p.1)
        linarith
      exact ⟨hpP, (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx i).mp hsdiff i₀
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩)⟩
  push Not at hSc_nontriv
  have hS_nontriv : ∃ m ∈ S, ∃ q ∈ bipartiteImplicationPolytope M,
      (∑ i ∈ B.I m, q.1 i) + (∑ j ∈ B.J m, q.2.1 j) ≠ 1 + q.2.2 l := by
    by_contra hallS
    push Not at hallS
    apply hFP
    ext p
    simp only [mem_nBlockFace_iff, and_iff_left_iff_imp]
    intro hpP
    have hd := hdecomp p
    change nBlockLHS B p - nBlockRHS B p =
      (∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l))) +
        ∑ m ∈ Finset.univ \ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) at hd
    have h1 : ∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l)) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ sub_eq_zero.mpr (hallS m hm p hpP)
    have h2 : ∑ m ∈ Finset.univ \ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ sub_eq_zero.mpr (hSc_nontriv m hm p hpP)
    linarith
  obtain ⟨m, hmS, q₀, hq₀P, hq₀ne⟩ := hS_nontriv
  rcases (Finset.mem_filter.mp hmS).2 with ⟨hIm_ne, hJm_ne⟩
  obtain ⟨I', J', hmax1, hprod_sub⟩ := exists_isMaximalOneBlock_superset (h1block m)
  rcases subset_of_product_subset hIm_ne hJm_ne hprod_sub with ⟨hI_sub, hJ_sub⟩
  have hFG' : nBlockFace B ⊆ oneBlockFace M l I' J' := fun p hp ↦ by
    have hpP := (mem_nBlockFace_iff.mp hp).1
    rcases coords_of_mem_bipartiteImplicationPolytope hpP with ⟨hx, hy, _, _, _, _⟩
    have ht := (htight p hp).1 m hmS
    have hleI : ∑ i ∈ B.I m, p.1 i ≤ ∑ i ∈ I', p.1 i :=
      Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun i _ _ ↦ hx i
    have hleJ : ∑ j ∈ B.J m, p.2.1 j ≤ ∑ j ∈ J', p.2.1 j :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun j _ _ ↦ hy j
    have hle' := oneBlock_le_of_mem_bipartiteImplicationPolytope hmax1.1 hpP
    exact mem_oneBlockFace_iff.mpr ⟨hpP, by linarith⟩
  by_cases hG'P : oneBlockFace M l I' J' ≠ bipartiteImplicationPolytope M
  · exact Or.inr (Or.inr (Or.inr ⟨l, I', J', hmax1,
      (hmax _ (isExposed_oneBlockFace hmax1.1) hFG' hG'P).symm⟩))
  · push Not at hG'P
    have hall_I'J' : ∀ p ∈ bipartiteImplicationPolytope M,
        (∑ i ∈ I', p.1 i) + (∑ j ∈ J', p.2.1 j) = 1 + p.2.2 l := fun p hp ↦
      (mem_oneBlockFace_iff.mp (hG'P ▸ hp)).2
    have hnot_both_eq : ¬ (B.I m = I' ∧ B.J m = J') := by
      rintro ⟨h1, h2⟩
      exact hq₀ne (by rw [h1, h2]; exact hall_I'J' q₀ hq₀P)
    by_cases hI_neq : B.I m ≠ I'
    · obtain ⟨i₀, hi₀I', hi₀nI⟩ := exists_mem_of_subset_of_ne hI_sub hI_neq
      refine Or.inl ⟨i₀, eq_coord_fst_face_of_subset hmax i₀ fun p hp ↦ ?_⟩
      have hpP := (mem_nBlockFace_iff.mp hp).1
      rcases coords_of_mem_bipartiteImplicationPolytope hpP with ⟨hx, hy, _, _, _, _⟩
      have ht := (htight p hp).1 m hmS
      have ht' := hall_I'J' p hpP
      have hleJ : ∑ j ∈ B.J m, p.2.1 j ≤ ∑ j ∈ J', p.2.1 j :=
        Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun j _ _ ↦ hy j
      have hsdiffI : ∑ i ∈ I' \ B.I m, p.1 i = 0 := by
        have h1 := Finset.sum_sdiff hI_sub (f := p.1)
        have h2 : 0 ≤ ∑ i ∈ I' \ B.I m, p.1 i := Finset.sum_nonneg fun i _ ↦ hx i
        linarith
      exact ⟨hpP, (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx i).mp hsdiffI i₀
        (Finset.mem_sdiff.mpr ⟨hi₀I', hi₀nI⟩)⟩
    · push Not at hI_neq
      have hJ_neq : B.J m ≠ J' := fun hJ_eq ↦ hnot_both_eq ⟨hI_neq, hJ_eq⟩
      obtain ⟨j₀, hj₀J', hj₀nJ⟩ := exists_mem_of_subset_of_ne hJ_sub hJ_neq
      refine Or.inr (Or.inl ⟨j₀, eq_coord_snd_fst_face_of_subset hmax j₀ fun p hp ↦ ?_⟩)
      have hpP := (mem_nBlockFace_iff.mp hp).1
      rcases coords_of_mem_bipartiteImplicationPolytope hpP with ⟨_, hy, _, _, _, _⟩
      have ht := (htight p hp).1 m hmS
      have ht' := hall_I'J' p hpP
      rw [hI_neq] at ht
      have hsdiffJ : ∑ j ∈ J' \ B.J m, p.2.1 j = 0 := by
        have := Finset.sum_sdiff hJ_sub (f := p.2.1)
        linarith
      exact ⟨hpP, (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy j).mp hsdiffJ j₀
        (Finset.mem_sdiff.mpr ⟨hj₀J', hj₀nJ⟩)⟩

/-- **Full Linear Description of $BIP(M)$ when $\gamma = 2$**: for nonempty finite index sets and
any map `M : α × β → Fin 2`, a point `p = (x, y, z)` belongs to `bipartiteImplicationPolytope M`
if and only if it lies in the product of unit simplices and satisfies every inclusion-maximal
$1$-block inequality. -/
theorem mem_bipartiteImplicationPolytope_fin_two_iff_maximal_oneBlock
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {M : α × β → Fin 2} {p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ)} :
    p ∈ bipartiteImplicationPolytope M ↔
      (∀ i, 0 ≤ p.1 i) ∧ (∀ j, 0 ≤ p.2.1 j) ∧ (∀ l, 0 ≤ p.2.2 l) ∧
        (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧ (∑ l, p.2.2 l = 1) ∧
        ∀ (l : Fin 2) (I : Finset α) (J : Finset β),
          IsMaximalOneBlock M l I J →
            (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) ≤ 1 + p.2.2 l := by
  classical
  constructor
  · intro hp
    rcases coords_of_mem_bipartiteImplicationPolytope hp with ⟨hx, hy, hz, hxs, hys, hzs⟩
    exact ⟨hx, hy, hz, hxs, hys, hzs,
      fun l I J hmax ↦ oneBlock_le_of_mem_bipartiteImplicationPolytope hmax.1 hp⟩
  · rintro ⟨hx, hy, hz, hxs, hys, hzs, hmax_all⟩
    by_cases hM : Function.Surjective M
    · rw [mem_bipartiteImplicationPolytope_iff_nBlock hM]
      refine ⟨hx, hy, hz, hxs, hys, hzs, fun B ↦ ?_⟩
      obtain ⟨l, h1block, _, hdecomp⟩ := nBlockData_fin_two_decomposition B
      let S : Finset (Fin B.n) :=
        Finset.univ.filter fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty
      have hd := hdecomp p
      change nBlockLHS B p - nBlockRHS B p =
        (∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l))) +
          ∑ m ∈ Finset.univ \ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) at hd
      have hS_le : ∑ m ∈ S,
          ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l)) ≤ 0 := by
        refine Finset.sum_nonpos fun m hm ↦ ?_
        rcases (Finset.mem_filter.mp hm).2 with ⟨hIm_ne, hJm_ne⟩
        obtain ⟨I', J', hmax1, hprod_sub⟩ := exists_isMaximalOneBlock_superset (h1block m)
        rcases subset_of_product_subset hIm_ne hJm_ne hprod_sub with ⟨hI_sub, hJ_sub⟩
        have hleI : ∑ i ∈ B.I m, p.1 i ≤ ∑ i ∈ I', p.1 i :=
          Finset.sum_le_sum_of_subset_of_nonneg hI_sub fun i _ _ ↦ hx i
        have hleJ : ∑ j ∈ B.J m, p.2.1 j ≤ ∑ j ∈ J', p.2.1 j :=
          Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun j _ _ ↦ hy j
        linarith [hmax_all l I' J' hmax1]
      have hSc_le : ∑ m ∈ Finset.univ \ S,
          ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) ≤ 0 := by
        refine Finset.sum_nonpos fun m hm ↦ ?_
        have hmS : m ∉ S := (Finset.mem_sdiff.mp hm).2
        have hdeg : ¬ ((B.I m).Nonempty ∧ (B.J m).Nonempty) := fun h ↦
          hmS (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
        linarith [degenerate_block_le_one hdeg hx hy hxs hys]
      linarith
    · rw [Function.Surjective] at hM
      push Not at hM
      obtain ⟨l₁, hl₁⟩ := hM
      let l₀ : Fin 2 := 1 - l₁
      have hM_const : ∀ ij : α × β, M ij = l₀ := fun ij ↦ fin_two_eq_other_of_ne (hl₁ ij)
      have hmax_univ : IsMaximalOneBlock M l₀ Finset.univ Finset.univ :=
        ⟨fun i _ j _ ↦ hM_const (i, j), fun I' J' _ hsub ↦
          Finset.Subset.antisymm
            (fun ⟨i, j⟩ _ ↦ Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩) hsub⟩
      have hge1 : 1 + 1 ≤ 1 + p.2.2 l₀ := by
        simpa [hxs, hys] using hmax_all l₀ Finset.univ Finset.univ hmax_univ
      have hsum2 : p.2.2 l₁ + p.2.2 l₀ = 1 := by simpa [fin_two_sum_pair p.2.2 l₁] using hzs
      have hzl₀ : p.2.2 l₀ = 1 := by linarith [hz l₁]
      have hzl₁ : p.2.2 l₁ = 0 := by linarith
      rw [mem_bipartiteImplicationPolytope_iff_exists_weights]
      let w : α × β → ℝ := fun ij ↦ p.1 ij.1 * p.2.1 ij.2
      have hw_sum : ∑ ij : α × β, w ij = 1 := by
        dsimp [w]
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, hys, mul_one, hxs]
      refine ⟨w, fun ij ↦ mul_nonneg (hx ij.1) (hy ij.2), hw_sum, ?_⟩
      rcases p with ⟨px, py, pz⟩
      ext k
      · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          bipVertex_fst_apply, w, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one]
          rw [← Finset.mul_sum, hys, mul_one]
        · intro i _ hik; simp [Ne.symm hik]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      · simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, bipVertex_snd_fst_apply, w, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one]
          rw [← Finset.sum_mul, hxs, one_mul]
        · intro j _ hjk; simp [Ne.symm hjk]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          bipVertex_snd_snd_apply, hM_const]
        by_cases hk : k = l₀
        · rw [hk]
          simp only [↓reduceIte, mul_one]
          exact hzl₀.trans hw_sum.symm
        · have hk1 : k = l₁ := by fin_cases l₁ <;> fin_cases k <;> simp [l₀] at hk ⊢
          rw [hk1]
          simp only [l₀, Ne.symm (fin_two_other_ne l₁), ↓reduceIte, mul_zero,
            Finset.sum_const_zero]
          exact hzl₁

/-- **$n$-Block Implicit-Equality Reduction when $\gamma = 2$**: if an $n$-block inequality
`B : NBlockData M` holds with equality on $BIP(M)$ for `M : α × β → Fin 2`, then either `B`
vanishes identically on the simplex affine subspace `∑ x = 1, ∑ y = 1`, or all nonempty blocks of
`B` coincide with a single inclusion-maximal $1$-block `(I, J)` satisfying `M⁻¹(l) = I × J` and
`I = Finset.univ ∨ J = Finset.univ`. -/
theorem nBlock_eq_on_bipartiteImplicationPolytope_fin_two
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {M : α × β → Fin 2} (B : NBlockData M)
    (heq : ∀ p ∈ bipartiteImplicationPolytope M, nBlockLHS B p = nBlockRHS B p) :
    (∀ p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ),
      ∑ i, p.1 i = 1 → ∑ j, p.2.1 j = 1 → nBlockLHS B p = nBlockRHS B p) ∨
      ∃ (l : Fin 2) (I : Finset α) (J : Finset β),
        1 ≤ B.c l ∧ IsMaximalOneBlock M l I J ∧
          (Finset.univ.filter fun ij : α × β ↦ M ij = l) = I ×ˢ J ∧
          (I = Finset.univ ∨ J = Finset.univ) ∧
          ∀ p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ),
            ∑ i, p.1 i = 1 → ∑ j, p.2.1 j = 1 →
              nBlockLHS B p - nBlockRHS B p =
                (B.c l : ℝ) * ((∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) - (1 + p.2.2 l)) := by
  classical
  obtain ⟨l, h1block, hcl, hdecomp⟩ := nBlockData_fin_two_decomposition B
  let S : Finset (Fin B.n) :=
    Finset.univ.filter fun m : Fin B.n ↦ (B.I m).Nonempty ∧ (B.J m).Nonempty
  have htight_S : ∀ m ∈ S, ∀ p ∈ bipartiteImplicationPolytope M,
      (∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) = 1 + p.2.2 l := fun m hm p hp ↦
    (nBlock_fin_two_summands_tight h1block hdecomp hp (heq p hp)).1 m hm
  have htight_Sc : ∀ m ∈ Finset.univ \ S, ∀ p ∈ bipartiteImplicationPolytope M,
      (∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) = 1 := fun m hm p hp ↦
    (nBlock_fin_two_summands_tight h1block hdecomp hp (heq p hp)).2 m hm
  have hSc_ident : ∀ m ∈ Finset.univ \ S, ∀ p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ),
      ∑ i, p.1 i = 1 → ∑ j, p.2.1 j = 1 →
        (∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1 = 0 := by
    intro m hm
    have hmS : m ∉ S := (Finset.mem_sdiff.mp hm).2
    have hdeg : ¬ ((B.I m).Nonempty ∧ (B.J m).Nonempty) := fun h ↦
      hmS (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h⟩)
    rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hdeg
    rcases hdeg with hI0 | hJ0
    · have hJuniv : B.J m = Finset.univ := by
        by_contra hne
        obtain ⟨j₀, _, hj₀⟩ := exists_mem_of_subset_of_ne (Finset.subset_univ (B.J m)) hne
        have hv := htight_Sc m hm (bipVertex M (Classical.arbitrary α, j₀))
          (bipVertex_mem_bipartiteImplicationPolytope M _)
        simp [hI0, Finset.sum_ite_eq', hj₀] at hv
      intro p _ hpy; simp [hI0, hJuniv, hpy]
    · have hIuniv : B.I m = Finset.univ := by
        by_contra hne
        obtain ⟨i₀, _, hi₀⟩ := exists_mem_of_subset_of_ne (Finset.subset_univ (B.I m)) hne
        have hv := htight_Sc m hm (bipVertex M (i₀, Classical.arbitrary β))
          (bipVertex_mem_bipartiteImplicationPolytope M _)
        simp [hJ0, Finset.sum_ite_eq', hi₀] at hv
      intro p hpx _; simp [hJ0, hIuniv, hpx]
  by_cases hS_ne : S.Nonempty
  · obtain ⟨m₀, hm₀⟩ := hS_ne
    rcases (Finset.mem_filter.mp hm₀).2 with ⟨hIm₀_ne, hJm₀_ne⟩
    rcases oneBlock_eq_on_bipartiteImplicationPolytope_iff.mp (htight_S m₀ hm₀) with
      ⟨hfib₀, hfull₀⟩
    have hmax₀ : IsMaximalOneBlock M l (B.I m₀) (B.J m₀) := by
      refine ⟨h1block m₀, fun I' J' h1' hsub' ↦ Finset.Subset.antisymm ?_ hsub'⟩
      rw [← hfib₀]
      rintro ⟨i, j⟩ hij
      rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1' i hi j hj⟩
    have hsame : ∀ m ∈ S, B.I m = B.I m₀ ∧ B.J m = B.J m₀ := fun m hm ↦ by
      rcases (Finset.mem_filter.mp hm).2 with ⟨hIm_ne, hJm_ne⟩
      rcases oneBlock_eq_on_bipartiteImplicationPolytope_iff.mp (htight_S m hm) with ⟨hfib, _⟩
      have hprod_eq : B.I m ×ˢ B.J m = B.I m₀ ×ˢ B.J m₀ := hfib.symm.trans hfib₀
      rcases subset_of_product_subset hIm_ne hJm_ne hprod_eq.le with ⟨hI1, hJ1⟩
      rcases subset_of_product_subset hIm₀_ne hJm₀_ne hprod_eq.ge with ⟨hI2, hJ2⟩
      exact ⟨Finset.Subset.antisymm hI1 hI2, Finset.Subset.antisymm hJ1 hJ2⟩
    refine Or.inr ⟨l, B.I m₀, B.J m₀, hcl ▸ Finset.card_pos.mpr ⟨m₀, hm₀⟩, hmax₀, hfib₀, hfull₀,
      fun p hpx hpy ↦ ?_⟩
    have hd := hdecomp p
    change nBlockLHS B p - nBlockRHS B p =
      (∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l))) +
        ∑ m ∈ Finset.univ \ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) at hd
    have hS_eval : ∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l)) =
        (B.c l : ℝ) * ((∑ i ∈ B.I m₀, p.1 i) + (∑ j ∈ B.J m₀, p.2.1 j) - (1 + p.2.2 l)) := by
      calc
        ∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l))
          = ∑ _m ∈ S, ((∑ i ∈ B.I m₀, p.1 i) + (∑ j ∈ B.J m₀, p.2.1 j) - (1 + p.2.2 l)) :=
            Finset.sum_congr rfl fun m hm ↦ by rw [(hsame m hm).1, (hsame m hm).2]
        _ = (B.c l : ℝ) *
              ((∑ i ∈ B.I m₀, p.1 i) + (∑ j ∈ B.J m₀, p.2.1 j) - (1 + p.2.2 l)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcl]
    have hSc_eval : ∑ m ∈ Finset.univ \ S,
        ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ hSc_ident m hm p hpx hpy
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS_ne
    refine Or.inl fun p hpx hpy ↦ ?_
    have hd := hdecomp p
    change nBlockLHS B p - nBlockRHS B p =
      (∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l))) +
        ∑ m ∈ Finset.univ \ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) at hd
    have h1 : ∑ m ∈ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - (1 + p.2.2 l)) = 0 := by
      simp [hS_ne]
    have h2 : ∑ m ∈ Finset.univ \ S, ((∑ i ∈ B.I m, p.1 i) + (∑ j ∈ B.J m, p.2.1 j) - 1) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ hSc_ident m hm p hpx hpy
    linarith

/-- **Sharp Characterization of Additional Valid Affine Equations on $BIP(M)$ for $\gamma = 2$**:
for nonempty finite index sets and surjective `M : α × β → Fin 2`, there exists an affine
functional vanishing on `bipartiteImplicationPolytope M` that is not a linear combination of
`∑ x_i - 1`, `∑ y_j - 1`, and `∑ z_l - 1` if and only if `M⁻¹(0) = I × J` for some subsets `I, J`
satisfying `I = Finset.univ ∨ J = Finset.univ`. -/
theorem exists_nontrivial_affineEq_bipartiteImplicationPolytope_fin_two_iff
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    {M : α × β → Fin 2} (hM : Function.Surjective M) :
    (∃ f : ((α → ℝ) × (β → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] ℝ,
      (∀ p ∈ bipartiteImplicationPolytope M, f p = 0) ∧
      ¬ ∃ c₁ c₂ c₃ : ℝ, ∀ p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ),
        f p = c₁ * ((∑ i, p.1 i) - 1) + c₂ * ((∑ j, p.2.1 j) - 1) +
          c₃ * ((∑ l, p.2.2 l) - 1)) ↔
      ∃ (I : Finset α) (J : Finset β),
        (Finset.univ.filter fun ij : α × β ↦ M ij = 0) = I ×ˢ J ∧
          (I = Finset.univ ∨ J = Finset.univ) := by
  classical
  constructor
  · rintro ⟨f, hf_zero, hf_nontriv⟩
    let L := f.linear
    let d : ℝ := -f 0
    have hf_decomp : ∀ p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ), f p = L p - d := fun p ↦ by
      have hv := f.map_vadd (0 : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ)) p
      simpa [d, sub_eq_add_neg] using hv
    let a : α → ℝ := fun i ↦ L (Pi.single i 1, 0, 0)
    let b : β → ℝ := fun j ↦ L (0, Pi.single j 1, 0)
    let c : Fin 2 → ℝ := fun l ↦ L (0, 0, Pi.single l 1)
    have hL_eval : ∀ p : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ),
        L p = (∑ i, a i * p.1 i) + (∑ j, b j * p.2.1 j) + (∑ l, c l * p.2.2 l) := fun p ↦ by
      have hp_eq : p =
          (∑ i : α, p.1 i • (Pi.single i (1 : ℝ), (0 : β → ℝ), (0 : Fin 2 → ℝ))) +
            (∑ j : β, p.2.1 j • ((0 : α → ℝ), Pi.single j (1 : ℝ), (0 : Fin 2 → ℝ))) +
            (∑ l : Fin 2, p.2.2 l • ((0 : α → ℝ), (0 : β → ℝ), Pi.single l (1 : ℝ))) := by
        rcases p with ⟨px, py, pz⟩
        ext k
        · simp [Prod.fst_sum, Pi.single_apply]
        · simp [Prod.snd_sum, Prod.fst_sum, Pi.single_apply]
        · fin_cases k <;> simp [Prod.snd_sum]
      conv_lhs => rw [hp_eq]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, a, b, c]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        · exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    have hvert : ∀ (i : α) (j : β), a i + b j + c (M (i, j)) = d := fun i j ↦ by
      have hv := hf_zero (bipVertex M (i, j)) (bipVertex_mem_bipartiteImplicationPolytope M (i, j))
      rw [hf_decomp, hL_eval] at hv
      simp only [bipVertex_fst_apply, bipVertex_snd_fst_apply, bipVertex_snd_snd_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
      linarith
    by_cases hc_eq : c 0 = c 1
    · exfalso
      apply hf_nontriv
      have hc_const : ∀ l : Fin 2, c l = c 0 := fun l ↦ by fin_cases l <;> simp [hc_eq]
      let i₀ : α := Classical.arbitrary α
      let j₀ : β := Classical.arbitrary β
      have ha_const : ∀ i : α, a i = a i₀ := fun i ↦ by
        have h1 := hvert i j₀; have h2 := hvert i₀ j₀
        rw [hc_const, hc_const] at h1 h2; linarith
      have hb_const : ∀ j : β, b j = b j₀ := fun j ↦ by
        have h1 := hvert i₀ j; have h2 := hvert i₀ j₀
        rw [hc_const, hc_const] at h1 h2; linarith
      have hd_eq : d = a i₀ + b j₀ + c 0 := by
        have h2 := hvert i₀ j₀; rw [hc_const] at h2; linarith
      refine ⟨a i₀, b j₀, c 0, fun p ↦ ?_⟩
      rw [hf_decomp, hL_eval, hd_eq]
      simp_rw [ha_const, hb_const, hc_const, ← Finset.mul_sum]
      ring
    · obtain ⟨⟨i₀, j₀⟩, hM₀⟩ := hM 0
      have hi₀j₀ : a i₀ + b j₀ + c 0 = d := by simpa [hM₀] using hvert i₀ j₀
      have hno_both : ¬ ((∃ i : α, M (i, j₀) = 1) ∧ (∃ j : β, M (i₀, j) = 1)) := by
        rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
        have h1 : a i₁ + b j₀ + c 1 = d := by simpa [hi₁] using hvert i₁ j₀
        have h2 : a i₀ + b j₁ + c 1 = d := by simpa [hj₁] using hvert i₀ j₁
        have h3 := hvert i₁ j₁
        rcases Fin.exists_fin_two.mp ⟨M (i₁, j₁), rfl⟩ with hM11 | hM11 <;>
          rw [hM11] at h3 <;> apply hc_eq <;> linarith
      rw [not_and_or] at hno_both
      push Not at hno_both
      rcases hno_both with hall_i | hall_j
      · have hMi0 : ∀ i : α, M (i, j₀) = 0 := fun i ↦ by
          rcases Fin.exists_fin_two.mp ⟨M (i, j₀), rfl⟩ with h | h
          · exact h
          · exact False.elim (hall_i i h)
        have ha_const : ∀ i : α, a i = a i₀ := fun i ↦ by
          have h1 : a i + b j₀ + c 0 = d := by simpa [hMi0 i] using hvert i j₀
          linarith
        have hM_indep : ∀ (i : α) (j : β), M (i, j) = M (i₀, j) := fun i j ↦ by
          have h1 := hvert i j; have h2 := hvert i₀ j
          rw [ha_const i] at h1
          have hceq : c (M (i, j)) = c (M (i₀, j)) := by linarith
          rcases Fin.exists_fin_two.mp ⟨M (i, j), rfl⟩ with hm1 | hm1 <;>
            rcases Fin.exists_fin_two.mp ⟨M (i₀, j), rfl⟩ with hm2 | hm2 <;>
            rw [hm1, hm2] at hceq ⊢
          · exact False.elim (hc_eq hceq)
          · exact False.elim (hc_eq hceq.symm)
        refine ⟨Finset.univ, Finset.univ.filter fun j ↦ M (i₀, j) = 0, ?_, Or.inl rfl⟩
        ext ⟨i, j⟩; simp [hM_indep i j]
      · have hM0j : ∀ j : β, M (i₀, j) = 0 := fun j ↦ by
          rcases Fin.exists_fin_two.mp ⟨M (i₀, j), rfl⟩ with h | h
          · exact h
          · exact False.elim (hall_j j h)
        have hb_const : ∀ j : β, b j = b j₀ := fun j ↦ by
          have h1 : a i₀ + b j + c 0 = d := by simpa [hM0j j] using hvert i₀ j
          linarith
        have hM_indep : ∀ (i : α) (j : β), M (i, j) = M (i, j₀) := fun i j ↦ by
          have h1 := hvert i j; have h2 := hvert i j₀
          rw [hb_const j] at h1
          have hceq : c (M (i, j)) = c (M (i, j₀)) := by linarith
          rcases Fin.exists_fin_two.mp ⟨M (i, j), rfl⟩ with hm1 | hm1 <;>
            rcases Fin.exists_fin_two.mp ⟨M (i, j₀), rfl⟩ with hm2 | hm2 <;>
            rw [hm1, hm2] at hceq ⊢
          · exact False.elim (hc_eq hceq)
          · exact False.elim (hc_eq hceq.symm)
        refine ⟨Finset.univ.filter fun i ↦ M (i, j₀) = 0, Finset.univ, ?_, Or.inr rfl⟩
        ext ⟨i, j⟩; simp [hM_indep i j]
  · rintro ⟨I, J, hfib, hfull⟩
    let L : ((α → ℝ) × (β → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) - p.2.2 0
        map_add' := fun p q ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]; ring
        map_smul' := fun r p ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← Finset.mul_sum]; ring }
    let f : ((α → ℝ) × (β → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] ℝ :=
      { toFun := fun p ↦ L p - 1
        linear := L
        map_vadd' := fun p v ↦ by change L (v + p) - 1 = L v + (L p - 1); rw [map_add]; ring }
    refine ⟨f, fun p hp ↦ ?_, ?_⟩
    · have heq := (oneBlock_eq_on_bipartiteImplicationPolytope_iff.mpr ⟨hfib, hfull⟩) p hp
      change (∑ i ∈ I, p.1 i) + (∑ j ∈ J, p.2.1 j) - p.2.2 0 - 1 = 0
      linarith
    · rintro ⟨c₁, c₂, c₃, hlin⟩
      let p₀ : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ) := (0, 0, fun l ↦ if l = 0 then 1 else 0)
      let p₁ : (α → ℝ) × (β → ℝ) × (Fin 2 → ℝ) := (0, 0, fun l ↦ if l = 1 then 1 else 0)
      have h0 := hlin p₀; have h1 := hlin p₁
      change (∑ i ∈ I, p₀.1 i) + (∑ j ∈ J, p₀.2.1 j) - p₀.2.2 0 - 1 = _ at h0
      change (∑ i ∈ I, p₁.1 i) + (∑ j ∈ J, p₁.2.1 j) - p₁.2.2 0 - 1 = _ at h1
      simp only [p₀, p₁, Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_sub,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero] at h0 h1
      linarith

/-! ### Explicit Counterexample to the Unguarded $\gamma = 2$ Implicit-Equality Claim -/

/-- Explicit surjective map `Fin 2 × Fin 2 → Fin 2` with `M⁻¹(0) = {0} × {0}` witnessing that
`M⁻¹(0) = I × J` alone does not yield a valid implicit equality `x(I) + y(J) = 1 + z_0` on
$BIP(M)$ when `I ≠ Finset.univ` and `J ≠ Finset.univ`. -/
def counterexampleMapGamma2 (ij : Fin 2 × Fin 2) : Fin 2 :=
  if ij = (0, 0) then 0 else 1

theorem counterexampleMapGamma2_def :
    counterexampleMapGamma2 = fun ij : Fin 2 × Fin 2 ↦ if ij = (0, 0) then 0 else 1 := by rfl

@[simp, grind =]
theorem counterexampleMapGamma2_apply (ij : Fin 2 × Fin 2) :
    counterexampleMapGamma2 ij = if ij = (0, 0) then 0 else 1 := by rfl

theorem counterexampleMapGamma2_surjective :
    Function.Surjective counterexampleMapGamma2 := by
  intro l
  fin_cases l
  · exact ⟨(0, 0), rfl⟩
  · exact ⟨(1, 1), rfl⟩

theorem counterexampleMapGamma2_fiber_zero :
    (Finset.univ.filter fun ij : Fin 2 × Fin 2 ↦ counterexampleMapGamma2 ij = 0) =
      ({0} : Finset (Fin 2)) ×ˢ ({0} : Finset (Fin 2)) := by decide

theorem counterexampleMapGamma2_isMaximalOneBlock :
    IsMaximalOneBlock counterexampleMapGamma2 0 {0} {0} := by
  refine ⟨fun i hi j hj ↦ ?_, fun I' J' h1' hsub' ↦ Finset.Subset.antisymm ?_ hsub'⟩
  · rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj]; rfl
  · rw [← counterexampleMapGamma2_fiber_zero]
    rintro ⟨i, j⟩ hij
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1' i hi j hj⟩

/-- At the vertex `bipVertex counterexampleMapGamma2 (1, 1) ∈ BIP(counterexampleMapGamma2)`, the
$1$-block equation `x({0}) + y({0}) = 1 + z_0` fails (`0 ≠ 1`), even though
`counterexampleMapGamma2⁻¹(0) = {0} × {0}` is a rectangular product. -/
theorem counterexampleMapGamma2_not_eq_at_one_one :
    bipVertex counterexampleMapGamma2 (1, 1) ∈
        bipartiteImplicationPolytope counterexampleMapGamma2 ∧
      (∑ i ∈ ({0} : Finset (Fin 2)), (bipVertex counterexampleMapGamma2 (1, 1)).1 i) +
        (∑ j ∈ ({0} : Finset (Fin 2)), (bipVertex counterexampleMapGamma2 (1, 1)).2.1 j) ≠
        1 + (bipVertex counterexampleMapGamma2 (1, 1)).2.2 0 :=
  ⟨bipVertex_mem_bipartiteImplicationPolytope counterexampleMapGamma2 (1, 1), by simp⟩

/-- Every affine functional vanishing on `bipartiteImplicationPolytope counterexampleMapGamma2` is
a linear combination of the three unit-simplex equations `∑ x_i = 1`, `∑ y_j = 1`, `∑ z_l = 1`. -/
theorem counterexampleMapGamma2_every_affineEq_trivial
    (f : ((Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) →ᵃ[ℝ] ℝ)
    (hf : ∀ p ∈ bipartiteImplicationPolytope counterexampleMapGamma2, f p = 0) :
    ∃ c₁ c₂ c₃ : ℝ, ∀ p : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ),
      f p = c₁ * ((∑ i, p.1 i) - 1) + c₂ * ((∑ j, p.2.1 j) - 1) +
        c₃ * ((∑ l, p.2.2 l) - 1) := by
  by_contra hnot
  obtain ⟨I, J, hfib, hfull⟩ :=
    (exists_nontrivial_affineEq_bipartiteImplicationPolytope_fin_two_iff
      counterexampleMapGamma2_surjective).mp ⟨f, hf, hnot⟩
  rw [counterexampleMapGamma2_fiber_zero] at hfib
  have hcard : (I ×ˢ J).card = 1 := by rw [← hfib]; decide
  rw [Finset.card_product] at hcard
  rcases hfull with rfl | rfl <;> simp at hcard

end GammaTwo

/-! ### $1$-Block Coverings and Lifted Graph Neighborhood-Dominance Blocks -/

section OneBlockCoverings

variable {α β γ : Type*}

/-- A family `blocks : γ → Set (Finset α × Finset β)` is a **$1$-block covering** of `M` if every
pair `(I, J) ∈ blocks l` is a $1$-block for outcome `l` and every index pair `(i, j) : α × β` is
covered by at least one block in `blocks (M (i, j))`. -/
def IsOneBlockFamilyCover (M : α × β → γ)
    (blocks : γ → Set (Finset α × Finset β)) : Prop :=
  (∀ l : γ, ∀ PJ ∈ blocks l, IsOneBlock M l PJ.1 PJ.2) ∧
    ∀ (i : α) (j : β), ∃ PJ ∈ blocks (M (i, j)), i ∈ PJ.1 ∧ j ∈ PJ.2

theorem isOneBlockFamilyCover_def (M : α × β → γ)
    (blocks : γ → Set (Finset α × Finset β)) :
    IsOneBlockFamilyCover M blocks =
      ((∀ l : γ, ∀ PJ ∈ blocks l, IsOneBlock M l PJ.1 PJ.2) ∧
        ∀ (i : α) (j : β), ∃ PJ ∈ blocks (M (i, j)), i ∈ PJ.1 ∧ j ∈ PJ.2) := by rfl

@[simp, grind =]
theorem isOneBlockFamilyCover_iff {M : α × β → γ}
    {blocks : γ → Set (Finset α × Finset β)} :
    IsOneBlockFamilyCover M blocks ↔
      (∀ l : γ, ∀ PJ ∈ blocks l, IsOneBlock M l PJ.1 PJ.2) ∧
        ∀ (i : α) (j : β), ∃ PJ ∈ blocks (M (i, j)), i ∈ PJ.1 ∧ j ∈ PJ.2 := by rfl

section CoverPolytope

variable [Fintype α] [Fintype β] [Fintype γ]

/-- The **$1$-block covering polytope** $B(M) \subseteq [0, 1]^{\alpha + \beta + \gamma}$ defined by
the unit simplex equations and the $1$-block inequalities for `(I, J) ∈ blocks l`. -/
def oneBlockCoverPolytope (blocks : γ → Set (Finset α × Finset β)) :
    Set ((α → ℝ) × (β → ℝ) × (γ → ℝ)) :=
  {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
    (∀ l, p.2.2 l ∈ Set.Icc 0 1) ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧ (∑ l, p.2.2 l = 1) ∧
    ∀ (l : γ), ∀ PJ ∈ blocks l, (∑ i ∈ PJ.1, p.1 i) + (∑ j ∈ PJ.2, p.2.1 j) ≤ 1 + p.2.2 l}

theorem oneBlockCoverPolytope_def (blocks : γ → Set (Finset α × Finset β)) :
    oneBlockCoverPolytope blocks =
      {p | (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        (∀ l, p.2.2 l ∈ Set.Icc 0 1) ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∑ l, p.2.2 l = 1) ∧ ∀ (l : γ), ∀ PJ ∈ blocks l,
          (∑ i ∈ PJ.1, p.1 i) + (∑ j ∈ PJ.2, p.2.1 j) ≤ 1 + p.2.2 l} := by rfl

@[simp, grind =]
theorem mem_oneBlockCoverPolytope_iff {blocks : γ → Set (Finset α × Finset β)}
    {p : (α → ℝ) × (β → ℝ) × (γ → ℝ)} :
    p ∈ oneBlockCoverPolytope blocks ↔
      (∀ i, p.1 i ∈ Set.Icc 0 1) ∧ (∀ j, p.2.1 j ∈ Set.Icc 0 1) ∧
        (∀ l, p.2.2 l ∈ Set.Icc 0 1) ∧ (∑ i, p.1 i = 1) ∧ (∑ j, p.2.1 j = 1) ∧
        (∑ l, p.2.2 l = 1) ∧ ∀ (l : γ), ∀ PJ ∈ blocks l,
          (∑ i ∈ PJ.1, p.1 i) + (∑ j ∈ PJ.2, p.2.1 j) ≤ 1 + p.2.2 l := by rfl

/-- Whenever `blocks` consists of valid $1$-blocks of `M`, `bipartiteImplicationPolytope M` is a
subset of `oneBlockCoverPolytope blocks`. -/
theorem bipartiteImplicationPolytope_subset_oneBlockCoverPolytope
    {M : α × β → γ} {blocks : γ → Set (Finset α × Finset β)}
    (hvalid : ∀ l : γ, ∀ PJ ∈ blocks l, IsOneBlock M l PJ.1 PJ.2) :
    bipartiteImplicationPolytope M ⊆ oneBlockCoverPolytope blocks := by
  intro p hp
  rcases coords_of_mem_bipartiteImplicationPolytope hp with ⟨hx, hy, hz, hxs, hys, hzs⟩
  refine ⟨fun i ↦ ⟨hx i, hxs ▸ Finset.single_le_sum (fun i' _ ↦ hx i') (Finset.mem_univ i)⟩,
    fun j ↦ ⟨hy j, hys ▸ Finset.single_le_sum (fun j' _ ↦ hy j') (Finset.mem_univ j)⟩,
    fun l ↦ ⟨hz l, hzs ▸ Finset.single_le_sum (fun l' _ ↦ hz l') (Finset.mem_univ l)⟩,
    hxs, hys, hzs,
    fun l PJ hPJ ↦ oneBlock_le_of_mem_bipartiteImplicationPolytope (hvalid l PJ hPJ) hp⟩

omit [Fintype α] [Fintype β] [Fintype γ] in
private lemma int_cast_mem_zero_one_of_mem_Icc {z : ℤ} (h : (z : ℝ) ∈ Set.Icc 0 1) :
    (z : ℝ) ∈ ({0, 1} : Set ℝ) := by
  have h0 : 0 ≤ z := by exact_mod_cast h.1
  have h1 : z ≤ 1 := by exact_mod_cast h.2
  have hz : z = 0 ∨ z = 1 := by omega
  rcases hz with rfl | rfl <;> simp

/-- Integer points in `bipartiteImplicationPolytope M` coincide with `bipGenerators M`. -/
theorem int_mem_bipartiteImplicationPolytope_iff_mem_bipGenerators
    (M : α × β → γ) (x : α → ℤ) (y : β → ℤ) (z : γ → ℤ) :
    ((fun i ↦ (x i : ℝ)), (fun j ↦ (y j : ℝ)), (fun l ↦ (z l : ℝ))) ∈
        bipartiteImplicationPolytope M ↔
      ((fun i ↦ (x i : ℝ)), (fun j ↦ (y j : ℝ)), (fun l ↦ (z l : ℝ))) ∈ bipGenerators M := by
  constructor
  · intro hp
    rcases coords_of_mem_bipartiteImplicationPolytope hp with ⟨hx, hy, hz, hxs, hys, hzs⟩
    have hx01 : ∀ i, (x i : ℝ) ∈ ({0, 1} : Set ℝ) := fun i ↦
      int_cast_mem_zero_one_of_mem_Icc
        ⟨hx i, hxs ▸ Finset.single_le_sum (fun i' _ ↦ hx i') (Finset.mem_univ i)⟩
    have hy01 : ∀ j, (y j : ℝ) ∈ ({0, 1} : Set ℝ) := fun j ↦
      int_cast_mem_zero_one_of_mem_Icc
        ⟨hy j, hys ▸ Finset.single_le_sum (fun j' _ ↦ hy j') (Finset.mem_univ j)⟩
    have hz01 : ∀ l, (z l : ℝ) ∈ ({0, 1} : Set ℝ) := fun l ↦
      int_cast_mem_zero_one_of_mem_Icc
        ⟨hz l, hzs ▸ Finset.single_le_sum (fun l' _ ↦ hz l') (Finset.mem_univ l)⟩
    rw [mem_bipGenerators_iff]
    refine ⟨hx01, hy01, hz01, fun i j ↦ ?_, hxs, hys, hzs⟩
    have hsingle : IsOneBlock M (M (i, j)) {i} {j} := fun i' hi' j' hj' ↦ by
      rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj']
    have hle := oneBlock_le_of_mem_bipartiteImplicationPolytope hsingle hp
    simp only [Finset.sum_singleton] at hle
    rcases hx01 i with hxi | hxi <;> rcases hy01 j with hyj | hyj
    · simp [hxi, hz (M (i, j))]
    · simp [hxi, hz (M (i, j))]
    · simp [hyj, hz (M (i, j))]
    · rw [Set.mem_singleton_iff] at hxi hyj
      dsimp only; rw [hxi, hyj] at hle ⊢; linarith
  · rw [bipartiteImplicationPolytope_def]
    exact fun h ↦ subset_convexHull ℝ (bipGenerators M) h

/-- **$1$-Block Covering Integer-Point Equivalence** ($B(M) \cap \mathbb{Z}^{\alpha + \beta +
\gamma} = BIP(M) \cap \mathbb{Z}^{\alpha + \beta + \gamma}$): for any $1$-block covering `blocks` of
`M`, the $1$-block covering polytope `oneBlockCoverPolytope blocks` has the exact same integer
points as `bipartiteImplicationPolytope M`. -/
theorem oneBlockCoverPolytope_int_eq
    {M : α × β → γ} {blocks : γ → Set (Finset α × Finset β)}
    (hcov : IsOneBlockFamilyCover M blocks)
    (x : α → ℤ) (y : β → ℤ) (z : γ → ℤ) :
    ((fun i ↦ (x i : ℝ)), (fun j ↦ (y j : ℝ)), (fun l ↦ (z l : ℝ))) ∈
        oneBlockCoverPolytope blocks ↔
      ((fun i ↦ (x i : ℝ)), (fun j ↦ (y j : ℝ)), (fun l ↦ (z l : ℝ))) ∈
        bipartiteImplicationPolytope M := by
  constructor
  · intro hp
    rw [int_mem_bipartiteImplicationPolytope_iff_mem_bipGenerators, mem_bipGenerators_iff]
    rcases mem_oneBlockCoverPolytope_iff.mp hp with ⟨hxI, hyI, hzI, hxs, hys, hzs, hblocks⟩
    have hx01 : ∀ i, (x i : ℝ) ∈ ({0, 1} : Set ℝ) := fun i ↦
      int_cast_mem_zero_one_of_mem_Icc (hxI i)
    have hy01 : ∀ j, (y j : ℝ) ∈ ({0, 1} : Set ℝ) := fun j ↦
      int_cast_mem_zero_one_of_mem_Icc (hyI j)
    have hz01 : ∀ l, (z l : ℝ) ∈ ({0, 1} : Set ℝ) := fun l ↦
      int_cast_mem_zero_one_of_mem_Icc (hzI l)
    refine ⟨hx01, hy01, hz01, fun i j ↦ ?_, hxs, hys, hzs⟩
    rcases hx01 i with hxi | hxi <;> rcases hy01 j with hyj | hyj
    · simp [hxi, (hzI (M (i, j))).1]
    · simp [hxi, (hzI (M (i, j))).1]
    · simp [hyj, (hzI (M (i, j))).1]
    · rw [Set.mem_singleton_iff] at hxi hyj
      obtain ⟨PJ, hPJ, hiPJ, hjPJ⟩ := hcov.2 i j
      have hle := hblocks (M (i, j)) PJ hPJ
      have hgeI : (1 : ℝ) ≤ ∑ i' ∈ PJ.1, (x i' : ℝ) :=
        hxi ▸ Finset.single_le_sum (fun i' _ ↦ (hxI i').1) hiPJ
      have hgeJ : (1 : ℝ) ≤ ∑ j' ∈ PJ.2, (y j' : ℝ) :=
        hyj ▸ Finset.single_le_sum (fun j' _ ↦ (hyI j').1) hjPJ
      dsimp only at hle ⊢; rw [hxi, hyj]; linarith
  · exact fun hp ↦ bipartiteImplicationPolytope_subset_oneBlockCoverPolytope hcov.1 hp

end CoverPolytope

/-! ### Graph Adjacency Implication Map and Neighborhood-Dominance Expanded Coverings -/

section GraphCoverings

variable {V : Type*}

/-- Two-outcome implication map `M_H : V × V → Fin 2` associated with a simple graph
`H : SimpleGraph V`, mapping adjacent vertex pairs to `0` and non-adjacent vertex pairs to `1`. -/
noncomputable def graphImplicationMap (H : SimpleGraph V) (ij : V × V) : Fin 2 :=
  @ite (Fin 2) (H.Adj ij.1 ij.2) (Classical.propDecidable _) 0 1

theorem graphImplicationMap_def (H : SimpleGraph V) [DecidableRel H.Adj] :
    graphImplicationMap H = fun ij : V × V ↦ if H.Adj ij.1 ij.2 then 0 else 1 := by
  ext ij; simp only [graphImplicationMap]; split_ifs <;> rfl

@[simp, grind =]
theorem graphImplicationMap_apply (H : SimpleGraph V) [DecidableRel H.Adj] (ij : V × V) :
    graphImplicationMap H ij = if H.Adj ij.1 ij.2 then 0 else 1 := by
  simp only [graphImplicationMap]; split_ifs <;> rfl

variable [Fintype V] [DecidableEq V]

/-- Expanded neighborhood-dominance edge $1$-block `({j | N(i) ⊆ N(j)}, N(i))` of a simple graph
`H` centered at vertex `i : V`. -/
def expandedEdgeBlock (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    Finset V × Finset V :=
  (Finset.univ.filter fun j : V ↦ H.neighborFinset i ⊆ H.neighborFinset j,
   H.neighborFinset i)

theorem expandedEdgeBlock_def (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    expandedEdgeBlock H i =
      (Finset.univ.filter fun j : V ↦ H.neighborFinset i ⊆ H.neighborFinset j,
       H.neighborFinset i) := by rfl

@[simp, grind =]
theorem expandedEdgeBlock_fst (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    (expandedEdgeBlock H i).1 =
      Finset.univ.filter fun j : V ↦ H.neighborFinset i ⊆ H.neighborFinset j := by rfl

@[simp, grind =]
theorem expandedEdgeBlock_snd (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    (expandedEdgeBlock H i).2 = H.neighborFinset i := by rfl

/-- Expanded neighborhood-dominance non-edge $1$-block
`({j | N(j) ⊆ N(i)}, V \ N(i))` (equivalently `({j | V \ N(i) ⊆ V \ N(j)}, V \ N(i))`) of a simple
graph `H` centered at vertex `i : V`. -/
def expandedNonEdgeBlock (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    Finset V × Finset V :=
  (Finset.univ.filter fun j : V ↦ H.neighborFinset j ⊆ H.neighborFinset i,
   Finset.univ \ H.neighborFinset i)

theorem expandedNonEdgeBlock_def (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    expandedNonEdgeBlock H i =
      (Finset.univ.filter fun j : V ↦ H.neighborFinset j ⊆ H.neighborFinset i,
       Finset.univ \ H.neighborFinset i) := by rfl

@[simp, grind =]
theorem expandedNonEdgeBlock_fst (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    (expandedNonEdgeBlock H i).1 =
      Finset.univ.filter fun j : V ↦ H.neighborFinset j ⊆ H.neighborFinset i := by rfl

@[simp, grind =]
theorem expandedNonEdgeBlock_snd (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    (expandedNonEdgeBlock H i).2 = Finset.univ \ H.neighborFinset i := by rfl

/-- Equivalence between complement containment `V \ N(i) ⊆ V \ N(j)` and reverse neighborhood
containment `N(j) ⊆ N(i)`. -/
theorem sdiff_neighborFinset_subset_iff (H : SimpleGraph V) [DecidableRel H.Adj] (i j : V) :
    Finset.univ \ H.neighborFinset i ⊆ Finset.univ \ H.neighborFinset j ↔
      H.neighborFinset j ⊆ H.neighborFinset i := by
  constructor
  · intro h v hv
    by_contra hvi
    exact (Finset.mem_sdiff.mp (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvi⟩))).2 hv
  · intro h v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvj ↦ (Finset.mem_sdiff.mp hv).2 (h hvj)⟩

theorem isOneBlock_expandedEdgeBlock (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    IsOneBlock (graphImplicationMap H) 0 (expandedEdgeBlock H i).1 (expandedEdgeBlock H i).2 := by
  intro u hu v hv
  have hadj : H.Adj u v := (H.mem_neighborFinset u v).mp ((Finset.mem_filter.mp hu).2 hv)
  simp [hadj]

theorem isOneBlock_expandedEdgeBlock_swap (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    IsOneBlock (graphImplicationMap H) 0 (expandedEdgeBlock H i).2 (expandedEdgeBlock H i).1 := by
  intro u hu v hv
  have hadj : H.Adj u v :=
    (H.adj_comm v u).mp ((H.mem_neighborFinset v u).mp ((Finset.mem_filter.mp hv).2 hu))
  simp [hadj]

theorem isOneBlock_expandedNonEdgeBlock (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    IsOneBlock (graphImplicationMap H) 1
      (expandedNonEdgeBlock H i).1 (expandedNonEdgeBlock H i).2 := by
  intro u hu v hv
  have hnmem : v ∉ H.neighborFinset u := fun hvu ↦
    (Finset.mem_sdiff.mp hv).2 ((Finset.mem_filter.mp hu).2 hvu)
  have hnadj : ¬ H.Adj u v := fun hadj ↦ hnmem ((H.mem_neighborFinset u v).mpr hadj)
  simp [hnadj]

theorem isOneBlock_expandedNonEdgeBlock_swap (H : SimpleGraph V) [DecidableRel H.Adj] (i : V) :
    IsOneBlock (graphImplicationMap H) 1
      (expandedNonEdgeBlock H i).2 (expandedNonEdgeBlock H i).1 := by
  intro u hu v hv
  have hnmem : u ∉ H.neighborFinset v := fun huv ↦
    (Finset.mem_sdiff.mp hu).2 ((Finset.mem_filter.mp hv).2 huv)
  have hnadj : ¬ H.Adj u v :=
    fun hadj ↦ hnmem ((H.mem_neighborFinset v u).mpr ((H.adj_comm u v).mp hadj))
  simp [hnadj]

/-- One-sided neighborhood-dominance expanded $1$-block family for `graphImplicationMap H`. -/
def expandedGraphBlocks (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fin 2 → Set (Finset V × Finset V)
  | 0 => Set.range (expandedEdgeBlock H)
  | 1 => Set.range (expandedNonEdgeBlock H)

@[simp, grind =]
theorem expandedGraphBlocks_zero (H : SimpleGraph V) [DecidableRel H.Adj] :
    expandedGraphBlocks H 0 = Set.range (expandedEdgeBlock H) := by rfl

@[simp, grind =]
theorem expandedGraphBlocks_one (H : SimpleGraph V) [DecidableRel H.Adj] :
    expandedGraphBlocks H 1 = Set.range (expandedNonEdgeBlock H) := by rfl

/-- Symmetric two-sided neighborhood-dominance expanded $1$-block family for
`graphImplicationMap H`, including both `(I, J)` and `(J, I)` for each vertex `i : V`. -/
def symmetricExpandedGraphBlocks (H : SimpleGraph V) [DecidableRel H.Adj] :
    Fin 2 → Set (Finset V × Finset V)
  | 0 => Set.range (expandedEdgeBlock H) ∪ Set.range (fun i ↦ (expandedEdgeBlock H i).swap)
  | 1 => Set.range (expandedNonEdgeBlock H) ∪ Set.range (fun i ↦ (expandedNonEdgeBlock H i).swap)

@[simp, grind =]
theorem symmetricExpandedGraphBlocks_zero (H : SimpleGraph V) [DecidableRel H.Adj] :
    symmetricExpandedGraphBlocks H 0 =
      Set.range (expandedEdgeBlock H) ∪
        Set.range (fun i ↦ (expandedEdgeBlock H i).swap) := by rfl

@[simp, grind =]
theorem symmetricExpandedGraphBlocks_one (H : SimpleGraph V) [DecidableRel H.Adj] :
    symmetricExpandedGraphBlocks H 1 =
      Set.range (expandedNonEdgeBlock H) ∪
        Set.range (fun i ↦ (expandedNonEdgeBlock H i).swap) := by rfl

/-- The one-sided neighborhood-dominance expanded blocks form a valid $1$-block covering of
`graphImplicationMap H`. -/
theorem isOneBlockFamilyCover_expandedGraphBlocks (H : SimpleGraph V) [DecidableRel H.Adj] :
    IsOneBlockFamilyCover (graphImplicationMap H) (expandedGraphBlocks H) := by
  refine ⟨fun l PJ hPJ ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases l
    · rcases hPJ with ⟨i, rfl⟩; exact isOneBlock_expandedEdgeBlock H i
    · rcases hPJ with ⟨i, rfl⟩; exact isOneBlock_expandedNonEdgeBlock H i
  · by_cases hadj : H.Adj i j
    · simp only [graphImplicationMap_apply, hadj, ↓reduceIte, expandedGraphBlocks_zero]
      exact ⟨expandedEdgeBlock H i, ⟨i, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.Subset.rfl⟩,
        (H.mem_neighborFinset i j).mpr hadj⟩
    · simp only [graphImplicationMap_apply, hadj, ↓reduceIte, expandedGraphBlocks_one]
      exact ⟨expandedNonEdgeBlock H i, ⟨i, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, Finset.Subset.rfl⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ j,
          fun hmem ↦ hadj ((H.mem_neighborFinset i j).mp hmem)⟩⟩

/-- The symmetric two-sided neighborhood-dominance expanded blocks form a valid $1$-block covering
of `graphImplicationMap H`. -/
theorem isOneBlockFamilyCover_symmetricExpandedGraphBlocks
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    IsOneBlockFamilyCover (graphImplicationMap H) (symmetricExpandedGraphBlocks H) := by
  have h1 := isOneBlockFamilyCover_expandedGraphBlocks H
  refine ⟨fun l PJ hPJ ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases l
    · rcases hPJ with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact isOneBlock_expandedEdgeBlock H i
      · exact isOneBlock_expandedEdgeBlock_swap H i
    · rcases hPJ with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact isOneBlock_expandedNonEdgeBlock H i
      · exact isOneBlock_expandedNonEdgeBlock_swap H i
  · obtain ⟨PJ, hPJ, hi, hj⟩ := h1.2 i j
    refine ⟨PJ, ?_, hi, hj⟩
    rcases Fin.exists_fin_two.mp ⟨graphImplicationMap H (i, j), rfl⟩ with hM | hM <;>
      rw [hM] at hPJ ⊢ <;> exact Or.inl hPJ

end GraphCoverings

end OneBlockCoverings

end Papers.arxiv_2507_12199
