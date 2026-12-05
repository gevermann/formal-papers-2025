module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu He, Jiaxi Nie, "Generalized
   Erdős-Rogers problems for hypergraphs", arXiv:2504.03138, https://arxiv.org/abs/2504.03138v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03138.Conjectures
public import Papers.arxiv_2504_03138.ExtendedJansonAndShadow

/-!
# Applications of the $k$-Shadow Homomorphism Upper Bound

This module formalizes the non-shadow-homomorphism criteria and Erdős–Rogers upper-bound
applications in He and Nie (`arXiv:2504.03138` / `arXiv:2504.03138v1`,
*Generalized Erdős–Rogers problems for hypergraphs*):

1. **Edge-triple injectivity (`shadowHomomorphism_injective_of_triple`)** and concrete boundary
   witnesses showing why $1 \le k_2$ is required in $k$-shadow monotonicity
   (`exists_zero_shadowHomomorphic_not_one_witness`) and why $2 \le r$ is required in edge-triple
   injectivity under $\mathbb{N}$-truncated subtraction
   (`exists_rank_one_triple_same_target_witness`).
2. **Cliques (`not_isShadowHomomorphic_complete_succ`, `dudek_mubayi_clique_upper`)**: for
   $s \ge r \ge 2$, $K^r_{s+1}$ is not $(r-1)$-shadow-homomorphic to $K^r_s$; for $s \ge r \ge 3$,
   this yields a new proof of the Dudek–Mubayi bound
   $f_{K^r_s, K^r_{s+1}}(n) \le c (\log n)^{1/(r-2)}$.
3. **Simplex hypergraphs (`not_isShadowHomomorphic_simplex_succ`,
   `isShadowHomomorphic_simplex_two_one`, `erdosRogersNumber_simplex_succ_upper`)**: for
   $2 \le t \le r$, $H^r_{t+1}$ is not $(r-1)$-shadow-homomorphic to $H^r_t$ (sharp at $t = 1$),
   giving $f_{H^r_t, H^r_{t+1}}(n) \le c (\log n)^{1/(r-2)}$ for $r \ge 3$ and $2 \le t \le r$.

## Main declarations

- `Papers.arxiv_2504_03138.exists_zero_shadowHomomorphic_not_one_witness`
- `Papers.arxiv_2504_03138.shadowHomomorphism_injective_of_triple`
- `Papers.arxiv_2504_03138.exists_rank_one_triple_same_target_witness`
- `Papers.arxiv_2504_03138.not_isShadowHomomorphic_complete_succ`
- `Papers.arxiv_2504_03138.dudek_mubayi_clique_upper`
- `Papers.arxiv_2504_03138.not_isShadowHomomorphic_simplex_succ`
- `Papers.arxiv_2504_03138.isShadowHomomorphic_simplex_two_one`
- `Papers.arxiv_2504_03138.erdosRogersNumber_simplex_succ_upper`

## Source correspondence

- `main.tex`:
  - Equation (2) (`equation:clique`, L150–152, L182, L354): `dudek_mubayi_clique_upper`.
  - Monotonicity remark boundary at $k_2 = 0$ (L168):
    `exists_zero_shadowHomomorphic_not_one_witness`.
  - Corollary 1.6 (`cor:Simplex`, L184–189, L366): `erdosRogersNumber_simplex_succ_upper`.
  - Lemma 4.3 (`lemma:injectivity`, L331–L337): `shadowHomomorphism_injective_of_triple`,
    `exists_rank_one_triple_same_target_witness`.
  - Proposition 4.4 (L340–L349): `not_isShadowHomomorphic_complete_succ`.
  - Proposition 4.5 (`proposition:simplex`, L356–L364): `not_isShadowHomomorphic_simplex_succ`,
    `isShadowHomomorphic_simplex_two_one`.

## Formalization Notes

- Monotonicity of $k$-shadow-homomorphisms (`main.tex:168`) fails at $k_2 = 0$, $k_1 = 1$:
  $K^2_3$ is $0$-shadow-homomorphic to $K^2_2$ but not $1$-shadow-homomorphic to $K^2_2$
  (`exists_zero_shadowHomomorphic_not_one_witness`).
-/

public section

namespace Papers.arxiv_2504_03138

open Finset TauCeti TauCeti.UniformHypergraph

/-! ### 1. Boundary counterexamples and edge-triple injectivity -/

section Injectivity

/-- Concrete counterexample showing that monotonicity of $k$-shadow homomorphisms requires
$1 \le k_2$: the triangle $K^2_3$ is $0$-shadow-homomorphic to $K^2_2$ (every $2$-edge maps
bijectively onto the single edge of $K^2_2$ and $\partial_0 = \{\emptyset\}$ imposes no cross-edge
vertex compatibility), whereas $K^2_3$ is not $1$-shadow-homomorphic to $K^2_2$. -/
theorem exists_zero_shadowHomomorphic_not_one_witness :
    IsShadowHomomorphic 0 (complete 2 (Fin 3)) (complete 2 (Fin 2)) ∧
      ¬ IsShadowHomomorphic 1 (complete 2 (Fin 3)) (complete 2 (Fin 2)) := by
  constructor
  · rw [isShadowHomomorphic_iff]
    have hempty : (∅ : Finset (Fin 2)) ∈ (shadowK 0 (complete 2 (Fin 2))).edges :=
      mem_shadowK_edges_iff.mpr
        ⟨Finset.card_empty, Finset.univ, mem_edges_complete.mpr (by decide), Finset.empty_subset _⟩
    have hS_card : ∀ S : ↥(shadowK 0 (complete 2 (Fin 3))).edges, #S.1 = 0 := fun S ↦
      (mem_shadowK_edges_iff.mp S.2).1
    refine ⟨{
      target := fun _ ↦ ∅
      target_mem := fun _ ↦ hempty
      bij := fun S ↦
        { toFun := fun x ↦ (by have := Finset.card_pos.mpr ⟨x.1, x.2⟩; have := hS_card S; omega)
          invFun := fun y ↦ (Finset.notMem_empty _ y.2).elim
          left_inv := fun x ↦ (by have := Finset.card_pos.mpr ⟨x.1, x.2⟩; have := hS_card S; omega)
          right_inv := fun y ↦ (Finset.notMem_empty _ y.2).elim }
      glues := fun e he ↦ by
        have hcard_eq : Fintype.card ↥e = Fintype.card ↥(Finset.univ : Finset (Fin 2)) := by
          simp [mem_edges_complete.mp he]
        refine ⟨Finset.univ, mem_edges_complete.mpr (by decide), Fintype.equivOfCardEq hcard_eq,
          fun S _ hS x ↦ ?_⟩
        have := Finset.card_pos.mpr ⟨x.1, x.2⟩; have := (mem_shadowK_edges_iff.mp hS).1; omega }⟩
  · rw [isShadowHomomorphic_one_iff_exists_isHom]
    rintro ⟨φ, hφ⟩
    have hpair : φ 0 = φ 1 ∨ φ 0 = φ 2 ∨ φ 1 = φ 2 := by
      by_contra hne; push Not at hne
      have := (φ 0).2; have := (φ 1).2; have := (φ 2).2
      have : (φ 0).1 ≠ (φ 1).1 := fun h ↦ hne.1 (Fin.ext h)
      have : (φ 0).1 ≠ (φ 2).1 := fun h ↦ hne.2.1 (Fin.ext h)
      have : (φ 1).1 ≠ (φ 2).1 := fun h ↦ hne.2.2 (Fin.ext h)
      omega
    rcases hpair with hEq | hEq | hEq
    · have : (0 : Fin 3) = 1 :=
        (hφ.injOn (e := {0, 1}) (mem_edges_complete.mpr (by decide))) (by simp) (by simp) hEq
      revert this; decide
    · have : (0 : Fin 3) = 2 :=
        (hφ.injOn (e := {0, 2}) (mem_edges_complete.mpr (by decide))) (by simp) (by simp) hEq
      revert this; decide
    · have : (1 : Fin 3) = 2 :=
        (hφ.injOn (e := {1, 2}) (mem_edges_complete.mpr (by decide))) (by simp) (by simp) hEq
      revert this; decide

/-- If $r \ge 2$, $\psi$ is an $(r-1)$-shadow homomorphism from $G$ to $F$, and $E_1, E_2, E_3$ are
edges of $G$ whose pairwise intersections have cardinality $r - 1$ and whose triple intersection
has cardinality $r - 2$, then any target edges $E_1', E_2'$ realizing the local gluing along $E_1$
and $E_2$ are distinct. -/
theorem shadowHomomorphism_injective_of_triple
    {r : ℕ} (hr : 2 ≤ r) {U_G U_F : Type*} [DecidableEq U_G]
    {G : UniformHypergraph r U_G} {F : UniformHypergraph r U_F}
    (ψ : ShadowHomomorphism (r - 1) G F)
    {E₁ E₂ E₃ : Finset U_G} (hE₁ : E₁ ∈ G.edges) (hE₂ : E₂ ∈ G.edges) (hE₃ : E₃ ∈ G.edges)
    (h₁₂ : #(E₁ ∩ E₂) = r - 1) (h₁₃ : #(E₁ ∩ E₃) = r - 1) (h₂₃ : #(E₂ ∩ E₃) = r - 1)
    (h₁₂₃ : #(E₁ ∩ E₂ ∩ E₃) = r - 2)
    {E₁' E₂' : Finset U_F} {g₁ : ↥E₁ ≃ ↥E₁'} {g₂ : ↥E₂ ≃ ↥E₂'}
    (hg₁ : ∀ (S : Finset U_G) (hSE : S ⊆ E₁) (hS : S ∈ (shadowK (r - 1) G).edges) (x : ↥S),
      (g₁ ⟨x.1, hSE x.2⟩).1 = (ψ.bij ⟨S, hS⟩ x).1)
    (hg₂ : ∀ (S : Finset U_G) (hSE : S ⊆ E₂) (hS : S ∈ (shadowK (r - 1) G).edges) (x : ↥S),
      (g₂ ⟨x.1, hSE x.2⟩).1 = (ψ.bij ⟨S, hS⟩ x).1) :
    E₁' ≠ E₂' := by
  classical
  rintro rfl
  let S : Finset U_G := E₁ ∩ E₂
  have hS_sub₁ : S ⊆ E₁ := Finset.inter_subset_left
  have hS_sub₂ : S ⊆ E₂ := Finset.inter_subset_right
  have hS_mem : S ∈ (shadowK (r - 1) G).edges := mem_shadowK_edges_iff.mpr ⟨h₁₂, E₁, hE₁, hS_sub₁⟩
  obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp (show #(E₁ \ S) = 1 by
    rw [Finset.card_sdiff_of_subset hS_sub₁, G.edge_card E₁ hE₁, h₁₂]; omega)
  obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp (show #(E₂ \ S) = 1 by
    rw [Finset.card_sdiff_of_subset hS_sub₂, G.edge_card E₂ hE₂, h₁₂]; omega)
  have hv₁_sdiff : v₁ ∈ E₁ \ S := hv₁_eq ▸ Finset.mem_singleton_self v₁
  have hv₂_sdiff : v₂ ∈ E₂ \ S := hv₂_eq ▸ Finset.mem_singleton_self v₂
  have hv₁₁ : v₁ ∈ E₁ := (Finset.mem_sdiff.mp hv₁_sdiff).1
  have hv₁_notS : v₁ ∉ S := (Finset.mem_sdiff.mp hv₁_sdiff).2
  have hv₂₂ : v₂ ∈ E₂ := (Finset.mem_sdiff.mp hv₂_sdiff).1
  have hE₁_ins : insert v₁ S = E₁ := by
    rw [← Finset.singleton_union, ← hv₁_eq, Finset.sdiff_union_of_subset hS_sub₁]
  have hE₂_ins : insert v₂ S = E₂ := by
    rw [← Finset.singleton_union, ← hv₂_eq, Finset.sdiff_union_of_subset hS_sub₂]
  have hv_ne : v₁ ≠ v₂ := fun h ↦ hv₁_notS (Finset.mem_inter.mpr ⟨hv₁₁, h ▸ hv₂₂⟩)
  have hv₁₃ : v₁ ∈ E₃ := by
    by_contra hv₁_not₃
    have hEq_inter : E₁ ∩ E₃ = E₁ ∩ E₂ ∩ E₃ := by
      ext x; simp only [Finset.mem_inter]
      refine ⟨fun ⟨hx₁, hx₃⟩ ↦ ⟨⟨hx₁, ?_⟩, hx₃⟩, fun ⟨⟨hx₁, _⟩, hx₃⟩ ↦ ⟨hx₁, hx₃⟩⟩
      rcases Finset.mem_insert.mp (hE₁_ins ▸ hx₁) with rfl | hxS
      · exact (hv₁_not₃ hx₃).elim
      · exact (Finset.mem_inter.mp hxS).2
    have := congrArg Finset.card hEq_inter; omega
  have hv₂₃ : v₂ ∈ E₃ := by
    by_contra hv₂_not₃
    have hEq_inter : E₂ ∩ E₃ = E₁ ∩ E₂ ∩ E₃ := by
      ext x; simp only [Finset.mem_inter]
      refine ⟨fun ⟨hx₂, hx₃⟩ ↦ ⟨⟨?_, hx₂⟩, hx₃⟩, fun ⟨⟨_, hx₂⟩, hx₃⟩ ↦ ⟨hx₂, hx₃⟩⟩
      rcases Finset.mem_insert.mp (hE₂_ins ▸ hx₂) with rfl | hxS
      · exact (hv₂_not₃ hx₃).elim
      · exact (Finset.mem_inter.mp hxS).1
    have := congrArg Finset.card hEq_inter; omega
  have hg₁_eq_g₂ : (g₁ ⟨v₁, hv₁₁⟩).1 = (g₂ ⟨v₂, hv₂₂⟩).1 := by
    let z : ↥E₂ := g₂.symm (g₁ ⟨v₁, hv₁₁⟩)
    have hz_val : (g₂ z).1 = (g₁ ⟨v₁, hv₁₁⟩).1 := by simp [z]
    rcases Finset.mem_insert.mp (hE₂_ins.symm.subset z.2) with hzv₂ | hzS
    · rw [← hz_val, show z = ⟨v₂, hv₂₂⟩ from Subtype.ext hzv₂]
    · have hg_on_S : (g₁ ⟨z.1, hS_sub₁ hzS⟩).1 = (g₂ z).1 := by
        rw [hg₁ S hS_sub₁ hS_mem ⟨z.1, hzS⟩, ← hg₂ S hS_sub₂ hS_mem ⟨z.1, hzS⟩,
          show (⟨z.1, hS_sub₂ hzS⟩ : ↥E₂) = z from Subtype.ext rfl]
      have hzv₁ : z.1 = v₁ :=
        congrArg Subtype.val (g₁.injective (Subtype.ext (hg_on_S.trans hz_val)))
      exact (hv₁_notS (hzv₁ ▸ hzS)).elim
  obtain ⟨E₃', _, g₃, hg₃⟩ := ψ.glues E₃ hE₃
  have hS₁₃_mem : E₁ ∩ E₃ ∈ (shadowK (r - 1) G).edges :=
    mem_shadowK_edges_iff.mpr ⟨h₁₃, E₁, hE₁, Finset.inter_subset_left⟩
  have hS₂₃_mem : E₂ ∩ E₃ ∈ (shadowK (r - 1) G).edges :=
    mem_shadowK_edges_iff.mpr ⟨h₂₃, E₂, hE₂, Finset.inter_subset_left⟩
  have hv₁_13 : v₁ ∈ E₁ ∩ E₃ := Finset.mem_inter.mpr ⟨hv₁₁, hv₁₃⟩
  have hv₂_23 : v₂ ∈ E₂ ∩ E₃ := Finset.mem_inter.mpr ⟨hv₂₂, hv₂₃⟩
  have hg₃_v₁ : (g₃ ⟨v₁, hv₁₃⟩).1 = (g₁ ⟨v₁, hv₁₁⟩).1 :=
    (hg₃ (E₁ ∩ E₃) Finset.inter_subset_right hS₁₃_mem ⟨v₁, hv₁_13⟩).trans
      (hg₁ (E₁ ∩ E₃) Finset.inter_subset_left hS₁₃_mem ⟨v₁, hv₁_13⟩).symm
  have hg₃_v₂ : (g₃ ⟨v₂, hv₂₃⟩).1 = (g₂ ⟨v₂, hv₂₂⟩).1 :=
    (hg₃ (E₂ ∩ E₃) Finset.inter_subset_right hS₂₃_mem ⟨v₂, hv₂_23⟩).trans
      (hg₂ (E₂ ∩ E₃) Finset.inter_subset_left hS₂₃_mem ⟨v₂, hv₂_23⟩).symm
  have hg₃_eq : g₃ ⟨v₁, hv₁₃⟩ = g₃ ⟨v₂, hv₂₃⟩ :=
    Subtype.ext (hg₃_v₁.trans (hg₁_eq_g₂.trans hg₃_v₂.symm))
  exact hv_ne (congrArg Subtype.val (g₃.injective hg₃_eq))

/-- Sharpness witness at $r = 1$ for `shadowHomomorphism_injective_of_triple`: because
$1 - 1 = 0$ and $1 - 2 = 0$ in $\mathbb{N}$, the three disjoint singleton edges $\{0\}, \{1\},
\{2\}$ of $K^1_3$ satisfy all intersection hypotheses at $r = 1$, yet map onto the same target edge
$\{0\}$ of $K^1_1$ under a $(1 - 1)$-shadow homomorphism. -/
theorem exists_rank_one_triple_same_target_witness :
    ∃ (ψ : ShadowHomomorphism (1 - 1) (complete 1 (Fin 3)) (complete 1 (Fin 1)))
      (E₁ E₂ E₃ : Finset (Fin 3)) (E' : Finset (Fin 1))
      (g₁ : ↥E₁ ≃ ↥E') (g₂ : ↥E₂ ≃ ↥E'),
      E₁ ∈ (complete 1 (Fin 3)).edges ∧ E₂ ∈ (complete 1 (Fin 3)).edges ∧
      E₃ ∈ (complete 1 (Fin 3)).edges ∧
      #(E₁ ∩ E₂) = 1 - 1 ∧ #(E₁ ∩ E₃) = 1 - 1 ∧ #(E₂ ∩ E₃) = 1 - 1 ∧
      #(E₁ ∩ E₂ ∩ E₃) = 1 - 2 ∧ E' ∈ (complete 1 (Fin 1)).edges ∧
      (∀ (S : Finset (Fin 3)) (hSE : S ⊆ E₁)
        (hS : S ∈ (shadowK (1 - 1) (complete 1 (Fin 3))).edges) (x : ↥S),
        (g₁ ⟨x.1, hSE x.2⟩).1 = (ψ.bij ⟨S, hS⟩ x).1) ∧
      (∀ (S : Finset (Fin 3)) (hSE : S ⊆ E₂)
        (hS : S ∈ (shadowK (1 - 1) (complete 1 (Fin 3))).edges) (x : ↥S),
        (g₂ ⟨x.1, hSE x.2⟩).1 = (ψ.bij ⟨S, hS⟩ x).1) := by
  have hhom : (complete 1 (Fin 3)).IsHom (complete 1 (Fin 1)) (fun _ ↦ 0) :=
    isHom_iff.mpr fun e he ↦ by
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (mem_edges_complete.mp he)
      exact mem_edges_complete.mpr (by simp)
  let gSing : ∀ u : Fin 3, ↥({u} : Finset (Fin 3)) ≃ ↥({(0 : Fin 1)} : Finset (Fin 1)) := fun u ↦
    { toFun := fun _ ↦ ⟨0, Finset.mem_singleton_self 0⟩
      invFun := fun _ ↦ ⟨u, Finset.mem_singleton_self u⟩
      left_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm
      right_inv := fun y ↦ Subtype.ext (Finset.mem_singleton.mp y.2).symm }
  refine ⟨ShadowHomomorphism.ofIsHom (1 - 1) hhom, {0}, {1}, {2}, {0}, gSing 0, gSing 1,
    mem_edges_complete.mpr (by decide), mem_edges_complete.mpr (by decide),
    mem_edges_complete.mpr (by decide), by decide, by decide, by decide, by decide,
    mem_edges_complete.mpr (by decide), ?_, ?_⟩ <;>
  · intro S _ hS x
    have := Finset.card_pos.mpr ⟨x.1, x.2⟩; have := (mem_shadowK_edges_iff.mp hS).1; omega

end Injectivity

/-! ### 2. Complete hypergraphs and the Dudek–Mubayi clique bound -/

section Cliques

/-- For all $s \ge r \ge 2$, the complete $r$-uniform hypergraph $K^r_{s+1}$ is not
$(r-1)$-shadow-homomorphic to $K^r_s$. -/
theorem not_isShadowHomomorphic_complete_succ
    {r s : ℕ} (hr : 2 ≤ r) (hs : r ≤ s) :
    ¬ IsShadowHomomorphic (r - 1) (complete r (Fin (s + 1))) (complete r (Fin s)) := by
  rw [isShadowHomomorphic_iff]
  rintro ⟨ψ⟩
  let U' : Finset (Fin (s + 1)) :=
    (Finset.range (r - 1)).attach.image fun k ↦
      ⟨k.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp k.2) (by omega)⟩
  have hU'_card : #U' = r - 1 := by
    rw [Finset.card_image_of_injective _ fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)]
    simp
  have hmem_U'_iff : ∀ u : Fin (s + 1), u ∈ U' ↔ u.1 < r - 1 := fun u ↦ by
    simp only [U', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    exact ⟨fun ⟨k, hk, hEq⟩ ↦ hEq ▸ hk, fun hu ↦ ⟨u.1, hu, Fin.ext rfl⟩⟩
  let u₀ : Fin (s + 1) := ⟨r - 1, by omega⟩
  have hu₀_not : u₀ ∉ U' := by rw [hmem_U'_iff]; exact Nat.lt_irrefl _
  have hU'_mem : U' ∈ (shadowK (r - 1) (complete r (Fin (s + 1)))).edges := by
    refine mem_shadowK_edges_iff.mpr ⟨hU'_card, insert u₀ U', ?_, Finset.subset_insert _ _⟩
    rw [mem_edges_complete, Finset.card_insert_of_notMem hu₀_not, hU'_card]; omega
  let V' : Finset (Fin s) := ψ.target ⟨U', hU'_mem⟩
  have hV'_card : #V' = r - 1 := (mem_shadowK_edges_iff.mp (ψ.target_mem ⟨U', hU'_mem⟩)).1
  let J : Finset (Fin (s + 1)) := Finset.univ \ U'
  have hJ_card : #J = s + 1 - (r - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U'), Finset.card_fin, hU'_card]
  have hcompl_card : #(Finset.univ \ V') = s - (r - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ V'), Finset.card_fin, hV'_card]
  let E : ↥J → Finset (Fin (s + 1)) := fun u ↦ insert u.1 U'
  have hE_mem : ∀ u : ↥J, E u ∈ (complete r (Fin (s + 1))).edges := fun u ↦ by
    rw [mem_edges_complete, Finset.card_insert_of_notMem (Finset.mem_sdiff.mp u.2).2, hU'_card]
    omega
  let E' : ↥J → Finset (Fin s) := fun u ↦ Classical.choose (ψ.glues (E u) (hE_mem u))
  have hE'_spec : ∀ u : ↥J, E' u ∈ (complete r (Fin s)).edges ∧
      ∃ g : ↥(E u) ≃ ↥(E' u),
        ∀ (S : Finset (Fin (s + 1))) (hSE : S ⊆ E u)
          (hS : S ∈ (shadowK (r - 1) (complete r (Fin (s + 1)))).edges) (x : ↥S),
          (g ⟨x.1, hSE x.2⟩).1 = (ψ.bij ⟨S, hS⟩ x).1 :=
    fun u ↦ Classical.choose_spec (ψ.glues (E u) (hE_mem u))
  let gMap : ∀ u : ↥J, ↥(E u) ≃ ↥(E' u) := fun u ↦ Classical.choose (hE'_spec u).2
  have hgMap : ∀ (u : ↥J) (S : Finset (Fin (s + 1))) (hSE : S ⊆ E u)
      (hS : S ∈ (shadowK (r - 1) (complete r (Fin (s + 1)))).edges) (x : ↥S),
      (gMap u ⟨x.1, hSE x.2⟩).1 = (ψ.bij ⟨S, hS⟩ x).1 :=
    fun u ↦ Classical.choose_spec (hE'_spec u).2
  let φ : ↥J → Fin s := fun u ↦ (gMap u ⟨u.1, Finset.mem_insert_self u.1 U'⟩).1
  have hφ_notV' : ∀ u : ↥J, φ u ∉ V' := fun u hφV ↦ by
    let x : ↥U' := (ψ.bij ⟨U', hU'_mem⟩).symm ⟨φ u, hφV⟩
    have hg_x : (gMap u ⟨x.1, Finset.mem_insert_of_mem x.2⟩).1 = φ u :=
      (hgMap u U' (Finset.subset_insert _ _) hU'_mem x).trans (by simp [x])
    have hux : x.1 = u.1 := congrArg Subtype.val ((gMap u).injective (Subtype.ext hg_x))
    exact (Finset.mem_sdiff.mp u.2).2 (hux ▸ x.2)
  have hE'_eq : ∀ u : ↥J, E' u = insert (φ u) V' := fun u ↦ by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨(gMap u _).2, ?_⟩) ?_
    · intro y hy
      let x : ↥U' := (ψ.bij ⟨U', hU'_mem⟩).symm ⟨y, hy⟩
      have hx_eq : (ψ.bij ⟨U', hU'_mem⟩ x).1 = y := by simp [x]
      rw [← hx_eq, ← hgMap u U' (Finset.subset_insert _ _) hU'_mem x]
      exact (gMap u _).2
    · rw [mem_edges_complete.mp (hE'_spec u).1, Finset.card_insert_of_notMem (hφ_notV' u), hV'_card]
      omega
  have hφ_inj : Function.Injective φ := fun u₁ u₂ hφEq ↦ by
    by_contra hne
    have hu_ne : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
    have hu₁_not : u₁.1 ∉ U' := (Finset.mem_sdiff.mp u₁.2).2
    have hu₂_not : u₂.1 ∉ U' := (Finset.mem_sdiff.mp u₂.2).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < #U')
    let W₀ : Finset (Fin (s + 1)) := U'.erase w
    have hW₀_card : #W₀ = r - 2 := by rw [Finset.card_erase_of_mem hw, hU'_card]; omega
    have hu₁_notW : u₁.1 ∉ W₀ := fun h ↦ hu₁_not (Finset.erase_subset _ _ h)
    have hu₂_notW : u₂.1 ∉ W₀ := fun h ↦ hu₂_not (Finset.erase_subset _ _ h)
    let E₃ : Finset (Fin (s + 1)) := insert u₁.1 (insert u₂.1 W₀)
    have hE₃_mem : E₃ ∈ (complete r (Fin (s + 1))).edges := by
      rw [mem_edges_complete, Finset.card_insert_of_notMem (by simp [hu_ne, hu₁_notW]),
        Finset.card_insert_of_notMem hu₂_notW, hW₀_card]
      omega
    have hinter₁₂ : E u₁ ∩ E u₂ = U' := by
      ext x; simp only [E, Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim (fun hx₁ ↦ h₂.elim (fun hx₂ ↦ (hu_ne (hx₁ ▸ hx₂)).elim) id) id,
        fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩
    have hinter₁₃ : E u₁ ∩ E₃ = insert u₁.1 W₀ := by
      ext x; simp only [E, E₃, W₀, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim Or.inl fun hxU ↦ h₂.elim Or.inl
        (·.elim (fun hxu₂ ↦ (hu₂_not (hxu₂ ▸ hxU)).elim) Or.inr), fun h ↦ ?_⟩
      exact h.elim (fun hxu₁ ↦ ⟨Or.inl hxu₁, Or.inl hxu₁⟩)
        fun ⟨hxw, hxU⟩ ↦ ⟨Or.inr hxU, Or.inr (Or.inr ⟨hxw, hxU⟩)⟩
    have hinter₂₃ : E u₂ ∩ E₃ = insert u₂.1 W₀ := by
      ext x; simp only [E, E₃, W₀, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨h₁, h₂⟩ ↦ h₁.elim Or.inl fun hxU ↦ h₂.elim
        (fun hxu₁ ↦ (hu₁_not (hxu₁ ▸ hxU)).elim) (·.elim Or.inl Or.inr), fun h ↦ ?_⟩
      exact h.elim (fun hxu₂ ↦ ⟨Or.inl hxu₂, Or.inr (Or.inl hxu₂)⟩)
        fun ⟨hxw, hxU⟩ ↦ ⟨Or.inr hxU, Or.inr (Or.inr ⟨hxw, hxU⟩)⟩
    have hinter₁₂₃ : E u₁ ∩ E u₂ ∩ E₃ = W₀ := by
      rw [hinter₁₂]; ext x
      simp only [E₃, W₀, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hxU, h₂⟩ ↦ h₂.elim (fun h ↦ (hu₁_not (h ▸ hxU)).elim)
        (·.elim (fun h ↦ (hu₂_not (h ▸ hxU)).elim) id),
        fun ⟨hxw, hxU⟩ ↦ ⟨hxU, Or.inr (Or.inr ⟨hxw, hxU⟩)⟩⟩
    have hE'_ne : E' u₁ ≠ E' u₂ :=
      shadowHomomorphism_injective_of_triple hr ψ (hE_mem u₁) (hE_mem u₂) hE₃_mem
        (by rw [hinter₁₂, hU'_card])
        (by rw [hinter₁₃, Finset.card_insert_of_notMem hu₁_notW, hW₀_card]; omega)
        (by rw [hinter₂₃, Finset.card_insert_of_notMem hu₂_notW, hW₀_card]; omega)
        (by rw [hinter₁₂₃, hW₀_card]) (hgMap u₁) (hgMap u₂)
    exact hE'_ne (by rw [hE'_eq u₁, hE'_eq u₂, hφEq])
  have himg_sub : Finset.univ.image φ ⊆ Finset.univ \ V' := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hφ_notV' u⟩
  have hcard_le := Finset.card_le_card himg_sub
  rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_coe, hJ_card,
    hcompl_card] at hcard_le
  omega

/-- For $s \ge r \ge 3$, there exists $c > 0$ such that for all sufficiently large $n$,
$f_{K^r_s, K^r_{s+1}}(n) \le c (\log n)^{1/(r-2)}$. -/
theorem dudek_mubayi_clique_upper
    {r s : ℕ} (hr : 3 ≤ r) (hs : r ≤ s) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (erdosRogersNumber (complete r (Fin s)) (complete r (Fin (s + 1))) n : ℝ) ≤
        c * (Real.log n) ^ ((1 : ℝ) / (r - 2 : ℝ)) := by
  obtain ⟨c, hc_pos, hbound⟩ :=
    erdosRogersNumber_le_log_pow_of_not_shadowHomomorphic (k := r - 1) (by omega) (by omega)
      (complete r (Fin s))
  obtain ⟨N₀, hN₀⟩ :=
    hbound (complete r (Fin (s + 1))) (not_isShadowHomomorphic_complete_succ (by omega) hs)
  have hexp : ((r - 1 : ℕ) : ℝ) - 1 = (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  exact ⟨c, hc_pos, N₀, fun n hn ↦ by simpa only [hexp] using hN₀ n hn⟩

end Cliques

/-! ### 3. Simplex hypergraphs and Corollary 1.6 -/

section Simplex

/-- For $2 \le r$ and $2 \le t \le r$, the simplex hypergraph $H^r_{t+1}$ is not
$(r-1)$-shadow-homomorphic to $H^r_t$. -/
theorem not_isShadowHomomorphic_simplex_succ
    {r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (htr : t ≤ r) :
    ¬ IsShadowHomomorphic (r - 1) (simplexHypergraph r (t + 1)) (simplexHypergraph r t) := by
  rw [isShadowHomomorphic_iff]
  rintro ⟨ψ⟩
  let G := simplexHypergraph r (t + 1)
  let F := simplexHypergraph r t
  let fEdge : ↥G.edges → ↥F.edges := fun E ↦
    ⟨Classical.choose (ψ.glues E.1 E.2), (Classical.choose_spec (ψ.glues E.1 E.2)).1⟩
  have hf_glues : ∀ E : ↥G.edges, ∃ g : ↥E.1 ≃ ↥(fEdge E).1,
      ∀ (S : Finset (Fin (r + 1))) (hSE : S ⊆ E.1)
        (hS : S ∈ (shadowK (r - 1) G).edges) (x : ↥S),
        (g ⟨x.1, hSE x.2⟩).1 = (ψ.bij ⟨S, hS⟩ x).1 :=
    fun E ↦ (Classical.choose_spec (ψ.glues E.1 E.2)).2
  have hcard_G : #G.edges = t + 1 := card_edges_simplexHypergraph (by omega)
  have hcard_F : #F.edges = t := card_edges_simplexHypergraph (by omega)
  have hf_inj : Function.Injective fEdge := fun E₁ E₂ hEq ↦ by
    by_contra hne
    have hE_ne : E₁.1 ≠ E₂.1 := fun h ↦ hne (Subtype.ext h)
    obtain ⟨E₃, hE₃_sdiff⟩ := Finset.card_pos.mp (show 0 < #(G.edges \ {E₁.1, E₂.1}) by
      have hsub : ({E₁.1, E₂.1} : Finset (Finset (Fin (r + 1)))) ⊆ G.edges :=
        Finset.insert_subset_iff.mpr ⟨E₁.2, Finset.singleton_subset_iff.mpr E₂.2⟩
      rw [Finset.card_sdiff_of_subset hsub, hcard_G, Finset.card_pair hE_ne]; omega)
    have hE₃_mem : E₃ ∈ G.edges := (Finset.mem_sdiff.mp hE₃_sdiff).1
    have hE₃_not : E₃ ∉ ({E₁.1, E₂.1} : Finset (Finset (Fin (r + 1)))) :=
      (Finset.mem_sdiff.mp hE₃_sdiff).2
    obtain ⟨i₁, _, hi₁⟩ := mem_edges_simplexHypergraph_iff.mp E₁.2
    obtain ⟨i₂, _, hi₂⟩ := mem_edges_simplexHypergraph_iff.mp E₂.2
    obtain ⟨i₃, _, hi₃⟩ := mem_edges_simplexHypergraph_iff.mp hE₃_mem
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ hE_ne (hi₁.symm.trans (h ▸ hi₂))
    have hi₁₃ : i₁ ≠ i₃ := fun h ↦
      hE₃_not (Finset.mem_insert.mpr (Or.inl (hi₃.symm.trans (h ▸ hi₁))))
    have hi₂₃ : i₂ ≠ i₃ := fun h ↦
      hE₃_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (hi₃.symm.trans (h ▸ hi₂)))))
    have herase_inter : ∀ {a b : Fin (r + 1)}, a ≠ b →
        #(Finset.univ.erase a ∩ Finset.univ.erase b) = r - 1 := fun {a b} hab ↦ by
      have hEq_set : Finset.univ.erase a ∩ Finset.univ.erase b = (Finset.univ.erase a).erase b := by
        ext x; simp [and_comm]
      rw [hEq_set, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; omega
    have herase_inter₃ :
        #(Finset.univ.erase i₁ ∩ Finset.univ.erase i₂ ∩ Finset.univ.erase i₃) = r - 2 := by
      have hEq_set : Finset.univ.erase i₁ ∩ Finset.univ.erase i₂ ∩ Finset.univ.erase i₃ =
          ((Finset.univ.erase i₁).erase i₂).erase i₃ := by ext x; simp [and_comm, and_assoc]
      have hi₃_mem : i₃ ∈ (Finset.univ.erase i₁).erase i₂ :=
        Finset.mem_erase.mpr ⟨hi₂₃.symm, Finset.mem_erase.mpr ⟨hi₁₃.symm, Finset.mem_univ i₃⟩⟩
      rw [hEq_set, Finset.card_erase_of_mem hi₃_mem,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]; omega
    obtain ⟨g₁, hg₁⟩ := hf_glues E₁; obtain ⟨g₂, hg₂⟩ := hf_glues E₂
    exact shadowHomomorphism_injective_of_triple hr ψ E₁.2 E₂.2 hE₃_mem
      (by rw [← hi₁, ← hi₂]; exact herase_inter hi₁₂)
      (by rw [← hi₁, ← hi₃]; exact herase_inter hi₁₃)
      (by rw [← hi₂, ← hi₃]; exact herase_inter hi₂₃)
      (by rw [← hi₁, ← hi₂, ← hi₃]; exact herase_inter₃) hg₁ hg₂ (congrArg Subtype.val hEq)
  have hcard_le : Fintype.card ↥G.edges ≤ Fintype.card ↥F.edges :=
    Fintype.card_le_of_injective fEdge hf_inj
  rw [Fintype.card_coe, Fintype.card_coe, hcard_G, hcard_F] at hcard_le
  omega

/-- Sharpness of the hypothesis $2 \le t$ in `not_isShadowHomomorphic_simplex_succ`: at $t = 1$
(for any $r \ge 1$), folding vertex $0$ onto vertex $1$ defines an explicit hypergraph homomorphism
from $H^r_2$ to $H^r_1$, so $H^r_2$ is $k$-shadow-homomorphic to $H^r_1$ for every $k$. -/
theorem isShadowHomomorphic_simplex_two_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    IsShadowHomomorphic k (simplexHypergraph r 2) (simplexHypergraph r 1) := by
  let v₀ : Fin (r + 1) := ⟨0, by omega⟩
  let v₁ : Fin (r + 1) := ⟨1, by omega⟩
  let φ : Fin (r + 1) → Fin (r + 1) := fun x ↦ if x = v₀ then v₁ else x
  have hv₀₁ : v₀ ≠ v₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [v₀, v₁] at this; omega
  have hhom : (simplexHypergraph r 2).IsHom (simplexHypergraph r 1) φ := by
    refine isHom_iff.mpr fun e he ↦ ?_
    obtain ⟨i, hi, rfl⟩ := mem_edges_simplexHypergraph_iff.mp he
    refine mem_edges_simplexHypergraph_iff.mpr ⟨v₀, by simp [v₀], ?_⟩
    rcases (show i = v₀ ∨ i = v₁ from (by omega : i.1 = 0 ∨ i.1 = 1).imp Fin.ext Fin.ext) with
      rfl | rfl
    · ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, φ]
      refine ⟨fun hy ↦ ⟨y, hy, ite_eq_right_iff.mpr fun h ↦ (hy h).elim⟩, ?_⟩
      rintro ⟨x, hx, rfl⟩; rwa [ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
    · ext y; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, φ]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · rcases eq_or_ne y v₁ with rfl | hy₁
        · exact ⟨v₀, hv₀₁, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim⟩
        · exact ⟨y, hy₁, ite_eq_right_iff.mpr fun h ↦ (hy h).elim⟩
      · rintro ⟨x, hx, rfl⟩; split_ifs with hx₀
        · exact hv₀₁.symm
        · exact hx₀
  exact isShadowHomomorphic_iff.mpr ⟨ShadowHomomorphism.ofIsHom k hhom⟩

/-- For $r \ge 3$ and $2 \le t \le r$, there exists $c > 0$ such that for all sufficiently large
$n$, $f_{H^r_t, H^r_{t+1}}(n) \le c (\log n)^{1/(r-2)}$. -/
theorem erdosRogersNumber_simplex_succ_upper
    {r t : ℕ} (hr : 3 ≤ r) (ht : 2 ≤ t) (htr : t ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      (erdosRogersNumber (simplexHypergraph r t) (simplexHypergraph r (t + 1)) n : ℝ) ≤
        c * (Real.log n) ^ ((1 : ℝ) / (r - 2 : ℝ)) := by
  obtain ⟨c, hc_pos, hbound⟩ :=
    erdosRogersNumber_le_log_pow_of_not_shadowHomomorphic (k := r - 1) (by omega) (by omega)
      (simplexHypergraph r t)
  obtain ⟨N₀, hN₀⟩ :=
    hbound (simplexHypergraph r (t + 1)) (not_isShadowHomomorphic_simplex_succ (by omega) ht htr)
  have hexp : ((r - 1 : ℕ) : ℝ) - 1 = (r : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  exact ⟨c, hc_pos, N₀, fun n hn ↦ by simpa only [hexp] using hN₀ n hn⟩

end Simplex

end Papers.arxiv_2504_03138
