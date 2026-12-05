module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saak Gabriyelyan, Evgenii Reznichenko,
   "Functions on products $X \times Y$ with applications to Ascoli spaces,
   $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces", arXiv:2507.09670,
   https://arxiv.org/abs/2507.09670. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.AscoliSpace
public import PaperLib.Topology.Compactification.DieudonneCompletion
public import PaperLib.Topology.Compactification.Realcompact
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactification.StoneCechChar
public import TauCeti.Topology.ContinuousMap.Ascoli
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Characterizations of Ascoli and Sequentially Ascoli Spaces

This module formalizes Section 3 (first half) of Gabriyelyan and Reznichenko,
*"Functions on products $X \times Y$ with applications to Ascoli spaces,
$k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces"*, proving all statements unconditionally
under standard Lean axioms:

1. **Separately continuous $k$-continuous function characterizations**: a Tychonoff space $X$ is
   an Ascoli space (resp. sequentially Ascoli space) if and only if for every compact Hausdorff
   space $K$ (resp. for the convergent sequence $\mathbf{s} \cong \mathbb{N} \cup \{\infty\}$),
   every separately continuous $k$-continuous function $\Phi : X \times K \to \mathbb{R}$ is
   jointly continuous (`t_Ascoli_scf`, `t_seq_Ascoli_scf`, `t_seq_Ascoli_scf_real`).
2. **$\mathbb{R}$-quotients and open subspaces**: preservation of the (sequentially) Ascoli
   property under $\mathbb{R}$-quotient maps (`p_Ascoli_R_quotient`, `p_seqAscoli_R_quotient`)
   and passage to open subspaces (`p_open_Ascoli`, `p_open_seqAscoli`).
3. **Cover-type and dense-subspace characterizations**: the four-way equivalence
   `t_characterization_Ascoli`, the dense Ascoli point-cover criterion `c_dense_Ascoli`, and
   inheritance from a dense Ascoli subspace in homogeneous spaces and topological groups
   (`p_dense_Ascoli`, `p_dense_Ascoli_of_isTopologicalGroup`,
   `p_dense_Ascoli_of_isTopologicalAddGroup`).
4. **Completions of (sequentially) Ascoli spaces**: continuous extension from $K \times Y$ to
   $K \times \gamma Y$ and $K \times \upsilon Y$ (`l_ext_prod_comp`), preservation of the
   (sequentially) Ascoli property for subspaces between $X$ and $\gamma X$ or $\upsilon X$
   (`t_completion_Ascoli`), and consequences for $\mu X$, $\gamma X$, and $\upsilon X$.
5. **Counterexample for arbitrary dense Ascoli subspaces**: inserting a single point
   $z \in \beta\mathbb{N} \setminus \mathbb{N}$ into $\mathbb{N}$ yields a subspace
   $Y = \mathbb{N} \cup \{z\} \subseteq \beta\mathbb{N}$ with dense Ascoli subspace $\mathbb{N}$
   that is not even sequentially Ascoli (`example_stoneCechNat_insert_not_seqAscoli`).
-/

public section

namespace Papers.arxiv_2507_09670

open TopologicalSpace Filter Topology Set
open scoped OnePoint

universe u v

/-! ### 1. Homeomorphism invariance and separately continuous $k$-continuous characterizations -/

section SeparatelyContinuousCharacterizations

private theorem isAscoliSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsAscoliSpace X) (e : X ≃ₜ Y) : IsAscoliSpace Y := by
  rw [isAscoliSpace_iff] at hX ⊢
  have : T35Space X := hX.1
  have : T35Space Y := e.symm.isEmbedding.t35Space
  let eMap : C(X, Y) := ⟨e, e.continuous⟩
  refine ⟨inferInstance, fun K hK ↦ ?_⟩
  let pre : C(Y, ℝ) → C(X, ℝ) := fun f ↦ f.comp eMap
  have hpre_cont : Continuous pre := ContinuousMap.continuous_precomp eMap
  have hequi : Set.Equicontinuous ((⇑) '' (pre '' K)) := hX.2 (pre '' K) (hK.image hpre_cont)
  have hrange : (⇑) '' (pre '' K) = Set.range (fun g : pre '' K ↦ (g.1 : X → ℝ)) := by
    ext h; simp
  rw [hrange] at hequi
  dsimp only [Set.Equicontinuous] at hequi
  rw [← equicontinuous_iff_range] at hequi
  have hrangeK : (⇑) '' K = Set.range (fun f : K ↦ (f.1 : Y → ℝ)) := by
    ext h; simp
  rw [hrangeK]
  dsimp only [Set.Equicontinuous]
  rw [← equicontinuous_iff_range]
  intro y₀
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  have hU := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi (e.symm y₀)) ε hε
  filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds hU] with y hy f
  have hmem : pre f.1 ∈ pre '' K := ⟨f.1, f.2, rfl⟩
  have hdist := hy ⟨pre f.1, hmem⟩
  simpa [pre, eMap] using hdist

private theorem homeomorph_isAscoliSpace_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : IsAscoliSpace X ↔ IsAscoliSpace Y :=
  ⟨fun hX ↦ isAscoliSpace_of_homeomorph hX e, fun hY ↦ isAscoliSpace_of_homeomorph hY e.symm⟩

private theorem isSeqAscoliSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsSeqAscoliSpace X) (e : X ≃ₜ Y) : IsSeqAscoliSpace Y := by
  rw [isSeqAscoliSpace_iff] at hX ⊢
  have : T35Space X := hX.1
  have : T35Space Y := e.symm.isEmbedding.t35Space
  let eMap : C(X, Y) := ⟨e, e.continuous⟩
  refine ⟨inferInstance, fun u f hu ↦ ?_⟩
  have hu' : Tendsto (fun n : ℕ ↦ (u n).comp eMap) atTop (𝓝 (f.comp eMap)) :=
    (ContinuousMap.continuous_precomp eMap).continuousAt.tendsto.comp hu
  have hequi := hX.2 (fun n : ℕ ↦ (u n).comp eMap) (f.comp eMap) hu'
  intro y₀
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  have hU := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi (e.symm y₀)) ε hε
  filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds hU] with y hy n
  simpa [eMap] using hy n

private lemma continuous_transpose_of_isKContinuous {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] {Φ : X × K → ℝ}
    (hΦ_x : ∀ k : K, Continuous fun x : X ↦ Φ (x, k)) (hΦ_kcont : IsKContinuous Φ) :
    Continuous (fun k : K ↦ (⟨fun x : X ↦ Φ (x, k), hΦ_x k⟩ : C(X, ℝ))) := by
  let Φtilde : K → C(X, ℝ) := fun k ↦ ⟨fun x : X ↦ Φ (x, k), hΦ_x k⟩
  rw [continuous_iff_continuousAt]
  intro k₀
  rw [ContinuousAt, ContinuousMap.nhds_compactOpen, Filter.tendsto_iInf]
  intro A
  rw [Filter.tendsto_iInf]
  intro hA
  rw [Filter.tendsto_iInf]
  intro W
  rw [Filter.tendsto_iInf]
  intro hW
  rw [Filter.tendsto_iInf]
  intro hmap
  rw [Filter.tendsto_principal]
  have hAimg : IsCompact ((Φtilde k₀) '' A) := hA.image (Φtilde k₀).continuous
  obtain ⟨ε, hε, hεW⟩ :=
    hAimg.exists_thickening_subset_open hW (image_subset_iff.mpr hmap)
  have hAK_cont : ContinuousOn Φ (A ×ˢ (univ : Set K)) :=
    (isKContinuous_iff.mp hΦ_kcont) (A ×ˢ univ) (hA.prod isCompact_univ)
  have hcover_pt : ∀ a ∈ A, ∃ O : Set K, O ∈ 𝓝 k₀ ∧ ∃ U : Set X, IsOpen U ∧ a ∈ U ∧
      ∀ x ∈ U ∩ A, ∀ k ∈ O, dist (Φ (x, k)) (Φ (a, k₀)) < ε / 2 := by
    intro a ha
    have hAt : ContinuousWithinAt Φ (A ×ˢ univ) (a, k₀) := hAK_cont (a, k₀) ⟨ha, mem_univ k₀⟩
    have hdist := Metric.continuousWithinAt_iff'.mp hAt (ε / 2) (half_pos hε)
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hdist
    obtain ⟨U', hU', O, hO, hUO⟩ := Filter.mem_prod_iff.mp hdist
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU'
    obtain ⟨U₁, hU₁_nhds, hU₁⟩ := hU'
    obtain ⟨U, hU_sub, hU_open, haU⟩ := mem_nhds_iff.mp hU₁_nhds
    refine ⟨O, hO, U, hU_open, haU, fun x hx k hk ↦ ?_⟩
    exact hUO (mk_mem_prod (hU₁ ⟨hU_sub hx.1, hx.2⟩) hk)
  choose O hO U hU_open haU hOU using hcover_pt
  have hA_cov : A ⊆ ⋃ a : A, U a.1 a.2 := fun a ha ↦ mem_iUnion.mpr ⟨⟨a, ha⟩, haU a ha⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover (fun a : A ↦ U a.1 a.2)
    (fun a ↦ hU_open a.1 a.2) hA_cov
  have hV : (⋂ a ∈ t, O a.1 a.2) ∈ 𝓝 k₀ :=
    (biInter_mem t.finite_toSet).mpr fun a _ ↦ hO a.1 a.2
  filter_upwards [hV] with k hk x hxA
  obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (ht hxA)
  have hkO : k ∈ O a.1 a.2 := mem_iInter₂.mp hk a hat
  have hk₀O : k₀ ∈ O a.1 a.2 := mem_of_mem_nhds (hO a.1 a.2)
  have h1 : dist (Φ (x, k)) (Φ (a.1, k₀)) < ε / 2 := hOU a.1 a.2 x ⟨hxa, hxA⟩ k hkO
  have h2 : dist (Φ (a.1, k₀)) (Φ (x, k₀)) < ε / 2 := by
    rw [dist_comm]
    exact hOU a.1 a.2 x ⟨hxa, hxA⟩ k₀ hk₀O
  refine hεW (Metric.mem_thickening_iff.mpr ?_)
  refine ⟨Φtilde k₀ x, mem_image_of_mem _ hxA, ?_⟩
  change dist (Φ (x, k)) (Φ (x, k₀)) < ε
  calc
    dist (Φ (x, k)) (Φ (x, k₀)) ≤ dist (Φ (x, k)) (Φ (a.1, k₀)) + dist (Φ (a.1, k₀)) (Φ (x, k₀)) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma continuous_of_equicontinuous_transpose {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] {Φ : X × K → ℝ}
    (hΦ_k : ∀ x : X, Continuous fun k : K ↦ Φ (x, k))
    (hΦ_x : ∀ k : K, Continuous fun x : X ↦ Φ (x, k))
    (hequi : Equicontinuous fun k : K ↦ (⟨fun x : X ↦ Φ (x, k), hΦ_x k⟩ : C(X, ℝ))) :
    Continuous Φ := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, k₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hU := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi x₀)
    (ε / 2) (half_pos hε)
  have hO := Metric.continuousAt_iff'.mp ((hΦ_k x₀).continuousAt (x := k₀))
    (ε / 2) (half_pos hε)
  filter_upwards [prod_mem_nhds hU hO] with ⟨x, k⟩ ⟨hxU, hkO⟩
  have h1 : dist (Φ (x, k)) (Φ (x₀, k)) < ε / 2 := by
    rw [dist_comm]
    exact hxU k
  have h2 : dist (Φ (x₀, k)) (Φ (x₀, k₀)) < ε / 2 := hkO
  calc
    dist (Φ (x, k)) (Φ (x₀, k₀)) ≤ dist (Φ (x, k)) (Φ (x₀, k)) + dist (Φ (x₀, k)) (Φ (x₀, k₀)) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma isKContinuous_eval_on_compact {X K : Type*} [TopologicalSpace X]
    [TopologicalSpace K] [CompactSpace K] (ψ : K → C(X, ℝ)) (hψ : Continuous ψ) :
    IsKContinuous (fun p : X × K ↦ ψ p.2 p.1) := by
  rw [isKContinuous_iff]
  intro C hC
  let A : Set X := Prod.fst '' C
  have hA : IsCompact A := hC.image continuous_fst
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let res : C(X, ℝ) → C(A, ℝ) := fun f ↦ f.restrict A
  have hres_cont : Continuous res := ContinuousMap.continuous_restrict A
  have hQA : IsCompact ((res ∘ ψ) '' (univ : Set K)) :=
    isCompact_univ.image (hres_cont.comp hψ)
  have hequiA : Equicontinuous fun g : ((res ∘ ψ) '' univ) ↦ (g.1 : A → ℝ) := hQA.equicontinuous
  have hevalA : Continuous fun q : A × K ↦ (res (ψ q.2)) q.1 := by
    refine continuous_of_equicontinuous_transpose
      (fun a ↦ ((continuous_eval_const a).comp (hres_cont.comp hψ)))
      (fun k ↦ (res (ψ k)).continuous) ?_
    intro a₀
    rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
    intro ε hε
    have hU := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequiA a₀) ε hε
    filter_upwards [hU] with a ha k
    exact ha ⟨res (ψ k), ⟨k, mem_univ k, rfl⟩⟩
  have hsub : C ⊆ A ×ˢ (univ : Set K) := fun p hp ↦ ⟨⟨p, hp, rfl⟩, mem_univ p.2⟩
  refine ContinuousOn.mono ?_ hsub
  rw [continuousOn_iff_continuous_domRestrict]
  let emb : (A ×ˢ (univ : Set K)) → A × K := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
  have hemb : Continuous emb :=
    (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hevalA.comp hemb

/-- Forward implication of `t_Ascoli_scf` across arbitrary universes: if $X$ is an Ascoli
space and $K$ is any compact Hausdorff space, every separately continuous $k$-continuous
function $\Phi : X \times K \to \mathbb{R}$ is jointly continuous. -/
theorem t_Ascoli_scf_mp {X : Type u} {K : Type v} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] (hX : IsAscoliSpace X) (Φ : X × K → ℝ)
    (hΦ_k : ∀ x, Continuous fun k ↦ Φ (x, k))
    (hΦ_x : ∀ k, Continuous fun x ↦ Φ (x, k))
    (hΦ_kcont : IsKContinuous Φ) : Continuous Φ := by
  rw [isAscoliSpace_iff] at hX
  let Φtilde : K → C(X, ℝ) := fun k ↦ ⟨fun x : X ↦ Φ (x, k), hΦ_x k⟩
  have hΦtilde_cont : Continuous Φtilde := continuous_transpose_of_isKContinuous hΦ_x hΦ_kcont
  have hQ : IsCompact (range Φtilde) := isCompact_range hΦtilde_cont
  have hequiQ : Set.Equicontinuous ((⇑) '' range Φtilde) := hX.2 (range Φtilde) hQ
  have hrange : (⇑) '' range Φtilde = Set.range (fun g : range Φtilde ↦ (g.1 : X → ℝ)) := by
    ext h; simp
  rw [hrange] at hequiQ
  dsimp only [Set.Equicontinuous] at hequiQ
  rw [← equicontinuous_iff_range] at hequiQ
  refine continuous_of_equicontinuous_transpose hΦ_k hΦ_x fun x₀ ↦ ?_
  rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
  intro ε hε
  have hU := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequiQ x₀) ε hε
  filter_upwards [hU] with x hx k
  exact hx ⟨Φtilde k, mem_range_self k⟩

/-- **Characterization of Ascoli spaces via separately continuous $k$-continuous functions**
(Gabriyelyan--Reznichenko, Theorem 3.1). A Tychonoff space $X$ is an Ascoli space if and only if
for every compact Hausdorff space $K$, every separately continuous $k$-continuous function
$\Phi : X \times K \to \mathbb{R}$ is jointly continuous. -/
theorem t_Ascoli_scf {X : Type u} [TopologicalSpace X] [T35Space X] :
    IsAscoliSpace X ↔
      ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
        (Φ : X × K → ℝ),
        (∀ x, Continuous fun k ↦ Φ (x, k)) →
        (∀ k, Continuous fun x ↦ Φ (x, k)) →
        IsKContinuous Φ → Continuous Φ := by
  constructor
  · intro hX K _ _ _ Φ hΦ_k hΦ_x hΦ_kcont
    exact t_Ascoli_scf_mp hX Φ hΦ_k hΦ_x hΦ_kcont
  · intro h
    rw [isAscoliSpace_iff]
    refine ⟨inferInstance, fun K hK ↦ ?_⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let Φ : X × K → ℝ := fun p ↦ p.2.1 p.1
    have hΦ_k : ∀ x : X, Continuous fun k : K ↦ Φ (x, k) := fun x ↦
      (continuous_eval_const x).comp continuous_subtype_val
    have hΦ_x : ∀ k : K, Continuous fun x : X ↦ Φ (x, k) := fun k ↦ k.1.continuous
    have hΦ_kcont : IsKContinuous Φ :=
      isKContinuous_eval_on_compact (fun k : K ↦ k.1) continuous_subtype_val
    have hΦ_cont : Continuous Φ := h K Φ hΦ_k hΦ_x hΦ_kcont
    have hrange : (⇑) '' K = Set.range (fun f : K ↦ (f.1 : X → ℝ)) := by
      ext g; simp
    rw [hrange]
    dsimp only [Set.Equicontinuous]
    rw [← equicontinuous_iff_range]
    intro x₀
    rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
    intro ε hε
    have hopen : ∀ f : K, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 f, ∀ x ∈ U, ∀ g ∈ V,
        dist (Φ (x, g)) (Φ (x₀, f)) < ε / 2 := by
      intro f
      have hAt := Metric.continuousAt_iff'.mp (hΦ_cont.continuousAt (x := (x₀, f)))
        (ε / 2) (half_pos hε)
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hAt
      exact ⟨U, hU, V, hV, fun x hx g hg ↦ hUV (mk_mem_prod hx hg)⟩
    choose U hU V hV hUV using hopen
    have hcover : (univ : Set K) ⊆ ⋃ f : K, interior (V f) := fun f _ ↦
      mem_iUnion.mpr ⟨f, mem_interior_iff_mem_nhds.mpr (hV f)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun f : K ↦ interior (V f))
      (fun _ ↦ isOpen_interior) hcover
    have hUmem : (⋂ f ∈ t, U f) ∈ 𝓝 x₀ :=
      (biInter_mem t.finite_toSet).mpr fun f _ ↦ hU f
    filter_upwards [hUmem] with x hx g
    obtain ⟨f, hft, hgf⟩ := mem_iUnion₂.mp (ht (mem_univ g))
    have hgx : dist (g.1 x) (f.1 x₀) < ε / 2 :=
      hUV f x (mem_iInter₂.mp hx f hft) g (interior_subset hgf)
    have hgx₀ : dist (g.1 x₀) (f.1 x₀) < ε / 2 :=
      hUV f x₀ (mem_of_mem_nhds (hU f)) g (interior_subset hgf)
    calc
      dist (g.1 x₀) (g.1 x) ≤ dist (g.1 x₀) (f.1 x₀) + dist (f.1 x₀) (g.1 x) :=
        dist_triangle _ _ _
      _ = dist (g.1 x₀) (f.1 x₀) + dist (g.1 x) (f.1 x₀) := by rw [dist_comm (f.1 x₀)]
      _ < ε / 2 + ε / 2 := add_lt_add hgx₀ hgx
      _ = ε := add_halves ε

/-- The convergent sequence subspace $\mathbf{s} = \{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}
\subseteq \mathbb{R}$. -/
abbrev ConvergentSeq : Set ℝ :=
  {x : ℝ | x = 0 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1)}

/-- Canonical homeomorphism $\mathbb{N} \cup \{\infty\} \simeq_{\mathrm{t}} \mathbf{s}$
identifying the Alexandroff one-point compactification of $\mathbb{N}$ with
$\{0\} \cup \{1/(n+1) : n \in \mathbb{N}\} \subseteq \mathbb{R}$. -/
noncomputable def onePointNatHomeomorphConvergentSeq : OnePoint ℕ ≃ₜ ConvergentSeq := by
  let φ : OnePoint ℕ → ConvergentSeq :=
    OnePoint.rec ⟨0, Or.inl rfl⟩ fun n : ℕ ↦ ⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩
  have hφ_cont : Continuous φ := by
    rw [OnePoint.continuous_iff_from_nat, tendsto_subtype_rng]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro a b hab
      rcases a with _ | n
      · rcases b with _ | m
        · rfl
        · have h0 : (0 : ℝ) = 1 / ((m : ℝ) + 1) := congrArg Subtype.val hab
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
      · rcases b with _ | m
        · have h0 : 1 / ((n : ℝ) + 1) = (0 : ℝ) := congrArg Subtype.val hab
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        · have heq : 1 / ((n : ℝ) + 1) = 1 / ((m : ℝ) + 1) := congrArg Subtype.val hab
          have hinv : ((n : ℝ) + 1)⁻¹ = ((m : ℝ) + 1)⁻¹ := by simpa only [one_div] using heq
          have hnm : (n : ℝ) + 1 = (m : ℝ) + 1 := inv_inj.mp hinv
          exact congrArg OnePoint.some (Nat.cast_injective (add_right_cancel hnm))
    · rintro ⟨x, rfl | ⟨n, rfl⟩⟩
      · exact ⟨∞, rfl⟩
      · exact ⟨(n : OnePoint ℕ), rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij) hφ_cont

/-- **Characterization of sequentially Ascoli spaces via separately continuous $k$-continuous
functions on $X \times (\mathbb{N} \cup \{\infty\})$** (Gabriyelyan--Reznichenko, Theorem 3.2). -/
theorem t_seq_Ascoli_scf {X : Type*} [TopologicalSpace X] [T35Space X] :
    IsSeqAscoliSpace X ↔
      ∀ (Φ : X × OnePoint ℕ → ℝ),
        (∀ x, Continuous fun k ↦ Φ (x, k)) →
        (∀ k, Continuous fun x ↦ Φ (x, k)) →
        IsKContinuous Φ → Continuous Φ := by
  constructor
  · intro hX Φ hΦ_k hΦ_x hΦ_kcont
    rw [isSeqAscoliSpace_iff] at hX
    let Φtilde : OnePoint ℕ → C(X, ℝ) := fun k ↦ ⟨fun x ↦ Φ (x, k), hΦ_x k⟩
    have hΦtilde_cont : Continuous Φtilde := continuous_transpose_of_isKContinuous hΦ_x hΦ_kcont
    have hnat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 (∞ : OnePoint ℕ)) :=
      (OnePoint.continuous_iff_from_nat id).mp continuous_id
    have hu : Tendsto (fun n : ℕ ↦ Φtilde (n : OnePoint ℕ)) atTop (𝓝 (Φtilde ∞)) :=
      hΦtilde_cont.continuousAt.tendsto.comp hnat
    have hequi_nat := hX.2 (fun n : ℕ ↦ Φtilde (n : OnePoint ℕ)) (Φtilde ∞) hu
    refine continuous_of_equicontinuous_transpose hΦ_k hΦ_x fun x₀ ↦ ?_
    rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
    intro ε hε
    have hU₁ := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hequi_nat x₀) ε hε
    have hU₂ := Metric.continuousAt_iff'.mp ((Φtilde ∞).continuous.continuousAt (x := x₀)) ε hε
    filter_upwards [inter_mem hU₁ hU₂] with x ⟨hx₁, hx₂⟩ k
    rcases k with _ | n
    · rw [dist_comm]
      exact hx₂
    · exact hx₁ n
  · intro h
    rw [isSeqAscoliSpace_iff]
    refine ⟨inferInstance, fun u f hu ↦ ?_⟩
    let ψ : OnePoint ℕ → C(X, ℝ) := OnePoint.rec f u
    have hψ_cont : Continuous ψ := (OnePoint.continuous_iff_from_nat ψ).mpr hu
    let Φ : X × OnePoint ℕ → ℝ := fun p ↦ ψ p.2 p.1
    have hΦ_k : ∀ x : X, Continuous fun k : OnePoint ℕ ↦ Φ (x, k) := fun x ↦
      (continuous_eval_const x).comp hψ_cont
    have hΦ_x : ∀ k : OnePoint ℕ, Continuous fun x : X ↦ Φ (x, k) := fun k ↦ (ψ k).continuous
    have hΦ_kcont : IsKContinuous Φ := isKContinuous_eval_on_compact ψ hψ_cont
    have hΦ_cont : Continuous Φ := h Φ hΦ_k hΦ_x hΦ_kcont
    intro x₀
    rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right]
    intro ε hε
    have hopen : ∀ k : OnePoint ℕ, ∃ U ∈ 𝓝 x₀, ∃ V ∈ 𝓝 k, ∀ x ∈ U, ∀ k' ∈ V,
        dist (Φ (x, k')) (Φ (x₀, k)) < ε / 2 := by
      intro k
      have hAt := Metric.continuousAt_iff'.mp (hΦ_cont.continuousAt (x := (x₀, k)))
        (ε / 2) (half_pos hε)
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hAt
      exact ⟨U, hU, V, hV, fun x hx k' hk' ↦ hUV (mk_mem_prod hx hk')⟩
    choose U hU V hV hUV using hopen
    have hcover : (univ : Set (OnePoint ℕ)) ⊆ ⋃ k : OnePoint ℕ, interior (V k) := fun k _ ↦
      mem_iUnion.mpr ⟨k, mem_interior_iff_mem_nhds.mpr (hV k)⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun k : OnePoint ℕ ↦ interior (V k))
      (fun _ ↦ isOpen_interior) hcover
    have hUmem : (⋂ k ∈ t, U k) ∈ 𝓝 x₀ :=
      (biInter_mem t.finite_toSet).mpr fun k _ ↦ hU k
    filter_upwards [hUmem] with x hx n
    obtain ⟨k, hkt, hnk⟩ := mem_iUnion₂.mp (ht (mem_univ ((n : OnePoint ℕ))))
    have hnx : dist (u n x) (Φ (x₀, k)) < ε / 2 :=
      hUV k x (mem_iInter₂.mp hx k hkt) (n : OnePoint ℕ) (interior_subset hnk)
    have hnx₀ : dist (u n x₀) (Φ (x₀, k)) < ε / 2 :=
      hUV k x₀ (mem_of_mem_nhds (hU k)) (n : OnePoint ℕ) (interior_subset hnk)
    calc
      dist (u n x₀) (u n x) ≤ dist (u n x₀) (Φ (x₀, k)) + dist (Φ (x₀, k)) (u n x) :=
        dist_triangle _ _ _
      _ = dist (u n x₀) (Φ (x₀, k)) + dist (u n x) (Φ (x₀, k)) := by rw [dist_comm (Φ (x₀, k))]
      _ < ε / 2 + ε / 2 := add_lt_add hnx₀ hnx
      _ = ε := add_halves ε

/-- **Characterization of sequentially Ascoli spaces via $X \times \mathbf{s}$** where
$\mathbf{s} = \{0\} \cup \{1/(n+1) : n \in \mathbb{N}\} \subseteq \mathbb{R}$
(Gabriyelyan--Reznichenko, Theorem 3.2). -/
theorem t_seq_Ascoli_scf_real {X : Type*} [TopologicalSpace X] [T35Space X] :
    IsSeqAscoliSpace X ↔
      ∀ (Φ : X × ConvergentSeq → ℝ),
        (∀ x, Continuous fun s ↦ Φ (x, s)) →
        (∀ s, Continuous fun x ↦ Φ (x, s)) →
        IsKContinuous Φ → Continuous Φ := by
  rw [t_seq_Ascoli_scf]
  let e := (Homeomorph.refl X).prodCongr onePointNatHomeomorphConvergentSeq
  constructor
  · intro h Φ hΦ_s hΦ_x hΦ_kcont
    have hcomp : Continuous (Φ ∘ e) :=
      h (Φ ∘ e) (fun x ↦ (hΦ_s x).comp onePointNatHomeomorphConvergentSeq.continuous)
        (fun k ↦ hΦ_x (onePointNatHomeomorphConvergentSeq k))
        (hΦ_kcont.comp (Continuous.isKContinuous e.continuous))
    have heq : Φ = (Φ ∘ e) ∘ e.symm := by
      ext p; simp [Function.comp_apply]
    rw [heq]
    exact hcomp.comp e.symm.continuous
  · intro h Φ hΦ_k hΦ_x hΦ_kcont
    have hcomp : Continuous (Φ ∘ e.symm) :=
      h (Φ ∘ e.symm) (fun x ↦ (hΦ_k x).comp onePointNatHomeomorphConvergentSeq.symm.continuous)
        (fun s ↦ hΦ_x (onePointNatHomeomorphConvergentSeq.symm s))
        (hΦ_kcont.comp (Continuous.isKContinuous e.symm.continuous))
    have heq : Φ = (Φ ∘ e.symm) ∘ e := by
      ext p; simp [Function.comp_apply]
    rw [heq]
    exact hcomp.comp e.continuous

end SeparatelyContinuousCharacterizations

/-! ### 2. Stability under $\mathbb{R}$-quotients and open subspaces -/

section QuotientsAndOpenSubspaces

/-- **$\mathbb{R}$-quotient image of an Ascoli space** (Gabriyelyan--Reznichenko,
Proposition 3.3). If $p : X \to Y$ is an $\mathbb{R}$-quotient map between Tychonoff spaces
and $X$ is Ascoli, then $Y$ is Ascoli. -/
theorem p_Ascoli_R_quotient {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space Y] {p : X → Y} (hp : IsRQuotientMap p)
    (hX : IsAscoliSpace X) : IsAscoliSpace Y := by
  rw [t_Ascoli_scf]
  intro K _ _ _ Φ hΦ_k hΦ_y hΦ_kcont
  have hp_prop := isRQuotientMap_iff.mp hp
  have hpK : IsRQuotientMap (Prod.map p (_root_.id : K → K)) :=
    hp.prod_id_of_weaklyLocallyCompactSpace
  have hcomp : Continuous (Φ ∘ Prod.map p (_root_.id : K → K)) :=
    t_Ascoli_scf_mp hX (Φ ∘ Prod.map p (_root_.id : K → K))
      (fun x ↦ hΦ_k (p x))
      (fun k ↦ (hΦ_y k).comp hp_prop.1)
      (hΦ_kcont.comp (Continuous.isKContinuous (hp_prop.1.prodMap continuous_id)))
  exact (isRQuotientMap_iff.mp hpK).2.2 Φ hcomp

/-- **$\mathbb{R}$-quotient image of a sequentially Ascoli space** (Gabriyelyan--Reznichenko,
Proposition 3.3). If $p : X \to Y$ is an $\mathbb{R}$-quotient map between Tychonoff spaces
and $X$ is sequentially Ascoli, then $Y$ is sequentially Ascoli. -/
theorem p_seqAscoli_R_quotient {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T35Space Y] {p : X → Y} (hp : IsRQuotientMap p)
    (hX : IsSeqAscoliSpace X) : IsSeqAscoliSpace Y := by
  have : T35Space X := (isSeqAscoliSpace_iff.mp hX).1
  rw [t_seq_Ascoli_scf]
  intro Φ hΦ_k hΦ_y hΦ_kcont
  have hp_prop := isRQuotientMap_iff.mp hp
  have hpK : IsRQuotientMap (Prod.map p (_root_.id : OnePoint ℕ → OnePoint ℕ)) :=
    hp.prod_id_of_weaklyLocallyCompactSpace
  have hcomp : Continuous (Φ ∘ Prod.map p (_root_.id : OnePoint ℕ → OnePoint ℕ)) :=
    (t_seq_Ascoli_scf.mp hX) (Φ ∘ Prod.map p (_root_.id : OnePoint ℕ → OnePoint ℕ))
      (fun x ↦ hΦ_k (p x))
      (fun k ↦ (hΦ_y k).comp hp_prop.1)
      (hΦ_kcont.comp (Continuous.isKContinuous (hp_prop.1.prodMap continuous_id)))
  exact (isRQuotientMap_iff.mp hpK).2.2 Φ hcomp

private lemma continuous_of_cutoff_extension {X K : Type*} [TopologicalSpace X]
    [T35Space X] [TopologicalSpace K] [T2Space K] {U : Set X} (hU : IsOpen U) {f : U × K → ℝ}
    (hf_k : ∀ u : U, Continuous fun k : K ↦ f (u, k))
    (hf_u : ∀ k : K, Continuous fun u : U ↦ f (u, k))
    (hf_kcont : IsKContinuous f)
    (hX_ext : ∀ Φ : X × K → ℝ, (∀ x, Continuous fun k ↦ Φ (x, k)) →
      (∀ k, Continuous fun x ↦ Φ (x, k)) → IsKContinuous Φ → Continuous Φ) :
    Continuous f := by
  classical
  rw [continuous_iff_continuousAt]
  rintro ⟨u₀, k₀⟩
  obtain ⟨g₀, hg₀_cont, hg₀_u, hg₀_compl⟩ :=
    CompletelyRegularSpace.completely_regular_isOpen u₀.1 U hU u₀.2
  let g : X → ℝ := fun x ↦ 1 - (g₀ x : ℝ)
  have hg_cont : Continuous g := continuous_const.sub (continuous_subtype_val.comp hg₀_cont)
  have hg_u : g u₀.1 = 1 := by simp [g, hg₀_u]
  have hg_compl : ∀ x ∉ U, g x = 0 := fun x hx ↦ by
    have h1 : (g₀ x : ℝ) = 1 := congrArg Subtype.val (hg₀_compl hx)
    simp [g, h1]
  let V : Set X := g ⁻¹' Ici (1 / 2)
  let W : Set X := g ⁻¹' Ioi (1 / 2)
  have hV_closed : IsClosed V := isClosed_Ici.preimage hg_cont
  have hW_open : IsOpen W := isOpen_Ioi.preimage hg_cont
  have hWV : W ⊆ V := preimage_mono Ioi_subset_Ici_self
  have hVU : V ⊆ U := by
    intro x hxV
    by_contra hxU
    have hg0 : g x = 0 := hg_compl x hxU
    have hle : (1 : ℝ) / 2 ≤ 0 := hg0 ▸ hxV
    norm_num at hle
  let g_cut : X → ℝ := fun x ↦ max 0 (2 * g x - 1)
  have hg_cut_cont : Continuous g_cut :=
    continuous_const.max ((continuous_const.mul hg_cont).sub continuous_const)
  have hg_cut_u : g_cut u₀.1 = 1 := by
    simp [g_cut, hg_u]
    norm_num
  have hg_cut_notW : ∀ x ∉ W, g_cut x = 0 := by
    intro x hxW
    have hle : g x ≤ 1 / 2 := not_lt.mp hxW
    simp only [g_cut, max_eq_left_iff]
    linarith
  let h : X × K → ℝ := fun p ↦ if hp : p.1 ∈ U then f (⟨p.1, hp⟩, p.2) * g_cut p.1 else 0
  have hh_U : ∀ (u : U) (k : K), h (u.1, k) = f (u, k) * g_cut u.1 := fun u k ↦ by
    simp [h, u.2]
  have hh_notW : ∀ (x : X) (k : K), x ∉ W → h (x, k) = 0 := by
    intro x k hxW
    by_cases hxU : x ∈ U
    · simp [h, hxU, hg_cut_notW x hxW]
    · simp [h, hxU]
  have hh_k : ∀ x : X, Continuous fun k : K ↦ h (x, k) := by
    intro x
    by_cases hxU : x ∈ U
    · have heq : (fun k : K ↦ h (x, k)) = fun k : K ↦ f (⟨x, hxU⟩, k) * g_cut x :=
        funext fun k ↦ hh_U ⟨x, hxU⟩ k
      rw [heq]
      exact (hf_k ⟨x, hxU⟩).mul continuous_const
    · have heq : (fun k : K ↦ h (x, k)) = fun _ : K ↦ (0 : ℝ) :=
        funext fun k ↦ by simp [h, hxU]
      rw [heq]
      exact continuous_const
  have hh_x : ∀ k : K, Continuous fun x : X ↦ h (x, k) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxU : x ∈ U
    · have hU_cont : ContinuousOn (fun x' : X ↦ h (x', k)) U := by
        rw [continuousOn_iff_continuous_domRestrict]
        have heqU : U.domRestrict (fun x' : X ↦ h (x', k)) =
            fun u : U ↦ f (u, k) * g_cut u.1 :=
          funext fun u ↦ hh_U u k
        rw [heqU]
        exact (hf_u k).mul (hg_cut_cont.comp continuous_subtype_val)
      exact (hU_cont x hxU).continuousAt (hU.mem_nhds hxU)
    · have hxV : x ∉ V := fun hxV ↦ hxU (hVU hxV)
      have hVc_nhds : Vᶜ ∈ 𝓝 x := hV_closed.isOpen_compl.mem_nhds hxV
      have heq0 : (fun x' : X ↦ h (x', k)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hVc_nhds] with x' hx'V
        exact hh_notW x' k fun hx'W ↦ hx'V (hWV hx'W)
      exact continuousAt_const.congr heq0.symm
  have hh_kcont : IsKContinuous h := by
    rw [isKContinuous_iff]
    intro C hC
    let C₁ : Set (X × K) := C ∩ (V ×ˢ univ)
    let C₂ : Set (X × K) := C ∩ (Wᶜ ×ˢ univ)
    have hC_closed : IsClosed C := hC.isClosed
    have hC₁_closed : IsClosed C₁ := hC_closed.inter (hV_closed.prod isClosed_univ)
    have hC₂_closed : IsClosed C₂ := hC_closed.inter (hW_open.isClosed_compl.prod isClosed_univ)
    have hC_union : C₁ ∪ C₂ = C := by
      ext ⟨x, k⟩
      simp only [C₁, C₂, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true, mem_compl_iff]
      constructor
      · rintro (⟨hxC, _⟩ | ⟨hxC, _⟩) <;> exact hxC
      · intro hxC
        by_cases hxW : x ∈ W
        · exact Or.inl ⟨hxC, hWV hxW⟩
        · exact Or.inr ⟨hxC, hxW⟩
    rw [← hC_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hC₁_closed hC₂_closed
    · let K₀ : Set U := Subtype.val ⁻¹' (V ∩ Prod.fst '' C)
      let K₁ : Set K := Prod.snd '' C
      have hK₀_comp : IsCompact K₀ := by
        have hV_comp : IsCompact (V ∩ Prod.fst '' C) :=
          (hC.image continuous_fst).inter_left hV_closed
        refine IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
        rw [Subtype.image_preimage_val, inter_eq_right.mpr (inter_subset_left.trans hVU)]
        exact hV_comp
      have hK₁_comp : IsCompact K₁ := hC.image continuous_snd
      have hf_on : ContinuousOn f (K₀ ×ˢ K₁) :=
        (isKContinuous_iff.mp hf_kcont) (K₀ ×ˢ K₁) (hK₀_comp.prod hK₁_comp)
      let emb : C₁ → K₀ ×ˢ K₁ := fun p ↦
        ⟨(⟨p.1.1, hVU p.2.2.1⟩, p.1.2),
          ⟨⟨p.2.2.1, ⟨p.1, p.2.1, rfl⟩⟩, ⟨p.1, p.2.1, rfl⟩⟩⟩
      have hemb_cont : Continuous emb := by
        refine Continuous.subtype_mk ?_ _
        exact (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      rw [continuousOn_iff_continuous_domRestrict]
      have heq₁ : C₁.domRestrict h =
          fun p : C₁ ↦ (K₀ ×ˢ K₁).domRestrict f (emb p) * g_cut p.1.1 := by
        ext p
        exact hh_U ⟨p.1.1, hVU p.2.2.1⟩ p.1.2
      rw [heq₁]
      exact ((continuousOn_iff_continuous_domRestrict.mp hf_on).comp hemb_cont).mul
        (hg_cut_cont.comp (continuous_fst.comp continuous_subtype_val))
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_
      exact hh_notW p.1 p.2 hp.2.1
  have hh_cont : Continuous h := hX_ext h hh_k hh_x hh_kcont
  let O_u : Set U := {u : U | g_cut u.1 ≠ 0}
  have hO_open : IsOpen O_u := isOpen_ne.preimage (hg_cut_cont.comp continuous_subtype_val)
  have hu₀_O : u₀ ∈ O_u := by simp [O_u, hg_cut_u]
  have heq_f : ∀ p ∈ O_u ×ˢ (univ : Set K), h (p.1.1, p.2) / g_cut p.1.1 = f p := by
    rintro ⟨u, k⟩ ⟨huO, _⟩
    rw [hh_U u k, mul_div_cancel_right₀ _ huO]
  have hdivAt : ContinuousAt (fun p : U × K ↦ h (p.1.1, p.2) / g_cut p.1.1) (u₀, k₀) :=
    (hh_cont.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousAt.div
      (hg_cut_cont.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      (by simp [hg_cut_u])
  refine hdivAt.congr ?_
  filter_upwards [(hO_open.prod isOpen_univ).mem_nhds ⟨hu₀_O, mem_univ k₀⟩] with p hp
  exact heq_f p hp

/-- **Open subspaces of Ascoli spaces are Ascoli** (Gabriyelyan--Reznichenko, Proposition 3.4). -/
theorem p_open_Ascoli {X : Type*} [TopologicalSpace X] [T35Space X] {U : Set X}
    (hU : IsOpen U) (hX : IsAscoliSpace X) : IsAscoliSpace U := by
  have : T35Space U := IsEmbedding.subtypeVal.t35Space
  rw [t_Ascoli_scf]
  intro K _ _ _ f hf_k hf_u hf_kcont
  exact continuous_of_cutoff_extension hU hf_k hf_u hf_kcont (t_Ascoli_scf_mp hX)

/-- **Open subspaces of sequentially Ascoli spaces are sequentially Ascoli**
(Gabriyelyan--Reznichenko, Proposition 3.4). -/
theorem p_open_seqAscoli {X : Type*} [TopologicalSpace X] [T35Space X] {U : Set X}
    (hU : IsOpen U) (hX : IsSeqAscoliSpace X) : IsSeqAscoliSpace U := by
  have : T35Space U := IsEmbedding.subtypeVal.t35Space
  rw [t_seq_Ascoli_scf]
  intro f hf_k hf_u hf_kcont
  exact continuous_of_cutoff_extension hU hf_k hf_u hf_kcont (t_seq_Ascoli_scf.mp hX)

end QuotientsAndOpenSubspaces

/-! ### 3. Cover-type characterizations and dense Ascoli subspaces -/

section CoverCharacterizations

/-- **Cover-type characterizations of Ascoli spaces** (Gabriyelyan--Reznichenko, Theorem 3.5).
For a Tychonoff space $X$, the following are equivalent:
(i) $X$ is an Ascoli space;
(ii) for every subset $A \subseteq X$ and $x \in \overline{A}$, there exists an Ascoli subspace
$B \subseteq X$ with $x \in B \cap \overline{A \cap B}$;
(ii') the same for every open subset $U \subseteq X$;
(iii) $X$ is strongly functionally generated by a family $\mathcal{M}$ of Ascoli subspaces. -/
theorem t_characterization_Ascoli {X : Type*} [TopologicalSpace X] [T35Space X] :
    List.TFAE [
      IsAscoliSpace X,
      ∀ A : Set X, ∀ x ∈ closure A, ∃ B : Set X, IsAscoliSpace B ∧ x ∈ B ∧ x ∈ closure (A ∩ B),
      ∀ U : Set X, IsOpen U → ∀ x ∈ closure U,
        ∃ B : Set X, IsAscoliSpace B ∧ x ∈ B ∧ x ∈ closure (U ∩ B),
      ∃ ℳ : Set (Set X), (∀ M ∈ ℳ, IsAscoliSpace M) ∧ ⋃₀ ℳ = Set.univ ∧
        ∀ f : X → ℝ, (∀ M ∈ ℳ, ContinuousOn f M) → Continuous f
    ] := by
  tfae_have 1 → 2 := by
    intro hX A x hx
    refine ⟨univ, ?_, mem_univ x, by simpa using hx⟩
    exact isAscoliSpace_of_homeomorph hX (Homeomorph.Set.univ X).symm
  tfae_have 2 → 3 := fun h U _ x hx ↦ h U x hx
  tfae_have 3 → 1 := by
    intro h
    by_contra hnot
    have hnot_equi : ¬ ∀ K : Set C(X, ℝ),
        @IsCompact C(X, ℝ) ContinuousMap.compactOpen K → Set.Equicontinuous ((⇑) '' K) :=
      fun heq ↦ hnot (isAscoliSpace_iff.mpr ⟨inferInstance, heq⟩)
    push Not at hnot_equi
    obtain ⟨K, hK, hK_not_equi⟩ := hnot_equi
    have hrange : (⇑) '' K = Set.range (fun f : K ↦ (f.1 : X → ℝ)) := by
      ext g; simp
    rw [hrange] at hK_not_equi
    dsimp only [Set.Equicontinuous] at hK_not_equi
    rw [← equicontinuous_iff_range] at hK_not_equi
    dsimp only [Equicontinuous] at hK_not_equi
    push Not at hK_not_equi
    obtain ⟨z, hz_not_equi⟩ := hK_not_equi
    rw [Metric.uniformity_basis_dist.equicontinuousAt_iff_right] at hz_not_equi
    push Not at hz_not_equi
    obtain ⟨ε₀, hε₀, hfail⟩ := hz_not_equi
    let ε₁ : ℝ := ε₀ / 2
    have hε₁ : 0 < ε₁ := half_pos hε₀
    let Nbhd := {U : Set X // IsOpen U ∧ z ∈ U}
    have hex_pt : ∀ U : Nbhd, ∃ f ∈ K, ∃ x ∈ U.1, ε₁ < |f x - f z| := by
      intro U
      obtain ⟨x, ⟨f, hdist⟩, hxU⟩ :=
        (hfail.and_eventually (U.2.1.mem_nhds U.2.2)).exists
      refine ⟨f.1, f.2, x, hxU, ?_⟩
      rw [Set.mem_ofPred_eq, not_lt, Real.dist_eq, abs_sub_comm] at hdist
      dsimp only [ε₁] at *
      linarith
    choose fU hfU xU hxU hdiffU using hex_pt
    let W : Nbhd → Set X := fun U ↦ {x ∈ U.1 | ε₁ < |fU U x - fU U z|}
    have hW_open : ∀ U : Nbhd, IsOpen (W U) := fun U ↦
      U.2.1.inter (isOpen_lt continuous_const ((fU U).continuous.sub continuous_const).abs)
    let A : Set X := ⋃ U : Nbhd, W U
    have hA_open : IsOpen A := isOpen_iUnion hW_open
    have hz_clA : z ∈ closure A := by
      rw [mem_closure_iff]
      intro O hO hzO
      let U : Nbhd := ⟨O, hO, hzO⟩
      exact ⟨xU U, hxU U, mem_iUnion.mpr ⟨U, hxU U, hdiffU U⟩⟩
    obtain ⟨B, hB_asc, hzB, hz_clAB⟩ := h A hA_open z hz_clA
    have hb_ex : ∀ b ∈ A ∩ B, ∃ U : Nbhd, ε₁ < |fU U b - fU U z| := by
      rintro b ⟨hbA, _⟩
      obtain ⟨U, _, hdiff⟩ := mem_iUnion.mp hbA
      exact ⟨U, hdiff⟩
    choose Ub hdiff_b using hb_ex
    let res : C(X, ℝ) → C(B, ℝ) := fun f ↦ f.restrict B
    have hres_cont : Continuous res := ContinuousMap.continuous_restrict B
    have hequiB := (isAscoliSpace_iff.mp hB_asc).2 (res '' K) (hK.image hres_cont)
    have hrangeB : (⇑) '' (res '' K) = Set.range (fun g : res '' K ↦ (g.1 : B → ℝ)) := by
      ext h; simp
    rw [hrangeB] at hequiB
    dsimp only [Set.Equicontinuous] at hequiB
    rw [← equicontinuous_iff_range] at hequiB
    have hV := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp
      (hequiB ⟨z, hzB⟩) (ε₁ / 2) (half_pos hε₁)
    rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hV
    obtain ⟨V₀, hV₀_sub, hV₀_open, hzV₀⟩ := eventually_nhds_iff.mp hV
    obtain ⟨b, hbV₀, hbAB⟩ := mem_closure_iff.mp hz_clAB V₀ hV₀_open hzV₀
    have hb_in_V : ∀ g : res '' K,
        dist (g.1 ⟨z, hzB⟩) (g.1 ⟨b, hbAB.2⟩) < ε₁ / 2 :=
      hV₀_sub b hbV₀ ⟨b, hbAB.2⟩ rfl
    let U₀ : Nbhd := Ub b hbAB
    have hmem_res : res (fU U₀) ∈ res '' K := ⟨fU U₀, hfU U₀, rfl⟩
    have hlt := hb_in_V ⟨res (fU U₀), hmem_res⟩
    rw [Real.dist_eq, abs_sub_comm] at hlt
    change |(res (fU U₀)) ⟨b, hbAB.2⟩ - (res (fU U₀)) ⟨z, hzB⟩| < ε₁ / 2 at hlt
    rw [ContinuousMap.restrict_apply, ContinuousMap.restrict_apply] at hlt
    have hgt := hdiff_b b hbAB
    change ε₁ < |fU U₀ b - fU U₀ z| at hgt
    dsimp only [ε₁] at *
    linarith
  tfae_have 1 → 4 := by
    intro hX
    refine ⟨{univ}, ?_, sUnion_singleton univ, fun f hf ↦ ?_⟩
    · rintro M rfl
      exact isAscoliSpace_of_homeomorph hX (Homeomorph.Set.univ X).symm
    · exact continuousOn_univ.mp (hf univ (mem_singleton univ))
  tfae_have 4 → 1 := by
    rintro ⟨ℳ, hℳ_asc, hℳ_cov, hℳ_gen⟩
    let Z := Σ M : ℳ, M.1
    let p : Z → X := fun q ↦ q.2.1
    have hp_rquot : IsRQuotientMap p := by
      rw [isRQuotientMap_iff]
      refine ⟨continuous_sigma_iff.mpr fun _ ↦ continuous_subtype_val, ?_, ?_⟩
      · intro x
        have hx : x ∈ ⋃₀ ℳ := by rw [hℳ_cov]; exact mem_univ x
        obtain ⟨M, hM, hxM⟩ := mem_sUnion.mp hx
        exact ⟨⟨⟨M, hM⟩, ⟨x, hxM⟩⟩, rfl⟩
      · intro f hfp
        refine hℳ_gen f fun M hM ↦ ?_
        rw [continuousOn_iff_continuous_domRestrict]
        exact hfp.comp (continuous_sigmaMk (i := ⟨M, hM⟩))
    have hZ_asc : IsAscoliSpace Z := IsAscoliSpace.sigma fun M : ℳ ↦ hℳ_asc M.1 M.2
    have : T35Space Z := (isAscoliSpace_iff.mp hZ_asc).1
    exact p_Ascoli_R_quotient hp_rquot hZ_asc
  tfae_finish

/-- **Dense Ascoli subspace point-cover characterization** (Gabriyelyan--Reznichenko,
Corollary 3.6; Banakh--Gabriyelyan, Proposition 5.10). A Tychonoff space $X$ is Ascoli if and
only if every point $x \in X$ is contained in a dense Ascoli subspace $B_x \subseteq X$. -/
theorem c_dense_Ascoli {X : Type*} [TopologicalSpace X] [T35Space X] :
    IsAscoliSpace X ↔ ∀ x : X, ∃ B : Set X, Dense B ∧ IsAscoliSpace B ∧ x ∈ B := by
  constructor
  · intro hX x
    refine ⟨univ, dense_univ, ?_, mem_univ x⟩
    exact isAscoliSpace_of_homeomorph hX (Homeomorph.Set.univ X).symm
  · intro h
    refine (t_characterization_Ascoli.out 3 1).mp fun U hU x hxU ↦ ?_
    obtain ⟨B, hB_dense, hB_asc, hxB⟩ := h x
    refine ⟨B, hB_asc, hxB, ?_⟩
    have hU_sub : U ⊆ closure (U ∩ B) := hB_dense.open_subset_closure_inter hU
    exact closure_minimal hU_sub isClosed_closure hxU

/-- **Homogeneous spaces with a dense Ascoli subspace are Ascoli**
(Gabriyelyan--Reznichenko, Proposition 3.7; Gabriyelyan--Gartside--Kąkol--Zdomskyy, Lemma 2.7). -/
theorem p_dense_Ascoli {X : Type*} [TopologicalSpace X] [T35Space X]
    (hhom : ∀ x y : X, ∃ h : X ≃ₜ X, h x = y) {Y : Set X}
    (hY_dense : Dense Y) (hY_asc : IsAscoliSpace Y) : IsAscoliSpace X := by
  rw [c_dense_Ascoli]
  intro x
  obtain ⟨y₀, hy₀⟩ := hY_dense.inter_open_nonempty univ isOpen_univ ⟨x, mem_univ x⟩
  obtain ⟨h, rfl⟩ := hhom y₀ x
  refine ⟨h '' Y, ?_, ?_, mem_image_of_mem h hy₀.2⟩
  · rw [dense_iff_closure_eq, ← h.image_closure, hY_dense.closure_eq,
      Set.image_univ_of_surjective h.surjective]
  · exact isAscoliSpace_of_homeomorph hY_asc (h.image Y)

/-- **Topological groups with a dense Ascoli subspace are Ascoli**
(Gabriyelyan--Reznichenko, Proposition 3.7). -/
theorem p_dense_Ascoli_of_isTopologicalGroup {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T35Space G] {Y : Set G}
    (hY_dense : Dense Y) (hY_asc : IsAscoliSpace Y) : IsAscoliSpace G :=
  p_dense_Ascoli
    (fun x y ↦ ⟨Homeomorph.mulLeft (y * x⁻¹), by simp⟩)
    hY_dense hY_asc

/-- **Additive topological groups with a dense Ascoli subspace are Ascoli**
(Gabriyelyan--Reznichenko, Proposition 3.7). -/
theorem p_dense_Ascoli_of_isTopologicalAddGroup {G : Type*} [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] [T35Space G] {Y : Set G}
    (hY_dense : Dense Y) (hY_asc : IsAscoliSpace Y) : IsAscoliSpace G :=
  p_dense_Ascoli
    (fun x y ↦ ⟨Homeomorph.addLeft (y - x), by simp⟩)
    hY_dense hY_asc

end CoverCharacterizations

/-! ### 4. Completions of Ascoli and sequentially Ascoli spaces -/

section CompletionsOfAscoliSpaces

/-- **Continuous extension of functions on $K \times Y$ to $K \times \gamma Y$**
(Gabriyelyan--Reznichenko, Lemma 3.8, part 1). Every continuous function $f : K \times Y \to
\mathbb{R}$ with $K$ compact Hausdorff and $Y$ Tychonoff extends continuously to
$K \times \gamma Y$. -/
theorem l_ext_prod_comp_dieudonneCompletion {K Y : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace Y] [T35Space Y] {f : K × Y → ℝ}
    (hf : Continuous f) :
    ∃ fhat : K × dieudonneCompletion Y → ℝ, Continuous fhat ∧
      ∀ (k : K) (y : Y),
        fhat (k, ⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩) = f (k, y) := by
  let φ : Y → C(K, ℝ) := fun y ↦ ⟨fun k ↦ f (k, y), hf.comp (continuous_id.prodMk continuous_const)⟩
  have hφ_cont : Continuous φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry φ ?_
    exact hf.comp continuous_swap
  obtain ⟨φhat, ⟨hφhat_cont, hφhat_ext⟩, _⟩ :=
    existsUnique_continuous_extension_dieudonneCompletion hφ_cont
  refine ⟨fun p ↦ φhat p.2 p.1, ?_, fun k y ↦ ?_⟩
  · exact continuous_eval.comp ((hφhat_cont.comp continuous_snd).prodMk continuous_fst)
  · simp [hφhat_ext y, φ]

/-- **Continuous extension of functions on $K \times Y$ to $K \times \upsilon Y$ for compact
metrizable $K$** (Gabriyelyan--Reznichenko, Lemma 3.8, part 2). -/
theorem l_ext_prod_comp_hewittRealcompactification {K Y : Type*} [TopologicalSpace K]
    [CompactSpace K] [MetrizableSpace K] [TopologicalSpace Y] {f : K × Y → ℝ}
    (hf : Continuous f) :
    ∃ fhat : K × hewittRealcompactification Y → ℝ, Continuous fhat ∧
      ∀ (k : K) (y : Y),
        fhat (k, ⟨stoneCechUnit y, stoneCechUnit_mem_hewittRealcompactification y⟩) = f (k, y) := by
  let φ : Y → C(K, ℝ) := fun y ↦ ⟨fun k ↦ f (k, y), hf.comp (continuous_id.prodMk continuous_const)⟩
  have hφ_cont : Continuous φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry φ ?_
    exact hf.comp continuous_swap
  obtain ⟨φhat, ⟨hφhat_cont, hφhat_ext⟩, _⟩ :=
    existsUnique_continuous_extension_hewittRealcompactification
      (isRealcompactSpace_continuousMap_real K) hφ_cont
  refine ⟨fun p ↦ φhat p.2 p.1, ?_, fun k y ↦ ?_⟩
  · exact continuous_eval.comp ((hφhat_cont.comp continuous_snd).prodMk continuous_fst)
  · simp [hφhat_ext y, φ]

/-- **Continuous extension lemma for products with compact spaces**
(Gabriyelyan--Reznichenko, Lemma 3.8). -/
theorem l_ext_prod_comp {K Y : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [TopologicalSpace Y] [T35Space Y] {f : K × Y → ℝ} (hf : Continuous f) :
    (∃ fhat : K × dieudonneCompletion Y → ℝ, Continuous fhat ∧
      ∀ (k : K) (y : Y),
        fhat (k, ⟨stoneCechUnit y, stoneCechUnit_mem_dieudonneCompletion y⟩) = f (k, y)) ∧
    (MetrizableSpace K →
      ∃ fhat : K × hewittRealcompactification Y → ℝ, Continuous fhat ∧
        ∀ (k : K) (y : Y),
          fhat (k, ⟨stoneCechUnit y, stoneCechUnit_mem_hewittRealcompactification y⟩) = f (k, y)) :=
  ⟨l_ext_prod_comp_dieudonneCompletion hf, fun _ ↦ l_ext_prod_comp_hewittRealcompactification hf⟩

private lemma denseRange_stoneCechUnit_sub {X : Type*} [TopologicalSpace X]
    {Y : Set (StoneCech X)} (hXY : Set.range (stoneCechUnit : X → StoneCech X) ⊆ Y) :
    DenseRange (fun x : X ↦ (⟨stoneCechUnit x, hXY ⟨x, rfl⟩⟩ : Y)) := by
  rw [denseRange_iff_closure_range]
  ext ⟨p, hp⟩
  simp only [mem_univ, iff_true, mem_closure_iff_nhds]
  intro U hU
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨V, hVp, hVU⟩ := hU
  obtain ⟨_, ⟨hV, ⟨x, rfl⟩⟩⟩ := mem_closure_iff_nhds.mp (denseRange_stoneCechUnit p) V hVp
  exact ⟨⟨stoneCechUnit x, hXY ⟨x, rfl⟩⟩, hVU hV, ⟨x, rfl⟩⟩

/-- **Completions of Ascoli and sequentially Ascoli spaces**
(Gabriyelyan--Reznichenko, Theorem 3.9). Let $X$ be a Tychonoff space and $X \subseteq Y \subseteq
\beta X$.
(i) If $X$ is Ascoli and $Y \subseteq \gamma X$, then $Y$ is Ascoli.
(ii) If $X$ is sequentially Ascoli and $Y \subseteq \upsilon X$, then $Y$ is sequentially Ascoli. -/
theorem t_completion_Ascoli {X : Type u} [TopologicalSpace X] [T35Space X]
    {Y : Set (StoneCech X)} (hXY : Set.range (stoneCechUnit : X → StoneCech X) ⊆ Y) :
    (IsAscoliSpace X → Y ⊆ dieudonneCompletion X → IsAscoliSpace Y) ∧
      (IsSeqAscoliSpace X → Y ⊆ hewittRealcompactification X → IsSeqAscoliSpace Y) := by
  have : T35Space Y := IsEmbedding.subtypeVal.t35Space
  let ι : X → Y := fun x ↦ ⟨stoneCechUnit x, hXY ⟨x, rfl⟩⟩
  have hι_cont : Continuous ι := continuous_stoneCechUnit.subtype_mk _
  have hι_dense : DenseRange ι := denseRange_stoneCechUnit_sub hXY
  constructor
  · intro hX hYD
    rw [t_Ascoli_scf]
    intro K _ _ _ f hf_k hf_y hf_kcont
    let g : X × K → ℝ := fun p ↦ f (ι p.1, p.2)
    have hg_cont : Continuous g :=
      t_Ascoli_scf_mp hX g (fun x ↦ hf_k (ι x)) (fun k ↦ (hf_y k).comp hι_cont)
        (hf_kcont.comp (Continuous.isKContinuous (hι_cont.prodMap continuous_id)))
    obtain ⟨ghat, hghat_cont, hghat_ext⟩ :=
      l_ext_prod_comp_dieudonneCompletion (hg_cont.comp continuous_swap)
    let fhat : Y × K → ℝ := fun p ↦ ghat (p.2, ⟨p.1.1, hYD p.1.2⟩)
    have hfhat_cont : Continuous fhat :=
      hghat_cont.comp (continuous_snd.prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _))
    have heq : f = fhat := by
      ext ⟨y, k⟩
      have heq_k : (fun y' : Y ↦ f (y', k)) = fun y' : Y ↦ fhat (y', k) := by
        refine hι_dense.equalizer (hf_y k)
          (hfhat_cont.comp (continuous_id.prodMk continuous_const)) (funext fun x ↦ ?_)
        change f (ι x, k) = ghat (k, ⟨stoneCechUnit x, hYD (hXY ⟨x, rfl⟩)⟩)
        exact (hghat_ext k x).symm
      exact congrFun heq_k y
    rw [heq]
    exact hfhat_cont
  · intro hX hYυ
    rw [t_seq_Ascoli_scf]
    intro f hf_k hf_y hf_kcont
    have : MetrizableSpace (OnePoint ℕ) :=
      onePointNatHomeomorphConvergentSeq.isEmbedding.metrizableSpace
    let g : X × OnePoint ℕ → ℝ := fun p ↦ f (ι p.1, p.2)
    have hg_cont : Continuous g :=
      (t_seq_Ascoli_scf.mp hX) g (fun x ↦ hf_k (ι x)) (fun k ↦ (hf_y k).comp hι_cont)
        (hf_kcont.comp (Continuous.isKContinuous (hι_cont.prodMap continuous_id)))
    obtain ⟨ghat, hghat_cont, hghat_ext⟩ :=
      l_ext_prod_comp_hewittRealcompactification (hg_cont.comp continuous_swap)
    let fhat : Y × OnePoint ℕ → ℝ := fun p ↦ ghat (p.2, ⟨p.1.1, hYυ p.1.2⟩)
    have hfhat_cont : Continuous fhat :=
      hghat_cont.comp (continuous_snd.prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _))
    have heq : f = fhat := by
      ext ⟨y, k⟩
      have heq_k : (fun y' : Y ↦ f (y', k)) = fun y' : Y ↦ fhat (y', k) := by
        refine hι_dense.equalizer (hf_y k)
          (hfhat_cont.comp (continuous_id.prodMk continuous_const)) (funext fun x ↦ ?_)
        change f (ι x, k) = ghat (k, ⟨stoneCechUnit x, hYυ (hXY ⟨x, rfl⟩)⟩)
        exact (hghat_ext k x).symm
      exact congrFun heq_k y
    rw [heq]
    exact hfhat_cont

/-- The Dieudonné completion $\gamma X$ of an Ascoli space $X$ is an Ascoli space. -/
theorem isAscoliSpace_dieudonneCompletion {X : Type*} [TopologicalSpace X] [T35Space X]
    (hX : IsAscoliSpace X) : IsAscoliSpace (dieudonneCompletion X) :=
  (t_completion_Ascoli (range_stoneCechUnit_subset_dieudonneCompletion X)).1 hX Subset.rfl

/-- The $\mu$-completion $\mu X$ of an Ascoli space $X$ is an Ascoli space. -/
theorem isAscoliSpace_muCompletion {X : Type*} [TopologicalSpace X] [T35Space X]
    (hX : IsAscoliSpace X) : IsAscoliSpace (muCompletion X) :=
  (t_completion_Ascoli (range_stoneCechUnit_subset_muCompletion X)).1 hX
    (muCompletion_subset_dieudonneCompletion X)

/-- The Hewitt realcompactification $\upsilon X$ of a sequentially Ascoli space $X$ is
sequentially Ascoli. -/
theorem isSeqAscoliSpace_hewittRealcompactification {X : Type*} [TopologicalSpace X]
    [T35Space X] (hX : IsSeqAscoliSpace X) : IsSeqAscoliSpace (hewittRealcompactification X) :=
  (t_completion_Ascoli (range_stoneCechUnit_subset_hewittRealcompactification X)).2 hX Subset.rfl

/-- The $\mu$-completion $\mu X$ of a sequentially Ascoli space $X$ is sequentially Ascoli. -/
theorem isSeqAscoliSpace_muCompletion {X : Type*} [TopologicalSpace X] [T35Space X]
    (hX : IsSeqAscoliSpace X) : IsSeqAscoliSpace (muCompletion X) :=
  (t_completion_Ascoli (range_stoneCechUnit_subset_muCompletion X)).2 hX
    (muCompletion_subset_hewittRealcompactification X)

end CompletionsOfAscoliSpaces

/-! ### 5. Counterexample: dense Ascoli subspace need not imply (sequentially) Ascoli -/

section CounterexampleStoneCechNat

private lemma exists_ultrafilter_mem_notMem_range_pure {I : Set ℕ} (hI : I.Infinite) :
    ∃ U : Ultrafilter ℕ, I ∈ U ∧ U ∉ Set.range (pure : ℕ → Ultrafilter ℕ) := by
  let F : Filter ℕ := Filter.cofinite ⊓ Filter.principal I
  have hF : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro s hs
    have hfin : sᶜ.Finite := Filter.mem_cofinite.mp hs
    have hdiff : (I \ sᶜ).Infinite := hI.sdiff hfin
    obtain ⟨n, hn⟩ := hdiff.nonempty
    exact ⟨n, not_not.mp hn.2, hn.1⟩
  let U : Ultrafilter ℕ := Ultrafilter.of F
  have hUF : (U : Filter ℕ) ≤ F := Ultrafilter.of_le F
  refine ⟨U, hUF (Filter.mem_inf_of_right (Filter.mem_principal_self I)), ?_⟩
  rintro ⟨n, hn⟩
  have hcof : ({n}ᶜ : Set ℕ) ∈ (U : Filter ℕ) := by
    refine hUF (Filter.mem_inf_of_left ?_)
    rw [Filter.mem_cofinite, compl_compl]
    exact finite_singleton n
  rw [← hn] at hcof
  exact hcof rfl

private lemma finite_of_isCompact_insert_stoneCechNat {z : StoneCech ℕ}
    (hz : z ∈ (Set.range (stoneCechUnit : ℕ → StoneCech ℕ))ᶜ)
    {C : Set ↑(Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ∪ ({z} : Set (StoneCech ℕ)))}
    (hC : IsCompact C) :
    C.Finite := by
  let Y : Set (StoneCech ℕ) :=
    Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ∪ ({z} : Set (StoneCech ℕ))
  let ι : ℕ → Y := fun n ↦ ⟨stoneCechUnit n, Or.inl ⟨n, rfl⟩⟩
  let I : Set ℕ := {n : ℕ | ι n ∈ C}
  have hC_sub : C ⊆ insert ⟨z, Or.inr rfl⟩ (ι '' I) := by
    rintro ⟨y, ⟨n, rfl⟩ | rfl⟩ hyC
    · exact Or.inr ⟨n, hyC, Subtype.ext rfl⟩
    · exact Or.inl rfl
  refine (Set.Finite.insert _ ?_).subset hC_sub
  refine Set.Finite.image ι ?_
  by_contra hI_inf
  have hI : I.Infinite := hI_inf
  let a : ℕ → ℕ := Nat.rec (Classical.choose hI.nonempty)
    fun _ prev ↦ Classical.choose (hI.exists_gt prev)
  have ha_mem : ∀ k : ℕ, a k ∈ I := by
    intro k
    cases k with
    | zero => exact Classical.choose_spec hI.nonempty
    | succ k => exact (Classical.choose_spec (hI.exists_gt (a k))).1
  have ha_step : ∀ k : ℕ, a k < a (k + 1) := fun k ↦
    (Classical.choose_spec (hI.exists_gt (a k))).2
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_step
  have ha_inj : Function.Injective a := ha_mono.injective
  let I₁ : Set ℕ := Set.range (fun k : ℕ ↦ a (2 * k))
  let I₂ : Set ℕ := Set.range (fun k : ℕ ↦ a (2 * k + 1))
  have hI₁_sub : I₁ ⊆ I := by rintro _ ⟨k, rfl⟩; exact ha_mem (2 * k)
  have hI₂_sub : I₂ ⊆ I := by rintro _ ⟨k, rfl⟩; exact ha_mem (2 * k + 1)
  have hI₁_inf : I₁.Infinite :=
    Set.infinite_range_of_injective fun k m h ↦ by
      have hkm : 2 * k = 2 * m := ha_inj h
      omega
  have hI₂_inf : I₂.Infinite :=
    Set.infinite_range_of_injective fun k m h ↦ by
      have hkm : 2 * k + 1 = 2 * m + 1 := ha_inj h
      omega
  have hdisj12 : Disjoint I₁ I₂ := by
    rw [Set.disjoint_iff]
    rintro _ ⟨⟨k, rfl⟩, ⟨m, hm⟩⟩
    have hkm : 2 * m + 1 = 2 * k := ha_inj hm
    omega
  obtain ⟨U₁, hIU₁, hU₁_rem⟩ := exists_ultrafilter_mem_notMem_range_pure hI
  have hsplit : ∃ J₁ J₂ : Set ℕ, J₁ ⊆ I ∧ J₂ ⊆ I ∧ J₁ ∈ U₁ ∧ J₂.Infinite ∧ Disjoint J₁ J₂ := by
    by_cases hI₁U : I₁ ∈ U₁
    · exact ⟨I₁, I₂, hI₁_sub, hI₂_sub, hI₁U, hI₂_inf, hdisj12⟩
    · have hcompl : I₁ᶜ ∈ U₁ := Ultrafilter.compl_mem_iff_notMem.mpr hI₁U
      refine ⟨I \ I₁, I₁, Set.sdiff_subset, hI₁_sub, inter_mem hIU₁ hcompl, hI₁_inf, ?_⟩
      exact disjoint_sdiff_self_left
  obtain ⟨J₁, J₂, hJ₁I, hJ₂I, hJ₁U₁, hJ₂_inf, hdisjJ⟩ := hsplit
  obtain ⟨U₂, hJ₂U₂, hU₂_rem⟩ := exists_ultrafilter_mem_notMem_range_pure hJ₂_inf
  have hU_ne : U₁ ≠ U₂ := by
    intro heq
    rw [heq] at hJ₁U₁
    obtain ⟨n, hn1, hn2⟩ := (Ultrafilter.nonempty_of_mem (inter_mem hJ₁U₁ hJ₂U₂))
    exact Set.disjoint_left.mp hdisjJ hn1 hn2
  let e := compactificationEquivStoneCechOfDiscrete (I := ℕ)
  have hC_closed : IsClosed (Subtype.val '' C : Set (StoneCech ℕ)) :=
    (hC.image continuous_subtype_val).isClosed
  have hmem_z : ∀ (U : Ultrafilter ℕ) (J : Set ℕ), J ⊆ I → J ∈ U →
      U ∉ Set.range (pure : ℕ → Ultrafilter ℕ) → e.toHomeomorph U = z := by
    intro U J hJI hJU hU_rem
    have hU_cl : U ∈ closure (pure '' J : Set (Ultrafilter ℕ)) := by
      rw [mem_closure_iff_nhds]
      intro O hO
      have hpre : pure ⁻¹' O ∈ U := Ultrafilter.tendsto_pure_self U hO
      obtain ⟨n, hnO, hnJ⟩ := Ultrafilter.nonempty_of_mem (inter_mem hpre hJU)
      exact ⟨pure n, hnO, mem_image_of_mem pure hnJ⟩
    have heU_cl : e.toHomeomorph U ∈ closure (stoneCechUnit '' J) := by
      have himg : e.toHomeomorph '' (pure '' J) = stoneCechUnit '' J := by
        ext p
        simp only [mem_image]
        exact ⟨fun ⟨_, ⟨n, hnJ, rfl⟩, hnp⟩ ↦ ⟨n, hnJ, by rw [← e.apply_iota, hnp]⟩,
          fun ⟨n, hnJ, hnp⟩ ↦ ⟨pure n, ⟨n, hnJ, rfl⟩, by rw [e.apply_iota, hnp]⟩⟩
      rw [← himg]
      exact image_closure_subset_closure_image e.toHomeomorph.continuous (mem_image_of_mem _ hU_cl)
    have hsubC : stoneCechUnit '' J ⊆ Subtype.val '' C := by
      rintro _ ⟨n, hnJ, rfl⟩
      exact ⟨ι n, hJI hnJ, rfl⟩
    have heU_in_Y : e.toHomeomorph U ∈ Y :=
      Subtype.coe_image_subset Y C ((closure_minimal hsubC hC_closed) heU_cl)
    have heU_not_range : e.toHomeomorph U ∉ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) := by
      rintro ⟨n, hn⟩
      apply hU_rem
      refine ⟨n, e.toHomeomorph.injective ?_⟩
      rw [e.apply_iota, hn]
    rcases heU_in_Y with hrange | hsing
    · exact False.elim (heU_not_range hrange)
    · exact hsing
  have h1 : e.toHomeomorph U₁ = z := hmem_z U₁ J₁ hJ₁I hJ₁U₁ hU₁_rem
  have h2 : e.toHomeomorph U₂ = z := hmem_z U₂ J₂ hJ₂I hJ₂U₂ hU₂_rem
  exact hU_ne (e.toHomeomorph.injective (h1.trans h2.symm))

/-- **Example of a dense Ascoli subspace in a non-(sequentially) Ascoli space**
(Gabriyelyan--Reznichenko, Example 3.10). For any $z \in \beta\mathbb{N} \setminus \mathbb{N}$,
the subspace $Y = \mathbb{N} \cup \{z\} \subseteq \beta\mathbb{N}$ contains $\mathbb{N}$ as a
dense Ascoli subspace, yet $Y$ is not sequentially Ascoli (and hence not Ascoli). -/
theorem example_stoneCechNat_insert_not_seqAscoli {z : StoneCech ℕ}
    (hz : z ∈ (Set.range (stoneCechUnit : ℕ → StoneCech ℕ))ᶜ) :
    let Y : Set (StoneCech ℕ) := Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ∪ {z}
    IsAscoliSpace (Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) ∧
      Dense {y : Y | y.1 ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)} ∧
      ¬ IsSeqAscoliSpace Y ∧ ¬ IsAscoliSpace Y := by
  classical
  intro Y
  have : T35Space Y := IsEmbedding.subtypeVal.t35Space
  have hNat_asc : IsAscoliSpace (Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) := by
    have hNat_kr : IsKRSpace ℕ := IsKRSpace.of_sequentialSpace
    exact isAscoliSpace_of_homeomorph hNat_kr.isAscoliSpace
      (isEmbedding_stoneCechUnit.toHomeomorph)
  have hNat_dense : Dense {y : Y | y.1 ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)} := by
    rw [dense_iff_closure_eq]
    ext ⟨y, hy⟩
    simp only [mem_univ, iff_true, mem_closure_iff_nhds]
    intro U hU
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
    obtain ⟨V, hVy, hVU⟩ := hU
    obtain ⟨_, ⟨hV, ⟨n, rfl⟩⟩⟩ := mem_closure_iff_nhds.mp (denseRange_stoneCechUnit y) V hVy
    exact ⟨⟨stoneCechUnit n, Or.inl ⟨n, rfl⟩⟩, hVU hV, ⟨n, rfl⟩⟩
  have hY_not_seq : ¬ IsSeqAscoliSpace Y := by
    intro hY_seq
    rw [t_seq_Ascoli_scf] at hY_seq
    let f : Y × OnePoint ℕ → ℝ := fun p ↦
      match p.2 with
      | none => 0
      | some n => if p.1.1 = stoneCechUnit n then 1 else 0
    have hf_y : ∀ y : Y, Continuous fun k : OnePoint ℕ ↦ f (y, k) := by
      intro ⟨y, hy⟩
      rw [OnePoint.continuous_iff_from_nat]
      rcases hy with ⟨m, hm⟩ | hyz
      · refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun n hn ↦ ?_
        have hne : y ≠ stoneCechUnit n := by
          rw [← hm]
          intro heq
          have := injective_stoneCechUnit_of_t35Space heq
          omega
        dsimp only [f]
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
      · rw [mem_singleton_iff] at hyz
        have heq : (fun n : ℕ ↦ f (⟨y, Or.inr hyz⟩, (n : OnePoint ℕ))) = fun _ ↦ (0 : ℝ) := by
          ext n
          have hne : y ≠ stoneCechUnit n := fun heq ↦ hz (hyz ▸ ⟨n, heq.symm⟩)
          dsimp only [f]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)
        rw [heq]
        exact tendsto_const_nhds
    have hf_k : ∀ k : OnePoint ℕ, Continuous fun y : Y ↦ f (y, k) := by
      intro k
      rcases k with _ | n
      · have heq : (fun y : Y ↦ f (y, (∞ : OnePoint ℕ))) = fun _ ↦ (0 : ℝ) := rfl
        rw [heq]
        exact continuous_const
      · let S : Set Y := {y : Y | y.1 = stoneCechUnit n}
        have hS_closed : IsClosed S := isClosed_singleton.preimage continuous_subtype_val
        have hS_open : IsOpen S := by
          have hop : IsOpen ({stoneCechUnit n} : Set (StoneCech ℕ)) := by
            rw [← Set.image_singleton]
            exact isOpen_stoneCechUnit_image_of_weaklyLocallyCompactSpace (isOpen_discrete _)
          exact hop.preimage continuous_subtype_val
        have hS_clopen : IsClopen S := ⟨hS_closed, hS_open⟩
        have heq : (fun y : Y ↦ f (y, (n : OnePoint ℕ))) = S.indicator (1 : Y → ℝ) := by
          ext y
          by_cases hyS : y ∈ S
          · have hyS' : y.1 = stoneCechUnit n := hyS
            dsimp only [f]
            rw [ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hyS'),
              indicator_of_mem hyS, Pi.one_apply]
          · have hyS' : y.1 ≠ stoneCechUnit n := hyS
            dsimp only [f]
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hyS' h), indicator_of_notMem hyS]
        rw [heq]
        exact hS_clopen.continuous_indicator continuous_one
    have hf_kcont : IsKContinuous f := by
      rw [isKContinuous_iff]
      intro C hC
      let A : Set Y := Prod.fst '' C
      have hA_fin : A.Finite := finite_of_isCompact_insert_stoneCechNat hz (hC.image continuous_fst)
      have : Finite A := hA_fin.to_subtype
      have hA_cont : Continuous fun q : A × OnePoint ℕ ↦ f (q.1.1, q.2) := by
        rw [continuous_iff_continuousAt]
        rintro ⟨a, k⟩
        have hslice : ContinuousAt (fun k' : OnePoint ℕ ↦ f (a.1, k')) k :=
          (hf_y a.1).continuousAt
        rw [ContinuousAt, Metric.tendsto_nhds] at hslice ⊢
        intro ε hε
        have ha_nhds : ({a} : Set A) ∈ 𝓝 a := by
          rw [nhds_discrete]
          exact Filter.mem_pure.mpr rfl
        filter_upwards [prod_mem_nhds ha_nhds (hslice ε hε)] with ⟨a', k'⟩ ⟨ha', hk'⟩
        rw [mem_singleton_iff] at ha'
        subst ha'
        exact hk'
      have hsub : C ⊆ A ×ˢ (univ : Set (OnePoint ℕ)) := fun p hp ↦ ⟨⟨p, hp, rfl⟩, mem_univ p.2⟩
      refine ContinuousOn.mono ?_ hsub
      rw [continuousOn_iff_continuous_domRestrict]
      let emb : (A ×ˢ (univ : Set (OnePoint ℕ))) → A × OnePoint ℕ := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
      have hemb : Continuous emb :=
        (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      exact hA_cont.comp hemb
    have hf_cont : Continuous f := hY_seq f hf_y hf_k hf_kcont
    let zY : Y := ⟨z, Or.inr rfl⟩
    have hf_z : f (zY, (∞ : OnePoint ℕ)) = 0 := rfl
    have hAt := Metric.continuousAt_iff'.mp (hf_cont.continuousAt (x := (zY, (∞ : OnePoint ℕ))))
      (1 / 2) (by norm_num)
    obtain ⟨U, hUz, V, hV_inf, hUV⟩ := mem_nhds_prod_iff.mp hAt
    have hnat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 (∞ : OnePoint ℕ)) :=
      (OnePoint.continuous_iff_from_nat id).mp continuous_id
    obtain ⟨N, hNV⟩ := eventually_atTop.mp (hnat.eventually hV_inf)
    let F_closed : Set Y := {y : Y | y.1 ∈ stoneCechUnit '' (Finset.range N : Set ℕ)}
    have hF_closed : IsClosed F_closed :=
      ((Finset.finite_toSet _).image _).isClosed.preimage continuous_subtype_val
    have hz_not_F : zY ∉ F_closed := fun hmem ↦ hz (image_subset_range _ _ hmem)
    have hU'_nhds : U ∩ F_closedᶜ ∈ 𝓝 zY :=
      inter_mem hUz (hF_closed.isOpen_compl.mem_nhds hz_not_F)
    have hz_cl : zY ∈ closure {y : Y | y.1 ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ)} := by
      rw [hNat_dense.closure_eq]
      exact mem_univ zY
    obtain ⟨y, ⟨hyU, hyF⟩, m, hmy⟩ := mem_closure_iff_nhds.mp hz_cl (U ∩ F_closedᶜ) hU'_nhds
    have hmN : N ≤ m := by
      by_contra hlt
      apply hyF
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_range.mpr (not_le.mp hlt)), hmy⟩
    have hval1 : f (y, (m : OnePoint ℕ)) = 1 := by
      dsimp only [f]
      exact ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hmy.symm)
    have hdist : dist (f (y, (m : OnePoint ℕ))) (f (zY, (∞ : OnePoint ℕ))) < 1 / 2 :=
      hUV (mk_mem_prod hyU (hNV m hmN))
    rw [hf_z, hval1, Real.dist_eq] at hdist
    norm_num at hdist
  exact ⟨hNat_asc, hNat_dense, hY_not_seq, fun hY_asc ↦ hY_not_seq hY_asc.isSeqAscoliSpace⟩

end CounterexampleStoneCechNat

end Papers.arxiv_2507_09670
