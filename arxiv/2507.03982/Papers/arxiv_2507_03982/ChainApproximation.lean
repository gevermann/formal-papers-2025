module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shital H. Joshi and Ekta Shah,
"Topological (F,G)-shadowing property", arXiv:2507.03982 (v1),
https://arxiv.org/abs/2507.03982. Original paper copyright (c) 2025 Shital H. Joshi and
Ekta Shah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode and
Section 5 of CC BY 4.0). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2507_03982/README.md.
-/

public import PaperLib.Combinatorics.Ramsey.Syndetic
public import Papers.arxiv_2507_03982.Preliminaries

/-!
# Closed-Chain and Pseudo-Orbit Approximation in the Chain-Recurrent Set

This module formalizes Lemmas 3.4–3.6 (L222–254) of Shital H. Joshi and Ekta Shah,
*Topological $(\mathscr{F}, \mathscr{G})$-shadowing property* (`arXiv:2507.03982v1`), establishing
uniform approximation of closed chains, thick pseudo-orbits, and global pseudo-orbits by chains and
pseudo-orbits inside the chain-recurrent set $\mathrm{CR}(f)$ on compact uniform spaces:

1. **Uniformity and chain-splicing helpers**:
   ultrafilter refinement of the uniformity filter (`exists_ultrafilter_uniformity`),
   entourage-composition inclusions (`subset_of_comp_subset`), open symmetric entourage extraction
   (`exists_isOpen_isSymm_mem_uniformity_subset`), subset invariance under chain concatenation
   (`chainAppend_mem_of_le`), and right-endpoint replacement in closed chains
   (`chain_replace_right`).
2. **Closed-chain approximation inside $\mathrm{CR}(f)$** (Lemma 3.4):
   closed $D$-chains on compact uniform spaces can be uniformly approximated by closed $E$-chains in
   $\mathrm{CR}(f)$ (`exists_entourage_closedChain_approx_in_chainRecurrentSet`), yielding internal
   chain recurrence $\mathrm{CR}(f|_{\mathrm{CR}(f)}) = \mathrm{CR}(f)$
   (`exists_closedChain_in_chainRecurrentSet`).
3. **Thick and eventual pseudo-orbit approximation inside $\mathrm{CR}(f)$** (Lemmas 3.5–3.6):
   $D$-pseudo-orbits on thick sets $T \subseteq \mathbb{N}$ can be approximated on thick subsets
   $T' \subseteq T$ by $E$-pseudo-orbits in $\mathrm{CR}(f)$
   (`exists_entourage_thick_pseudoOrbit_approx_in_chainRecurrentSet`,
   `exists_entourage_thick_approx_in_chainRecurrentSet_of_uniformContinuous`), and global
   $D$-pseudo-orbits can be eventually approximated by global $E$-pseudo-orbits in $\mathrm{CR}(f)$
   (`exists_entourage_eventually_pseudoOrbit_approx_in_chainRecurrentSet`).

## Main declarations

- `exists_ultrafilter_uniformity`, `subset_of_comp_subset`, `chainAppend_mem_of_le`,
  `chain_replace_right`, `exists_isOpen_isSymm_mem_uniformity_subset`.
- `exists_entourage_closedChain_approx_in_chainRecurrentSet`,
  `exists_closedChain_in_chainRecurrentSet`.
- `exists_entourage_thick_pseudoOrbit_approx_in_chainRecurrentSet`,
  `exists_entourage_thick_approx_in_chainRecurrentSet_of_uniformContinuous`,
  `exists_entourage_eventually_pseudoOrbit_approx_in_chainRecurrentSet`.

## Source correspondence

Corresponds to `Draft_7.tex`:
- Section 3, Lemma 3.4 (`\label{L1}`, L222–235):
  `exists_entourage_closedChain_approx_in_chainRecurrentSet`,
  `exists_closedChain_in_chainRecurrentSet`.
- Section 3, Lemma 3.5 (`\label{L2}`, L237–245):
  `exists_entourage_thick_pseudoOrbit_approx_in_chainRecurrentSet`,
  `exists_entourage_thick_approx_in_chainRecurrentSet_of_uniformContinuous`.
- Section 3, Lemma 3.6 (`\label{L3}`, L247–254):
  `exists_entourage_eventually_pseudoOrbit_approx_in_chainRecurrentSet`.

## Formalization notes

- **Right-endpoint trim in Lemma 3.5 (`\label{L2}`, L244)**: Choosing $b_k - a_k \ge k + 2$ and
  setting $T' = \bigcup_k [a_k, b_k - 1]$ rather than $\bigcup_k [a_k, b_k]$ keeps $T' \subseteq T$
  thick while ensuring both $i$ and $i + 1$ lie in $[a_k, b_k]$ for every $i \in T'$.
- **Splice composition in Lemma 3.6 (`\label{L3}`, L251–253)**: Choosing $E'$ symmetric with
  $E' \circ E' \circ E' \subseteq E$ absorbs the three-step junction across $p_l$ between
  consecutive approximated blocks, and periodic backward extension of $y^{(0)}$ modulo $a_1 - a_0$
  handles indices below $a_0$.
-/

namespace Papers.arxiv_2507_03982

@[expose] public section

open Filter Function Set TopologicalSpace Dynamics
open scoped Topology Uniformity SetRel

/-! ### 1. Uniformity, Chain-Splicing, and Discretization Helpers -/

section UniformityAndChainHelpers

/-- On any uniform space `X`, there exists an ultrafilter `𝒰` on `{D : Set (X × X) // D ∈ 𝓤 X}`
that contains `{D | D.1 ⊆ U}` for every entourage `U ∈ 𝓤 X`. -/
theorem exists_ultrafilter_uniformity (X : Type*) [UniformSpace X] :
    ∃ 𝒰 : Ultrafilter {D : Set (X × X) // D ∈ 𝓤 X},
      ∀ U ∈ 𝓤 X, {D : {D : Set (X × X) // D ∈ 𝓤 X} | D.1 ⊆ U} ∈ 𝒰 := by
  let I := {D : Set (X × X) // D ∈ 𝓤 X}
  let ℱ : Filter I := ⨅ U ∈ 𝓤 X, 𝓟 {D : I | D.1 ⊆ U}
  have hbasis : ℱ.HasBasis (· ∈ 𝓤 X) (fun U ↦ {D : I | D.1 ⊆ U}) := by
    refine Filter.hasBasis_biInf_principal ?_ ⟨Set.univ, Filter.univ_mem⟩
    intro U₁ hU₁ U₂ hU₂
    exact ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
      fun D hD ↦ hD.trans Set.inter_subset_left, fun D hD ↦ hD.trans Set.inter_subset_right⟩
  have hne : ℱ.NeBot := hbasis.neBot_iff.mpr fun hU ↦ ⟨(⟨_, hU⟩ : I), Subset.rfl⟩
  let 𝒰 : Ultrafilter I := Ultrafilter.of ℱ
  exact ⟨𝒰, fun U hU ↦ Ultrafilter.of_le ℱ (hbasis.mem_of_mem hU)⟩

/-- Any entourage `V ∈ 𝓤 X` whose relational square `V ○ V` is contained in `U` satisfies
`V ⊆ U`. -/
theorem subset_of_comp_subset {X : Type*} [UniformSpace X] {V U : Set (X × X)}
    (hV : V ∈ 𝓤 X) (hcomp : V ○ V ⊆ U) : V ⊆ U :=
  fun ⟨_, _⟩ hab ↦ hcomp (SetRel.prodMk_mem_comp hab (refl_mem_uniformity hV))

private lemma comp_subset_of_comp_comp_subset {X : Type*} [UniformSpace X] {V U : Set (X × X)}
    (hV : V ∈ 𝓤 X) (hcomp : (V ○ V) ○ V ⊆ U) : V ○ V ⊆ U :=
  fun ⟨_, _⟩ hab ↦ hcomp (SetRel.prodMk_mem_comp hab (refl_mem_uniformity hV))

private lemma subset_of_comp_comp_subset {X : Type*} [UniformSpace X] {V U : Set (X × X)}
    (hV : V ∈ 𝓤 X) (hcomp : (V ○ V) ○ V ⊆ U) : V ⊆ U :=
  subset_of_comp_subset hV (comp_subset_of_comp_comp_subset hV hcomp)

/-- Concatenation `chainAppend p c₁ c₂` preserves membership in a set `S` on `{0, ..., p + q}`
whenever `c₁` lies in `S` on `{0, ..., p}`, `c₂` lies in `S` on `{0, ..., q}`, and
`c₁ p = c₂ 0`. -/
theorem chainAppend_mem_of_le {X : Type*} {p q : ℕ} {c₁ c₂ : ℕ → X} {S : Set X}
    (hjoin : c₁ p = c₂ 0) (hc₁ : ∀ i ≤ p, c₁ i ∈ S) (hc₂ : ∀ i ≤ q, c₂ i ∈ S) :
    ∀ i ≤ p + q, chainAppend p c₁ c₂ i ∈ S := fun i hi ↦ by
  by_cases hip : i ≤ p
  · rw [chainAppend_of_le hjoin hip]
    exact hc₁ i hip
  · have heq : i = p + (i - p) := by omega
    rw [heq, chainAppend_add]
    exact hc₂ (i - p) (by omega)

/-- Replacing the terminal vertex of a closed `E₁`-chain at `a` in `chainRecurrentSet f` by a
nearby point `b ∈ chainRecurrentSet f` with `(a, b) ∈ E₁` and `E₁ ○ E₁ ⊆ D` yields a `D`-chain
from `a` to `b` inside `chainRecurrentSet f`. -/
theorem chain_replace_right {X : Type*} [UniformSpace X] {f : X → X}
    {D E₁ : Set (X × X)} (hE₁ : E₁ ∈ 𝓤 X) (hcomp : E₁ ○ E₁ ⊆ D) {n : ℕ} {c : ℕ → X} {a b : X}
    (hn : 0 < n) (hc0 : c 0 = a) (hcn : c n = a) (haCR : ∀ i ≤ n, c i ∈ chainRecurrentSet f)
    (hbCR : b ∈ chainRecurrentSet f) (hc : IsUniformChain f E₁ n c) (hab : (a, b) ∈ E₁) :
    ∃ d : ℕ → X, d 0 = a ∧ d n = b ∧ (∀ i ≤ n, d i ∈ chainRecurrentSet f) ∧
      IsUniformChain f D n d := by
  classical
  have hE₁_sub : E₁ ⊆ D := subset_of_comp_subset hE₁ hcomp
  let d : ℕ → X := fun i ↦ if i = n then b else c i
  refine ⟨d, by simp only [d, hn.ne, ↓reduceIte, hc0], by simp only [d, ↓reduceIte], fun i hi ↦ ?_,
    isUniformChain_iff.mpr fun i hi ↦ ?_⟩
  · by_cases hin : i = n <;> simp only [d, hin, ↓reduceIte]
    exacts [hbCR, haCR i hi]
  · have hin : i ≠ n := ne_of_lt hi
    simp only [d, hin, ↓reduceIte]
    by_cases hi1 : i + 1 = n <;> simp only [hi1, ↓reduceIte]
    · have h1 : (f (c i), a) ∈ E₁ := by simpa only [hi1, hcn] using isUniformChain_iff.mp hc i hi
      exact hcomp (SetRel.prodMk_mem_comp h1 hab)
    · exact hE₁_sub (isUniformChain_iff.mp hc i hi)

private lemma exists_fin_discretization {X : Type*} [UniformSpace X] [CompactSpace X]
    {f : X → X} (hf : Continuous f) {E₁ E₂ : Set (X × X)} (hE₁ : E₁ ∈ 𝓤 X) (hE₂ : E₂ ∈ 𝓤 X) :
    ∃ D ∈ 𝓤 X, ∀ x : ℕ → X, ∃ (s : ℕ) (p : Fin (s + 1) → X) (idx : ℕ → Fin (s + 1)),
      (∀ i : ℕ, (x i, p (idx i)) ∈ E₁) ∧
      (∀ i : ℕ, (f (x i), x (i + 1)) ∈ D → (f (p (idx i)), p (idx (i + 1))) ∈ E₂) := by
  obtain ⟨E₃, hE₃, hE₃_symm, hE₃_comp⟩ := comp_comp_symm_mem_uniformity_sets hE₂
  let E₁' : SetRel X X := SetRel.symmetrize E₁
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  let D : SetRel X X := (E₃ ∩ E₁') ∩ (Prod.map f f ⁻¹' E₃)
  have hD : D ∈ 𝓤 X :=
    Filter.inter_mem (Filter.inter_mem hE₃ (symmetrize_mem_uniformity hE₁)) (huc hE₃)
  have hD_symm : D.IsSymm := inferInstance
  refine ⟨D, hD, fun x ↦ ?_⟩
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun a : X ↦ SetRel.ball D a)
    (fun a ↦ SetRel.ball_mem_nhds a hD)
  let L : List X := x 0 :: t.toList
  have hcov : ∀ i : ℕ, ∃ r : Fin (t.toList.length + 1), (L.get r, x i) ∈ D := fun i ↦ by
    have hmem : x i ∈ ⋃ a ∈ t, SetRel.ball D a := by rw [ht]; trivial
    obtain ⟨a, hat, hxa⟩ := Set.mem_iUnion₂.mp hmem
    obtain ⟨r, hr⟩ := List.mem_iff_get.mp (List.mem_cons_of_mem _ (Finset.mem_toList.mpr hat))
    exact ⟨r, hr.symm ▸ SetRel.symm D (SetRel.mem_ball.mp hxa)⟩
  choose idx hidx using hcov
  exact ⟨t.toList.length, L.get, idx,
    fun i ↦ SetRel.symmetrize_subset_self (SetRel.symm D (hidx i)).1.2,
    fun i hstep ↦ hE₃_comp (SetRel.prodMk_mem_comp
      (SetRel.prodMk_mem_comp (hidx i).2 hstep.1.1) (SetRel.symm D (hidx (i + 1))).1.1)⟩

/-- Every entourage `D ∈ 𝓤 X` contains an open symmetric entourage `D₀ ∈ 𝓤 X`. -/
theorem exists_isOpen_isSymm_mem_uniformity_subset {X : Type*} [UniformSpace X]
    {D : Set (X × X)} (hD : D ∈ 𝓤 X) :
    ∃ D₀ ∈ 𝓤 X, IsOpen D₀ ∧ SetRel.IsSymm D₀ ∧ D₀ ⊆ D := by
  let S : SetRel X X := SetRel.symmetrize D
  have hS : S ∈ 𝓤 X := symmetrize_mem_uniformity hD
  have hS_symm : S.IsSymm := inferInstance
  let D₀ : Set (X × X) := interior S
  have hD₀_symm : SetRel.IsSymm D₀ := ⟨fun {a b} hab ↦ by
    have hswap : Prod.swap '' D₀ ⊆ S := by
      rintro ⟨u, v⟩ ⟨⟨p, q⟩, hpq, h_eq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
      exact SetRel.symm S (interior_subset hpq)
    exact interior_maximal hswap ((Homeomorph.prodComm X X).isOpenMap D₀ isOpen_interior)
      ⟨(a, b), hab, rfl⟩⟩
  exact ⟨D₀, interior_mem_uniformity hS, isOpen_interior, hD₀_symm,
    interior_subset.trans SetRel.symmetrize_subset_self⟩

end UniformityAndChainHelpers

/-! ### 2. Closed-Chain Approximation in `chainRecurrentSet f` -/

section ClosedChainApproximation

variable {X : Type*} [UniformSpace X] [CompactSpace X]

/-- On a compact uniform space, for every continuous self-map `f : X → X` and every entourage
`E ∈ 𝓤 X`, there exists an entourage `D ∈ 𝓤 X` such that every positive-length closed `D`-chain `x`
(`x n = x 0`) can be uniformly `E`-approximated on `{0, ..., n}` by a closed `E`-chain `y` (`y n =
y 0`) whose vertices all lie in `chainRecurrentSet f`. -/
theorem exists_entourage_closedChain_approx_in_chainRecurrentSet {f : X → X} (hf : Continuous f)
    {E : Set (X × X)} (hE : E ∈ 𝓤 X) :
    ∃ D ∈ 𝓤 X, ∀ (n : ℕ) (x : ℕ → X), 0 < n → x n = x 0 → IsUniformChain f D n x →
      ∃ y : ℕ → X, (∀ i ≤ n, y i ∈ chainRecurrentSet f) ∧ y n = y 0 ∧
        IsUniformChain f E n y ∧ ∀ i ≤ n, (x i, y i) ∈ E := by
  classical
  by_contra hnot
  push Not at hnot
  let I := {D : Set (X × X) // D ∈ 𝓤 X}
  choose n_D x_D hn hloop hchain hno using fun D : I ↦ hnot D.1 D.2
  obtain ⟨𝒰, h𝒰_sub⟩ := exists_ultrafilter_uniformity X
  let C : Set X := {z : X | ∀ W ∈ 𝓤 X, {D : I | ∃ j ≤ n_D D, (z, x_D D j) ∈ W} ∈ 𝒰}
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  have hC_CR : ∀ z ∈ C, z ∈ chainRecurrentSet f := by
    intro z hz
    rw [mem_chainRecurrentSet_iff, isChainRecurrentPt_iff_forall_isUniformChainFromTo]
    intro G hG
    obtain ⟨G₁, hG₁, hG₁_symm, hG₁_comp⟩ := comp_comp_symm_mem_uniformity_sets hG
    let G₂ : SetRel X X := G₁ ∩ (Prod.map f f ⁻¹' G₁)
    have hG₂ : G₂ ∈ 𝓤 X := Filter.inter_mem hG₁ (huc hG₁)
    have hG₂_symm : G₂.IsSymm := inferInstance
    obtain ⟨D, ⟨j, hj_le, hzxj⟩, hDG₁⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (hz G₂ hG₂) (h𝒰_sub G₁ hG₁))
    let m : ℕ := n_D D
    let q : ℕ → X := fun k ↦ x_D D (k % m)
    have hq_po : IsUniformPseudoOrbit f D.1 q :=
      (hchain D).periodicPseudoOrbit (hn D) (hloop D)
    have hqj : q j = x_D D j := by
      rcases lt_or_eq_of_le hj_le with hlt | rfl
      · simp [q, m, Nat.mod_eq_of_lt hlt]
      · simp [q, m, (hloop D).symm]
    let r : ℕ → X := fun i ↦ q (j + i)
    have hr0 : r 0 = x_D D j := by simpa [r] using hqj
    have hrm : r m = x_D D j := by simpa [r, q, Nat.add_mod_right] using hqj
    let c : ℕ → X := fun i ↦ if i = 0 ∨ i = m then z else r i
    have hcr : ∀ i : ℕ, (c i, r i) ∈ G₂ := fun i ↦ by
      by_cases hi : i = 0 ∨ i = m
      · rcases hi with rfl | rfl
        · simpa only [c, true_or, ↓reduceIte, hr0] using hzxj
        · simpa only [c, or_true, ↓reduceIte, hrm] using hzxj
      · simpa only [c, hi, ↓reduceIte] using refl_mem_uniformity hG₂
    refine isUniformChainFromTo_iff.mpr ⟨m, c, hn D, by simp [c], by simp [c],
      isUniformChain_iff.mpr fun i _ ↦ ?_⟩
    have h2 : (f (r i), r (i + 1)) ∈ G₁ := by
      simpa only [r, Nat.add_assoc] using hDG₁ (isUniformPseudoOrbit_iff.mp hq_po (j + i))
    exact hG₁_comp (SetRel.prodMk_mem_comp
      (SetRel.prodMk_mem_comp (hcr i).2 h2) (SetRel.symm G₂ (hcr (i + 1))).1)
  have hcover : ∀ W ∈ 𝓤 X, {D : I | ∀ j ≤ n_D D, ∃ y ∈ C, (x_D D j, y) ∈ W} ∈ 𝒰 := by
    intro W hW
    by_contra hnot_mem
    let S : Set I := {D : I | ∃ j ≤ n_D D, ∀ y ∈ C, (x_D D j, y) ∉ W}
    have hS : S ∈ 𝒰 := by
      refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hnot_mem) fun D hD ↦ ?_
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hD; push Not at hD; exact hD
    have hsel : ∀ D : I, ∃ j ≤ n_D D, D ∈ S → ∀ y ∈ C, (x_D D j, y) ∉ W := fun D ↦ by
      by_cases hDS : D ∈ S
      · obtain ⟨j, hj, hbad⟩ := hDS; exact ⟨j, hj, fun _ ↦ hbad⟩
      · exact ⟨0, Nat.zero_le _, fun h ↦ (hDS h).elim⟩
    choose j_sel hj_le hj_bad using hsel
    let p : I → X := fun D ↦ x_D D (j_sel D)
    obtain ⟨z, _, hz_lim⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map p) (by simp)
    have h_tendsto : Tendsto p (𝒰 : Filter I) (𝓝 z) := hz_lim
    have hzC : z ∈ C := fun V hV ↦ by
      let V' : SetRel X X := SetRel.symmetrize V
      have hV' : V' ∈ 𝓤 X := symmetrize_mem_uniformity hV
      have hV'_symm : V'.IsSymm := inferInstance
      refine Filter.mem_of_superset (h_tendsto.eventually (SetRel.ball_mem_nhds z hV')) fun D hD ↦
        ⟨j_sel D, hj_le D, SetRel.symmetrize_subset_self (SetRel.symm V' hD)⟩
    obtain ⟨D, hDW, hDS⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem (h_tendsto.eventually (SetRel.ball_mem_nhds z hW)) hS)
    exact hj_bad D hDS z hzC hDW
  obtain ⟨E₁, hE₁, hE₁_symm, hE₁_comp⟩ := comp_comp_symm_mem_uniformity_sets hE
  have hE₁_sub : E₁ ⊆ E := subset_of_comp_comp_subset hE₁ hE₁_comp
  let W : SetRel X X := E₁ ∩ (Prod.map f f ⁻¹' E₁)
  have hW : W ∈ 𝓤 X := Filter.inter_mem hE₁ (huc hE₁)
  have hW_symm : W.IsSymm := inferInstance
  obtain ⟨D, hDW, hDE₁⟩ :=
    Filter.nonempty_of_mem (Filter.inter_mem (hcover W hW) (h𝒰_sub E₁ hE₁))
  let m : ℕ := n_D D
  have hy_ex : ∀ j : ℕ, ∃ y : X, j ≤ m → y ∈ C ∧ (x_D D j, y) ∈ W := fun j ↦ by
    by_cases hj : j ≤ m
    · obtain ⟨y, hyC, hxy⟩ := hDW j hj; exact ⟨y, fun _ ↦ ⟨hyC, hxy⟩⟩
    · obtain ⟨y₀, hy₀C, _⟩ := hDW 0 (Nat.zero_le _); exact ⟨y₀, fun h ↦ (hj h).elim⟩
  choose y_raw hy_raw using hy_ex
  let y : ℕ → X := fun i ↦ if i = m then y_raw 0 else y_raw i
  have hm_pos : 0 < m := hn D
  have hyn : y m = y 0 := by simp only [y, hm_pos.ne, ↓reduceIte]
  have hy_W : ∀ i ≤ m, y i ∈ C ∧ (x_D D i, y i) ∈ W := fun i hi ↦ by
    by_cases him : i = m
    · rw [him, hloop D]; simpa only [y, ↓reduceIte] using hy_raw 0 (Nat.zero_le _)
    · simpa only [y, him, ↓reduceIte] using hy_raw i hi
  have hy_CR : ∀ i ≤ m, y i ∈ chainRecurrentSet f := fun i hi ↦ hC_CR (y i) (hy_W i hi).1
  have hy_chain : IsUniformChain f E m y := isUniformChain_iff.mpr fun i hi ↦
    hE₁_comp (SetRel.prodMk_mem_comp
      (SetRel.prodMk_mem_comp (SetRel.symm W (hy_W i (Nat.le_of_lt hi)).2).2
        (hDE₁ (isUniformChain_iff.mp (hchain D) i hi)))
      (hy_W (i + 1) hi).2.1)
  obtain ⟨i, hi_le, hbad⟩ := hno D y hy_CR hyn hy_chain
  exact hbad (hE₁_sub (hy_W i hi_le).2.1)

/-- Internal chain-recurrence theorem on compact uniform spaces: for every continuous self-map
`f : X → X`, every chain-recurrent point `x ∈ chainRecurrentSet f`, and every entourage `E ∈ 𝓤 X`,
there exists a positive-length closed `E`-chain from `x` to `x` whose vertices all lie in
`chainRecurrentSet f`. -/
theorem exists_closedChain_in_chainRecurrentSet {f : X → X} (hf : Continuous f)
    {x : X} (hx : x ∈ chainRecurrentSet f) {E : Set (X × X)} (hE : E ∈ 𝓤 X) :
    IsUniformChainInFromTo f E (chainRecurrentSet f) x x := by
  classical
  obtain ⟨E₁, hE₁, hE₁_symm, hE₁_comp⟩ := comp_comp_symm_mem_uniformity_sets hE
  let E₂ : SetRel X X := E₁ ∩ (Prod.map f f ⁻¹' E₁)
  have hE₂ : E₂ ∈ 𝓤 X :=
    Filter.inter_mem hE₁ ((CompactSpace.uniformContinuous_of_continuous hf) hE₁)
  have hE₂_symm : E₂.IsSymm := inferInstance
  obtain ⟨D, hD, hD_approx⟩ := exists_entourage_closedChain_approx_in_chainRecurrentSet hf hE₂
  obtain ⟨n, c, hn, hc0, hcn, hc⟩ := isUniformChainFromTo_iff.mp
    (isChainRecurrentPt_iff_forall_isUniformChainFromTo.mp (mem_chainRecurrentSet_iff.mp hx) D hD)
  obtain ⟨y, hyCR, _, hy_chain, hy_approx⟩ := hD_approx n c hn (hcn.trans hc0.symm) hc
  let z : ℕ → X := fun i ↦ if i = 0 ∨ i = n then x else y i
  have hzy : ∀ i ≤ n, (z i, y i) ∈ E₂ := fun i _ ↦ by
    by_cases hbd : i = 0 ∨ i = n
    · rcases hbd with hi0 | hin
      · rw [hi0]; simpa only [z, true_or, ↓reduceIte, ← hc0] using hy_approx 0 (Nat.zero_le n)
      · rw [hin]; simpa only [z, or_true, ↓reduceIte, ← hcn] using hy_approx n le_rfl
    · simpa only [z, hbd, ↓reduceIte] using refl_mem_uniformity hE₂
  refine isUniformChainInFromTo_iff.mpr ⟨n, z, hn, by simp [z], by simp [z], fun i hi ↦ ?_,
    isUniformChain_iff.mpr fun i hi ↦ ?_⟩
  · by_cases hbd : i = 0 ∨ i = n <;> simp only [z, hbd, ↓reduceIte]
    exacts [hx, hyCR i hi]
  · exact hE₁_comp (SetRel.prodMk_mem_comp
      (SetRel.prodMk_mem_comp (hzy i (Nat.le_of_lt hi)).2 (isUniformChain_iff.mp hy_chain i hi).1)
      (SetRel.symm E₂ (hzy (i + 1) hi)).1)

end ClosedChainApproximation

/-! ### 3. Thick and Eventual Pseudo-Orbit Approximation in `chainRecurrentSet f` -/

section PseudoOrbitApproximation

variable {X : Type*} [UniformSpace X] [CompactSpace X]

/-- On a compact uniform space, for every continuous self-map `f : X → X` and every entourage
`E ∈ 𝓤 X`, there exists an entourage `D ∈ 𝓤 X` such that for every thick set `T ⊆ ℕ` and every
`D`-pseudo-orbit `x` on `T`, there exist a thick subset `T' ⊆ T` and an `E`-pseudo-orbit `y` on `T'`
with all terms in `chainRecurrentSet f` satisfying `(x i, y i) ∈ E` for every `i ∈ T'`. -/
theorem exists_entourage_thick_pseudoOrbit_approx_in_chainRecurrentSet {f : X → X}
    (hf : Continuous f) {E : Set (X × X)} (hE : E ∈ 𝓤 X) :
    ∃ D ∈ 𝓤 X, ∀ {T : Set ℕ}, T.IsThick → ∀ x : ℕ → X, IsUniformPseudoOrbitOn f D T x →
      ∃ T' ⊆ T, T'.IsThick ∧ ∃ y : ℕ → X, (∀ i : ℕ, y i ∈ chainRecurrentSet f) ∧
        IsUniformPseudoOrbitOn f E T' y ∧ ∀ i ∈ T', (x i, y i) ∈ E := by
  classical
  obtain ⟨E₁, hE₁, hE₁_symm, hE₁_comp⟩ := comp_symm_mem_uniformity_sets hE
  have hE₁_sub : E₁ ⊆ E := subset_of_comp_subset hE₁ hE₁_comp
  obtain ⟨E₂, hE₂, hE₂_approx⟩ :=
    exists_entourage_closedChain_approx_in_chainRecurrentSet hf hE₁
  obtain ⟨D, hD, hdisc⟩ := exists_fin_discretization hf hE₁ hE₂
  refine ⟨D, hD, fun {T} hT x hx ↦ ?_⟩
  obtain ⟨s, p, idx, hxp, hstep⟩ := hdisc x
  have hstep_T : ∀ i ∈ T, (f (p (idx i)), p (idx (i + 1))) ∈ E₂ :=
    fun i hi ↦ hstep i (isUniformPseudoOrbitOn_iff.mp hx i hi)
  have hblock : ∀ (k M : ℕ), ∃ α β : ℕ,
      M ≤ α ∧ α + (k + 2) ≤ β ∧ Set.Icc α β ⊆ T ∧ idx α = idx β := by
    intro k M
    let d : ℕ := k + 2
    obtain ⟨a₀, ha₀⟩ := Set.isThick_iff.mp hT (M + (d * (s + 1) + 1))
    let a : ℕ := a₀ + M
    have ha_mem : ∀ j ≤ d * (s + 1), a + j ∈ T := fun j hj ↦ by
      rw [show a + j = a₀ + (M + j) by omega]
      exact ha₀ (M + j) (by omega)
    have hcard : Fintype.card (Fin (s + 1)) < Fintype.card (Fin (s + 2)) := by simp
    obtain ⟨r₁, r₂, hne, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun r : Fin (s + 2) ↦ idx (a + r.1 * d)) hcard
    let u : ℕ := min r₁.1 r₂.1
    let v : ℕ := max r₁.1 r₂.1
    have huv_lt : u < v := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · simp [u, v, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
      · simp [u, v, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
    have hv_le : v ≤ s + 1 := max_le (Nat.le_of_lt_succ r₁.2) (Nat.le_of_lt_succ r₂.2)
    have hidx_eq : idx (a + u * d) = idx (a + v * d) := by
      rcases le_total r₁.1 r₂.1 with hle | hle
      · simpa [u, v, min_eq_left hle, max_eq_right hle] using heq
      · simpa [u, v, min_eq_right hle, max_eq_left hle] using heq.symm
    refine ⟨a + u * d, a + v * d, by omega, ?_, ?_, hidx_eq⟩
    · have hmul : (u + 1) * d ≤ v * d := Nat.mul_le_mul_right d huv_lt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · rintro m ⟨hm1, hm2⟩
      have hvd : v * d ≤ d * (s + 1) := by
        rw [Nat.mul_comm d (s + 1)]
        exact Nat.mul_le_mul_right d hv_le
      rw [show m = a + (m - a) by omega]
      exact ha_mem (m - a) (by omega)
  choose step_α step_β hstep_lo hstep_len hstep_sub hstep_eq using hblock
  let pair : ℕ → ℕ × ℕ := fun k ↦
    Nat.rec (step_α 0 0, step_β 0 0) (fun k' prev ↦ (step_α (k' + 1) (prev.2 + 2),
      step_β (k' + 1) (prev.2 + 2))) k
  let α : ℕ → ℕ := fun k ↦ (pair k).1
  let β : ℕ → ℕ := fun k ↦ (pair k).2
  have hlen : ∀ k : ℕ, α k + (k + 2) ≤ β k := fun k ↦ by cases k <;> exact hstep_len _ _
  have hsub_T : ∀ k : ℕ, Set.Icc (α k) (β k) ⊆ T := fun k ↦ by cases k <;> exact hstep_sub _ _
  have hidx_loop : ∀ k : ℕ, idx (α k) = idx (β k) := fun k ↦ by cases k <;> exact hstep_eq _ _
  have hgap : ∀ k : ℕ, β k + 2 ≤ α (k + 1) := fun k ↦ hstep_lo (k + 1) (β k + 2)
  have hlt_cross : ∀ {k₁ k₂ : ℕ}, k₁ < k₂ → β k₁ < α k₂ := by
    intro k₁ k₂ hlt
    induction k₂, hlt using Nat.le_induction with
    | base => rw [Nat.succ_eq_add_one]; have := hgap k₁; omega
    | succ m _ ih => have := hlen m; have := hgap m; omega
  have huniq : ∀ {k₁ k₂ i : ℕ}, i ∈ Set.Icc (α k₁) (β k₁) →
      i ∈ Set.Icc (α k₂) (β k₂) → k₁ = k₂ := by
    rintro k₁ k₂ i ⟨hi₁1, hi₁2⟩ ⟨hi₂1, hi₂2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hlt_cross hlt; omega
    · have := hlt_cross hgt; omega
  have hchain_ex : ∀ k : ℕ, ∃ y_k : ℕ → X,
      (∀ j ≤ β k - α k, y_k j ∈ chainRecurrentSet f) ∧
      IsUniformChain f E₁ (β k - α k) y_k ∧
      ∀ j ≤ β k - α k, (p (idx (α k + j)), y_k j) ∈ E₁ := fun k ↦ by
    let n_k : ℕ := β k - α k
    have hn_k : 0 < n_k := by have := hlen k; omega
    let c_k : ℕ → X := fun j ↦ p (idx (α k + j))
    have hc_loop : c_k n_k = c_k 0 := by
      dsimp only [c_k, n_k]
      rw [show α k + (β k - α k) = β k by have := hlen k; omega, add_zero, hidx_loop k]
    have hc_chain : IsUniformChain f E₂ n_k c_k := isUniformChain_iff.mpr fun j hj ↦ by
      simpa only [c_k, Nat.add_assoc] using hstep_T (α k + j) (hsub_T k ⟨by omega, by omega⟩)
    obtain ⟨y_k, hy_CR, _, hy_ch, hy_ap⟩ := hE₂_approx n_k c_k hn_k hc_loop hc_chain
    exact ⟨y_k, hy_CR, hy_ch, hy_ap⟩
  choose y_seq hy_CR hy_ch hy_ap using hchain_ex
  let q : X := y_seq 0 0
  have hq_CR : q ∈ chainRecurrentSet f := hy_CR 0 0 (Nat.zero_le _)
  let y : ℕ → X := fun i ↦
    if h : ∃ k : ℕ, i ∈ Set.Icc (α k) (β k) then
      y_seq (Classical.choose h) (i - α (Classical.choose h))
    else q
  have hy_eval : ∀ (k i : ℕ), i ∈ Set.Icc (α k) (β k) → y i = y_seq k (i - α k) := by
    intro k i hi
    have hex : ∃ k' : ℕ, i ∈ Set.Icc (α k') (β k') := ⟨k, hi⟩
    have hk_eq : Classical.choose hex = k := huniq (Classical.choose_spec hex) hi
    simp only [y, hex, ↓reduceDIte, hk_eq]
  let T' : Set ℕ := ⋃ k : ℕ, Set.Icc (α k) (β k - 1)
  have hT'_sub : T' ⊆ T := fun i hi ↦ by
    obtain ⟨k, hk1, hk2⟩ := Set.mem_iUnion.mp hi; exact hsub_T k ⟨hk1, by omega⟩
  have hT'_thick : T'.IsThick := Set.isThick_iff.mpr fun m ↦
    ⟨α m, fun j hj ↦ Set.mem_iUnion.mpr ⟨m, ⟨by omega, by have := hlen m; omega⟩⟩⟩
  refine ⟨T', hT'_sub, hT'_thick, y, fun i ↦ ?_, isUniformPseudoOrbitOn_iff.mpr fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · by_cases hex : ∃ k : ℕ, i ∈ Set.Icc (α k) (β k)
    · obtain ⟨k, hk1, hk2⟩ := hex
      rw [hy_eval k i ⟨hk1, hk2⟩]; exact hy_CR k (i - α k) (by omega)
    · simp only [y, hex, ↓reduceDIte]; exact hq_CR
  · obtain ⟨k, hk1, hk2⟩ := Set.mem_iUnion.mp hi
    have hlen_k := hlen k
    have hi0 : i ∈ Set.Icc (α k) (β k) := ⟨hk1, by omega⟩
    have hi1 : i + 1 ∈ Set.Icc (α k) (β k) := ⟨by omega, by omega⟩
    rw [hy_eval k i hi0, hy_eval k (i + 1) hi1, show i + 1 - α k = i - α k + 1 by omega]
    exact hE₁_sub (isUniformChain_iff.mp (hy_ch k) (i - α k) (by omega))
  · obtain ⟨k, hk1, hk2⟩ := Set.mem_iUnion.mp hi
    rw [hy_eval k i ⟨hk1, by omega⟩]
    have h2 : (p (idx i), y_seq k (i - α k)) ∈ E₁ := by
      simpa only [show α k + (i - α k) = i by omega] using hy_ap k (i - α k) (by omega)
    exact hE₁_comp (SetRel.prodMk_mem_comp (hxp i) h2)

/-- Uniform-continuity hypothesis specialization of
`exists_entourage_thick_pseudoOrbit_approx_in_chainRecurrentSet` on a compact uniform space. -/
theorem exists_entourage_thick_approx_in_chainRecurrentSet_of_uniformContinuous
    {f : X → X} (hf : UniformContinuous f) {E : Set (X × X)} (hE : E ∈ 𝓤 X) :
    ∃ D ∈ 𝓤 X, ∀ {T : Set ℕ}, T.IsThick → ∀ x : ℕ → X, IsUniformPseudoOrbitOn f D T x →
      ∃ T' ⊆ T, T'.IsThick ∧ ∃ y : ℕ → X, (∀ i : ℕ, y i ∈ chainRecurrentSet f) ∧
        IsUniformPseudoOrbitOn f E T' y ∧ ∀ i ∈ T', (x i, y i) ∈ E :=
  exists_entourage_thick_pseudoOrbit_approx_in_chainRecurrentSet hf.continuous hE

/-- On a compact uniform space, for every continuous self-map `f : X → X` and every entourage
`E ∈ 𝓤 X`, there exists an entourage `D ∈ 𝓤 X` such that every global `D`-pseudo-orbit `x` admits
a global `E`-pseudo-orbit `y` with all terms in `chainRecurrentSet f` and a positive index `N > 0`
satisfying `(x i, y i) ∈ E` for every `i ≥ N`. -/
theorem exists_entourage_eventually_pseudoOrbit_approx_in_chainRecurrentSet {f : X → X}
    (hf : Continuous f) {E : Set (X × X)} (hE : E ∈ 𝓤 X) :
    ∃ D ∈ 𝓤 X, ∀ x : ℕ → X, IsUniformPseudoOrbit f D x →
      ∃ (y : ℕ → X) (N : ℕ), 0 < N ∧ (∀ i : ℕ, y i ∈ chainRecurrentSet f) ∧
        IsUniformPseudoOrbit f E y ∧ ∀ i ≥ N, (x i, y i) ∈ E := by
  classical
  obtain ⟨E₁, hE₁, hE₁_symm, hE₁_comp3⟩ := comp_comp_symm_mem_uniformity_sets hE
  have hE₁_comp2 : E₁ ○ E₁ ⊆ E := comp_subset_of_comp_comp_subset hE₁ hE₁_comp3
  have hE₁_sub : E₁ ⊆ E := subset_of_comp_comp_subset hE₁ hE₁_comp3
  obtain ⟨E₂, hE₂, hE₂_approx⟩ :=
    exists_entourage_closedChain_approx_in_chainRecurrentSet hf hE₁
  obtain ⟨D, hD, hdisc⟩ := exists_fin_discretization hf hE₁ hE₂
  refine ⟨D, hD, fun x hx ↦ ?_⟩
  obtain ⟨s, p, idx, hxp, hstep⟩ := hdisc x
  have hstep_all : ∀ i : ℕ, (f (p (idx i)), p (idx (i + 1))) ∈ E₂ :=
    fun i ↦ hstep i (isUniformPseudoOrbit_iff.mp hx i)
  obtain ⟨r₀, hr₀_inf⟩ := Finite.exists_infinite_fiber (fun m : ℕ ↦ idx (m + 1))
  let S : Set ℕ := (fun m : ℕ ↦ idx (m + 1)) ⁻¹' {r₀}
  have hS_inf : S.Infinite := Set.infinite_coe_iff.mp hr₀_inf
  let m_seq : ℕ → ℕ := fun k ↦
    Nat.rec hS_inf.nonempty.choose (fun _ prev ↦ (hS_inf.exists_gt prev).choose) k
  have hm_mem : ∀ k : ℕ, m_seq k ∈ S := fun k ↦ by
    cases k with
    | zero => exact hS_inf.nonempty.choose_spec
    | succ k' => exact (hS_inf.exists_gt (m_seq k')).choose_spec.1
  have hm_lt : ∀ k : ℕ, m_seq k < m_seq (k + 1) :=
    fun k ↦ (hS_inf.exists_gt (m_seq k)).choose_spec.2
  let a : ℕ → ℕ := fun k ↦ m_seq k + 1
  have ha0_pos : 0 < a 0 := Nat.succ_pos _
  have ha_lt : ∀ k : ℕ, a k < a (k + 1) := fun k ↦ Nat.add_lt_add_right (hm_lt k) 1
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ ha_lt
  have ha_idx : ∀ k : ℕ, idx (a k) = r₀ := fun k ↦ hm_mem k
  have ha_unbdd : ∀ i : ℕ, a 0 ≤ i → ∃ k : ℕ, i ∈ Set.Ico (a k) (a (k + 1)) := by
    intro i hi
    have hex : ∃ k : ℕ, i < a k := ⟨i + 1, lt_of_lt_of_le (Nat.lt_succ_self i) (ha_mono.id_le _)⟩
    let k₁ : ℕ := Nat.find hex
    have hk₁_spec : i < a k₁ := Nat.find_spec hex
    have hk₁_pos : 0 < k₁ := by
      by_contra hk0; rw [show k₁ = 0 by omega] at hk₁_spec; omega
    have hnot : ¬ (i < a (k₁ - 1)) := Nat.find_min hex (by omega)
    exact ⟨k₁ - 1, by omega, by simpa [show k₁ - 1 + 1 = k₁ by omega] using hk₁_spec⟩
  have ha_uniq : ∀ {k₁ k₂ i : ℕ}, i ∈ Set.Ico (a k₁) (a (k₁ + 1)) →
      i ∈ Set.Ico (a k₂) (a (k₂ + 1)) → k₁ = k₂ := by
    rintro k₁ k₂ i ⟨hi₁1, hi₁2⟩ ⟨hi₂1, hi₂2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : a (k₁ + 1) ≤ a k₂ := ha_mono.monotone hlt; omega
    · have : a (k₂ + 1) ≤ a k₁ := ha_mono.monotone hgt; omega
  let L : ℕ → ℕ := fun k ↦ a (k + 1) - a k
  have hL_pos : ∀ k : ℕ, 0 < L k := fun k ↦ by have := ha_lt k; dsimp [L]; omega
  have hchain_ex : ∀ k : ℕ, ∃ y_k : ℕ → X,
      (∀ j ≤ L k, y_k j ∈ chainRecurrentSet f) ∧ y_k (L k) = y_k 0 ∧
      IsUniformChain f E₁ (L k) y_k ∧ ∀ j ≤ L k, (p (idx (a k + j)), y_k j) ∈ E₁ := fun k ↦ by
    let c_k : ℕ → X := fun j ↦ p (idx (a k + j))
    have hc_loop : c_k (L k) = c_k 0 := by
      dsimp only [c_k, L]
      rw [show a k + (a (k + 1) - a k) = a (k + 1) by have := ha_lt k; omega,
        add_zero, ha_idx (k + 1), ha_idx k]
    have hc_chain : IsUniformChain f E₂ (L k) c_k := isUniformChain_iff.mpr fun j _ ↦ by
      simpa only [c_k, Nat.add_assoc] using hstep_all (a k + j)
    exact hE₂_approx (L k) c_k (hL_pos k) hc_loop hc_chain
  choose y_seq hy_CR hy_loop hy_ch hy_ap using hchain_ex
  let L₀ : ℕ := L 0
  have hL₀_pos : 0 < L₀ := hL_pos 0
  let shift : ℕ := L₀ - a 0 % L₀
  let w : ℕ → X := fun j ↦ y_seq 0 ((j + shift) % L₀)
  have hw_po : IsUniformPseudoOrbit f E₁ w := by
    have hper := (hy_ch 0).periodicPseudoOrbit hL₀_pos (hy_loop 0)
    refine isUniformPseudoOrbit_iff.mpr fun j ↦ ?_
    simpa only [w, show j + 1 + shift = j + shift + 1 by omega] using
      isUniformPseudoOrbit_iff.mp hper (j + shift)
  have hw_a0 : w (a 0) = y_seq 0 0 := by
    dsimp only [w, shift]
    have hmod_lt : a 0 % L₀ < L₀ := Nat.mod_lt (a 0) hL₀_pos
    have hdiv := Nat.div_add_mod (a 0) L₀
    rw [show a 0 + (L₀ - a 0 % L₀) = L₀ * (a 0 / L₀ + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.mul_mod_right]
  let y : ℕ → X := fun i ↦
    if hi : a 0 ≤ i then
      y_seq (Classical.choose (ha_unbdd i hi)) (i - a (Classical.choose (ha_unbdd i hi)))
    else w i
  have hy_ge : ∀ (k i : ℕ), i ∈ Set.Ico (a k) (a (k + 1)) → y i = y_seq k (i - a k) := by
    intro k i hi
    have hi0 : a 0 ≤ i := (ha_mono.monotone (Nat.zero_le k)).trans hi.1
    have hk_eq : Classical.choose (ha_unbdd i hi0) = k :=
      ha_uniq (Classical.choose_spec (ha_unbdd i hi0)) hi
    simp only [y, hi0, ↓reduceDIte, hk_eq]
  refine ⟨y, a 0, ha0_pos, fun i ↦ ?_, isUniformPseudoOrbit_iff.mpr fun i ↦ ?_, fun i hi ↦ ?_⟩
  · by_cases hi0 : a 0 ≤ i
    · obtain ⟨k, hk1, hk2⟩ := ha_unbdd i hi0
      rw [hy_ge k i ⟨hk1, hk2⟩]; exact hy_CR k (i - a k) (by dsimp [L]; omega)
    · simp only [y, hi0, ↓reduceDIte]; exact hy_CR 0 _ (Nat.le_of_lt (Nat.mod_lt _ hL₀_pos))
  · by_cases hi0 : a 0 ≤ i
    · obtain ⟨k, hk1, hk2⟩ := ha_unbdd i hi0
      rw [hy_ge k i ⟨hk1, hk2⟩]
      by_cases hi1 : i + 1 < a (k + 1)
      · rw [hy_ge k (i + 1) ⟨by omega, hi1⟩, show i + 1 - a k = i - a k + 1 by omega]
        exact hE₁_sub (isUniformChain_iff.mp (hy_ch k) (i - a k) (by dsimp [L]; omega))
      · have heq1 : i + 1 = a (k + 1) := by omega
        rw [heq1, hy_ge (k + 1) (a (k + 1)) ⟨le_rfl, ha_lt (k + 1)⟩, Nat.sub_self]
        have h1 : (f (y_seq k (i - a k)), y_seq k (L k)) ∈ E₁ := by
          rw [show L k = i - a k + 1 by dsimp [L]; omega]
          exact isUniformChain_iff.mp (hy_ch k) (i - a k) (by dsimp [L]; omega)
        have h2 : (y_seq k (L k), p r₀) ∈ E₁ := by
          have hap := hy_ap k (L k) le_rfl
          rw [show a k + L k = a (k + 1) by have := ha_lt k; dsimp [L]; omega,
            ha_idx (k + 1)] at hap
          exact SetRel.symm E₁ hap
        have h3 : (p r₀, y_seq (k + 1) 0) ∈ E₁ := by
          simpa only [add_zero, ha_idx (k + 1)] using hy_ap (k + 1) 0 (Nat.zero_le _)
        exact hE₁_comp3 (SetRel.prodMk_mem_comp (SetRel.prodMk_mem_comp h1 h2) h3)
    · have hy_i : y i = w i := by simp only [y, hi0, ↓reduceDIte]
      by_cases hi1 : i + 1 = a 0
      · have hy_i1 : y (i + 1) = w (i + 1) := by
          rw [hi1, hy_ge 0 (a 0) ⟨le_rfl, ha_lt 0⟩, Nat.sub_self, hw_a0]
        rw [hy_i, hy_i1]; exact hE₁_sub (isUniformPseudoOrbit_iff.mp hw_po i)
      · have hnot1 : ¬ (a 0 ≤ i + 1) := by omega
        have hy_i1 : y (i + 1) = w (i + 1) := by simp only [y, hnot1, ↓reduceDIte]
        rw [hy_i, hy_i1]; exact hE₁_sub (isUniformPseudoOrbit_iff.mp hw_po i)
  · obtain ⟨k, hk1, hk2⟩ := ha_unbdd i hi
    rw [hy_ge k i ⟨hk1, hk2⟩]
    have h2 : (p (idx i), y_seq k (i - a k)) ∈ E₁ := by
      simpa only [show a k + (i - a k) = i by omega] using
        hy_ap k (i - a k) (by dsimp [L]; omega)
    exact hE₁_comp2 (SetRel.prodMk_mem_comp (hxp i) h2)

end PseudoOrbitApproximation

end

end Papers.arxiv_2507_03982
