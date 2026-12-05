module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Đorđe Mitrović, Gabriel Verret, "On
   transitive permutation groups with exponential graph growth", arXiv:2508.12588,
   https://arxiv.org/abs/2508.12588. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalAction.Defs
public import Papers.arxiv_2508_12588.BipartiteCovers

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# Imprimitive Wreath Embedding and Lexicographic Bubble Automorphisms

Formalization of Section 3, Phases I–III (`\label{ProofOfMainThm}`, equations
`\label{EmbeddingOfL}`–`\label{chiconjbyg}`) of Đorđe Mitrović and Gabriel Verret, *On transitive
permutation groups with exponential graph growth*, `arXiv:2508.12588` (2025):

1. **Phase I**: Given a finite transitive permutation group $L \le \mathrm{Perm}(\Omega)$ admitting
   a nontrivial block $B$ with $L_{(\Omega \setminus B)} \ne 1$, we identify $\Omega$ with
   $\mathrm{Fin}\, k \times \mathrm{Fin}\, n$ ($k, n \ge 2$) so that $B$ corresponds to
   $\mathrm{Fin}\, k \times \{0\}$, choose coherent coset representatives $\ell_i \in L$ with
   $\ell_i \cdot (x, 0) = (x, i)$, embed $L$ into $S_k \wr S_n$, and prove the wreath conjugation
   identities (`\label{hishift}` and `\label{ConjSteps}`).
2. **Phases II–III**: For any graph $\Gamma$, we form the lexicographic product
   $\Lambda = \Gamma[\overline{K_k}]$ on $\mathrm{Fin}\, k \times V(\Gamma)$ and construct the
   lifted graph automorphisms $\overline{g}$, single-bubble permutations $[a]_u$, and partition-part
   bubble products $\chi(a, P)$ along with all commutation and conjugation identities.

## Main declarations

* `Papers.arxiv_2508_12588.BlockWreathEmbedding`: block-coordinate identification
  $\mathrm{Fin}\, k \times \mathrm{Fin}\, n \simeq \Omega$, coherent transversal $\ell_i \in L$,
  and wreath projection maps `baseHom` and `fiberPerm`.
* `Papers.arxiv_2508_12588.exists_blockWreathEmbedding`: existence of `BlockWreathEmbedding L B`
  whenever $L$ acts pretransitively on finite $\Omega$ with nontrivial block $B$ and
  `fixingSubgroup L Bᶜ ≠ ⊥`.
* `Papers.arxiv_2508_12588.lexGraph`: the lexicographic product $\Gamma[\overline{K_k}]$ on
  `Fin k × V`.
* `Papers.arxiv_2508_12588.liftGraphIso`: lifted automorphism $\overline{g}$ of `lexGraph k Γ`.
* `Papers.arxiv_2508_12588.bubblePerm`: single-bubble permutation $[a]_u$ on `lexGraph k Γ`.
* `Papers.arxiv_2508_12588.partBubblePerm`: partition-part bubble product $\chi(a, P)$ on
  `lexGraph k Γ`.

## Source correspondence

* Phase I (`BlockComplement.tex`, lines 261–310): `BlockWreathEmbedding`,
  `exists_blockWreathEmbedding`, `BlockWreathEmbedding.fiberPerm_mul`,
  `BlockWreathEmbedding.fiberPerm_inv`, `BlockWreathEmbedding.exists_complFixer`,
  `BlockWreathEmbedding.conj_single_zero_by_transversal`,
  `BlockWreathEmbedding.conj_single_zero_by_shift_alpha`.
* Phase II (`BlockComplement.tex`, lines 312–320): `lexGraph`, `lexGraph_connected`.
* Phase III (`BlockComplement.tex`, lines 321–364): `liftGraphIso`, `bubblePerm`,
  `partBubblePerm`, and their multiplication, commutation, and conjugation lemmas.
-/

@[expose] public section

namespace Papers.arxiv_2508_12588

open SimpleGraph
open scoped Pointwise

/-! ### Phase I: Block Coordinates and Wreath Product Embedding -/

/-- Block-coordinate identification $\mathrm{Fin}\, k \times \mathrm{Fin}\, n \simeq \Omega$ for an
imprimitive transitive permutation group $L \le \mathrm{Perm}(\Omega)$ with block $B$ corresponding
to $\mathrm{Fin}\, k \times \{0\}$, together with coherent block-transversal elements
$\ell_i \in L$ (`\label{hidef}`, `\label{hiaction}`) and wreath coordinates (`\label{EmbeddingOfL}`,
`\label{ElementsOfL}`). -/
structure BlockWreathEmbedding {Ω : Type*} [Finite Ω] (L : Subgroup (Equiv.Perm Ω))
    (B : Set Ω) where
  /-- Block size $k = |B| \ge 2$. -/
  k : ℕ
  /-- Number of blocks $n = |\mathcal{B}| \ge 2$. -/
  n : ℕ
  /-- Non-triviality lower bound $k \ge 2$. -/
  hk : 2 ≤ k
  /-- Properness lower bound $n \ge 2$. -/
  hn : 2 ≤ n
  /-- Coordinate bijection $\mathrm{Fin}\, k \times \mathrm{Fin}\, n \simeq \Omega$. -/
  coord : Fin k × Fin n ≃ Ω
  /-- $B$ corresponds to the $0$-th fiber $\mathrm{Fin}\, k \times \{0\}$. -/
  mem_B_iff : ∀ p : Fin k × Fin n, coord p ∈ B ↔ p.2 = ⟨0, by omega⟩
  /-- Coherent transversal $\ell_i \in L$ mapping $B_0$ to $B_i$ via $(x, 0) \mapsto (x, i)$. -/
  transversal : Fin n → L
  /-- $\ell_0 = 1$. -/
  transversal_zero : transversal ⟨0, by omega⟩ = 1
  /-- Equation `\label{hiaction}`: $\ell_i \cdot (x, 0) = (x, i)$ for all $x, i$. -/
  transversal_smul_zero :
    ∀ (i : Fin n) (x : Fin k), transversal i • coord (x, ⟨0, by omega⟩) = coord (x, i)
  /-- Induced permutation action $L^{\mathcal{B}} \le \mathrm{Perm}(\mathrm{Fin}\, n)$ on the block
  system. -/
  baseHom : L →* Equiv.Perm (Fin n)
  /-- Fiber permutations $a_j \in \mathrm{Perm}(\mathrm{Fin}\, k)$ in the wreath embedding. -/
  fiberPerm : L → Fin n → Equiv.Perm (Fin k)
  /-- Wreath product action formula (`\label{ElementsOfL}`):
  $g \cdot \mathrm{coord}(x, j) = \mathrm{coord}(a_j(x), a(j))$. -/
  smul_coord :
    ∀ (g : L) (x : Fin k) (j : Fin n),
      g • coord (x, j) = coord (fiberPerm g j x, baseHom g j)

namespace BlockWreathEmbedding

variable {Ω : Type*} [Finite Ω] {L : Subgroup (Equiv.Perm Ω)} {B : Set Ω}
  (E : BlockWreathEmbedding L B)

/-- The image `E.baseHom.range` ($L^{\mathcal{B}}$) acts pretransitively on `Fin E.n` whenever
`L` acts pretransitively on `Ω`. -/
theorem isPretransitive_baseHom_range [MulAction.IsPretransitive L Ω] :
    MulAction.IsPretransitive E.baseHom.range (Fin E.n) where
  exists_smul_eq i j := by
    have hk0 : 0 < E.k := by have := E.hk; omega
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq L (E.coord (⟨0, hk0⟩, i)) (E.coord (⟨0, hk0⟩, j))
    rw [E.smul_coord] at hg
    have hp := E.coord.injective hg
    refine ⟨⟨E.baseHom g, ⟨g, rfl⟩⟩, ?_⟩
    exact congrArg Prod.snd hp

/-- Fiber permutation of `1 : L` is `1`. -/
@[simp]
theorem fiberPerm_one (j : Fin E.n) : E.fiberPerm 1 j = 1 := by
  apply Equiv.ext
  intro x
  have h1 : E.coord (E.fiberPerm 1 j x, E.baseHom 1 j) =
      E.coord ((1 : Equiv.Perm (Fin E.k)) x, j) := by
    rw [← E.smul_coord, one_smul]
    simp
  exact (Prod.ext_iff.mp (E.coord.injective h1)).1

/-- Left-action wreath product multiplication law (corresponding to `\label{MultiplicationInL}`):
the $j$-th fiber component of $g h$ is $a_{b(j)} \circ b_j$. -/
theorem fiberPerm_mul (g h : L) (j : Fin E.n) :
    E.fiberPerm (g * h) j = E.fiberPerm g (E.baseHom h j) * E.fiberPerm h j := by
  apply Equiv.ext
  intro x
  have h1 : E.coord (E.fiberPerm (g * h) j x, E.baseHom (g * h) j) =
      E.coord ((E.fiberPerm g (E.baseHom h j) * E.fiberPerm h j) x, E.baseHom (g * h) j) := by
    rw [← E.smul_coord, mul_smul, E.smul_coord, E.smul_coord]
    simp
  exact (Prod.ext_iff.mp (E.coord.injective h1)).1

/-- Left-action wreath product inversion law (corresponding to `\label{InversionInL}`). -/
theorem fiberPerm_inv (g : L) (j : Fin E.n) :
    E.fiberPerm g⁻¹ j = (E.fiberPerm g ((E.baseHom g)⁻¹ j))⁻¹ := by
  have h1 := E.fiberPerm_mul g⁻¹ g ((E.baseHom g)⁻¹ j)
  rw [inv_mul_cancel, E.fiberPerm_one] at h1
  simp at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

/-- `E.baseHom (E.transversal i)` sends `0` to `i`. -/
@[simp]
theorem baseHom_transversal_zero (i : Fin E.n) :
    E.baseHom (E.transversal i) ⟨0, by have := E.hn; omega⟩ = i := by
  have h := E.transversal_smul_zero i ⟨0, by have := E.hk; omega⟩
  rw [E.smul_coord] at h
  exact (Prod.ext_iff.mp (E.coord.injective h)).2

/-- `E.fiberPerm (E.transversal i)` at index `0` is `1`. -/
@[simp]
theorem fiberPerm_transversal_zero (i : Fin E.n) :
    E.fiberPerm (E.transversal i) ⟨0, by have := E.hn; omega⟩ = 1 := by
  apply Equiv.ext
  intro x
  have h := E.transversal_smul_zero i x
  rw [E.smul_coord] at h
  exact (Prod.ext_iff.mp (E.coord.injective h)).1

/-- Any nontrivial element of $L_{(\Omega \setminus B)}$ yields
$c \in \mathrm{Perm}(\mathrm{Fin}\, k)$ with $c \ne 1$ and $k_0 \in L$ represented by
$(\mathrm{Pi.mulSingle}\, 0\, c, 1)$. -/
theorem exists_complFixer (hfix : fixingSubgroup L Bᶜ ≠ ⊥) :
    ∃ (c : Equiv.Perm (Fin E.k)) (k₀ : L),
      c ≠ 1 ∧ E.baseHom k₀ = 1 ∧
        E.fiberPerm k₀ = Pi.mulSingle ⟨0, by have := E.hn; omega⟩ c := by
  have hex : ∃ g ∈ fixingSubgroup L Bᶜ, g ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hfix ((Subgroup.eq_bot_iff_forall _).mpr hall)
  obtain ⟨g, hg_mem, hg_ne⟩ := hex
  have hg_fix : ∀ y ∈ Bᶜ, g • y = y := (mem_fixingSubgroup_iff L).mp hg_mem
  have hk0 : 0 < E.k := by have := E.hk; omega
  have hn0 : 0 < E.n := by have := E.hn; omega
  have hfix_ne_zero : ∀ j : Fin E.n, j ≠ ⟨0, hn0⟩ →
      E.baseHom g j = j ∧ E.fiberPerm g j = 1 := by
    intro j hj
    have hj_mem : ∀ x : Fin E.k, E.coord (x, j) ∈ Bᶜ := by
      intro x hBmem
      exact hj ((E.mem_B_iff (x, j)).mp hBmem)
    have h0 := hg_fix (E.coord (⟨0, hk0⟩, j)) (hj_mem ⟨0, hk0⟩)
    rw [E.smul_coord] at h0
    have hbase : E.baseHom g j = j := (Prod.ext_iff.mp (E.coord.injective h0)).2
    refine ⟨hbase, ?_⟩
    apply Equiv.ext
    intro x
    have hx := hg_fix (E.coord (x, j)) (hj_mem x)
    rw [E.smul_coord, hbase] at hx
    exact (Prod.ext_iff.mp (E.coord.injective hx)).1
  have hbase_one : E.baseHom g = 1 := by
    apply Equiv.ext
    intro j
    by_cases hj : j = ⟨0, hn0⟩
    · subst hj
      by_contra hne0
      have hne_symm : (E.baseHom g)⁻¹ ⟨0, hn0⟩ ≠ ⟨0, hn0⟩ := by
        intro heq
        apply hne0
        calc
          E.baseHom g ⟨0, hn0⟩ = E.baseHom g ((E.baseHom g)⁻¹ ⟨0, hn0⟩) := by rw [heq]
          _ = ⟨0, hn0⟩ := Equiv.apply_symm_apply _ _
      have h1 := (hfix_ne_zero ((E.baseHom g)⁻¹ ⟨0, hn0⟩) hne_symm).1
      have h2 : E.baseHom g ((E.baseHom g)⁻¹ ⟨0, hn0⟩) = ⟨0, hn0⟩ := Equiv.apply_symm_apply _ _
      exact hne_symm (h1.symm.trans h2)
    · exact (hfix_ne_zero j hj).1
  refine ⟨E.fiberPerm g ⟨0, hn0⟩, g, ?_, hbase_one, ?_⟩
  · intro hc1
    apply hg_ne
    ext ω
    obtain ⟨⟨x, j⟩, rfl⟩ := E.coord.surjective ω
    change g • E.coord (x, j) = E.coord (x, j)
    rw [E.smul_coord, hbase_one, Equiv.Perm.coe_one, id_eq]
    by_cases hj : j = ⟨0, hn0⟩
    · subst hj; rw [hc1]; rfl
    · rw [(hfix_ne_zero j hj).2]; rfl
  · funext j
    by_cases hj : j = ⟨0, hn0⟩
    · subst hj; simp
    · simp [Pi.mulSingle_eq_of_ne hj, (hfix_ne_zero j hj).2]

/-- Equation `\label{hishift}`: conjugating $(c, 1, \dots, 1)$ by $\ell_j$ places $c$ in the
$j$-th fiber position. -/
theorem conj_single_zero_by_transversal {c : Equiv.Perm (Fin E.k)} {k₀ : L}
    (hk₀_base : E.baseHom k₀ = 1)
    (hk₀_fiber : E.fiberPerm k₀ = Pi.mulSingle ⟨0, by have := E.hn; omega⟩ c) (j : Fin E.n) :
    E.baseHom (E.transversal j * k₀ * (E.transversal j)⁻¹) = 1 ∧
      E.fiberPerm (E.transversal j * k₀ * (E.transversal j)⁻¹) = Pi.mulSingle j c := by
  have hn0 : 0 < E.n := by have := E.hn; omega
  let f : Fin E.n → Equiv.Perm (Fin E.k) := Pi.mulSingle j c
  have hact : ∀ (x : Fin E.k) (m : Fin E.n),
      (E.transversal j * k₀ * (E.transversal j)⁻¹) • E.coord (x, m) =
        E.coord (f m x, m) := by
    intro x m
    by_cases hm : m = j
    · subst hm
      have hinv : (E.transversal m)⁻¹ • E.coord (x, m) = E.coord (x, ⟨0, hn0⟩) := by
        rw [inv_smul_eq_iff, E.transversal_smul_zero]
      calc
        (E.transversal m * k₀ * (E.transversal m)⁻¹) • E.coord (x, m)
          = E.transversal m • (k₀ • ((E.transversal m)⁻¹ • E.coord (x, m))) := by
            simp [mul_smul]
        _ = E.transversal m • (k₀ • E.coord (x, ⟨0, hn0⟩)) := by rw [hinv]
        _ = E.transversal m • E.coord (c x, ⟨0, hn0⟩) := by
            rw [E.smul_coord, hk₀_base, hk₀_fiber]; simp
        _ = E.coord (c x, m) := E.transversal_smul_zero m (c x)
        _ = E.coord (f m x, m) := by simp [f]
    · obtain ⟨⟨y, i⟩, hyi⟩ := E.coord.surjective ((E.transversal j)⁻¹ • E.coord (x, m))
      have hi_ne : i ≠ ⟨0, hn0⟩ := by
        intro hi0
        subst hi0
        have h1 : E.coord (x, m) = E.transversal j • E.coord (y, ⟨0, hn0⟩) :=
          inv_smul_eq_iff.mp hyi.symm
        rw [E.transversal_smul_zero] at h1
        exact hm (Prod.ext_iff.mp (E.coord.injective h1)).2
      calc
        (E.transversal j * k₀ * (E.transversal j)⁻¹) • E.coord (x, m)
          = E.transversal j • (k₀ • ((E.transversal j)⁻¹ • E.coord (x, m))) := by
            simp [mul_smul]
        _ = E.transversal j • (k₀ • E.coord (y, i)) := by rw [hyi]
        _ = E.transversal j • E.coord (y, i) := by
            rw [E.smul_coord, hk₀_base, hk₀_fiber, Pi.mulSingle_eq_of_ne hi_ne]; simp
        _ = E.coord (x, m) := (inv_smul_eq_iff.mp hyi.symm).symm
        _ = E.coord (f m x, m) := by simp [f, Pi.mulSingle_eq_of_ne hm]
  refine ⟨?_, ?_⟩
  · apply Equiv.ext
    intro m
    have hk0 : 0 < E.k := by have := E.hk; omega
    have h := hact ⟨0, hk0⟩ m
    rw [E.smul_coord] at h
    exact (Prod.ext_iff.mp (E.coord.injective h)).2
  · funext m
    apply Equiv.ext
    intro x
    have h := hact x m
    rw [E.smul_coord] at h
    exact (Prod.ext_iff.mp (E.coord.injective h)).1

/-- Equation `\label{ConjSteps}`: conjugating $(c, 1, \dots, 1)$ by
$\ell_{j^a}^{-1} \alpha \ell_j$ yields $(a_j c a_j^{-1}, 1, \dots, 1) \in K \le L$. -/
theorem conj_single_zero_by_shift_alpha {c : Equiv.Perm (Fin E.k)} {k₀ : L}
    (hk₀_base : E.baseHom k₀ = 1)
    (hk₀_fiber : E.fiberPerm k₀ = Pi.mulSingle ⟨0, by have := E.hn; omega⟩ c)
    (α : L) (j : Fin E.n) :
    let γ := (E.transversal (E.baseHom α j))⁻¹ * α * E.transversal j
    E.baseHom (γ * k₀ * γ⁻¹) = 1 ∧
      E.fiberPerm (γ * k₀ * γ⁻¹) =
        Pi.mulSingle ⟨0, by have := E.hn; omega⟩
          (E.fiberPerm α j * c * (E.fiberPerm α j)⁻¹) := by
  intro γ
  have hn0 : 0 < E.n := by have := E.hn; omega
  let f : Fin E.n → Equiv.Perm (Fin E.k) :=
    Pi.mulSingle ⟨0, hn0⟩ (E.fiberPerm α j * c * (E.fiberPerm α j)⁻¹)
  have hγ_zero : ∀ x : Fin E.k,
      γ • E.coord (x, ⟨0, hn0⟩) = E.coord (E.fiberPerm α j x, ⟨0, hn0⟩) := by
    intro x
    calc
      γ • E.coord (x, ⟨0, hn0⟩)
        = (E.transversal (E.baseHom α j))⁻¹ • (α • (E.transversal j • E.coord (x, ⟨0, hn0⟩))) := by
          simp [γ, mul_smul]
      _ = (E.transversal (E.baseHom α j))⁻¹ • (α • E.coord (x, j)) := by
          rw [E.transversal_smul_zero]
      _ = (E.transversal (E.baseHom α j))⁻¹ •
            E.coord (E.fiberPerm α j x, E.baseHom α j) := by
          rw [E.smul_coord]
      _ = E.coord (E.fiberPerm α j x, ⟨0, hn0⟩) := by
          rw [inv_smul_eq_iff, E.transversal_smul_zero]
  have hact : ∀ (x : Fin E.k) (m : Fin E.n),
      (γ * k₀ * γ⁻¹) • E.coord (x, m) =
        E.coord (f m x, m) := by
    intro x m
    by_cases hm : m = ⟨0, hn0⟩
    · subst hm
      have hγ_inv : γ⁻¹ • E.coord (x, ⟨0, hn0⟩) =
          E.coord ((E.fiberPerm α j)⁻¹ x, ⟨0, hn0⟩) := by
        rw [inv_smul_eq_iff, hγ_zero]
        simp
      calc
        (γ * k₀ * γ⁻¹) • E.coord (x, ⟨0, hn0⟩)
          = γ • (k₀ • (γ⁻¹ • E.coord (x, ⟨0, hn0⟩))) := by simp [mul_smul]
        _ = γ • (k₀ • E.coord ((E.fiberPerm α j)⁻¹ x, ⟨0, hn0⟩)) := by rw [hγ_inv]
        _ = γ • E.coord (c ((E.fiberPerm α j)⁻¹ x), ⟨0, hn0⟩) := by
            rw [E.smul_coord, hk₀_base, hk₀_fiber]; simp
        _ = E.coord (E.fiberPerm α j (c ((E.fiberPerm α j)⁻¹ x)), ⟨0, hn0⟩) :=
            hγ_zero _
        _ = E.coord (f ⟨0, hn0⟩ x, ⟨0, hn0⟩) := by simp [f]
    · obtain ⟨⟨y, i⟩, hyi⟩ := E.coord.surjective (γ⁻¹ • E.coord (x, m))
      have hi_ne : i ≠ ⟨0, hn0⟩ := by
        intro hi0
        subst hi0
        have h1 : E.coord (x, m) = γ • E.coord (y, ⟨0, hn0⟩) := inv_smul_eq_iff.mp hyi.symm
        rw [hγ_zero] at h1
        exact hm (Prod.ext_iff.mp (E.coord.injective h1)).2
      calc
        (γ * k₀ * γ⁻¹) • E.coord (x, m)
          = γ • (k₀ • (γ⁻¹ • E.coord (x, m))) := by simp [mul_smul]
        _ = γ • (k₀ • E.coord (y, i)) := by rw [hyi]
        _ = γ • E.coord (y, i) := by
            rw [E.smul_coord, hk₀_base, hk₀_fiber, Pi.mulSingle_eq_of_ne hi_ne]; simp
        _ = E.coord (x, m) := (inv_smul_eq_iff.mp hyi.symm).symm
        _ = E.coord (f m x, m) := by simp [f, Pi.mulSingle_eq_of_ne hm]
  refine ⟨?_, ?_⟩
  · apply Equiv.ext
    intro m
    have hk0 : 0 < E.k := by have := E.hk; omega
    have h := hact ⟨0, hk0⟩ m
    rw [E.smul_coord] at h
    exact (Prod.ext_iff.mp (E.coord.injective h)).2
  · funext m
    apply Equiv.ext
    intro x
    have h := hact x m
    rw [E.smul_coord] at h
    exact (Prod.ext_iff.mp (E.coord.injective h)).1

end BlockWreathEmbedding

/-- Existence of `BlockWreathEmbedding L B` (Phase I, `\label{EmbeddingOfL}`–`\label{hiaction}`)
for any transitive permutation group $L \le \mathrm{Perm}(\Omega)$ on a finite set $\Omega$
admitting a nontrivial block $B$ with $L_{(\Omega \setminus B)} \ne 1$. -/
theorem exists_blockWreathEmbedding {Ω : Type*} [Finite Ω] (L : Subgroup (Equiv.Perm Ω))
    [MulAction.IsPretransitive L Ω] {B : Set Ω} (hB : MulAction.IsBlock L B) (hne : B.Nonempty)
    (hproper : B ≠ Set.univ) (hfix : fixingSubgroup L Bᶜ ≠ ⊥) :
    Nonempty (BlockWreathEmbedding L B) := by
  classical
  have hB_fin : Finite B := Subtype.finite
  have horb_fin : Finite (MulAction.orbit L B) := Subtype.finite
  let k : ℕ := Nat.card B
  let n : ℕ := Nat.card (MulAction.orbit L B)
  obtain ⟨b₀, hb₀⟩ := hne
  have hk_pos : 0 < k := Nat.card_pos_iff.mpr ⟨⟨b₀, hb₀⟩, hB_fin⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hk_lt2
    have hk1 : k = 1 := by omega
    have hB_subsingleton : Subsingleton B := (Nat.card_eq_one_iff_unique.mp hk1).1
    apply hfix
    rw [Subgroup.eq_bot_iff_forall]
    intro g hg
    have hg_fix : ∀ y ∈ Bᶜ, g • y = y := (mem_fixingSubgroup_iff L).mp hg
    ext ω
    by_cases hω : ω ∈ B
    · by_contra hne_b₀
      have hgm_mem : g • ω ∈ Bᶜ := by
        intro hgmB
        have heq : (⟨g • ω, hgmB⟩ : B) = ⟨ω, hω⟩ :=
          @Subsingleton.elim B hB_subsingleton _ _
        exact hne_b₀ (congrArg Subtype.val heq)
      have h1 : g • (g • ω) = g • ω := hg_fix (g • ω) hgm_mem
      have h2 : g • ω = ω := (MulAction.bijective g).1 h1
      exact hne_b₀ h2
    · exact hg_fix ω hω
  let B₀ : MulAction.orbit L B := ⟨B, MulAction.mem_orbit_self B⟩
  have hn_pos : 0 < n := Nat.card_pos_iff.mpr ⟨⟨B₀⟩, horb_fin⟩
  have hn_ge2 : 2 ≤ n := by
    by_contra hn_lt2
    have hn1 : n = 1 := by omega
    have horb_subsingleton : Subsingleton (MulAction.orbit L B) :=
      (Nat.card_eq_one_iff_unique.mp hn1).1
    apply hproper
    ext ω
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq L b₀ ω
    have hgB : (⟨g • B, ⟨g, rfl⟩⟩ : MulAction.orbit L B) = B₀ :=
      @Subsingleton.elim (MulAction.orbit L B) horb_subsingleton _ _
    have hB_eq : g • B = B := congrArg Subtype.val hgB
    rw [← hg, ← hB_eq]
    exact ⟨b₀, hb₀, rfl⟩
  let φB : Fin k ≃ B := (Finite.equivFin B).symm
  let φSys₀ : Fin n ≃ MulAction.orbit L B := (Finite.equivFin (MulAction.orbit L B)).symm
  let i₀ : Fin n := φSys₀.symm B₀
  let φSys : Fin n ≃ MulAction.orbit L B :=
    (Equiv.swap (⟨0, hn_pos⟩ : Fin n) i₀).trans φSys₀
  have hφSys_zero : φSys ⟨0, hn_pos⟩ = B₀ := by
    simp [φSys, i₀]
  let transversal : Fin n → L := fun i ↦
    if hi : i = ⟨0, hn_pos⟩ then 1 else Classical.choose (φSys i).2
  have htrans_zero : transversal ⟨0, hn_pos⟩ = 1 := by simp [transversal]
  have htrans_smul : ∀ i : Fin n, transversal i • B = (φSys i).1 := by
    intro i
    dsimp [transversal]
    split_ifs with hi
    · subst hi; rw [one_smul, hφSys_zero]
    · exact Classical.choose_spec (φSys i).2
  let toCoord : Fin k × Fin n → Ω := fun p ↦ transversal p.2 • (φB p.1 : Ω)
  have htoCoord_inj : Function.Injective toCoord := by
    rintro ⟨x₁, j₁⟩ ⟨x₂, j₂⟩ hEq
    have hmem₁ : toCoord (x₁, j₁) ∈ (φSys j₁).1 := by
      rw [← htrans_smul j₁]
      exact ⟨(φB x₁ : Ω), (φB x₁).2, rfl⟩
    have hmem₂ : toCoord (x₁, j₁) ∈ (φSys j₂).1 := by
      rw [hEq, ← htrans_smul j₂]
      exact ⟨(φB x₂ : Ω), (φB x₂).2, rfl⟩
    have hj_eq : j₁ = j₂ := by
      by_contra hne_j
      have hdisj : Disjoint (transversal j₁ • B) (transversal j₂ • B) := by
        have hg_ne : ((transversal j₂)⁻¹ * transversal j₁) • B ≠ B := by
          intro hEqB
          have hEq12 : transversal j₁ • B = transversal j₂ • B := by
            rw [← inv_smul_eq_iff, ← mul_smul]
            exact hEqB
          rw [htrans_smul j₁, htrans_smul j₂] at hEq12
          exact hne_j (φSys.injective (Subtype.ext hEq12))
        have hd := hB.disjoint_smul_of_ne hg_ne
        rw [Set.disjoint_left] at hd ⊢
        intro y hy₁ hy₂
        have hy₁' : (transversal j₂)⁻¹ • y ∈ ((transversal j₂)⁻¹ * transversal j₁) • B := by
          rw [mul_smul]
          exact Set.smul_mem_smul_set hy₁
        have hy₂' : (transversal j₂)⁻¹ • y ∈ B := by
          obtain ⟨b, hb, rfl⟩ := hy₂
          rw [inv_smul_smul]
          exact hb
        exact hd hy₁' hy₂'
      rw [htrans_smul j₁, htrans_smul j₂] at hdisj
      exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
    subst hj_eq
    have hx_sub : (φB x₁ : Ω) = (φB x₂ : Ω) := (MulAction.bijective (transversal j₁)).1 hEq
    exact Prod.ext (φB.injective (Subtype.ext hx_sub)) rfl
  have htoCoord_surj : Function.Surjective toCoord := by
    intro ω
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq L b₀ ω
    let j : Fin n := φSys.symm ⟨g • B, ⟨g, rfl⟩⟩
    have hω_mem : ω ∈ transversal j • B := by
      rw [htrans_smul j, Equiv.apply_symm_apply]
      exact ⟨b₀, hb₀, hg⟩
    obtain ⟨y, hyB, hy_eq⟩ := hω_mem
    dsimp only at hy_eq
    refine ⟨(φB.symm ⟨y, hyB⟩, j), ?_⟩
    dsimp [toCoord]
    rw [Equiv.apply_symm_apply φB, hy_eq]
  obtain ⟨coord, hcoord_apply⟩ : ∃ e : Fin k × Fin n ≃ Ω, ∀ p, e p = toCoord p :=
    ⟨Equiv.ofBijective toCoord ⟨htoCoord_inj, htoCoord_surj⟩, fun _ ↦ rfl⟩
  let actOrbit : L →* Equiv.Perm (MulAction.orbit L B) :=
    MulAction.toPermHom L (MulAction.orbit L B)
  let baseHom : L →* Equiv.Perm (Fin n) :=
    (Equiv.permCongrHom φSys.symm).toMonoidHom.comp actOrbit
  have hbase_spec : ∀ (g : L) (j : Fin n),
      (φSys (baseHom g j)).1 = g • (φSys j).1 := by
    intro g j
    have h1 : φSys (baseHom g j) = g • φSys j := by
      simp [baseHom, actOrbit]
    exact congrArg Subtype.val h1
  let fiberPerm : L → Fin n → Equiv.Perm (Fin k) := fun g j ↦
    { toFun := fun x ↦ (coord.symm (g • coord (x, j))).1
      invFun := fun y ↦ (coord.symm (g⁻¹ • coord (y, baseHom g j))).1
      left_inv := fun x ↦ by
        have hmem : g • coord (x, j) ∈ transversal (baseHom g j) • B := by
          rw [htrans_smul, hbase_spec, ← htrans_smul]
          exact ⟨coord (x, j), by rw [hcoord_apply]; exact ⟨(φB x : Ω), (φB x).2, rfl⟩, rfl⟩
        obtain ⟨y, hyB, hy_eq⟩ := hmem
        dsimp only at hy_eq
        have hcoord_eq : g • coord (x, j) = coord (φB.symm ⟨y, hyB⟩, baseHom g j) := by
          conv_rhs => rw [hcoord_apply]
          dsimp [toCoord]
          rw [Equiv.apply_symm_apply φB, hy_eq]
        have hsnd : (coord.symm (g • coord (x, j))).2 = baseHom g j := by
          rw [hcoord_eq, Equiv.symm_apply_apply]
        have hpair : coord ((coord.symm (g • coord (x, j))).1, baseHom g j) = g • coord (x, j) := by
          have hz : ((coord.symm (g • coord (x, j))).1, baseHom g j) =
              coord.symm (g • coord (x, j)) := Prod.ext rfl hsnd.symm
          rw [hz]
          exact Equiv.apply_symm_apply coord _
        have hact_eq : g⁻¹ • coord ((coord.symm (g • coord (x, j))).1, baseHom g j) =
            coord (x, j) := by
          rw [hpair, inv_smul_smul]
        exact (congrArg (fun ω ↦ (coord.symm ω).1) hact_eq).trans
          (congrArg Prod.fst (Equiv.symm_apply_apply coord (x, j)))
      right_inv := fun y ↦ by
        have hmem : g⁻¹ • coord (y, baseHom g j) ∈ transversal j • B := by
          rw [htrans_smul]
          have hinv_orb : g⁻¹ • (φSys (baseHom g j)).1 = (φSys j).1 := by
            rw [hbase_spec, inv_smul_smul]
          rw [← hinv_orb, ← htrans_smul]
          exact ⟨coord (y, baseHom g j), by
            rw [hcoord_apply]; exact ⟨(φB y : Ω), (φB y).2, rfl⟩, rfl⟩
        obtain ⟨x, hxB, hx_eq⟩ := hmem
        dsimp only at hx_eq
        have hcoord_eq : g⁻¹ • coord (y, baseHom g j) = coord (φB.symm ⟨x, hxB⟩, j) := by
          conv_rhs => rw [hcoord_apply]
          dsimp [toCoord]
          rw [Equiv.apply_symm_apply φB, hx_eq]
        have hsnd : (coord.symm (g⁻¹ • coord (y, baseHom g j))).2 = j := by
          rw [hcoord_eq, Equiv.symm_apply_apply]
        have hpair : coord ((coord.symm (g⁻¹ • coord (y, baseHom g j))).1, j) =
            g⁻¹ • coord (y, baseHom g j) := by
          have hz : ((coord.symm (g⁻¹ • coord (y, baseHom g j))).1, j) =
              coord.symm (g⁻¹ • coord (y, baseHom g j)) := Prod.ext rfl hsnd.symm
          rw [hz]
          exact Equiv.apply_symm_apply coord _
        have hact_eq : g • coord ((coord.symm (g⁻¹ • coord (y, baseHom g j))).1, j) =
            coord (y, baseHom g j) := by
          rw [hpair, smul_inv_smul]
        exact (congrArg (fun ω ↦ (coord.symm ω).1) hact_eq).trans
          (congrArg Prod.fst (Equiv.symm_apply_apply coord (y, baseHom g j))) }
  have hsmul_coord : ∀ (g : L) (x : Fin k) (j : Fin n),
      g • coord (x, j) = coord (fiberPerm g j x, baseHom g j) := by
    intro g x j
    have hmem : g • coord (x, j) ∈ transversal (baseHom g j) • B := by
      rw [htrans_smul, hbase_spec, ← htrans_smul]
      exact ⟨coord (x, j), by rw [hcoord_apply]; exact ⟨(φB x : Ω), (φB x).2, rfl⟩, rfl⟩
    obtain ⟨y, hyB, hy_eq⟩ := hmem
    dsimp only at hy_eq
    have hcoord_eq : g • coord (x, j) = coord (φB.symm ⟨y, hyB⟩, baseHom g j) := by
      conv_rhs => rw [hcoord_apply]
      dsimp [toCoord]
      rw [Equiv.apply_symm_apply φB, hy_eq]
    have hsnd : (coord.symm (g • coord (x, j))).2 = baseHom g j := by
      rw [hcoord_eq, Equiv.symm_apply_apply]
    dsimp [fiberPerm]
    have hz : ((coord.symm (g • coord (x, j))).1, baseHom g j) =
        coord.symm (g • coord (x, j)) := Prod.ext rfl hsnd.symm
    rw [hz]
    exact (Equiv.apply_symm_apply coord _).symm
  refine ⟨⟨k, n, hk_ge2, hn_ge2, coord, ?_, transversal, htrans_zero, ?_, baseHom, fiberPerm,
    hsmul_coord⟩⟩
  · intro ⟨x, j⟩
    refine ⟨fun hmem ↦ ?_, fun hj0 ↦ ?_⟩
    · by_contra hj_ne
      have hdisj : Disjoint (transversal j • B) B := by
        apply hB.disjoint_smul_of_ne
        rw [htrans_smul j]
        intro hEq
        have hj0 : j = ⟨0, hn_pos⟩ :=
          φSys.injective (Subtype.ext (hEq.trans (congrArg Subtype.val hφSys_zero).symm))
        exact hj_ne hj0
      have hpB : coord (x, j) ∈ transversal j • B := by
        rw [hcoord_apply]
        exact ⟨(φB x : Ω), (φB x).2, rfl⟩
      exact Set.disjoint_left.mp hdisj hpB hmem
    · dsimp at hj0
      subst hj0
      rw [hcoord_apply]
      dsimp [toCoord]
      rw [htrans_zero, one_smul]
      exact (φB x).2
  · intro i x
    rw [hcoord_apply, hcoord_apply]
    dsimp [toCoord]
    rw [htrans_zero, one_smul]

/-! ### Phase II: Lexicographic Product $\Lambda = \Gamma[\overline{K_k}]$ -/

/-- Lexicographic product $\Lambda = \Gamma[\overline{K_k}]$ on `Fin k × V`: two vertices
`(x, u)` and `(y, v)` are adjacent iff `Γ.Adj u v`. -/
def lexGraph (k : ℕ) {V : Type*} (Γ : SimpleGraph V) : SimpleGraph (Fin k × V) where
  Adj p q := Γ.Adj p.2 q.2
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p h ↦ Γ.loopless.irrefl p.2 h⟩

@[simp]
theorem lexGraph_adj {k : ℕ} {V : Type*} {Γ : SimpleGraph V} {p q : Fin k × V} :
    (lexGraph k Γ).Adj p q ↔ Γ.Adj p.2 q.2 :=
  Iff.rfl

instance instDecidableRelLexGraph {k : ℕ} {V : Type*} {Γ : SimpleGraph V} [DecidableRel Γ.Adj] :
    DecidableRel (lexGraph k Γ).Adj := fun p q ↦ inferInstanceAs (Decidable (Γ.Adj p.2 q.2))

/-- `lexGraph k Γ` is connected whenever `Γ` is connected, `0 < k`, and every vertex of `Γ` has
at least one neighbor. -/
theorem lexGraph_connected {k : ℕ} (hk : 0 < k) {V : Type*} {Γ : SimpleGraph V}
    (hconn : Γ.Connected) (hdeg : ∀ v : V, ∃ u : V, Γ.Adj v u) :
    (lexGraph k Γ).Connected := by
  have : Nonempty V := hconn.nonempty
  have : Nonempty (Fin k × V) := ⟨(⟨0, hk⟩, Classical.arbitrary V)⟩
  refine ⟨fun ⟨x, u⟩ ⟨y, v⟩ ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    obtain ⟨w, hw⟩ := hdeg u
    have h1 : (lexGraph k Γ).Adj (x, u) (⟨0, hk⟩, w) := hw
    have h2 : (lexGraph k Γ).Adj (⟨0, hk⟩, w) (y, u) := hw.symm
    exact Reachable.trans h1.reachable h2.reachable
  · obtain ⟨p⟩ := hconn u v
    have hwalk : ∀ {a b : V} (q : Γ.Walk a b), a ≠ b → ∀ (xa xb : Fin k),
        (lexGraph k Γ).Reachable (xa, a) (xb, b) := by
      intro a b q
      induction q with
      | nil => intro hab; exact (hab rfl).elim
      | @cons a c b hadj q' ih =>
        intro _ xa xb
        by_cases hcb : c = b
        · subst hcb
          have h1 : (lexGraph k Γ).Adj (xa, a) (xb, c) := hadj
          exact h1.reachable
        · have h1 : (lexGraph k Γ).Adj (xa, a) (⟨0, hk⟩, c) := hadj
          exact Reachable.trans h1.reachable (ih hcb ⟨0, hk⟩ xb)
    exact hwalk p huv x y

/-! ### Phase III: Bubble Automorphisms of $\Lambda$ -/

/-- Lifted graph automorphism $\overline{g} \in \mathrm{Aut}(\Lambda)$ (`\label{glift}`) acting
by $\overline{g}(x, v) = (x, g(v))$. -/
def liftGraphIso (k : ℕ) {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ) :
    lexGraph k Γ ≃g lexGraph k Γ where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin k)) φ.toEquiv
  map_rel_iff' := φ.map_rel_iff

@[simp]
theorem liftGraphIso_apply {k : ℕ} {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ)
    (p : Fin k × V) : liftGraphIso k φ p = (p.1, φ p.2) :=
  rfl

@[simp]
theorem liftGraphIso_one {k : ℕ} {V : Type*} {Γ : SimpleGraph V} :
    liftGraphIso k (1 : Γ ≃g Γ) = 1 := by
  apply RelIso.ext; rintro ⟨x, v⟩; rfl

@[simp]
theorem liftGraphIso_mul {k : ℕ} {V : Type*} {Γ : SimpleGraph V} (φ ψ : Γ ≃g Γ) :
    liftGraphIso k (φ * ψ) = liftGraphIso k φ * liftGraphIso k ψ := by
  apply RelIso.ext; rintro ⟨x, v⟩; rfl

@[simp]
theorem liftGraphIso_inv {k : ℕ} {V : Type*} {Γ : SimpleGraph V} (φ : Γ ≃g Γ) :
    (liftGraphIso k φ)⁻¹ = liftGraphIso k φ⁻¹ := by
  apply RelIso.ext; rintro ⟨x, v⟩; rfl

/-- Single-bubble automorphism $[a]_u \in \mathrm{Aut}(\Lambda)$ (`\label{[a]v}`), permuting the
bubble $\{1, \dots, k\} \times \{u\}$ by $a$ and fixing all other vertices. -/
def bubblePerm {k : ℕ} {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (a : Equiv.Perm (Fin k)) (u : V) : lexGraph k Γ ≃g lexGraph k Γ where
  toFun p := (if p.2 = u then a p.1 else p.1, p.2)
  invFun p := (if p.2 = u then a⁻¹ p.1 else p.1, p.2)
  left_inv p := by
    dsimp
    split_ifs <;> simp
  right_inv p := by
    dsimp
    split_ifs <;> simp
  map_rel_iff' := Iff.rfl

@[simp]
theorem bubblePerm_apply_self {k : ℕ} {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (a : Equiv.Perm (Fin k)) (u : V) (x : Fin k) :
    bubblePerm (Γ := Γ) a u (x, u) = (a x, u) := by
  simp [bubblePerm]

@[simp]
theorem bubblePerm_apply_of_ne {k : ℕ} {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (a : Equiv.Perm (Fin k)) {u v : V} (h : v ≠ u) (x : Fin k) :
    bubblePerm (Γ := Γ) a u (x, v) = (x, v) := by
  simp [bubblePerm, h]

@[simp]
theorem bubblePerm_one {k : ℕ} {V : Type*} [DecidableEq V] {Γ : SimpleGraph V} (u : V) :
    bubblePerm (Γ := Γ) (1 : Equiv.Perm (Fin k)) u = 1 := by
  apply RelIso.ext; rintro ⟨x, v⟩
  simp [bubblePerm]

/-- Equation `\label{[a]vrelations}` (part 1): $[a]_u [b]_u = [ab]_u$. -/
@[simp]
theorem bubblePerm_mul {k : ℕ} {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (a b : Equiv.Perm (Fin k)) (u : V) :
    bubblePerm (Γ := Γ) a u * bubblePerm (Γ := Γ) b u = bubblePerm (Γ := Γ) (a * b) u := by
  apply RelIso.ext; rintro ⟨x, v⟩
  rw [RelIso.mul_apply]
  by_cases hvu : v = u
  · subst hvu; simp
  · simp [hvu]

@[simp]
theorem bubblePerm_inv {k : ℕ} {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (a : Equiv.Perm (Fin k)) (u : V) :
    (bubblePerm (Γ := Γ) a u)⁻¹ = bubblePerm (Γ := Γ) a⁻¹ u := by
  apply RelIso.ext; rintro ⟨x, v⟩; rfl

/-- Equation `\label{[a]vrelations}` (part 2): $[a]_u [b]_v = [b]_v [a]_u$ for $u \ne v$. -/
theorem bubblePerm_comm {k : ℕ} {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (a b : Equiv.Perm (Fin k)) {u v : V} (huv : u ≠ v) :
    bubblePerm (Γ := Γ) a u * bubblePerm (Γ := Γ) b v =
      bubblePerm (Γ := Γ) b v * bubblePerm (Γ := Γ) a u := by
  apply RelIso.ext; rintro ⟨x, w⟩
  rw [RelIso.mul_apply, RelIso.mul_apply]
  by_cases hwu : w = u
  · subst hwu
    rw [bubblePerm_apply_of_ne b huv, bubblePerm_apply_self]
    exact (bubblePerm_apply_of_ne b huv (a x)).symm
  · by_cases hwv : w = v
    · subst hwv
      rw [bubblePerm_apply_self, bubblePerm_apply_of_ne a (Ne.symm huv),
        bubblePerm_apply_of_ne a (Ne.symm huv), bubblePerm_apply_self]
    · rw [bubblePerm_apply_of_ne b hwv, bubblePerm_apply_of_ne a hwu]
      exact (bubblePerm_apply_of_ne b hwv x).symm

/-- Equation `\label{[a]vconjbyg}`: $\overline{g} [a]_u \overline{g}^{-1} = [a]_{g(u)}$. -/
theorem liftGraphIso_conj_bubblePerm {k : ℕ} {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    (φ : Γ ≃g Γ) (a : Equiv.Perm (Fin k)) (u : V) :
    liftGraphIso k φ * bubblePerm (Γ := Γ) a u * (liftGraphIso k φ)⁻¹ =
      bubblePerm (Γ := Γ) a (φ u) := by
  apply RelIso.ext; rintro ⟨x, w⟩
  rw [RelIso.mul_apply, RelIso.mul_apply]
  have hinv : (liftGraphIso k φ)⁻¹ (x, w) = (x, φ.symm w) := rfl
  rw [hinv]
  have hiff : φ.symm w = u ↔ w = φ u := RelIso.symm_apply_eq φ
  by_cases hw : w = φ u
  · rw [hiff.mpr hw, hw, bubblePerm_apply_self a u, liftGraphIso_apply]
    exact (bubblePerm_apply_self a (φ u) x).symm
  · have hne : φ.symm w ≠ u := fun h ↦ hw (hiff.mp h)
    rw [bubblePerm_apply_of_ne a hne, liftGraphIso_apply, φ.apply_symm_apply,
      bubblePerm_apply_of_ne a hw]

/-- Partition-part bubble product $\chi(a, P) \in \mathrm{Aut}(\Lambda)$ (`\label{chidef}`),
acting by $a$ on every bubble $\Sigma_v$ with $v \in P$ and trivially outside $P$. -/
noncomputable def partBubblePerm {k : ℕ} {V : Type*} {Γ : SimpleGraph V}
    (a : Equiv.Perm (Fin k)) (P : Set V) : lexGraph k Γ ≃g lexGraph k Γ := by
  classical
  exact
    { toFun := fun p ↦ (if p.2 ∈ P then a p.1 else p.1, p.2)
      invFun := fun p ↦ (if p.2 ∈ P then a⁻¹ p.1 else p.1, p.2)
      left_inv := fun p ↦ by dsimp; split_ifs <;> simp
      right_inv := fun p ↦ by dsimp; split_ifs <;> simp
      map_rel_iff' := Iff.rfl }

@[simp]
theorem partBubblePerm_apply_mem {k : ℕ} {V : Type*} {Γ : SimpleGraph V}
    (a : Equiv.Perm (Fin k)) {P : Set V} {v : V} (hv : v ∈ P) (x : Fin k) :
    partBubblePerm (Γ := Γ) a P (x, v) = (a x, v) := by
  classical
  change (if v ∈ P then a x else x, v) = (a x, v)
  simp [hv]

@[simp]
theorem partBubblePerm_apply_notMem {k : ℕ} {V : Type*} {Γ : SimpleGraph V}
    (a : Equiv.Perm (Fin k)) {P : Set V} {v : V} (hv : v ∉ P) (x : Fin k) :
    partBubblePerm (Γ := Γ) a P (x, v) = (x, v) := by
  classical
  change (if v ∈ P then a x else x, v) = (x, v)
  simp [hv]

/-- Product decomposition `\label{chidef}`: $\chi(a, P) = \prod_{v \in P} [a]_v$ on a finite
vertex type (expressed via `List.prod` over `(Finset.univ.filter (· ∈ P)).toList`). -/
theorem partBubblePerm_eq_listProd {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} (a : Equiv.Perm (Fin k)) (P : Set V) [DecidablePred (· ∈ P)] :
    partBubblePerm (Γ := Γ) a P =
      ((Finset.univ.filter (· ∈ P)).toList.map (fun v ↦ bubblePerm (Γ := Γ) a v)).prod := by
  apply RelIso.ext; rintro ⟨x, w⟩
  have hlist : ∀ (l : List V),
      (l.map (fun v ↦ bubblePerm (Γ := Γ) a v)).prod (x, w) =
        (if w ∈ l then (a ^ l.count w) x else x, w) := by
    intro l
    induction l with
    | nil => simp
    | cons u l ih =>
      rw [List.map_cons, List.prod_cons, RelIso.mul_apply, ih]
      by_cases hwu : w = u
      · subst hwu
        rw [bubblePerm_apply_self]
        by_cases hwl : w ∈ l
        · simp [hwl, pow_succ']
        · simp [hwl, List.count_eq_zero.mpr hwl]
      · rw [bubblePerm_apply_of_ne a hwu]
        simp [hwu, List.count_cons_of_ne (Ne.symm hwu)]
  have hnodup : (Finset.univ.filter (· ∈ P)).toList.Nodup := Finset.nodup_toList _
  rw [hlist]
  by_cases hw : w ∈ P
  · have hw_mem : w ∈ (Finset.univ.filter (· ∈ P)).toList := by simp [hw]
    have hcnt : (Finset.univ.filter (· ∈ P)).toList.count w = 1 :=
      List.count_eq_one_of_mem hnodup hw_mem
    rw [partBubblePerm_apply_mem a hw]
    simp [hw_mem, hcnt]
  · have hw_nmem : w ∉ (Finset.univ.filter (· ∈ P)).toList := by simp [hw]
    rw [partBubblePerm_apply_notMem a hw]
    simp [hw_nmem]

@[simp]
theorem partBubblePerm_one {k : ℕ} {V : Type*} {Γ : SimpleGraph V} (P : Set V) :
    partBubblePerm (Γ := Γ) (1 : Equiv.Perm (Fin k)) P = 1 := by
  apply RelIso.ext; rintro ⟨x, v⟩
  by_cases hv : v ∈ P
  · rw [partBubblePerm_apply_mem _ hv]; rfl
  · rw [partBubblePerm_apply_notMem _ hv]; rfl

/-- Equation `\label{chiproduct}`: $\chi(a, P) \chi(b, P) = \chi(ab, P)$. -/
@[simp]
theorem partBubblePerm_mul {k : ℕ} {V : Type*} {Γ : SimpleGraph V}
    (a b : Equiv.Perm (Fin k)) (P : Set V) :
    partBubblePerm (Γ := Γ) a P * partBubblePerm (Γ := Γ) b P =
      partBubblePerm (Γ := Γ) (a * b) P := by
  apply RelIso.ext; rintro ⟨x, v⟩
  rw [RelIso.mul_apply]
  by_cases hv : v ∈ P
  · rw [partBubblePerm_apply_mem b hv, partBubblePerm_apply_mem a hv,
      partBubblePerm_apply_mem (a * b) hv]
    rfl
  · rw [partBubblePerm_apply_notMem b hv, partBubblePerm_apply_notMem a hv,
      partBubblePerm_apply_notMem (a * b) hv]

@[simp]
theorem partBubblePerm_inv {k : ℕ} {V : Type*} {Γ : SimpleGraph V}
    (a : Equiv.Perm (Fin k)) (P : Set V) :
    (partBubblePerm (Γ := Γ) a P)⁻¹ = partBubblePerm (Γ := Γ) a⁻¹ P := by
  apply mul_left_cancel (a := partBubblePerm (Γ := Γ) a P)
  rw [mul_inv_cancel, partBubblePerm_mul, mul_inv_cancel, partBubblePerm_one]

/-- Equation `\label{chicommuting}`: $\chi(a, P) \chi(b, Q) = \chi(b, Q) \chi(a, P)$ for disjoint
sets $P$ and $Q$. -/
theorem partBubblePerm_comm {k : ℕ} {V : Type*} {Γ : SimpleGraph V}
    (a b : Equiv.Perm (Fin k)) {P Q : Set V} (hPQ : Disjoint P Q) :
    partBubblePerm (Γ := Γ) a P * partBubblePerm (Γ := Γ) b Q =
      partBubblePerm (Γ := Γ) b Q * partBubblePerm (Γ := Γ) a P := by
  apply RelIso.ext; rintro ⟨x, v⟩
  rw [RelIso.mul_apply, RelIso.mul_apply]
  by_cases hvP : v ∈ P
  · have hvQ : v ∉ Q := Set.disjoint_left.mp hPQ hvP
    rw [partBubblePerm_apply_notMem b hvQ, partBubblePerm_apply_mem a hvP]
    exact (partBubblePerm_apply_notMem b hvQ (a x)).symm
  · by_cases hvQ : v ∈ Q
    · rw [partBubblePerm_apply_mem b hvQ, partBubblePerm_apply_notMem a hvP,
        partBubblePerm_apply_notMem a hvP, partBubblePerm_apply_mem b hvQ]
    · rw [partBubblePerm_apply_notMem b hvQ, partBubblePerm_apply_notMem a hvP]
      exact (partBubblePerm_apply_notMem b hvQ x).symm

/-- Equation `\label{chiconjbyg}`: $\overline{g} \chi(a, P) \overline{g}^{-1} = \chi(a, g(P))$. -/
theorem liftGraphIso_conj_partBubblePerm {k : ℕ} {V : Type*} {Γ : SimpleGraph V}
    (φ : Γ ≃g Γ) (a : Equiv.Perm (Fin k)) (P : Set V) :
    liftGraphIso k φ * partBubblePerm (Γ := Γ) a P * (liftGraphIso k φ)⁻¹ =
      partBubblePerm (Γ := Γ) a (φ '' P) := by
  apply RelIso.ext; rintro ⟨x, w⟩
  rw [RelIso.mul_apply, RelIso.mul_apply]
  have hinv : (liftGraphIso k φ)⁻¹ (x, w) = (x, φ.symm w) := rfl
  rw [hinv]
  by_cases hw : w ∈ φ '' P
  · have hsymm : φ.symm w ∈ P := by
      obtain ⟨u, huP, rfl⟩ := hw
      simpa using huP
    rw [partBubblePerm_apply_mem a hsymm, liftGraphIso_apply, φ.apply_symm_apply,
      partBubblePerm_apply_mem a hw]
  · have hsymm : φ.symm w ∉ P := fun h ↦ hw ⟨φ.symm w, h, φ.apply_symm_apply w⟩
    rw [partBubblePerm_apply_notMem a hsymm, liftGraphIso_apply, φ.apply_symm_apply,
      partBubblePerm_apply_notMem a hw]

end Papers.arxiv_2508_12588
