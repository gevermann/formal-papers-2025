module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Tight analysis of the
   primal-dual method for edge-covering pliable set families", arXiv:2504.03910,
   https://arxiv.org/abs/2504.03910. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03910.LaminarTree

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# White Chains and Structural Chain Lemmas

Formalization of Definition `d:chain` and Lemmas `l:a`, `l:cases`, `l:9`, and `l:12` of
`arXiv:2504.03910`:

* Definition `d:chain` (`main.tex:401-411`): `WhiteChain` and its edge weights.
* Lemma `l:a` (`main.tex:567-577`): `whiteChain_core_inter_bottom`,
  `whiteChain_bottom_owns_of_a0_mem`, `whiteChain_len_eq_of_a_mem`, `whiteChain_len_of_b_mem`.
* Lemma `l:cases` (`main.tex:594-610`): `heavy_whiteChain_cases`.
* Lemma `l:9` (`main.tex:462-464`): `whiteChain_weight_le_five`,
  `whiteChain_bottom_black_of_weight_five`.
* Lemma `l:12` (`main.tex:637-647`): `badPair_whiteChains_upper_and_lower`.
* Sparsity parent-blackness helper (`sparse_parent_black_of_top_edge_in_U`) for Lemma `l:sparse`
  and Corollary `c:bad`.
-/

public section

namespace Papers.arxiv_2504_03910

open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V]

section WhiteChainDefs

/-- Definition `d:chain` (`main.tex:401-411`): a **white chain**
$\mathcal{S} = (S_1, \dots, S_\ell)$ in $\mathcal{L} \setminus \{V\}$ of length $\ell \ge 1$,
stored together with the unique child $S_0$ of $S_1$ as `sets : Fin (len + 1) → Finset V`. -/
structure WhiteChain (ℱ ℒ₀ : Finset (Finset V)) where
  /-- Length $\ell \ge 1$ of the white chain. -/
  len : ℕ
  /-- A white chain has at least one white set. -/
  len_pos : 1 ≤ len
  /-- The chain sets $S_0, S_1, \dots, S_\ell$, where $S_0$ is the child of $S_1$. -/
  sets : Fin (len + 1) → Finset V
  /-- $S_0 \in \mathcal{L}_0$. -/
  bottom_mem : sets 0 ∈ ℒ₀
  /-- Each $S_1, \dots, S_\ell$ lies in $\mathcal{L}_0$. -/
  chain_mem : ∀ i : Fin len, sets i.succ ∈ ℒ₀
  /-- Each $S_1, \dots, S_\ell$ is white in $\mathcal{L} \cup \{V\}$. -/
  chain_white : ∀ i : Fin len, IsWhiteSet ℱ (augLaminar ℒ₀) (sets i.succ)
  /-- $S_i$ is the unique child of $S_{i+1}$ in $\mathcal{L} \cup \{V\}$. -/
  chain_uniqueChild : ∀ i : Fin len,
    laminarChildren (augLaminar ℒ₀) (sets i.succ) = {sets i.castSucc}

/-- Every set `S_i` (`i : Fin (len + 1)`) of a white chain lies in `ℒ₀`. -/
theorem WhiteChain.mem_laminar {ℱ ℒ₀ : Finset (Finset V)} (𝒮 : WhiteChain ℱ ℒ₀)
    (i : Fin (𝒮.len + 1)) : 𝒮.sets i ∈ ℒ₀ := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact 𝒮.bottom_mem
  · exact 𝒮.chain_mem j

/-- The bottom set $S_0$ of a white chain. -/
def WhiteChain.bottom {ℱ ℒ₀ : Finset (Finset V)} (𝒮 : WhiteChain ℱ ℒ₀) : Finset V :=
  𝒮.sets 0

/-- The top set $S_\ell$ of a white chain. -/
def WhiteChain.top {ℱ ℒ₀ : Finset (Finset V)} (𝒮 : WhiteChain ℱ ℒ₀) : Finset V :=
  𝒮.sets (Fin.last 𝒮.len)

/-- `𝒮.bottom` equals `𝒮.sets 0`. -/
theorem WhiteChain.bottom_eq {ℱ ℒ₀ : Finset (Finset V)} (𝒮 : WhiteChain ℱ ℒ₀) :
    𝒮.bottom = 𝒮.sets 0 := by rfl

/-- `𝒮.top` equals `𝒮.sets (Fin.last 𝒮.len)`. -/
theorem WhiteChain.top_eq {ℱ ℒ₀ : Finset (Finset V)} (𝒮 : WhiteChain ℱ ℒ₀) :
    𝒮.top = 𝒮.sets (Fin.last 𝒮.len) := by rfl

/-- `𝒮.top` belongs to `ℒ₀`. -/
theorem WhiteChain.top_mem {ℱ ℒ₀ : Finset (Finset V)} (𝒮 : WhiteChain ℱ ℒ₀) :
    𝒮.top ∈ ℒ₀ :=
  𝒮.mem_laminar (Fin.last 𝒮.len)

/-- The edge $a_i b_{i+1} \in I$ covering $S_i$ for $i \in \{0, \dots, \ell\}$. -/
noncomputable def WhiteChain.edge {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (𝒮 : WhiteChain ℱ ℒ₀) (i : Fin (𝒮.len + 1)) : E :=
  edgeOfSet hwit (𝒮.sets i) (𝒮.mem_laminar i)

/-- Formula for `𝒮.edge hwit i`. -/
theorem WhiteChain.edge_eq {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (𝒮 : WhiteChain ℱ ℒ₀) (i : Fin (𝒮.len + 1)) :
    𝒮.edge hwit i = edgeOfSet hwit (𝒮.sets i) (𝒮.mem_laminar i) := by rfl

/-- The inner endpoint $a_i \in S_i$ of edge $a_i b_{i+1}$ (`main.tex:406`). -/
noncomputable def WhiteChain.a {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (𝒮 : WhiteChain ℱ ℒ₀) (i : Fin (𝒮.len + 1)) : V :=
  innerEnd hwit (𝒮.sets i) (𝒮.mem_laminar i)

/-- The outer endpoint $b_{i+1} \notin S_i$ of edge $a_i b_{i+1}$ (`main.tex:406`). -/
noncomputable def WhiteChain.bNext {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (𝒮 : WhiteChain ℱ ℒ₀) (i : Fin (𝒮.len + 1)) : V :=
  outerEnd hwit (𝒮.sets i) (𝒮.mem_laminar i)

/-- The weight $w(\mathcal{S}) = \sum_{i=0}^\ell w(a_i b_{i+1})$ of a white chain
(`main.tex:409`). -/
noncomputable def WhiteChain.weight {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (𝒮 : WhiteChain ℱ ℒ₀) : ℕ :=
  ∑ i : Fin (𝒮.len + 1), edgeWeight ends (cores ℱ) (𝒮.edge hwit i)

/-- Formula for `𝒮.weight hwit`. -/
theorem WhiteChain.weight_eq {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hwit : IsWitnessFamily ends I ℱ ℒ₀) (𝒮 : WhiteChain ℱ ℒ₀) :
    𝒮.weight hwit = ∑ i : Fin (𝒮.len + 1), edgeWeight ends (cores ℱ) (𝒮.edge hwit i) := by rfl

/-- Strict monotonicity of sets along a white chain: `S_i ⊂ S_{i+1}`. -/
theorem WhiteChain.sets_strict_step {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    (𝒮 : WhiteChain ℱ ℒ₀) (i : Fin 𝒮.len) :
    𝒮.sets i.castSucc ⊂ 𝒮.sets i.succ := by
  have hch : 𝒮.sets i.castSucc ∈ laminarChildren (augLaminar ℒ₀) (𝒮.sets i.succ) :=
    (𝒮.chain_uniqueChild i).symm ▸ mem_singleton_self _
  obtain ⟨_, hnu, hpar⟩ := mem_laminarChildren.mp hch
  have hne := hℱ.nonempty_of_mem (hsub (𝒮.mem_laminar i.castSucc))
  exact hpar ▸ (laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hne hnu).2.1

/-- Monotonicity of sets along a white chain: `i ≤ j → S_i ⊆ S_j`. -/
theorem WhiteChain.sets_mono {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    (𝒮 : WhiteChain ℱ ℒ₀) {i j : Fin (𝒮.len + 1)} (hij : i ≤ j) :
    𝒮.sets i ⊆ 𝒮.sets j := by
  have hnat : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < 𝒮.len + 1) →
      𝒮.sets ⟨k, by omega⟩ ⊆ 𝒮.sets ⟨k + d, hk⟩ := by
    intro d
    induction d with
    | zero => intro _ _; exact Subset.rfl
    | succ d ih =>
      intro k hk
      exact (ih k (by omega)).trans (𝒮.sets_strict_step hℱ hlam hsub ⟨k + d, by omega⟩).subset
  have hd : i.1 + (j.1 - i.1) = j.1 := Nat.add_sub_of_le hij
  have h := hnat (j.1 - i.1) i.1 (by omega)
  have hjeq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (𝒮.len + 1)) = j := Fin.ext hd
  rwa [hjeq] at h

/-- For `i : Fin 𝒮.len`, both $a_{i+1}$ and $b_{i+1}$ lie in $S_{i+1} \setminus S_i$. -/
theorem WhiteChain.a_bNext_mem_sdiff {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (𝒮 : WhiteChain ℱ ℒ₀) (i : Fin 𝒮.len) :
    𝒮.a hwit i.succ ∈ 𝒮.sets i.succ \ 𝒮.sets i.castSucc ∧
    𝒮.bNext hwit i.castSucc ∈ 𝒮.sets i.succ \ 𝒮.sets i.castSucc := by
  have hch : 𝒮.sets i.castSucc ∈ laminarChildren (augLaminar ℒ₀) (𝒮.sets i.succ) :=
    (𝒮.chain_uniqueChild i).symm ▸ mem_singleton_self _
  have hpar : laminarParent (augLaminar ℒ₀) (𝒮.sets i.castSucc) = 𝒮.sets i.succ :=
    (mem_laminarChildren.mp hch).2.2
  have hb := outerEnd_mem_parent_sdiff hℱ hlam hwit (𝒮.mem_laminar i.castSucc)
  rw [hpar] at hb
  have ha_mem : 𝒮.a hwit i.succ ∈ 𝒮.sets i.succ :=
    (edgeOfSet_ends_spec hwit (𝒮.mem_laminar i.succ)).2.2.1
  have ha_not : 𝒮.a hwit i.succ ∉ 𝒮.sets i.castSucc := by
    intro hmem
    have hsub := subset_of_innerEnd_mem hlam hwit (𝒮.mem_laminar i.succ)
      (mem_augLaminar.mpr (Or.inr (𝒮.mem_laminar i.castSucc))) hmem
    have hlt := 𝒮.sets_strict_step hℱ hlam hwit.subset i
    exact (Finset.ssubset_iff_subset_ne.mp hlt).2 (Finset.Subset.antisymm hlt.subset hsub)
  exact ⟨mem_sdiff.mpr ⟨ha_mem, ha_not⟩, hb⟩

/-- Every edge weight in a white chain satisfies the endpoint-indicator formula. -/
theorem WhiteChain.edge_weight_eq {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (i : Fin (𝒮.len + 1)) :
    (∀ C ∈ cores ℱ, ¬ (𝒮.a hwit i ∈ C ∧ 𝒮.bNext hwit i ∈ C)) ∧
    (𝒮.a hwit i ∈ coreUnion ℱ ∨ 𝒮.bNext hwit i ∈ coreUnion ℱ) ∧
    edgeWeight ends (cores ℱ) (𝒮.edge hwit i) =
      (if 𝒮.a hwit i ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit i ∈ coreUnion ℱ then 1 else 0) := by
  obtain ⟨heI, _, _, _, hend⟩ := edgeOfSet_ends_spec hwit (𝒮.mem_laminar i)
  exact edgeWeight_eq_indicators hℱ hend (hI_core _ heI)

/-- If a core `C` meets `S_{i+1} \ S_i` (for `i : Fin 𝒮.len`), then `C ∩ S_{i+1}` and
`C \ S_{i+1}` are both nonempty and `C.Crosses S_{i+1}`. -/
theorem WhiteChain.core_crosses_of_mem_sdiff {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    (𝒮 : WhiteChain ℱ ℒ₀) (i : Fin 𝒮.len) {C : Finset V} (hC : C ∈ cores ℱ)
    {x : V} (hxC : x ∈ C) (hxS : x ∈ 𝒮.sets i.succ \ 𝒮.sets i.castSucc) :
    (C ∩ 𝒮.sets i.succ).Nonempty ∧ (C \ 𝒮.sets i.succ).Nonempty ∧ C.Crosses (𝒮.sets i.succ) := by
  have hinter : (C ∩ 𝒮.sets i.succ).Nonempty :=
    ⟨x, mem_inter.mpr ⟨hxC, (mem_sdiff.mp hxS).1⟩⟩
  have hnotSub : ¬ C ⊆ 𝒮.sets i.succ := by
    intro hCS
    have hOw := owner_ssubset_of_white hℱ hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
      (𝒮.chain_white i) hC hCS
    have hCne := hℱ.nonempty_of_mem (cores_subset ℱ hC)
    have hOspec := owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hCne
    have hne_all : ∀ T ∈ augLaminar ℒ₀, T ≠ Finset.univ → T.Nonempty := by
      intro T hT hTnu
      rcases mem_augLaminar.mp hT with h | h
      · exact False.elim (hTnu h)
      · exact hℱ.nonempty_of_mem (hsub h)
    obtain ⟨ch, hch, hOch⟩ :=
      exists_child_superset hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hne_all
        (isWhiteSet_iff.mp (𝒮.chain_white i)).1 hOspec.1 hOw
    rw [𝒮.chain_uniqueChild i, mem_singleton] at hch
    subst hch
    exact (mem_sdiff.mp hxS).2 (hOch (hOspec.2.1 hxC))
  have hdiff : (C \ 𝒮.sets i.succ).Nonempty := Finset.sdiff_nonempty.mpr hnotSub
  have hcross : C.Crosses (𝒮.sets i.succ) := by
    rcases hℱ.core_subset_or_crosses (hsub (𝒮.chain_mem i)) hC hinter with hsubC | hcr
    · exact False.elim (hnotSub hsubC)
    · exact hcr.1
  exact ⟨hinter, hdiff, hcross⟩

end WhiteChainDefs

section LemmaA

/-- Lemma `l:a` part 0a (`main.tex:568`): if $S_0 \cap C \ne \emptyset$, then either
$a_1, b_1 \in C$, or $S_0$ or a descendant of $S_0$ owns $C$ (`owner C ⊆ S_0`). -/
theorem whiteChain_core_inter_bottom {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (𝒮 : WhiteChain ℱ ℒ₀) {C : Finset V} (hC : C ∈ cores ℱ)
    (hinter : (𝒮.bottom ∩ C).Nonempty) :
    (𝒮.a hwit ⟨1, by have := 𝒮.len_pos; omega⟩ ∈ C ∧ 𝒮.bNext hwit 0 ∈ C) ∨
      owner (augLaminar ℒ₀) C ⊆ 𝒮.bottom := by
  by_cases hCS₀ : C ⊆ 𝒮.bottom
  · right
    have hCne := hℱ.pliable.nonempty_of_mem (cores_subset ℱ hC)
    exact (owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hCne).2.2 𝒮.bottom
      (mem_augLaminar.mpr (Or.inr 𝒮.bottom_mem)) hCS₀
  · left
    have hdiff : (C \ 𝒮.bottom).Nonempty := Finset.sdiff_nonempty.mpr hCS₀
    have hinter' : (C ∩ 𝒮.bottom).Nonempty := Finset.inter_comm 𝒮.bottom C ▸ hinter
    let i0 : Fin 𝒮.len := ⟨0, 𝒮.len_pos⟩
    have hsubC : 𝒮.sets i0.succ \ 𝒮.sets i0.castSucc ⊆ C :=
      white_uniqueChild_sdiff_subset hℱ hlam hwit.subset (𝒮.chain_white i0)
        (𝒮.chain_uniqueChild i0) hC hinter' hdiff
    have hab := 𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit i0
    exact ⟨hsubC hab.1, hsubC hab.2⟩

/-- Lemma `l:a` part 0b (`main.tex:569`): if $a_0 \in C$ then $S_0$ owns $C$ (and in particular
$S_0$ is black). -/
theorem whiteChain_bottom_owns_of_a0_mem {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) {C : Finset V} (hC : C ∈ cores ℱ)
    (ha0 : 𝒮.a hwit 0 ∈ C) :
    owner (augLaminar ℒ₀) C = 𝒮.bottom ∧ IsBlackSet ℱ (augLaminar ℒ₀) 𝒮.bottom := by
  have ha0S₀ : 𝒮.a hwit 0 ∈ 𝒮.bottom := (edgeOfSet_ends_spec hwit 𝒮.bottom_mem).2.2.1
  have hinter : (𝒮.bottom ∩ C).Nonempty := ⟨𝒮.a hwit 0, mem_inter.mpr ⟨ha0S₀, ha0⟩⟩
  rcases whiteChain_core_inter_bottom hℱ hlam hwit 𝒮 hC hinter with ⟨_, hb1C⟩ | hOsub
  · exfalso
    exact (𝒮.edge_weight_eq hℱ.pliable hwit hI_core 0).1 C hC ⟨ha0, hb1C⟩
  · have hCne := hℱ.pliable.nonempty_of_mem (cores_subset ℱ hC)
    have hOspec := owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hCne
    have hS₀sub : 𝒮.bottom ⊆ owner (augLaminar ℒ₀) C :=
      subset_of_innerEnd_mem hlam hwit 𝒮.bottom_mem hOspec.1 (hOspec.2.1 ha0)
    have heq : owner (augLaminar ℒ₀) C = 𝒮.bottom := Finset.Subset.antisymm hOsub hS₀sub
    exact ⟨heq, isBlackSet_iff.mpr ⟨mem_augLaminar.mpr (Or.inr 𝒮.bottom_mem), C, hC, heq⟩⟩

/-- Lemma `l:a` part (i) (`main.tex:572`): for $1 \le i \le \ell$, if $a_i \in C$ then
$i = \ell$. -/
theorem whiteChain_len_eq_of_a_mem {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) {i : Fin 𝒮.len} {C : Finset V} (hC : C ∈ cores ℱ)
    (hai : 𝒮.a hwit i.succ ∈ C) :
    i.1 + 1 = 𝒮.len := by
  by_contra hne
  have hlt : i.1 + 1 < 𝒮.len := by omega
  let j : Fin 𝒮.len := ⟨i.1 + 1, hlt⟩
  have hab := 𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit i
  obtain ⟨hinter, hdiff, _⟩ :=
    𝒮.core_crosses_of_mem_sdiff hℱ.pliable hlam hwit.subset i hC hai hab.1
  have hcast : j.castSucc = i.succ := Fin.ext rfl
  rw [← hcast] at hinter hdiff
  have hsubC : 𝒮.sets j.succ \ 𝒮.sets j.castSucc ⊆ C :=
    white_uniqueChild_sdiff_subset hℱ hlam hwit.subset (𝒮.chain_white j) (𝒮.chain_uniqueChild j)
      hC hinter hdiff
  have hbnext : 𝒮.bNext hwit j.castSucc ∈ C :=
    hsubC (𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit j).2
  rw [hcast] at hbnext
  exact (𝒮.edge_weight_eq hℱ.pliable hwit hI_core i.succ).1 C hC ⟨hai, hbnext⟩

/-- Lemma `l:a` part (ii) (`main.tex:574-575`): for $1 \le i \le \ell$, if $b_i \in C$, then either
$\ell = i$, or $\ell = i + 1$ and $a_{i+1}, b_{i+1} \in C$. -/
theorem whiteChain_len_of_b_mem {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) {i : Fin 𝒮.len} {C : Finset V} (hC : C ∈ cores ℱ)
    (hbi : 𝒮.bNext hwit i.castSucc ∈ C) :
    i.1 + 1 = 𝒮.len ∨
      ∃ hlt : i.1 + 1 < 𝒮.len,
        i.1 + 2 = 𝒮.len ∧
        𝒮.a hwit ⟨i.1 + 2, by omega⟩ ∈ C ∧
        𝒮.bNext hwit ⟨i.1 + 1, by omega⟩ ∈ C := by
  by_cases heq : i.1 + 1 = 𝒮.len
  · exact Or.inl heq
  · right
    have hlt : i.1 + 1 < 𝒮.len := by omega
    let j : Fin 𝒮.len := ⟨i.1 + 1, hlt⟩
    have hab := 𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit i
    obtain ⟨hinter, hdiff, _⟩ :=
      𝒮.core_crosses_of_mem_sdiff hℱ.pliable hlam hwit.subset i hC hbi hab.2
    have hcast : j.castSucc = i.succ := Fin.ext rfl
    rw [← hcast] at hinter hdiff
    have hsubC : 𝒮.sets j.succ \ 𝒮.sets j.castSucc ⊆ C :=
      white_uniqueChild_sdiff_subset hℱ hlam hwit.subset (𝒮.chain_white j) (𝒮.chain_uniqueChild j)
        hC hinter hdiff
    have habj := 𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit j
    have hajC : 𝒮.a hwit j.succ ∈ C := hsubC habj.1
    have hbjC : 𝒮.bNext hwit j.castSucc ∈ C := hsubC habj.2
    have hlen : j.1 + 1 = 𝒮.len := whiteChain_len_eq_of_a_mem hℱ hlam hwit hI_core 𝒮 hC hajC
    exact ⟨hlt, hlen, hajC, hbjC⟩

end LemmaA

section LemmaCasesAndNine

/-- Full structural classification of any white chain (`main.tex:462-464, 594-620`). -/
theorem whiteChain_structure {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) :
    (𝒮.len = 1) ∨
    (∃ h2 : 𝒮.len = 2,
      𝒮.a hwit ⟨1, by omega⟩ ∉ coreUnion ℱ ∧
      ((∃ C ∈ cores ℱ,
          𝒮.bNext hwit ⟨0, by omega⟩ ∈ C ∧
          𝒮.bNext hwit ⟨1, by omega⟩ ∈ C ∧
          𝒮.a hwit ⟨2, by omega⟩ ∈ C) ∨
       (𝒮.bNext hwit ⟨0, by omega⟩ ∉ coreUnion ℱ ∧
        𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ ∧
        𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ))) ∨
    (∃ h3 : 𝒮.len = 3,
      𝒮.a hwit ⟨1, by omega⟩ ∉ coreUnion ℱ ∧
      𝒮.bNext hwit ⟨0, by omega⟩ ∉ coreUnion ℱ ∧
      𝒮.a hwit ⟨2, by omega⟩ ∉ coreUnion ℱ ∧
      𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ ∧
      ∃ C ∈ cores ℱ,
        𝒮.bNext hwit ⟨1, by omega⟩ ∈ C ∧
        𝒮.bNext hwit ⟨2, by omega⟩ ∈ C ∧
        𝒮.a hwit ⟨3, by omega⟩ ∈ C) := by
  by_cases h1 : 𝒮.len = 1
  · exact Or.inl h1
  · have hge2 : 2 ≤ 𝒮.len := by have := 𝒮.len_pos; omega
    let i0 : Fin 𝒮.len := ⟨0, 𝒮.len_pos⟩
    have ha1_not : 𝒮.a hwit ⟨1, by omega⟩ ∉ coreUnion ℱ := by
      intro hmem
      obtain ⟨C, hC, ha1C⟩ := mem_coreUnion.mp hmem
      have heq := whiteChain_len_eq_of_a_mem hℱ hlam hwit hI_core 𝒮 (i := i0) hC ha1C
      dsimp only [i0] at heq
      omega
    have hb2_mem : 𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ := by
      rcases (𝒮.edge_weight_eq hℱ.pliable hwit hI_core ⟨1, by omega⟩).2.1 with h | h
      · exact False.elim (ha1_not h)
      · exact h
    by_cases hb1 : 𝒮.bNext hwit ⟨0, by omega⟩ ∈ coreUnion ℱ
    · obtain ⟨C, hC, hb1C⟩ := mem_coreUnion.mp hb1
      rcases whiteChain_len_of_b_mem hℱ hlam hwit hI_core 𝒮 (i := i0) hC hb1C with heq |
        ⟨_, hlen2, ha2C, hb2C⟩
      · dsimp only [i0] at heq; omega
      · right; left
        exact ⟨hlen2.symm, ha1_not, Or.inl ⟨C, hC, hb1C, hb2C, ha2C⟩⟩
    · have ha0_mem : 𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ := by
        rcases (𝒮.edge_weight_eq hℱ.pliable hwit hI_core ⟨0, by omega⟩).2.1 with h | h
        · exact h
        · exact False.elim (hb1 h)
      obtain ⟨C, hC, hb2C⟩ := mem_coreUnion.mp hb2_mem
      let i1 : Fin 𝒮.len := ⟨1, by omega⟩
      rcases whiteChain_len_of_b_mem hℱ hlam hwit hI_core 𝒮 (i := i1) hC hb2C with hlen2 |
        ⟨_, hlen3, ha3C, hb3C⟩
      · right; left
        dsimp only [i1] at hlen2
        exact ⟨hlen2.symm, ha1_not, Or.inr ⟨hb1, ha0_mem, hb2_mem⟩⟩
      · have ha2_not : 𝒮.a hwit ⟨2, by omega⟩ ∉ coreUnion ℱ := by
          intro hmem
          obtain ⟨C', hC', ha2C'⟩ := mem_coreUnion.mp hmem
          have heq := whiteChain_len_eq_of_a_mem hℱ hlam hwit hI_core 𝒮 (i := i1) hC' ha2C'
          dsimp only [i1, Fin.val_mk] at heq hlen3
          omega
        right; right
        dsimp only [i1] at hlen3
        exact ⟨hlen3.symm, ha1_not, hb1, ha2_not, ha0_mem, C, hC, hb2C, hb3C, ha3C⟩

/-- Weight expansion for a white chain of length `1`. -/
private theorem whiteChain_weight_len1 {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (h1 : 𝒮.len = 1) :
    𝒮.weight hwit =
      (if 𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨0, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.a hwit ⟨1, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ then 1 else 0) := by
  classical
  have hsum : 𝒮.weight hwit =
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨0, by omega⟩) +
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨1, by omega⟩) := by
    unfold WhiteChain.weight
    have huniv : (Finset.univ : Finset (Fin (𝒮.len + 1))) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext c
      simp only [mem_univ, mem_insert, mem_singleton, true_iff, Fin.ext_iff]
      omega
    rw [huniv, Finset.sum_insert, Finset.sum_singleton]
    simp [Fin.ext_iff]
  have hw0 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨0, by omega⟩).2.2
  have hw1 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨1, by omega⟩).2.2
  rw [hsum, hw0, hw1]
  omega

/-- Weight expansion for a white chain of length `2`. -/
private theorem whiteChain_weight_len2 {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (h2 : 𝒮.len = 2) :
    𝒮.weight hwit =
      (if 𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨0, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.a hwit ⟨1, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.a hwit ⟨2, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨2, by omega⟩ ∈ coreUnion ℱ then 1 else 0) := by
  classical
  have hsum : 𝒮.weight hwit =
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨0, by omega⟩) +
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨1, by omega⟩) +
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨2, by omega⟩) := by
    unfold WhiteChain.weight
    have huniv : (Finset.univ : Finset (Fin (𝒮.len + 1))) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext c
      simp only [mem_univ, mem_insert, mem_singleton, true_iff, Fin.ext_iff]
      omega
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · omega
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  have hw0 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨0, by omega⟩).2.2
  have hw1 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨1, by omega⟩).2.2
  have hw2 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨2, by omega⟩).2.2
  rw [hsum, hw0, hw1, hw2]
  omega

/-- Weight expansion for a white chain of length `3`. -/
private theorem whiteChain_weight_len3 {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (h3 : 𝒮.len = 3) :
    𝒮.weight hwit =
      (if 𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨0, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.a hwit ⟨1, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.a hwit ⟨2, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨2, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.a hwit ⟨3, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
      (if 𝒮.bNext hwit ⟨3, by omega⟩ ∈ coreUnion ℱ then 1 else 0) := by
  classical
  have hsum : 𝒮.weight hwit =
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨0, by omega⟩) +
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨1, by omega⟩) +
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨2, by omega⟩) +
      edgeWeight ends (cores ℱ) (𝒮.edge hwit ⟨3, by omega⟩) := by
    unfold WhiteChain.weight
    have huniv : (Finset.univ : Finset (Fin (𝒮.len + 1))) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
      ext c
      simp only [mem_univ, mem_insert, mem_singleton, true_iff, Fin.ext_iff]
      omega
    rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · omega
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  have hw0 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨0, by omega⟩).2.2
  have hw1 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨1, by omega⟩).2.2
  have hw2 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨2, by omega⟩).2.2
  have hw3 := (𝒮.edge_weight_eq hℱ hwit hI_core ⟨3, by omega⟩).2.2
  rw [hsum, hw0, hw1, hw2, hw3]
  omega

/-- Lemma `l:cases` (`main.tex:594-610`): partial characterization of heavy white chains
($w(\mathcal{S}) \ge 3$). The four cases (1), (2a), (2b), (3) are mutually exclusive. -/
theorem heavy_whiteChain_cases {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (hheavy : 3 ≤ 𝒮.weight hwit) :
    (∃ h1 : 𝒮.len = 1,
      3 ≤ (if 𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
          (if 𝒮.bNext hwit ⟨0, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
          (if 𝒮.a hwit ⟨1, by omega⟩ ∈ coreUnion ℱ then 1 else 0) +
          (if 𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ then 1 else 0)) ∨
    (∃ h2 : 𝒮.len = 2,
      𝒮.a hwit ⟨1, by omega⟩ ∉ coreUnion ℱ ∧
      ((∃ C ∈ cores ℱ,
          𝒮.bNext hwit ⟨0, by omega⟩ ∈ C ∧
          𝒮.bNext hwit ⟨1, by omega⟩ ∈ C ∧
          𝒮.a hwit ⟨2, by omega⟩ ∈ C) ∨
       (𝒮.bNext hwit ⟨0, by omega⟩ ∉ coreUnion ℱ ∧
        𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ ∧
        𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ ∧
        (𝒮.a hwit ⟨2, by omega⟩ ∈ coreUnion ℱ ∨ 𝒮.bNext hwit ⟨2, by omega⟩ ∈ coreUnion ℱ)))) ∨
    (∃ h3 : 𝒮.len = 3,
      𝒮.a hwit ⟨1, by omega⟩ ∉ coreUnion ℱ ∧
      𝒮.bNext hwit ⟨0, by omega⟩ ∉ coreUnion ℱ ∧
      𝒮.a hwit ⟨2, by omega⟩ ∉ coreUnion ℱ ∧
      𝒮.a hwit ⟨0, by omega⟩ ∈ coreUnion ℱ ∧
      ∃ C ∈ cores ℱ,
        𝒮.bNext hwit ⟨1, by omega⟩ ∈ C ∧
        𝒮.bNext hwit ⟨2, by omega⟩ ∈ C ∧
        𝒮.a hwit ⟨3, by omega⟩ ∈ C) := by
  classical
  rcases whiteChain_structure hℱ hlam hwit hI_core 𝒮 with h1 | ⟨h2, ha1, h2ab⟩ | h3
  · left
    refine ⟨h1, ?_⟩
    rw [← whiteChain_weight_len1 hℱ.pliable hwit hI_core 𝒮 h1]
    exact hheavy
  · right; left
    refine ⟨h2, ha1, ?_⟩
    rcases h2ab with h2a | ⟨hb1, ha0, hb2⟩
    · exact Or.inl h2a
    · right
      refine ⟨hb1, ha0, hb2, ?_⟩
      have hw := whiteChain_weight_len2 hℱ.pliable hwit hI_core 𝒮 h2
      by_contra hneither
      push Not at hneither
      simp only [ha1, hb1, ha0, hb2, hneither.1, hneither.2, ↓reduceIte] at hw
      omega
  · right; right
    exact h3

/-- Lemma `l:9` (`main.tex:462-464`): for any white chain $\mathcal{S}$, $w(\mathcal{S}) \le 5$;
moreover, if $w(\mathcal{S}) = 5$ then $a_0, a_\ell, b_{\ell+1} \in U$ and $S_0$ is black. -/
theorem whiteChain_weight_le_five {ends : E → Sym2 V} {I : Finset E} {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) :
    𝒮.weight hwit ≤ 5 ∧
    (𝒮.weight hwit = 5 →
      𝒮.a hwit 0 ∈ coreUnion ℱ ∧
      𝒮.a hwit (Fin.last 𝒮.len) ∈ coreUnion ℱ ∧
      𝒮.bNext hwit (Fin.last 𝒮.len) ∈ coreUnion ℱ ∧
      IsBlackSet ℱ (augLaminar ℒ₀) 𝒮.bottom) := by
  classical
  have hblack_of_a0 : 𝒮.a hwit 0 ∈ coreUnion ℱ → IsBlackSet ℱ (augLaminar ℒ₀) 𝒮.bottom := by
    intro ha0
    obtain ⟨C, hC, ha0C⟩ := mem_coreUnion.mp ha0
    exact (whiteChain_bottom_owns_of_a0_mem hℱ hlam hwit hI_core 𝒮 hC ha0C).2
  rcases whiteChain_structure hℱ hlam hwit hI_core 𝒮 with h1 | ⟨h2, ha1, h2ab⟩ |
    ⟨h3, ha1, hb1, ha2, ha0, C, hC, hb2C, hb3C, ha3C⟩
  · have hw := whiteChain_weight_len1 hℱ.pliable hwit hI_core 𝒮 h1
    refine ⟨by split_ifs at hw <;> omega, fun h5 ↦ by split_ifs at hw <;> omega⟩
  · have hw := whiteChain_weight_len2 hℱ.pliable hwit hI_core 𝒮 h2
    rcases h2ab with ⟨C, hC, hb1C, hb2C, ha2C⟩ | ⟨hb1, ha0, hb2⟩
    · have hb1U : 𝒮.bNext hwit ⟨0, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, hb1C⟩
      have hb2U : 𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, hb2C⟩
      have ha2U : 𝒮.a hwit ⟨2, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, ha2C⟩
      simp only [ha1, hb1U, hb2U, ha2U, ↓reduceIte] at hw
      refine ⟨by split_ifs at hw <;> omega, fun h5 ↦ ?_⟩
      have ha0U : 𝒮.a hwit 0 ∈ coreUnion ℱ := by
        by_contra h
        have h' : 𝒮.a hwit ⟨0, by omega⟩ ∉ coreUnion ℱ := h
        simp only [h', ↓reduceIte] at hw
        split_ifs at hw <;> omega
      have hb3U : 𝒮.bNext hwit ⟨2, by omega⟩ ∈ coreUnion ℱ := by
        by_contra h
        simp only [h, ↓reduceIte] at hw
        split_ifs at hw <;> omega
      have hlast : Fin.last 𝒮.len = ⟨2, by omega⟩ := Fin.ext h2
      rw [hlast]
      exact ⟨ha0U, ha2U, hb3U, hblack_of_a0 ha0U⟩
    · simp only [ha1, hb1, ha0, hb2, ↓reduceIte] at hw
      refine ⟨by split_ifs at hw <;> omega, fun h5 ↦ by split_ifs at hw <;> omega⟩
  · have hw := whiteChain_weight_len3 hℱ.pliable hwit hI_core 𝒮 h3
    have hb2U : 𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, hb2C⟩
    have hb3U : 𝒮.bNext hwit ⟨2, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, hb3C⟩
    have ha3U : 𝒮.a hwit ⟨3, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, ha3C⟩
    simp only [ha1, hb1, ha2, ha0, hb2U, hb3U, ha3U, ↓reduceIte] at hw
    refine ⟨by split_ifs at hw <;> omega, fun h5 ↦ ?_⟩
    have hb4U : 𝒮.bNext hwit ⟨3, by omega⟩ ∈ coreUnion ℱ := by
      by_contra h
      simp only [h, ↓reduceIte] at hw
      omega
    have hlast : Fin.last 𝒮.len = ⟨3, by omega⟩ := Fin.ext h3
    have ha0' : 𝒮.a hwit 0 ∈ coreUnion ℱ := ha0
    rw [hlast]
    exact ⟨ha0', ha3U, hb4U, hblack_of_a0 ha0'⟩

/-- Convenience corollary of Lemma `l:9` (`main.tex:463`): if $w(\mathcal{S}) = 5$ then $S_0$ is
black. -/
theorem whiteChain_bottom_black_of_weight_five {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (h5 : 𝒮.weight hwit = 5) :
    IsBlackSet ℱ (augLaminar ℒ₀) 𝒮.bottom :=
  ((whiteChain_weight_le_five hℱ hlam hwit hI_core 𝒮).2 h5).2.2.2

/-- If a white chain has weight $4$, then either $S_0$ is black or both $a_\ell, b_{\ell+1} \in U$
(used in Lemma `l:sparse`, `main.tex:749-751`). -/
theorem whiteChain_weight_four_ends {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (h4 : 𝒮.weight hwit = 4) :
    IsBlackSet ℱ (augLaminar ℒ₀) 𝒮.bottom ∨
      (𝒮.a hwit (Fin.last 𝒮.len) ∈ coreUnion ℱ ∧ 𝒮.bNext hwit (Fin.last 𝒮.len) ∈ coreUnion ℱ) := by
  classical
  have hblack_of_a0 : 𝒮.a hwit 0 ∈ coreUnion ℱ → IsBlackSet ℱ (augLaminar ℒ₀) 𝒮.bottom := by
    intro ha0
    obtain ⟨C, hC, ha0C⟩ := mem_coreUnion.mp ha0
    exact (whiteChain_bottom_owns_of_a0_mem hℱ hlam hwit hI_core 𝒮 hC ha0C).2
  rcases whiteChain_structure hℱ hlam hwit hI_core 𝒮 with h1 | ⟨h2, ha1, h2ab⟩ |
    ⟨h3, _, _, _, ha0, _, _, _, _, _⟩
  · have hw := whiteChain_weight_len1 hℱ.pliable hwit hI_core 𝒮 h1
    have ha0U : 𝒮.a hwit 0 ∈ coreUnion ℱ := by
      by_contra h
      have h' : 𝒮.a hwit ⟨0, by omega⟩ ∉ coreUnion ℱ := h
      simp only [h', ↓reduceIte] at hw
      split_ifs at hw <;> omega
    exact Or.inl (hblack_of_a0 ha0U)
  · have hw := whiteChain_weight_len2 hℱ.pliable hwit hI_core 𝒮 h2
    rcases h2ab with ⟨C, hC, hb1C, hb2C, ha2C⟩ | ⟨_, ha0, _⟩
    · have hb1U : 𝒮.bNext hwit ⟨0, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, hb1C⟩
      have hb2U : 𝒮.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, hb2C⟩
      have ha2U : 𝒮.a hwit ⟨2, by omega⟩ ∈ coreUnion ℱ := mem_coreUnion.mpr ⟨C, hC, ha2C⟩
      simp only [ha1, hb1U, hb2U, ha2U, ↓reduceIte] at hw
      by_cases ha0U : 𝒮.a hwit 0 ∈ coreUnion ℱ
      · exact Or.inl (hblack_of_a0 ha0U)
      · right
        have ha0' : 𝒮.a hwit ⟨0, by omega⟩ ∉ coreUnion ℱ := ha0U
        have hb3U : 𝒮.bNext hwit ⟨2, by omega⟩ ∈ coreUnion ℱ := by
          by_contra h
          simp only [ha0', h, ↓reduceIte] at hw
          omega
        have hlast : Fin.last 𝒮.len = ⟨2, by omega⟩ := Fin.ext h2
        rw [hlast]
        exact ⟨ha2U, hb3U⟩
    · exact Or.inl (hblack_of_a0 ha0)
  · exact Or.inl (hblack_of_a0 ha0)

/-- Every heavy white chain has a core hitting `S_ℓ \ S_{ℓ-1}`. -/
theorem heavy_whiteChain_exists_core_in_top_sdiff {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (hheavy : 3 ≤ 𝒮.weight hwit) :
    ∃ C ∈ cores ℱ, ∃ x ∈ 𝒮.top \ 𝒮.sets ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩, x ∈ C := by
  classical
  rcases heavy_whiteChain_cases hℱ hlam hwit hI_core 𝒮 hheavy with
    ⟨h1, h3⟩ | ⟨h2, _, h2ab⟩ | ⟨h3, _, _, _, _, C, hC, _, _, ha3C⟩
  · have hor : 𝒮.a hwit ⟨1, by omega⟩ ∈ coreUnion ℱ ∨ 𝒮.bNext hwit ⟨0, by omega⟩ ∈ coreUnion ℱ := by
      by_contra h; push Not at h
      simp only [h.1, h.2, ↓reduceIte] at h3
      split_ifs at h3 <;> omega
    have hab := 𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit ⟨0, by omega⟩
    have htop : 𝒮.top = 𝒮.sets ⟨1, by omega⟩ := congrArg 𝒮.sets (Fin.ext h1)
    have hprev : 𝒮.sets ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩ = 𝒮.sets ⟨0, by omega⟩ :=
      congrArg 𝒮.sets (Fin.ext (by dsimp only; omega))
    rw [htop, hprev]
    rcases hor with ha1 | hb1
    · obtain ⟨C, hC, hx⟩ := mem_coreUnion.mp ha1
      exact ⟨C, hC, _, hab.1, hx⟩
    · obtain ⟨C, hC, hx⟩ := mem_coreUnion.mp hb1
      exact ⟨C, hC, _, hab.2, hx⟩
  · have hab := 𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit ⟨1, by omega⟩
    have htop : 𝒮.top = 𝒮.sets ⟨2, by omega⟩ := congrArg 𝒮.sets (Fin.ext h2)
    have hprev : 𝒮.sets ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩ = 𝒮.sets ⟨1, by omega⟩ :=
      congrArg 𝒮.sets (Fin.ext (by dsimp only; omega))
    rw [htop, hprev]
    rcases h2ab with ⟨C, hC, _, hb2C, _⟩ | ⟨_, _, hb2U, _⟩
    · exact ⟨C, hC, _, hab.2, hb2C⟩
    · obtain ⟨C, hC, hb2C⟩ := mem_coreUnion.mp hb2U
      exact ⟨C, hC, _, hab.2, hb2C⟩
  · have hab := 𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit ⟨2, by omega⟩
    have htop : 𝒮.top = 𝒮.sets ⟨3, by omega⟩ := congrArg 𝒮.sets (Fin.ext h3)
    have hprev : 𝒮.sets ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩ = 𝒮.sets ⟨2, by omega⟩ :=
      congrArg 𝒮.sets (Fin.ext (by dsimp only; omega))
    rw [htop, hprev]
    exact ⟨C, hC, _, hab.1, ha3C⟩

/-- Corollary: every heavy white chain has a core crossing its top set `𝒮.top`. -/
theorem heavy_whiteChain_exists_crossing_core {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀) (hheavy : 3 ≤ 𝒮.weight hwit) :
    ∃ C ∈ cores ℱ, C.Crosses 𝒮.top := by
  obtain ⟨C, hC, x, hxS, hxC⟩ :=
    heavy_whiteChain_exists_core_in_top_sdiff hℱ hlam hwit hI_core 𝒮 hheavy
  let iLast : Fin 𝒮.len := ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩
  have hsucc : iLast.succ = Fin.last 𝒮.len := Fin.ext (by simp [iLast]; have := 𝒮.len_pos; omega)
  have hcast : iLast.castSucc = ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩ := Fin.ext rfl
  have hxS' : x ∈ 𝒮.sets iLast.succ \ 𝒮.sets iLast.castSucc := by
    rwa [hsucc, hcast]
  have hcr := (𝒮.core_crosses_of_mem_sdiff hℱ.pliable hlam hwit.subset iLast hC hxC hxS').2.2
  rw [hsucc] at hcr
  exact ⟨C, hC, hcr⟩

end LemmaCasesAndNine

section LemmaTwelveAndSparseParent

/-- Helper for Lemma `l:12`: a core meeting `𝒮.top \ S_{ℓ-1}` has nonempty intersection with
and nonempty difference from `𝒮'.bottom`. -/
private theorem core_in_lower_crosses_upper_bottom {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsPliable ℱ) (hlam : IsLaminar ℒ₀) (hsub : ℒ₀ ⊆ ℱ)
    (𝒮 𝒮' : WhiteChain ℱ ℒ₀)
    (hbelow : 𝒮.top ⊂ 𝒮'.bottom)
    (hwhite_between : ∀ X ∈ augLaminar ℒ₀, 𝒮.top ⊂ X → X ⊆ 𝒮'.bottom →
      IsWhiteSet ℱ (augLaminar ℒ₀) X)
    {C : Finset V} (hC : C ∈ cores ℱ)
    {x : V} (hxC : x ∈ C) (hxS : x ∈ 𝒮.top \ 𝒮.sets ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩) :
    (C ∩ 𝒮'.bottom).Nonempty ∧ (C \ 𝒮'.bottom).Nonempty := by
  have hinter : (C ∩ 𝒮'.bottom).Nonempty :=
    ⟨x, mem_inter.mpr ⟨hxC, hbelow.subset (mem_sdiff.mp hxS).1⟩⟩
  have hnotSub : ¬ C ⊆ 𝒮'.bottom := by
    intro hCsub
    have hCne := hℱ.nonempty_of_mem (cores_subset ℱ hC)
    have hOspec := owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hCne
    have hO_le : owner (augLaminar ℒ₀) C ⊆ 𝒮'.bottom :=
      hOspec.2.2 𝒮'.bottom (mem_augLaminar.mpr (Or.inr 𝒮'.bottom_mem)) hCsub
    have hO_black : IsBlackSet ℱ (augLaminar ℒ₀) (owner (augLaminar ℒ₀) C) :=
      isBlackSet_iff.mpr ⟨hOspec.1, C, hC, rfl⟩
    let iLast : Fin 𝒮.len := ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩
    have hsucc : iLast.succ = Fin.last 𝒮.len :=
      Fin.ext (by simp [iLast]; have := 𝒮.len_pos; omega)
    have hnod := hlam.of_augLaminar.nestedOrDisjoint hOspec.1
      (mem_augLaminar.mpr (Or.inr 𝒮.top_mem))
    rw [Finset.nestedOrDisjoint_def] at hnod
    rcases hnod with h1 | h2 | h3
    · have hne : owner (augLaminar ℒ₀) C ≠ 𝒮.top := by
        intro heq
        have hw := 𝒮.chain_white iLast
        rw [hsucc, ← 𝒮.top_eq] at hw
        exact (isWhiteSet_iff.mp hw).2 (heq ▸ hO_black)
      have hlt : owner (augLaminar ℒ₀) C ⊂ 𝒮.top := Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne⟩
      have hne_all : ∀ T ∈ augLaminar ℒ₀, T ≠ Finset.univ → T.Nonempty := by
        intro T hT hTnu
        rcases mem_augLaminar.mp hT with h | h
        · exact False.elim (hTnu h)
        · exact hℱ.nonempty_of_mem (hsub h)
      obtain ⟨ch, hch, hOch⟩ :=
        exists_child_superset hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hne_all
          (mem_augLaminar.mpr (Or.inr 𝒮.top_mem)) hOspec.1 hlt
      have huc := 𝒮.chain_uniqueChild iLast
      rw [hsucc, ← 𝒮.top_eq] at huc
      rw [huc, mem_singleton] at hch
      subst hch
      exact (mem_sdiff.mp hxS).2 (hOch (hOspec.2.1 hxC))
    · by_cases heq : 𝒮.top = owner (augLaminar ℒ₀) C
      · have hw := 𝒮.chain_white iLast
        rw [hsucc, ← 𝒮.top_eq] at hw
        exact (isWhiteSet_iff.mp hw).2 (heq ▸ hO_black)
      · have hlt : 𝒮.top ⊂ owner (augLaminar ℒ₀) C := Finset.ssubset_iff_subset_ne.mpr ⟨h2, heq⟩
        exact (isWhiteSet_iff.mp (hwhite_between _ hOspec.1 hlt hO_le)).2 hO_black
    · exact Finset.disjoint_left.mp h3 (hOspec.2.1 hxC) (mem_sdiff.mp hxS).1
  exact ⟨hinter, Finset.sdiff_nonempty.mpr hnotSub⟩

/-- Lemma `l:12` (`main.tex:637-667`): for two heavy white chains `𝒮` and `𝒮'` with
`𝒮.top ⊂ 𝒮'.bottom` and no black set `X ∈ augLaminar ℒ₀` satisfying `𝒮.top ⊂ X ⊆ 𝒮'.bottom`:
1. `w(𝒮') = 3`, `ℓ' = 1`, `a'_0 ∉ U` (and `a'_1, b'_2 ∈ U`),
2. `w(𝒮) ≤ 4`, and if `ℓ = 1` then `a_0 ∈ U`. -/
theorem badPair_whiteChains_upper_and_lower {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hlam : IsLaminar ℒ₀) (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 𝒮' : WhiteChain ℱ ℒ₀)
    (hheavy : 3 ≤ 𝒮.weight hwit) (hheavy' : 3 ≤ 𝒮'.weight hwit)
    (hbelow : 𝒮.top ⊂ 𝒮'.bottom)
    (hwhite_between : ∀ X ∈ augLaminar ℒ₀, 𝒮.top ⊂ X → X ⊆ 𝒮'.bottom →
      IsWhiteSet ℱ (augLaminar ℒ₀) X) :
    (𝒮'.weight hwit = 3 ∧ 𝒮'.len = 1 ∧ 𝒮'.a hwit 0 ∉ coreUnion ℱ ∧
      𝒮'.a hwit (Fin.last 𝒮'.len) ∈ coreUnion ℱ ∧
      𝒮'.bNext hwit (Fin.last 𝒮'.len) ∈ coreUnion ℱ) ∧
    (𝒮.weight hwit ≤ 4 ∧ (𝒮.len = 1 → 𝒮.a hwit 0 ∈ coreUnion ℱ)) := by
  classical
  obtain ⟨C, hC, x, hxS, hxC⟩ :=
    heavy_whiteChain_exists_core_in_top_sdiff hℱ hlam hwit hI_core 𝒮 hheavy
  obtain ⟨hinter, hdiff⟩ :=
    core_in_lower_crosses_upper_bottom hℱ.pliable hlam hwit.subset 𝒮 𝒮' hbelow hwhite_between
      hC hxC hxS
  let i0' : Fin 𝒮'.len := ⟨0, 𝒮'.len_pos⟩
  have hsubC : 𝒮'.sets i0'.succ \ 𝒮'.sets i0'.castSucc ⊆ C :=
    white_uniqueChild_sdiff_subset hℱ hlam hwit.subset (𝒮'.chain_white i0')
      (𝒮'.chain_uniqueChild i0') hC hinter hdiff
  have ha1'_mem : 𝒮'.a hwit i0'.succ ∈ C :=
    hsubC (𝒮'.a_bNext_mem_sdiff hℱ.pliable hlam hwit i0').1
  have hlen' : 𝒮'.len = 1 :=
    (whiteChain_len_eq_of_a_mem hℱ hlam hwit hI_core 𝒮' hC ha1'_mem).symm
  have ha0'_not : 𝒮'.a hwit 0 ∉ coreUnion ℱ := by
    intro ha0U
    obtain ⟨C₀, hC₀, ha0C₀⟩ := mem_coreUnion.mp ha0U
    have hb := (whiteChain_bottom_owns_of_a0_mem hℱ hlam hwit hI_core 𝒮' hC₀ ha0C₀).2
    exact (isWhiteSet_iff.mp
      (hwhite_between 𝒮'.bottom (mem_augLaminar.mpr (Or.inr 𝒮'.bottom_mem)) hbelow Subset.rfl)).2 hb
  have hw' := whiteChain_weight_len1 hℱ.pliable hwit hI_core 𝒮' hlen'
  have ha0'' : 𝒮'.a hwit ⟨0, by omega⟩ ∉ coreUnion ℱ := ha0'_not
  simp only [ha0'', ↓reduceIte] at hw'
  have hw'_eq : 𝒮'.weight hwit = 3 := by split_ifs at hw' <;> omega
  have ha1'U : 𝒮'.a hwit ⟨1, by omega⟩ ∈ coreUnion ℱ := by
    by_contra h; simp only [h, ↓reduceIte] at hw'; split_ifs at hw' <;> omega
  have hb2'U : 𝒮'.bNext hwit ⟨1, by omega⟩ ∈ coreUnion ℱ := by
    by_contra h; simp only [h, ↓reduceIte] at hw'; split_ifs at hw' <;> omega
  have hlast' : Fin.last 𝒮'.len = ⟨1, by omega⟩ := Fin.ext hlen'
  have hnot_both : ¬ (𝒮.a hwit (Fin.last 𝒮.len) ∈ coreUnion ℱ ∧
      𝒮.bNext hwit (Fin.last 𝒮.len) ∈ coreUnion ℱ) := by
    rintro ⟨haU, hbU⟩
    obtain ⟨C₁, hC₁, haC₁⟩ := mem_coreUnion.mp haU
    obtain ⟨C₂, hC₂, hbC₂⟩ := mem_coreUnion.mp hbU
    have hneC : C₁ ≠ C₂ := by
      intro heq; subst heq
      exact (𝒮.edge_weight_eq hℱ.pliable hwit hI_core (Fin.last 𝒮.len)).1 C₁ hC₁ ⟨haC₁, hbC₂⟩
    let iLast : Fin 𝒮.len := ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩
    have hsucc : iLast.succ = Fin.last 𝒮.len :=
      Fin.ext (by simp [iLast]; have := 𝒮.len_pos; omega)
    have hcast : iLast.castSucc = ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩ := Fin.ext rfl
    have ha_sdiff : 𝒮.a hwit (Fin.last 𝒮.len) ∈
        𝒮.top \ 𝒮.sets ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩ := by
      have hab := (𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit iLast).1
      rwa [hsucc, hcast] at hab
    obtain ⟨hinter1, hdiff1⟩ :=
      core_in_lower_crosses_upper_bottom hℱ.pliable hlam hwit.subset 𝒮 𝒮' hbelow hwhite_between
        hC₁ haC₁ ha_sdiff
    have hsubC₁ : 𝒮'.sets i0'.succ \ 𝒮'.sets i0'.castSucc ⊆ C₁ :=
      white_uniqueChild_sdiff_subset hℱ hlam hwit.subset (𝒮'.chain_white i0')
        (𝒮'.chain_uniqueChild i0') hC₁ hinter1 hdiff1
    have hSne := hℱ.pliable.nonempty_of_mem (hwit.subset 𝒮.top_mem)
    have hSnu : 𝒮.top ≠ Finset.univ :=
      fun h ↦ hℱ.pliable.univ_notMem (h ▸ hwit.subset 𝒮.top_mem)
    have hpar_spec := laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hSne hSnu
    have hpar_le : laminarParent (augLaminar ℒ₀) 𝒮.top ⊆ 𝒮'.bottom :=
      hpar_spec.2.2 𝒮'.bottom (mem_augLaminar.mpr (Or.inr 𝒮'.bottom_mem)) hbelow
    have hb_in_par : 𝒮.bNext hwit (Fin.last 𝒮.len) ∈ laminarParent (augLaminar ℒ₀) 𝒮.top :=
      (mem_sdiff.mp (outerEnd_mem_parent_sdiff hℱ.pliable hlam hwit 𝒮.top_mem)).1
    have hinter2 : (C₂ ∩ 𝒮'.bottom).Nonempty :=
      ⟨𝒮.bNext hwit (Fin.last 𝒮.len), mem_inter.mpr ⟨hbC₂, hpar_le hb_in_par⟩⟩
    have hnotSub2 : ¬ C₂ ⊆ 𝒮'.bottom := by
      intro hC₂sub
      have hC₂ne := hℱ.pliable.nonempty_of_mem (cores_subset ℱ hC₂)
      have hOspec := owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hC₂ne
      have hO_le : owner (augLaminar ℒ₀) C₂ ⊆ 𝒮'.bottom :=
        hOspec.2.2 𝒮'.bottom (mem_augLaminar.mpr (Or.inr 𝒮'.bottom_mem)) hC₂sub
      have hpar_le_O : laminarParent (augLaminar ℒ₀) 𝒮.top ⊆ owner (augLaminar ℒ₀) C₂ :=
        parent_subset_of_outerEnd_mem hℱ.pliable hlam hwit 𝒮.top_mem hOspec.1
          (hOspec.2.1 hbC₂)
      have hS_lt_O : 𝒮.top ⊂ owner (augLaminar ℒ₀) C₂ :=
        Finset.ssubset_of_ssubset_of_subset hpar_spec.2.1 hpar_le_O
      exact (isWhiteSet_iff.mp (hwhite_between _ hOspec.1 hS_lt_O hO_le)).2
        (isBlackSet_iff.mpr ⟨hOspec.1, C₂, hC₂, rfl⟩)
    have hdiff2 : (C₂ \ 𝒮'.bottom).Nonempty := Finset.sdiff_nonempty.mpr hnotSub2
    have hsubC₂ : 𝒮'.sets i0'.succ \ 𝒮'.sets i0'.castSucc ⊆ C₂ :=
      white_uniqueChild_sdiff_subset hℱ hlam hwit.subset (𝒮'.chain_white i0')
        (𝒮'.chain_uniqueChild i0') hC₂ hinter2 hdiff2
    have ha1'C₁ : 𝒮'.a hwit i0'.succ ∈ C₁ :=
      hsubC₁ (𝒮'.a_bNext_mem_sdiff hℱ.pliable hlam hwit i0').1
    have ha1'C₂ : 𝒮'.a hwit i0'.succ ∈ C₂ :=
      hsubC₂ (𝒮'.a_bNext_mem_sdiff hℱ.pliable hlam hwit i0').1
    exact Finset.disjoint_left.mp (hℱ.pliable.cores_pairwise_disjoint hC₁ hC₂ hneC) ha1'C₁ ha1'C₂
  have hle5 := whiteChain_weight_le_five hℱ hlam hwit hI_core 𝒮
  have hle4 : 𝒮.weight hwit ≤ 4 := by
    by_contra hgt
    have h5 : 𝒮.weight hwit = 5 := by omega
    have hspec5 := hle5.2 h5
    exact hnot_both ⟨hspec5.2.1, hspec5.2.2.1⟩
  have hlen1_a0 : 𝒮.len = 1 → 𝒮.a hwit 0 ∈ coreUnion ℱ := by
    intro h1
    have hw := whiteChain_weight_len1 hℱ.pliable hwit hI_core 𝒮 h1
    have hlast : Fin.last 𝒮.len = ⟨1, by omega⟩ := Fin.ext h1
    rw [hlast] at hnot_both
    by_contra ha0_not
    have ha0' : 𝒮.a hwit ⟨0, by omega⟩ ∉ coreUnion ℱ := ha0_not
    by_cases ha1 : 𝒮.a hwit ⟨1, by omega⟩ ∈ coreUnion ℱ
    · have hb2 : 𝒮.bNext hwit ⟨1, by omega⟩ ∉ coreUnion ℱ := fun h ↦ hnot_both ⟨ha1, h⟩
      simp only [ha0', ha1, hb2, ↓reduceIte] at hw
      split_ifs at hw <;> omega
    · simp only [ha0', ha1, ↓reduceIte] at hw
      split_ifs at hw <;> omega
  refine ⟨⟨hw'_eq, hlen', ha0'_not, hlast' ▸ ha1'U, hlast' ▸ hb2'U⟩, ⟨hle4, hlen1_a0⟩⟩

/-- Key sparsity helper (used in Lemma `l:sparse` and Corollary `c:bad`, `main.tex:745-752`):
if `ℱ` is sparse and `a_ℓ, b_{ℓ+1} ∈ U` for a white chain `𝒮`, then
`laminarParent (augLaminar ℒ₀) 𝒮.top` is black. -/
theorem sparse_parent_black_of_top_edge_in_U {ends : E → Sym2 V} {I : Finset E}
    {ℱ ℒ₀ : Finset (Finset V)}
    (hℱ : IsGammaPliable ℱ) (hsp : IsSparse ℱ) (hlam : IsLaminar ℒ₀)
    (hwit : IsWitnessFamily ends I ℱ ℒ₀)
    (hI_core : ∀ e ∈ I, ∃ C ∈ cores ℱ, (ends e).Crosses (C : Set V))
    (𝒮 : WhiteChain ℱ ℒ₀)
    (haU : 𝒮.a hwit (Fin.last 𝒮.len) ∈ coreUnion ℱ)
    (hbU : 𝒮.bNext hwit (Fin.last 𝒮.len) ∈ coreUnion ℱ) :
    IsBlackSet ℱ (augLaminar ℒ₀) (laminarParent (augLaminar ℒ₀) 𝒮.top) := by
  obtain ⟨C₁, hC₁, haC₁⟩ := mem_coreUnion.mp haU
  obtain ⟨C₂, hC₂, hbC₂⟩ := mem_coreUnion.mp hbU
  have hneC : C₁ ≠ C₂ := by
    intro heq; subst heq
    exact (𝒮.edge_weight_eq hℱ.pliable hwit hI_core (Fin.last 𝒮.len)).1 C₁ hC₁ ⟨haC₁, hbC₂⟩
  have hSne := hℱ.pliable.nonempty_of_mem (hwit.subset 𝒮.top_mem)
  have hSnu : 𝒮.top ≠ Finset.univ :=
    fun h ↦ hℱ.pliable.univ_notMem (h ▸ hwit.subset 𝒮.top_mem)
  obtain ⟨hPmem, _, _⟩ :=
    laminarParent_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hSne hSnu
  by_contra hPnotB
  have hPw : IsWhiteSet ℱ (augLaminar ℒ₀) (laminarParent (augLaminar ℒ₀) 𝒮.top) :=
    isWhiteSet_iff.mpr ⟨hPmem, hPnotB⟩
  let iLast : Fin 𝒮.len := ⟨𝒮.len - 1, by have := 𝒮.len_pos; omega⟩
  have hsucc : iLast.succ = Fin.last 𝒮.len :=
    Fin.ext (by simp [iLast]; have := 𝒮.len_pos; omega)
  have ha_sdiff : 𝒮.a hwit iLast.succ ∈ 𝒮.sets iLast.succ \ 𝒮.sets iLast.castSucc :=
    (𝒮.a_bNext_mem_sdiff hℱ.pliable hlam hwit iLast).1
  have haC₁' : 𝒮.a hwit iLast.succ ∈ C₁ := hsucc ▸ haC₁
  obtain ⟨hinter1, hdiff1, _⟩ :=
    𝒮.core_crosses_of_mem_sdiff hℱ.pliable hlam hwit.subset iLast hC₁ haC₁' ha_sdiff
  rw [hsucc] at hinter1 hdiff1
  have hchild : 𝒮.top ∈ laminarChildren (augLaminar ℒ₀) (laminarParent (augLaminar ℒ₀) 𝒮.top) :=
    mem_laminarChildren.mpr ⟨mem_augLaminar.mpr (Or.inr 𝒮.top_mem), hSnu, rfl⟩
  obtain ⟨_, hPℱ, _, hC₁crP⟩ :=
    white_child_crosses hℱ.pliable hlam hwit.subset hPw hchild hC₁ hinter1 hdiff1
  have hbP : 𝒮.bNext hwit (Fin.last 𝒮.len) ∈ laminarParent (augLaminar ℒ₀) 𝒮.top :=
    (mem_sdiff.mp (outerEnd_mem_parent_sdiff hℱ.pliable hlam hwit 𝒮.top_mem)).1
  have hinter2 : (C₂ ∩ laminarParent (augLaminar ℒ₀) 𝒮.top).Nonempty :=
    ⟨𝒮.bNext hwit (Fin.last 𝒮.len), mem_inter.mpr ⟨hbC₂, hbP⟩⟩
  have hnotSub2 : ¬ C₂ ⊆ laminarParent (augLaminar ℒ₀) 𝒮.top := by
    intro hC₂sub
    have hOw := owner_ssubset_of_white hℱ.pliable hlam.of_augLaminar (univ_mem_augLaminar ℒ₀)
      hPw hC₂ hC₂sub
    have hC₂ne := hℱ.pliable.nonempty_of_mem (cores_subset ℱ hC₂)
    have hOspec := owner_spec hlam.of_augLaminar (univ_mem_augLaminar ℒ₀) hC₂ne
    have hP_le_O : laminarParent (augLaminar ℒ₀) 𝒮.top ⊆ owner (augLaminar ℒ₀) C₂ :=
      parent_subset_of_outerEnd_mem hℱ.pliable hlam hwit 𝒮.top_mem hOspec.1
        (hOspec.2.1 hbC₂)
    exact (Finset.ssubset_iff_subset_ne.mp hOw).2 (Finset.Subset.antisymm hOw.subset hP_le_O)
  have hC₂crP : C₂.Crosses (laminarParent (augLaminar ℒ₀) 𝒮.top) := by
    rcases hℱ.pliable.core_subset_or_crosses hPℱ hC₂ hinter2 with hsub2 | hcr2
    · exact False.elim (hnotSub2 hsub2)
    · exact hcr2.1
  exact hneC (hsp.unique_core_crossing hPℱ hC₁ hC₂ hC₁crP.symm hC₂crP.symm)

end LemmaTwelveAndSparseParent

end Papers.arxiv_2504_03910
