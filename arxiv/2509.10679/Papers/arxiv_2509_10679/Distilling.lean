module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Keevash, Peleg Michaeli, "A
   generalised Ramsey--Turán problem for matchings", arXiv:2509.10679 (v1),
   https://arxiv.org/abs/2509.10679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10679.Peeling
public import Papers.arxiv_2509_10679.Convexity

import Mathlib.Tactic.Linarith

/-!
# Distilling Algorithm and Structural Theorem 1.1 (`thm:max`)

Formalizes Subsection 3.3 (`sec:distil`: Algorithm 9 `alg:distil` and Lemma 3.11 `lem:distil`) and
Theorem 1.1 (`thm:max`, plus the above-threshold formulation `thm_max_above_threshold`) from
Peter Keevash and Peleg Michaeli, *"A generalised Ramsey–Turán problem for matchings"*
(`arXiv:2509.10679v1`, `monomatch.tex:449-454, 2366-2532`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_10679

open SimpleGraph Finset
open scoped BigOperators

/-! ### 1. Internal Matching and $D$-Acyclic Structure Helpers -/

private lemma maxMatchingSize_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).maxMatchingSize = 0 := by
  rw [← Nat.le_zero, maxMatchingSize_le_iff]
  intro M hM
  rcases M.eq_empty_or_nonempty with rfl | ⟨e, he⟩
  · simp
  · induction e using Sym2.ind with
    | _ u v => exact absurd (hM.1 he) (by simp)

private lemma maxMatchingSize_eq_of_adj_clique {V : Type*} [Fintype V]
    {H : SimpleGraph V} {K : Finset V} {κ : ℕ} (hK : K.card = 2 * κ + 1)
    (hadj : ∀ u v : V, H.Adj u v ↔ u ≠ v ∧ u ∈ K ∧ v ∈ K) :
    H.maxMatchingSize = κ := by
  classical
  refine le_antisymm ?_ ?_
  · have hle : H.maxMatchingSize ≤ K.card / 2 :=
      maxMatchingSize_le_half_of_adj_mem fun u v huv ↦ ((hadj u v).mp huv).2
    rw [hK] at hle
    omega
  · let e : Fin K.card ≃ K := K.equivFin.symm
    let f : Fin κ → Sym2 V := fun i ↦
      s((e ⟨2 * i.1, by omega⟩).1, (e ⟨2 * i.1 + 1, by omega⟩).1)
    have hf_mem : ∀ (i : Fin κ) (v : V),
        v ∈ f i ↔ v = (e ⟨2 * i.1, by omega⟩).1 ∨ v = (e ⟨2 * i.1 + 1, by omega⟩).1 := by
      intro i v
      simp [f, Sym2.mem_iff]
    have he_inj : ∀ a b : Fin K.card, (e a).1 = (e b).1 → a = b := fun a b h ↦
      e.injective (Subtype.ext h)
    have hf_inj : Function.Injective f := by
      intro i j heq
      have hi := i.2
      have hj := j.2
      have hm : (e ⟨2 * i.1, by omega⟩).1 ∈ f j := by
        rw [← heq]
        exact Sym2.mem_mk_left _ _
      rw [hf_mem] at hm
      rcases hm with h | h
      · have hidx := Fin.mk.inj (he_inj _ _ h)
        exact Fin.ext (by omega)
      · have hidx := Fin.mk.inj (he_inj _ _ h)
        omega
    let M : Finset (Sym2 V) := Finset.univ.image f
    have hM_card : M.card = κ := by
      rw [card_image_of_injective _ hf_inj, card_fin]
    have hM_match : H.IsMatchingSet (M : Set (Sym2 V)) := by
      rw [isMatchingSet_iff]
      refine ⟨?_, ?_⟩
      · intro edge hedge
        obtain ⟨i, _, rfl⟩ := mem_image.mp (mem_coe.mp hedge)
        have hi := i.2
        have hne_idx : (⟨2 * i.1, by omega⟩ : Fin K.card) ≠ ⟨2 * i.1 + 1, by omega⟩ := by
          intro h
          have := Fin.mk.inj h
          omega
        have hne_v : (e ⟨2 * i.1, by omega⟩).1 ≠ (e ⟨2 * i.1 + 1, by omega⟩).1 := fun h ↦
          hne_idx (he_inj _ _ h)
        exact (hadj _ _).mpr ⟨hne_v, (e ⟨2 * i.1, by omega⟩).2, (e ⟨2 * i.1 + 1, by omega⟩).2⟩
      · intro e₁ he₁ e₂ he₂ hne
        rw [Set.disjoint_left]
        intro v hv₁ hv₂
        rw [SetLike.mem_coe] at hv₁ hv₂
        obtain ⟨i₁, _, rfl⟩ := mem_image.mp (mem_coe.mp he₁)
        obtain ⟨i₂, _, rfl⟩ := mem_image.mp (mem_coe.mp he₂)
        have hi₁ := i₁.2
        have hi₂ := i₂.2
        rw [hf_mem] at hv₁ hv₂
        have hij : i₁ = i₂ := by
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
          · exact Fin.ext (by have := Fin.mk.inj (he_inj _ _ h); omega)
          · have := Fin.mk.inj (he_inj _ _ h); omega
          · have := Fin.mk.inj (he_inj _ _ h); omega
          · exact Fin.ext (by have := Fin.mk.inj (he_inj _ _ h); omega)
        exact hne (congrArg f hij)
    rw [← hM_card]
    exact hM_match.card_le_maxMatchingSize

private lemma mem_nontrivialComps_of_adj_of_isDAcyclic {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hacyc : IsDAcyclic G) {j : Fin q} {u v : V}
    (hadj : (G.color j).Adj u v) :
    ∃ K ∈ geComps (G.color j), (j, K) ∈ nontrivialComps G ∧ u ∈ K ∧ v ∈ K := by
  classical
  have hD : IsDComplete (G.color j) := (isDCompleteMC_iff.mp (isDAcyclic_iff.mp hacyc).1) j
  have hD_univ : geD (G.color j) = univ := (isDComplete_iff.mp hD).2.2.1
  have hprops := geComps_props (G.color j)
  have hu_mem : u ∈ (geComps (G.color j)).biUnion id := by
    rw [hprops.2.2.2, hD_univ]
    exact mem_univ u
  obtain ⟨K, hK, huK⟩ := mem_biUnion.mp hu_mem
  have hvK : v ∈ K := hprops.2.1 K hK u huK v (hD_univ ▸ mem_univ v) hadj
  have h2 : 2 ≤ K.card := one_lt_card.mpr ⟨u, huK, v, hvK, hadj.ne⟩
  exact ⟨K, hK, mem_nontrivialComps.mpr ⟨hK, h2⟩, huK, hvK⟩

private lemma nontrivialComps_clique_disjoint_theta {V : Type*} [Fintype V] {q : ℕ}
    {G : PartialMultiColoring V q} (hprop : IsProper G) (hacyc : IsDAcyclic G)
    {j : Fin q} {K : Finset V} (hmem : (j, K) ∈ nontrivialComps G) :
    (G.color j).IsClique (K : Set V) ∧ Odd K.card ∧ Disjoint K G.theta := by
  classical
  obtain ⟨hK, h2⟩ := mem_nontrivialComps.mp hmem
  have hD : IsDComplete (G.color j) := (isDCompleteMC_iff.mp (isDAcyclic_iff.mp hacyc).1) j
  obtain ⟨hcliq, hodd⟩ := (isDComplete_iff.mp hD).2.2.2 K hK
  refine ⟨hcliq, hodd, disjoint_left.mpr fun u huK huθ ↦ ?_⟩
  have hpos : 0 < (K.erase u).card := by
    rw [card_erase_of_mem huK]
    dsimp only at h2
    omega
  obtain ⟨v, hv⟩ := card_pos.mp hpos
  obtain ⟨hvu, hvK⟩ := mem_erase.mp hv
  have hadj : (G.color j).Adj u v := hcliq huK hvK hvu.symm
  exact (hprop.adj_color_notMem_theta hadj).1 huθ

/-! ### 2. Algorithm 9 (`alg:distil`) and Lemma 3.11 (`lem:distil`) -/

/-- **Algorithm 9 (`\label{alg:distil}`, `monomatch.tex:2377-2392`)**: Runs $AD$-completion on
each colour, `decycle`, and `peel` in sequence, returning `(G', dec.2 ∪ pl.2)`. -/
noncomputable def distil {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (c : Fin q → SimpleGraph V) : PartialMultiColoring V q × Finset V :=
  let cCirc : Fin q → SimpleGraph V := fun j ↦ adComplete (c j)
  let dec := decycle (ofColoring cCirc)
  let pl := peel dec.1
  (pl.1, dec.2 ∪ pl.2)

theorem distil_def {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (c : Fin q → SimpleGraph V) :
    distil c =
      (let cCirc : Fin q → SimpleGraph V := fun j ↦ adComplete (c j)
       let dec := decycle (ofColoring cCirc)
       let pl := peel dec.1
       (pl.1, dec.2 ∪ pl.2)) := by
  rw [distil]

@[simp, grind =]
theorem distil_fst {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (c : Fin q → SimpleGraph V) :
    (distil c).1 = (peel (decycle (ofColoring (fun j ↦ adComplete (c j)))).1).1 := by
  rw [distil_def]

@[simp, grind =]
theorem distil_snd {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (c : Fin q → SimpleGraph V) :
    (distil c).2 =
      (decycle (ofColoring (fun j ↦ adComplete (c j)))).2 ∪
        (peel (decycle (ofColoring (fun j ↦ adComplete (c j)))).1).2 := by
  rw [distil_def]

/-- **Lemma 3.11 (`\label{lem:distil}`, `monomatch.tex:2394-2493`)**: Distilling a
$q$-multi-colouring `c` with `2 * ν(c j) < |V|` for all `j` and `∑ j, ν(c j) < |V|`
produces a partial multi-colouring `G'` and cone set `S` whose underlying graph is a
clique-cone graph on `(K, S)` with `|K| = 2κ + 1`, concentrated in a single colour `j₀`,
preserving $m_\ell$ and bounding $\kappa + |S| \le \sum_j \nu(c_j)$. -/
theorem lem_distil {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (hq : 1 ≤ q)
    (c : Fin q → SimpleGraph V)
    (hc_match : ∀ j : Fin q, 2 * (c j).maxMatchingSize < Fintype.card V)
    (hmns : ∑ j : Fin q, (c j).maxMatchingSize < Fintype.card V) :
    let G' := (distil c).1
    let S := (distil c).2
    ∃ (κ : ℕ) (j₀ : Fin q) (K : Finset V),
      (∀ j : Fin q, j ≠ j₀ → G'.color j = ⊥) ∧
      (K.card = 2 * κ + 1 ∧ Disjoint K S ∧
        ∀ u v : V, (G'.color j₀).Adj u v ↔ u ≠ v ∧ u ∈ K ∧ v ∈ K) ∧
      (∀ ℓ : ℕ, (ofColoring c).copyCount ℓ ≤ G'.copyCount ℓ) ∧
      ((∀ j : Fin q, (G'.color j).maxMatchingSize ≤ (c j).maxMatchingSize) ∧
        (G'.color j₀).maxMatchingSize = κ ∧
        ∀ j : Fin q, j ≠ j₀ → (G'.color j).maxMatchingSize = 0) ∧
      (matchingNumSum G' = κ ∧
        matchingNumSum G' + S.card ≤ ∑ j : Fin q, (c j).maxMatchingSize) ∧
      (IsProper G' ∧ G'.theta = S ∧ G'.uncolored = starGraph S ∧
        G'.uncolored.IsVertexCover (S : Set V)) ∧
      IsCliqueConeGraph (underlyingGraph G') K S := by
  intro G' S
  let cCirc : Fin q → SimpleGraph V := fun j ↦ adComplete (c j)
  let G₀ : PartialMultiColoring V q := ofColoring cCirc
  let dec := decycle G₀
  let pl := peel dec.1
  have hG'_eq : G' = pl.1 := distil_fst c
  have hS_eq : S = dec.2 ∪ pl.2 := distil_snd c
  have hc_ad : ∀ j : Fin q,
      c j ≤ cCirc j ∧ (cCirc j).maxMatchingSize = (c j).maxMatchingSize ∧
        IsADComplete (cCirc j) := fun j ↦ cor_adComplete (hc_match j)
  have hG₀_prop : IsProper G₀ := isProper_ofColoring cCirc
  have hG₀_theta : IsThetaComplete G₀ := by
    rw [isThetaComplete_def]
    intro j
    rw [ofColoring_theta, sdiff_empty, ofColoring_color]
    have hAD := (hc_ad j).2.2
    rw [isADComplete_def, isCADComplete_def, cadComplete_def] at hAD
    rw [isADCompleteOn_def, isCADCompleteOn_def, ← geC_def]
    exact hAD
  have hG₀_under : underlyingGraph (ofColoring c) ≤ underlyingGraph G₀ := by
    rw [underlyingGraph_ofColoring, underlyingGraph_ofColoring]
    exact iSup_le fun j ↦ (hc_ad j).1.trans (le_iSup cCirc j)
  have hG₀_copy : ∀ ℓ : ℕ, (ofColoring c).copyCount ℓ ≤ G₀.copyCount ℓ :=
    copyCount_mono_of_underlyingGraph_le hG₀_under
  have hG₀_nu : ∀ j : Fin q, (G₀.color j).maxMatchingSize = (c j).maxMatchingSize := fun j ↦ by
    rw [ofColoring_color]
    exact (hc_ad j).2.1
  have hG₀_mns : matchingNumSum G₀ = ∑ j : Fin q, (c j).maxMatchingSize := by
    rw [matchingNumSum_ofColoring]
    exact sum_congr rfl fun j _ ↦ (hc_ad j).2.1
  obtain ⟨hdec_copy, hdec_nu, hdec_mns, _, hdec_theta, hdec_prop, hdec_acyc⟩ :=
    lem_decycle hG₀_prop hG₀_theta
  obtain ⟨hpl_prop, hpl_acyc, _, hpl_nt, hpl_copy, hpl_nu, hpl_mns, hpl_disj, hpl_theta⟩ :=
    lem_peel hdec_prop hdec_acyc
  have hdec_theta_eq : dec.1.theta = dec.2 := by
    rw [hdec_theta, ofColoring_theta, empty_union]
  have hdisj_dec_pl : Disjoint dec.2 pl.2 := hdec_theta_eq ▸ hpl_disj
  have hS_card : S.card = dec.2.card + pl.2.card := by
    rw [hS_eq, card_union_of_disjoint hdisj_dec_pl]
  have hG'_prop : IsProper G' := hG'_eq ▸ hpl_prop
  have hG'_acyc : IsDAcyclic G' := hG'_eq ▸ hpl_acyc
  have hG'_nt : (nontrivialComps G').card ≤ 1 := hG'_eq ▸ hpl_nt
  have hG'_theta : G'.theta = S := by
    rw [hG'_eq, hS_eq, hpl_theta, hdec_theta_eq]
  have h_copy : ∀ ℓ : ℕ, (ofColoring c).copyCount ℓ ≤ G'.copyCount ℓ := fun ℓ ↦ by
    rw [hG'_eq]
    exact (hG₀_copy ℓ).trans ((hdec_copy ℓ).trans (hpl_copy ℓ))
  have h_nu_le : ∀ j : Fin q, (G'.color j).maxMatchingSize ≤ (c j).maxMatchingSize := fun j ↦ by
    rw [hG'_eq]
    exact (hpl_nu j).trans ((hdec_nu j).trans_eq (hG₀_nu j))
  have h_mns_le : matchingNumSum G' + S.card ≤ ∑ j : Fin q, (c j).maxMatchingSize := by
    rw [hG'_eq, hS_card]
    dsimp only [pl, dec]
    omega
  have h_exist : ∃ (κ : ℕ) (j₀ : Fin q) (K : Finset V),
      (∀ j : Fin q, j ≠ j₀ → G'.color j = ⊥) ∧
      (K.card = 2 * κ + 1 ∧ Disjoint K S ∧
        ∀ u v : V, (G'.color j₀).Adj u v ↔ u ≠ v ∧ u ∈ K ∧ v ∈ K) := by
    by_cases hne : (nontrivialComps G').Nonempty
    · obtain ⟨⟨j₀, K⟩, hmem⟩ := hne
      obtain ⟨hK_cliq, hK_odd, hK_disj_theta⟩ :=
        nontrivialComps_clique_disjoint_theta hG'_prop hG'_acyc hmem
      obtain ⟨κ, hK_card⟩ := hK_odd
      refine ⟨κ, j₀, K, fun j hj ↦ ?_, hK_card, hG'_theta ▸ hK_disj_theta, fun u v ↦ ?_⟩
      · ext u v
        simp only [bot_adj, iff_false]
        intro hadj
        obtain ⟨C, _, hCmem, _, _⟩ := mem_nontrivialComps_of_adj_of_isDAcyclic hG'_acyc hadj
        have heq := card_le_one.mp hG'_nt (j, C) hCmem (j₀, K) hmem
        exact hj (Prod.ext_iff.mp heq).1
      · refine ⟨fun hadj ↦ ?_, fun ⟨hne', hu, hv⟩ ↦ hK_cliq hu hv hne'⟩
        obtain ⟨C, _, hCmem, huC, hvC⟩ := mem_nontrivialComps_of_adj_of_isDAcyclic hG'_acyc hadj
        have heq : (j₀, C) = (j₀, K) := card_le_one.mp hG'_nt (j₀, C) hCmem (j₀, K) hmem
        have hCK : C = K := (Prod.ext_iff.mp heq).2
        exact ⟨hadj.ne, hCK ▸ huC, hCK ▸ hvC⟩
    · let j₀ : Fin q := ⟨0, hq⟩
      have hall_bot : ∀ j : Fin q, G'.color j = ⊥ := fun j ↦ by
        ext u v
        simp only [bot_adj, iff_false]
        intro hadj
        obtain ⟨C, _, hCmem, _, _⟩ := mem_nontrivialComps_of_adj_of_isDAcyclic hG'_acyc hadj
        exact hne ⟨(j, C), hCmem⟩
      have hdiff_pos : 0 < (univ \ S).card := by
        have hsum_card := card_sdiff_add_card_eq_card (subset_univ S)
        rw [card_univ] at hsum_card
        omega
      obtain ⟨v₀, hv₀⟩ := card_pos.mp hdiff_pos
      have hv₀_notS : v₀ ∉ S := (mem_sdiff.mp hv₀).2
      refine ⟨0, j₀, {v₀}, fun j _ ↦ hall_bot j, by simp,
        disjoint_singleton_left.mpr hv₀_notS, fun u v ↦ ?_⟩
      rw [hall_bot j₀, bot_adj]
      simp only [false_iff, not_and, mem_singleton]
      intro huv hu hv
      exact huv (hu.trans hv.symm)
  obtain ⟨κ, j₀, K, hj_bot, hK_card, hK_disj, hK_adj⟩ := h_exist
  have h_nu_j₀ : (G'.color j₀).maxMatchingSize = κ :=
    maxMatchingSize_eq_of_adj_clique hK_card hK_adj
  have h_nu_zero : ∀ j : Fin q, j ≠ j₀ → (G'.color j).maxMatchingSize = 0 := fun j hj ↦ by
    rw [hj_bot j hj]
    exact maxMatchingSize_bot
  have hmns_eq : matchingNumSum G' = κ := by
    rw [matchingNumSum_def, Finset.sum_eq_single j₀]
    · exact h_nu_j₀
    · intro j _ hj
      exact h_nu_zero j hj
    · intro hnot
      exact absurd (mem_univ j₀) hnot
  have hG'_uncol : G'.uncolored = starGraph S :=
    hG'_prop.uncolored_eq_starGraph.trans (by rw [hG'_theta])
  have hG'_vc : G'.uncolored.IsVertexCover (S : Set V) :=
    hG'_uncol ▸ starGraph_isVertexCover S
  have h_cc : IsCliqueConeGraph (underlyingGraph G') K S := by
    rw [isCliqueConeGraph_iff]
    refine ⟨hK_disj, fun u v ↦ ?_⟩
    rw [underlyingGraph_adj, hG'_uncol, starGraph_adj]
    constructor
    · rintro (⟨hne, hS⟩ | ⟨j, hj⟩)
      · exact ⟨hne, Or.inr hS⟩
      · by_cases hjj₀ : j = j₀
        · subst hjj₀
          obtain ⟨hne, huK, hvK⟩ := (hK_adj u v).mp hj
          exact ⟨hne, Or.inl ⟨huK, hvK⟩⟩
        · rw [hj_bot j hjj₀, bot_adj] at hj
          exact False.elim hj
    · rintro ⟨hne, (⟨huK, hvK⟩ | huS | hvS)⟩
      · exact Or.inr ⟨j₀, (hK_adj u v).mpr ⟨hne, huK, hvK⟩⟩
      · exact Or.inl ⟨hne, Or.inl huS⟩
      · exact Or.inl ⟨hne, Or.inr hvS⟩
  exact ⟨κ, j₀, K, hj_bot, ⟨hK_card, hK_disj, hK_adj⟩, h_copy,
    ⟨h_nu_le, h_nu_j₀, h_nu_zero⟩, ⟨hmns_eq, h_mns_le⟩,
    ⟨hG'_prop, hG'_theta, hG'_uncol, hG'_vc⟩, h_cc⟩

/-! ### 3. Theorem 1.1 (`thm:max`) -/

/-- **Above-threshold structural theorem**: for $\ell \ge 1$, $q \ge 1$, $\mathbf{t} \in
\mathbb{N}_+^q$, and $n > \|\mathbf{t}\|_\infty + \Lambda_{\mathbf{t}}$, some clique-cone
graph $G_{n,x,y}$ with $1 \le x \le 2\|\mathbf{t}\|_\infty - 1$, $x + y \le n$, $(x, y) \in
\mathcal{A}_0$, and $(x, y) \in \mathcal{A}$ achieves
$\mathbf{GRT}_\ell(n \to \mathbf{t} K_2) = \varphi_{\ell,n}(x,y)$. -/
theorem thm_max_above_threshold {ℓ q n : ℕ} (hℓ : 1 ≤ ℓ) (hq : 1 ≤ q) {t : Fin q → ℕ}
    (ht : ∀ i, 1 ≤ t i) (hn : matchingTargetMax t + matchingTargetExcess t < n) :
    ∃ x y : ℕ, 1 ≤ x ∧ x ≤ 2 * matchingTargetMax t - 1 ∧ x + y ≤ n ∧
      (x, y) ∈ admissibleUpperRegion t ∧
      (x, y) ∈ admissibleRegion n t ∧
      (cliqueConeGraph n x y).copyCount (⊤ : SimpleGraph (Fin ℓ)) =
        cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) ∧
      cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) = cliqueConePhi ℓ n x y := by
  classical
  have hex : ∃ G : SimpleGraph (Fin n), ¬ G.IsEdgeRamsey (matchingTargetFam t) :=
    ⟨⊥, not_isEdgeRamsey_bot_matchingTargetFam hq ht⟩
  obtain ⟨G, hG_notR, hG_cnt⟩ :=
    exists_not_isEdgeRamsey_copyCount_eq_generalizedRamseyTuranNumber
      (⊤ : SimpleGraph (Fin ℓ)) n (matchingTargetFam t) hex
  rw [← cliqueGeneralizedRamseyTuranNumber_def] at hG_cnt
  obtain ⟨c, hc_multi, hc_nu⟩ := (not_isEdgeRamsey_matchingTargetFam_iff hq ht).mp hG_notR
  have hM1 : 1 ≤ matchingTargetMax t := one_le_matchingTargetMax hq ht
  have hMΛ : matchingTargetMax t - 1 ≤ matchingTargetExcess t :=
    matchingTargetMax_sub_one_le_matchingTargetExcess hq t
  have hc_match : ∀ j : Fin q, 2 * (c j).maxMatchingSize < Fintype.card (Fin n) := fun j ↦ by
    have h1 := hc_nu j
    have h2 := le_matchingTargetMax t j
    have h3 := ht j
    rw [Fintype.card_fin]
    omega
  have hmns_sum : ∑ j : Fin q, (c j).maxMatchingSize ≤ matchingTargetExcess t := by
    rw [matchingTargetExcess_def]
    exact sum_le_sum fun j _ ↦ hc_nu j
  have hmns : ∑ j : Fin q, (c j).maxMatchingSize < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨κ, j₀, K, _, hK, hml, hnu, hmns_dist, hvc, hcc⟩ :=
    lem_distil hq c hc_match hmns
  set G' := (distil c).1
  set S := (distil c).2
  set x := K.card
  set y := S.card
  have hx1 : 1 ≤ x := by
    dsimp only [x]
    omega
  have hκ_le : κ ≤ t j₀ - 1 := by
    have := hnu.2.1
    have := hnu.1 j₀
    have := hc_nu j₀
    omega
  have hx2 : x ≤ 2 * matchingTargetMax t - 1 := by
    have := le_matchingTargetMax t j₀
    have := ht j₀
    dsimp only [x]
    omega
  have hxy : x + y ≤ n := by
    dsimp only [x, y]
    rw [← card_union_of_disjoint hK.2.1]
    exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hupper : (x, y) ∈ admissibleUpperRegion t := by
    rw [mem_admissibleUpperRegion]
    have hx_div : x / 2 = κ := by
      rw [hK.1]
      omega
    dsimp only [x, y] at hx_div ⊢
    have := hmns_dist.1
    have := hmns_dist.2
    omega
  let s : Fin q → ℕ := fun j ↦ if j = j₀ then (t j₀ - 1) - κ else t j - 1
  have hs_sum : (∑ j : Fin q, s j) + κ = matchingTargetExcess t := by
    rw [matchingTargetExcess_def,
      ← Finset.sum_erase_add (Finset.univ : Finset (Fin q)) (fun j ↦ t j - 1)
        (Finset.mem_univ j₀),
      ← Finset.sum_erase_add (Finset.univ : Finset (Fin q)) s (Finset.mem_univ j₀)]
    have hsum_er : ∑ j ∈ Finset.univ.erase j₀, s j =
        ∑ j ∈ Finset.univ.erase j₀, (t j - 1) := by
      refine sum_congr rfl fun j hj ↦ ?_
      simp [s, Finset.ne_of_mem_erase hj]
    rw [hsum_er]
    simp only [s, ↓reduceIte]
    omega
  have hS_le : S.card ≤ ∑ j : Fin q, s j := by
    have := hmns_dist.1
    have := hmns_dist.2
    omega
  obtain ⟨P, _, hP_cov, hP_card⟩ := exists_finset_cover_card_le S s hS_le
  let F : Fin q → SimpleGraph (Fin n) := fun j ↦
    { Adj u v := G'.uncolored.Adj u v ∧ (u ∈ P j ∨ v ∈ P j)
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G'.uncolored.loopless.irrefl _ h.1⟩ }
  let cPlus : Fin q → SimpleGraph (Fin n) := fun j ↦ G'.color j ⊔ F j
  have hcPlus_multi : IsMultiColoring (underlyingGraph G') cPlus := by
    rw [isMultiColoring_iff_adj]
    intro u v
    rw [underlyingGraph_adj]
    constructor
    · rintro (hu0 | ⟨j, hj⟩)
      · rcases hvc.2.2.2 hu0 with huS | hvS
        · obtain ⟨j, _, hjP⟩ := mem_biUnion.mp (hP_cov huS)
          exact ⟨j, Or.inr ⟨hu0, Or.inl hjP⟩⟩
        · obtain ⟨j, _, hjP⟩ := mem_biUnion.mp (hP_cov hvS)
          exact ⟨j, Or.inr ⟨hu0, Or.inr hjP⟩⟩
      · exact ⟨j, Or.inl hj⟩
    · rintro ⟨j, hj⟩
      dsimp only [cPlus] at hj
      rw [sup_adj] at hj
      rcases hj with hc | hF
      · exact Or.inr ⟨j, hc⟩
      · exact Or.inl hF.1
  have hcPlus_nu : ∀ j : Fin q, (cPlus j).maxMatchingSize ≤ t j - 1 := fun j ↦ by
    have hF_cov : (F j).IsVertexCover (P j : Set (Fin n)) := fun _ _ h ↦ h.2
    have hsup := maxMatchingSize_sup_le_add_card_of_isVertexCover (G := G'.color j) hF_cov
    have hPc := hP_card j
    by_cases hjj₀ : j = j₀
    · subst hjj₀
      have hnu0 := hnu.2.1
      dsimp only [cPlus, s] at hsup hPc ⊢
      simp only [↓reduceIte] at hPc
      omega
    · have hnu0 := hnu.2.2 j hjj₀
      dsimp only [cPlus, s] at hsup hPc ⊢
      simp only [hjj₀, ↓reduceIte] at hPc
      omega
  have hG'_notR : ¬ (underlyingGraph G').IsEdgeRamsey (matchingTargetFam t) :=
    (not_isEdgeRamsey_matchingTargetFam_iff hq ht).mpr ⟨cPlus, hcPlus_multi, hcPlus_nu⟩
  let iso := isoCliqueConeGraphOfIsCliqueConeGraph hcc
  have hCC_notR : ¬ (cliqueConeGraph n x y).IsEdgeRamsey (matchingTargetFam t) := by
    have hiff := iso.isEdgeRamsey_iff (H := matchingTargetFam t)
    dsimp only [x, y]
    rw [Fintype.card_fin] at hiff
    exact fun hR ↦ hG'_notR (hiff.mpr hR)
  have hmem : (x, y) ∈ admissibleRegion n t :=
    mem_admissibleRegion.mpr ⟨hxy, hx1, hx2, hCC_notR⟩
  have hCC_phi : (cliqueConeGraph n x y).copyCount (⊤ : SimpleGraph (Fin ℓ)) =
      cliqueConePhi ℓ n x y :=
    copyCount_cliqueConeGraph_eq_cliqueConePhi hℓ hxy
  have hG'_phi : (underlyingGraph G').copyCount (⊤ : SimpleGraph (Fin ℓ)) =
      cliqueConePhi ℓ n x y := by
    have h := copyCount_eq_cliqueConePhi_of_isCliqueConeGraph hcc hℓ
    rwa [Fintype.card_fin] at h
  have hgrt_le : cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) ≤
      (cliqueConeGraph n x y).copyCount (⊤ : SimpleGraph (Fin ℓ)) := by
    rw [← hG_cnt, ← copyCount_ofColoring_eq hc_multi ℓ]
    have hle := (hml ℓ).trans_eq (PartialMultiColoring.copyCount_def G' ℓ)
    rw [hG'_phi, ← hCC_phi] at hle
    exact hle
  have hle_grt : (cliqueConeGraph n x y).copyCount (⊤ : SimpleGraph (Fin ℓ)) ≤
      cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) := by
    rw [cliqueGeneralizedRamseyTuranNumber_def]
    exact copyCount_le_generalizedRamseyTuranNumber (Fintype.card_fin n) hCC_notR
  have hCC_cnt : (cliqueConeGraph n x y).copyCount (⊤ : SimpleGraph (Fin ℓ)) =
      cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) :=
    le_antisymm hle_grt hgrt_le
  exact ⟨x, y, hx1, hx2, hxy, hupper, hmem, hCC_cnt, hCC_cnt.symm.trans hCC_phi⟩

/-- **Theorem 1.1 (`\label{thm:max}`, `monomatch.tex:449-454, 2495-2532`)**: For any
integers $n \ge \ell \ge 2$, $q \ge 1$, and $\mathbf{t} \in \mathbb{N}_+^q$, there exist
$1 \le x \le 2\|\mathbf{t}\|_\infty - 1$ and $x + y \le n$ such that
$G_{n,x,y} \not\to \mathbf{t} K_2$ and
$m_\ell(G_{n,x,y}) = \mathbf{GRT}_\ell(n \to \mathbf{t} K_2)$. -/
theorem thm_max {ℓ q n : ℕ} (hℓ : 2 ≤ ℓ) (hℓn : ℓ ≤ n) (hq : 1 ≤ q)
    {t : Fin q → ℕ} (ht : ∀ i, 1 ≤ t i) :
    ∃ x y : ℕ, 1 ≤ x ∧ x ≤ 2 * matchingTargetMax t - 1 ∧ x + y ≤ n ∧
      ¬ (cliqueConeGraph n x y).IsEdgeRamsey (matchingTargetFam t) ∧
      (cliqueConeGraph n x y).copyCount (⊤ : SimpleGraph (Fin ℓ)) =
        cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) := by
  by_cases hn : n ≤ matchingTargetMax t + matchingTargetExcess t
  · have hM1 : 1 ≤ matchingTargetMax t := one_le_matchingTargetMax hq ht
    have htop : cliqueConeGraph n 1 (n - 1) = ⊤ := by
      ext u v
      rw [cliqueConeGraph_adj, top_adj]
      refine ⟨And.left, fun hne ↦ ⟨hne, ?_⟩⟩
      have hu := u.2
      have hv := v.2
      by_cases h1 : u.1 < n - 1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : v.1 < n - 1
        · exact Or.inr (Or.inr h2)
        · exact absurd (Fin.ext (by omega : u.1 = v.1)) hne
    have hnotR : ¬ (⊤ : SimpleGraph (Fin n)).IsEdgeRamsey (matchingTargetFam t) :=
      not_isEdgeRamsey_top_of_le hq ht hn
    have hle_grt : (⊤ : SimpleGraph (Fin n)).copyCount (⊤ : SimpleGraph (Fin ℓ)) ≤
        cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) := by
      rw [cliqueGeneralizedRamseyTuranNumber_def]
      exact copyCount_le_generalizedRamseyTuranNumber (Fintype.card_fin n) hnotR
    have hgrt_le : cliqueGeneralizedRamseyTuranNumber ℓ n (matchingTargetFam t) ≤
        (⊤ : SimpleGraph (Fin n)).copyCount (⊤ : SimpleGraph (Fin ℓ)) := by
      rw [cliqueGeneralizedRamseyTuranNumber_def,
        generalizedRamseyTuranNumber_le_iff ⟨⊤, hnotR⟩]
      intro G _
      exact copyCount_top_mono le_top ℓ
    have hn2 : 2 ≤ n := hℓ.trans hℓn
    refine ⟨1, n - 1, le_rfl, by omega, by omega, ?_, ?_⟩
    · rw [htop]
      exact hnotR
    · rw [htop]
      exact le_antisymm hle_grt hgrt_le
  · have hn_gt : matchingTargetMax t + matchingTargetExcess t < n := lt_of_not_ge hn
    obtain ⟨x, y, hx1, hx2, hxy, _, hmem, hcnt, _⟩ :=
      thm_max_above_threshold (by omega : 1 ≤ ℓ) hq ht hn_gt
    exact ⟨x, y, hx1, hx2, hxy, (mem_admissibleRegion.mp hmem).2.2.2, hcnt⟩

end Papers.arxiv_2509_10679
