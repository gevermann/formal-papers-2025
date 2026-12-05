module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.Encoding

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Basic

/-!
# Polynomial-Time Model Checking for Quantifier-Free Logics (Section 3.1)

This module formalizes Section 3.1 of Liang and Wáng (`arXiv:2504.01733`):
* Definition `def:trans-e` (`transEEdge`, `transEPlusEdge`, `transEPlusModel`),
* Proposition (`main.tex:872`: `M^+_φ` is a model),
* Lemma `lem:trans-e` (`main.tex:876`, parts 1 and 2),
* Lemma `lem:mc-el` (`ModelChecking LangMask.L ∈ P encMCInstance`),
* Lemma `thm:complexity` (`ModelChecking m ∈ P encMCInstance` for all `m ⊆ L_{CDEF}`),
* Theorem (`main.tex:996`: `ModelChecking m ∈ P encMCInstance` for all `m ⊆ L_{CDEF+-=≡}`).
-/

public section

namespace Papers.arxiv_2504_01733

open Turing.MultiTapeTM

universe u

/-! ### Definition `def:trans-e`, Proposition (`main.tex:872`), and Lemma `lem:trans-e` -/

section TransE

variable {W : Type u}

/-- Edge function `E_χ` of Definition `def:trans-e` (`main.tex:864`), where each group
`G ∈ χ.ecGroups` is assigned a fresh skill `tag G : ℕ`. -/
@[expose] def transEEdge (M : WeightedModel W) (χ : Formula) (tag : AgentGroup → ℕ)
    (w u : W) : Set ℕ :=
  M.E w u ∪ {s | ∃ G ∈ χ.ecGroups, tag G = s ∧ ∃ a ∈ G.toList, M.C a ⊆ M.E w u}

/-- Transitive-closure edge function `E^+_χ` of Definition `def:trans-e` (`main.tex:865`). -/
@[expose] def transEPlusEdge (M : WeightedModel W) (χ : Formula) (tag : AgentGroup → ℕ)
    (w u : W) : Set ℕ :=
  transEEdge M χ tag w u ∪
    {s | ∃ G ∈ χ.ecGroups, tag G = s ∧
      Relation.TransGen (fun x y => tag G ∈ transEEdge M χ tag x y) w u}

theorem transEEdge_symm (M : WeightedModel W) (χ : Formula) (tag : AgentGroup → ℕ) (w u : W) :
    transEEdge M χ tag w u = transEEdge M χ tag u w := by
  ext s
  simp only [transEEdge, Set.mem_union, Set.mem_ofPred_eq, M.symmetry w u]

theorem transGen_symm {r : W → W → Prop} (hsym : ∀ x y, r x y → r y x) {w u : W}
    (h : Relation.TransGen r w u) : Relation.TransGen r u w := by
  induction h with
  | single hxy => exact Relation.TransGen.single (hsym _ _ hxy)
  | tail _ hbc ih => exact Relation.TransGen.head (hsym _ _ hbc) ih

theorem transEPlusEdge_symm (M : WeightedModel W) (χ : Formula) (tag : AgentGroup → ℕ) (w u : W) :
    transEPlusEdge M χ tag w u = transEPlusEdge M χ tag u w := by
  ext s
  simp only [transEPlusEdge, Set.mem_union, Set.mem_ofPred_eq, transEEdge_symm M χ tag w u]
  constructor
  · rintro (h | ⟨G, hG, rfl, hp⟩)
    · exact Or.inl h
    · refine Or.inr ⟨G, hG, rfl, transGen_symm ?_ hp⟩
      intro x y hxy
      rwa [transEEdge_symm M χ tag x y] at hxy
  · rintro (h | ⟨G, hG, rfl, hp⟩)
    · exact Or.inl h
    · refine Or.inr ⟨G, hG, rfl, transGen_symm ?_ hp⟩
      intro x y hxy
      rwa [transEEdge_symm M χ tag x y] at hxy

/-- **Proposition (`main.tex:872`)**: For any model `M`, formula `χ`, and fresh-skill tagging `tag`
leaving at least one skill outside `M.E w u` for distinct `w ≠ u`, `M^+_χ = (W, E^+_χ, C, β)` is
a weighted Kripke model. -/
@[expose] def transEPlusModel (M : WeightedModel W) (χ : Formula) (tag : AgentGroup → ℕ)
    (hpos : ∀ w u, w ≠ u → ∃ s, s ∉ M.E w u ∧ ∀ G ∈ χ.ecGroups, s ≠ tag G) :
    WeightedModel W where
  nonempty := M.nonempty
  E := transEPlusEdge M χ tag
  C := M.C
  val := M.val
  positivity w u h := by
    by_contra hne
    rcases hpos w u hne with ⟨s, hsE, hstag⟩
    have hmem : s ∈ transEPlusEdge M χ tag w u := by
      rw [h]
      trivial
    rcases hmem with (hs1 | ⟨G, hG, rfl, _⟩) | ⟨G, hG, rfl, _⟩
    · exact hsE hs1
    · exact hstag G hG rfl
    · exact hstag G hG rfl
  symmetry := transEPlusEdge_symm M χ tag

theorem cap_subset_transEPlusEdge_iff (M : WeightedModel W) (χ : Formula) (tag : AgentGroup → ℕ)
    (htag_cap : ∀ G ∈ χ.ecGroups, ∀ a, tag G ∉ M.C a) (a : ℕ) (w u : W) :
    M.C a ⊆ transEPlusEdge M χ tag w u ↔ M.C a ⊆ M.E w u := by
  constructor
  · intro h s hs
    rcases h hs with (hsE | ⟨G, hG, rfl, _⟩) | ⟨G, hG, rfl, _⟩
    · exact hsE
    · exact absurd hs (htag_cap G hG a)
    · exact absurd hs (htag_cap G hG a)
  · intro h s hs
    exact Or.inl (Or.inl (h hs))

/-- **Lemma `lem:trans-e` (1)** (`main.tex:879`): `M, w ⊨ φ ↔ M^+_χ, w ⊨ φ` for every `φ` in
`L_{CDEF}` (in fact for any formula without updates/quantifiers). -/
theorem lem_transE_part1 (M : WeightedModel W) (χ φ : Formula) (tag : AgentGroup → ℕ)
    (hpos : ∀ w u, w ≠ u → ∃ s, s ∉ M.E w u ∧ ∀ G ∈ χ.ecGroups, s ≠ tag G)
    (htag_cap : ∀ G ∈ χ.ecGroups, ∀ a, tag G ∉ M.C a)
    (hφ : φ.inLang LangMask.LCDEF = true) (w : W) :
    Models M w φ ↔ Models (transEPlusModel M χ tag hpos) w φ := by
  induction φ generalizing w with
  | atom p => rfl
  | neg ψ ih =>
    simp only [Models_neg, Formula.inLang_neg] at hφ ⊢
    exact not_congr (ih hφ w)
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [Formula.inLang_imp, Bool.and_eq_true] at hφ
    simp only [Models_imp]
    exact imp_congr (ih₁ hφ.1 w) (ih₂ hφ.2 w)
  | know a ψ ih =>
    simp only [Formula.inLang_know] at hφ
    simp only [Models_know]
    constructor <;> intro h u hu
    · exact (ih hφ u).mp (h u ((cap_subset_transEPlusEdge_iff M χ tag htag_cap a w u).mp hu))
    · exact (ih hφ u).mpr (h u ((cap_subset_transEPlusEdge_iff M χ tag htag_cap a w u).mpr hu))
  | common G ψ ih =>
    simp only [Formula.inLang_common, LangMask.LCDEF_def, Bool.true_and] at hφ
    have hstep : ∀ x y, (transEPlusModel M χ tag hpos).gStep G x y ↔ M.gStep G x y := by
      intro x y
      simp only [WeightedModel.gStep_def, transEPlusModel,
        cap_subset_transEPlusEdge_iff M χ tag htag_cap]
    have hpath : ∀ x y, (transEPlusModel M χ tag hpos).GPath G x y ↔ M.GPath G x y := by
      intro x y
      constructor <;> intro hp
      · exact Relation.TransGen.mono (fun u v huv => (hstep u v).mp huv) x y hp
      · exact Relation.TransGen.mono (fun u v huv => (hstep u v).mpr huv) x y hp
    simp only [Models_common]
    constructor <;> intro h u hu
    · exact (ih hφ u).mp (h u ((hpath w u).mp hu))
    · exact (ih hφ u).mpr (h u ((hpath w u).mpr hu))
  | distrib G ψ ih =>
    simp only [Formula.inLang_distrib, LangMask.LCDEF_def, Bool.true_and] at hφ
    have hsub : ∀ u, (transEPlusModel M χ tag hpos).groupUnionCap G ⊆ transEPlusEdge M χ tag w u ↔
        M.groupUnionCap G ⊆ M.E w u := by
      intro u
      simp only [WeightedModel.groupUnionCap_subset_iff, transEPlusModel,
        cap_subset_transEPlusEdge_iff M χ tag htag_cap]
    simp only [Models_distrib]
    constructor <;> intro h u hu
    · exact (ih hφ u).mp (h u ((hsub u).mp hu))
    · exact (ih hφ u).mpr (h u ((hsub u).mpr hu))
  | every G ψ ih =>
    simp only [Formula.inLang_every, LangMask.LCDEF_def, Bool.true_and] at hφ
    simp only [Models_every, transEPlusModel]
    constructor <;> intro h a ha u hu
    · exact (ih hφ u).mp (h a ha u ((cap_subset_transEPlusEdge_iff M χ tag htag_cap a w u).mp hu))
    · exact (ih hφ u).mpr (h a ha u ((cap_subset_transEPlusEdge_iff M χ tag htag_cap a w u).mpr hu))
  | field G ψ ih =>
    simp only [Formula.inLang_field, LangMask.LCDEF_def, Bool.true_and] at hφ
    have hsub : ∀ u, (transEPlusModel M χ tag hpos).groupInterCap G ⊆ transEPlusEdge M χ tag w u ↔
        M.groupInterCap G ⊆ M.E w u := by
      intro u
      constructor
      · intro h s hs
        have hG1 : s ∈ M.C G.1 := hs G.1 (by simp [AgentGroup.toList_def])
        rcases h hs with (hsE | ⟨H, hH, rfl, _⟩) | ⟨H, hH, rfl, _⟩
        · exact hsE
        · exact absurd hG1 (htag_cap H hH G.1)
        · exact absurd hG1 (htag_cap H hH G.1)
      · intro h s hs
        exact Or.inl (Or.inl (h hs))
    simp only [Models_field]
    constructor <;> intro h u hu
    · exact (ih hφ u).mp (h u ((hsub u).mp hu))
    · exact (ih hφ u).mpr (h u ((hsub u).mpr hu))
  | upskill _ _ _ _ | downskill _ _ _ _ | reskill _ _ _ _ | learn _ _ _ _
  | boxPlus _ _ _ | boxMinus _ _ _ | boxReskill _ _ _ | univ _ _ =>
    simp [LangMask.LCDEF_def] at hφ

theorem mem_transEEdge_iff (M : WeightedModel W) (χ : Formula) (tag : AgentGroup → ℕ)
    (htag_inj : ∀ G₁ ∈ χ.ecGroups, ∀ G₂ ∈ χ.ecGroups, tag G₁ = tag G₂ → G₁ = G₂)
    (htag_edge : ∀ G ∈ χ.ecGroups, ∀ x y, tag G ∉ M.E x y)
    {G : AgentGroup} (hG : G ∈ χ.ecGroups) (w u : W) :
    tag G ∈ transEEdge M χ tag w u ↔ M.gStep G w u := by
  constructor
  · rintro (hE | ⟨H, hH, hEq, hstep⟩)
    · exact absurd hE (htag_edge G hG w u)
    · have := htag_inj H hH G hG hEq
      subst this
      exact hstep
  · intro hstep
    exact Or.inr ⟨G, hG, rfl, hstep⟩

theorem mem_transEPlusEdge_iff (M : WeightedModel W) (χ : Formula) (tag : AgentGroup → ℕ)
    (htag_inj : ∀ G₁ ∈ χ.ecGroups, ∀ G₂ ∈ χ.ecGroups, tag G₁ = tag G₂ → G₁ = G₂)
    (htag_edge : ∀ G ∈ χ.ecGroups, ∀ x y, tag G ∉ M.E x y)
    {G : AgentGroup} (hG : G ∈ χ.ecGroups) (w u : W) :
    tag G ∈ transEPlusEdge M χ tag w u ↔ M.GPath G w u := by
  have hrel : ∀ x y, tag G ∈ transEEdge M χ tag x y ↔ M.gStep G x y :=
    mem_transEEdge_iff M χ tag htag_inj htag_edge hG
  constructor
  · rintro (h1 | ⟨H, hH, hEq, hp⟩)
    · exact Relation.TransGen.single ((hrel w u).mp h1)
    · have := htag_inj H hH G hG hEq
      subst this
      exact Relation.TransGen.mono (fun x y hxy => (hrel x y).mp hxy) w u hp
  · intro hp
    exact Or.inr ⟨G, hG, rfl, Relation.TransGen.mono (fun x y hxy => (hrel x y).mpr hxy) w u hp⟩

/-- **Lemma `lem:trans-e` (2)** (`main.tex:880`): If `G ∈ χ.ecGroups`, then `M, w ⊨ C_G φ` iff
`M, u ⊨ φ` for every world `u` with `tag G ∈ E^+_χ(w, u)`. -/
theorem lem_transE_part2 (M : WeightedModel W) (χ φ : Formula) (tag : AgentGroup → ℕ)
    (hpos : ∀ w u, w ≠ u → ∃ s, s ∉ M.E w u ∧ ∀ G ∈ χ.ecGroups, s ≠ tag G)
    (htag_inj : ∀ G₁ ∈ χ.ecGroups, ∀ G₂ ∈ χ.ecGroups, tag G₁ = tag G₂ → G₁ = G₂)
    (htag_edge : ∀ G ∈ χ.ecGroups, ∀ x y, tag G ∉ M.E x y)
    {G : AgentGroup} (hG : G ∈ χ.ecGroups) (w : W) :
    Models M w (.common G φ) ↔
      ∀ u : W, tag G ∈ (transEPlusModel M χ tag hpos).E w u → Models M u φ := by
  simp only [Models_common, transEPlusModel, mem_transEPlusEdge_iff M χ tag htag_inj htag_edge hG]

/-- Base-case equivalence for `E_G φ` inside the proof of Lemma `lem:trans-e` (`main.tex:888`). -/
theorem lem_transE_every (M : WeightedModel W) (χ φ : Formula) (tag : AgentGroup → ℕ)
    (htag_inj : ∀ G₁ ∈ χ.ecGroups, ∀ G₂ ∈ χ.ecGroups, tag G₁ = tag G₂ → G₁ = G₂)
    (htag_edge : ∀ G ∈ χ.ecGroups, ∀ x y, tag G ∉ M.E x y)
    {G : AgentGroup} (hG : G ∈ χ.ecGroups) (w : W) :
    Models M w (.every G φ) ↔ ∀ u : W, tag G ∈ transEEdge M χ tag w u → Models M u φ := by
  simp only [Models_every, mem_transEEdge_iff M χ tag htag_inj htag_edge hG,
    WeightedModel.gStep_def]
  constructor
  · intro h u ⟨a, ha, hsub⟩
    exact h a ha u hsub
  · intro h a ha u hsub
    exact h u ⟨a, ha, hsub⟩

end TransE

/-! ### Bounded-length reachability on finite domains (`Fin N`) -/

section FinReachability

/-- On `Fin N`, any nonempty `r`-path can be shortened to one of length `1 ≤ m ≤ N`. -/
theorem transGen_fin_bounded {N : ℕ} (r : Fin N → Fin N → Prop) {x y : Fin N}
    (h : Relation.TransGen r x y) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧
      ∃ p : Fin (m + 1) → Fin N, p 0 = x ∧ p ⟨m, Nat.lt_succ_self m⟩ = y ∧
        ∀ i : Fin m, r (p i.castSucc) (p i.succ) := by
  classical
  have hex : ∃ m : ℕ, 1 ≤ m ∧
      ∃ p : Fin (m + 1) → Fin N, p 0 = x ∧ p ⟨m, Nat.lt_succ_self m⟩ = y ∧
        ∀ i : Fin m, r (p i.castSucc) (p i.succ) := by
    induction h with
    | @single b hxy =>
      refine ⟨1, le_rfl, fun i => if i.1 = 0 then x else b, rfl, by simp, fun i => ?_⟩
      simp [hxy]
    | @tail b c _ hbc ih =>
      rcases ih with ⟨m, hm, p, hp0, hpm, hstep⟩
      refine ⟨m + 1, by omega,
        fun i => if hlt : i.1 ≤ m then p ⟨i.1, Nat.lt_succ_of_le hlt⟩ else c,
        by simp [hp0], by simp, fun i => ?_⟩
      by_cases hi : i.1 < m
      · have h1 : i.1 ≤ m := le_of_lt hi
        have h2 : i.1 + 1 ≤ m := hi
        simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
        exact hstep ⟨i.1, hi⟩
      · have heq : i.1 = m := by omega
        have h1 : i.1 ≤ m := le_of_eq heq
        have h2 : ¬ (i.1 + 1 ≤ m) := by omega
        simp only [Fin.val_castSucc, h1, ↓reduceDIte, Fin.val_succ, h2]
        have hpeq : p ⟨i.1, Nat.lt_succ_of_le h1⟩ = b := by
          convert hpm
        rw [hpeq]
        exact hbc
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  rcases hm_spec with ⟨hm1, p, hp0, hpm, hstep⟩
  refine ⟨m, hm1, ?_, p, hp0, hpm, hstep⟩
  by_contra hgt
  have hgt : N < m := Nat.lt_of_not_le hgt
  -- `p` maps `Fin m` (indices `0, ..., m - 1`) into `Fin N` with `N < m`, so two indices collide.
  let q : Fin m → Fin N := fun i => p i.castSucc
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin m) := by simp [hgt]
  rcases Fintype.exists_ne_map_eq_of_card_lt q hcard with ⟨i, j, hij, hqeq⟩
  wlog hlt : i.1 < j.1 generalizing i j
  · exact this j i hij.symm hqeq.symm (by omega)
  -- Splice out the cycle from `i` to `j` (strictly shorter length `m' = m - (j - i) ≥ 1`).
  let d := j.1 - i.1
  let m' := m - d
  have hd_pos : 0 < d := by omega
  have hm'_lt : m' < m := by omega
  have hm'_pos : 1 ≤ m' := by omega
  let p' : Fin (m' + 1) → Fin N := fun k =>
    if hk : k.1 < i.1 then p ⟨k.1, by omega⟩
    else p ⟨k.1 + d, by omega⟩
  have hp'0 : p' 0 = x := by
    dsimp [p']
    by_cases hi0 : 0 < i.1
    · simp [hi0, hp0]
    · have hi_eq : i.1 = 0 := by omega
      simp only [hi0, ↓reduceDIte, Nat.zero_add]
      have hjd : d = j.1 := by omega
      have h1 : (⟨d, by omega⟩ : Fin (m + 1)) = j.castSucc := Fin.ext hjd
      have h2 : i.castSucc = (0 : Fin (m + 1)) := Fin.ext hi_eq
      rw [h1, show p j.castSucc = p i.castSucc from hqeq.symm, h2, hp0]
  have hp'm : p' ⟨m', Nat.lt_succ_self m'⟩ = y := by
    dsimp [p']
    have hnot : ¬ m' < i.1 := by omega
    simp only [hnot, ↓reduceDIte]
    have h1 : (⟨m' + d, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, hpm]
  have hp'step : ∀ k : Fin m', r (p' k.castSucc) (p' k.succ) := by
    intro k
    dsimp [p']
    by_cases hk1 : k.1 + 1 < i.1
    · have hk0 : k.1 < i.1 := by omega
      simp only [hk0, ↓reduceDIte, hk1]
      exact hstep ⟨k.1, by omega⟩
    · by_cases hk0 : k.1 < i.1
      · have hkeq : k.1 + 1 = i.1 := by omega
        simp only [hk0, ↓reduceDIte, hk1]
        have heq_r : p ⟨k.1 + 1 + d, by omega⟩ = p i.castSucc := by
          have : (⟨k.1 + 1 + d, by omega⟩ : Fin (m + 1)) = j.castSucc :=
            Fin.ext (by dsimp; omega)
          rw [this]
          exact hqeq.symm
        rw [heq_r]
        have heq_l : (⟨k.1, by omega⟩ : Fin (m + 1)) = (⟨k.1, by omega⟩ : Fin m).castSucc := rfl
        have heq_s : i.castSucc = (⟨k.1, by omega⟩ : Fin m).succ :=
          Fin.ext (by simp [hkeq])
        rw [heq_l, heq_s]
        exact hstep ⟨k.1, by omega⟩
      · have hk1' : ¬ (k.1 + 1 < i.1) := by omega
        simp only [hk0, ↓reduceDIte, hk1']
        have hs := hstep ⟨k.1 + d, by omega⟩
        have h1 : (⟨k.1 + d, by omega⟩ : Fin (m + 1)) =
            (⟨k.1 + d, by omega⟩ : Fin m).castSucc := rfl
        have h2 : (⟨k.1 + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨k.1 + d, by omega⟩ : Fin m).succ :=
          Fin.ext (by simp; omega)
        rw [h1, h2]
        exact hs
  exact Nat.find_min hex hm'_lt ⟨hm'_pos, p', hp'0, hp'm, hp'step⟩

theorem gPath_fin_iff_exists_le {N : ℕ} (M : WeightedModel (Fin N)) (G : AgentGroup)
    (x y : Fin N) :
    M.GPath G x y ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ GPathN M G m x y := by
  constructor
  · intro h
    rcases transGen_fin_bounded (M.gStep G) h with ⟨m, hm1, hmN, p, hp0, hpm, hstep⟩
    refine ⟨m, hm1, hmN, ?_⟩
    have hgen : ∀ k (hk : k ≤ m), GPathN M G k (p ⟨m - k, by omega⟩) y := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa [GPathN_zero] using hpm
      | succ k ih =>
        intro hk
        refine ⟨p ⟨m - k, by omega⟩, ?_, ih (by omega)⟩
        have hs := hstep ⟨m - (k + 1), by omega⟩
        have h1 : (⟨m - (k + 1), by omega⟩ : Fin (m + 1)) =
            (⟨m - (k + 1), by omega⟩ : Fin m).castSucc := rfl
        have h2 : (⟨m - k, by omega⟩ : Fin (m + 1)) =
            (⟨m - (k + 1), by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
        rw [h1, h2]
        exact hs
    have := hgen m le_rfl
    simpa [hp0] using this
  · rintro ⟨m, hm1, _, hm⟩
    rw [gPath_iff_exists_gPathN]
    exact ⟨m - 1, by rwa [Nat.sub_add_cancel hm1]⟩

end FinReachability

/-! ### Polynomial-time evaluator for `L_{CDEF+-=≡}` (Algorithms 1 & 2 + Section 3.1.3) -/

section PolyTimeEval

/-- Agents referenced by a single formula token. -/
@[expose] def tokenAgents (t : FormulaToken) : List ℕ :=
  match t.1 with
  | .know => [t.2.1]
  | .common | .distrib | .every | .field => t.2.1 :: t.2.2
  | .upskill | .downskill | .reskill => [t.2.1]
  | .learn => t.2.1 :: t.2.2
  | .boxPlus | .boxMinus | .boxReskill => [t.2.1]
  | _ => []

/-- Skills explicitly listed in an update token. -/
@[expose] def tokenSkills (t : FormulaToken) : List ℕ :=
  match t.1 with
  | .upskill | .downskill | .reskill => t.2.2
  | _ => []

/-- All agents appearing in `M.caps` or `φ.tokens`. -/
@[expose] def mcAgents (M : FinModel) (φ : Formula) : List ℕ :=
  M.caps.map Prod.fst ++ φ.tokens.flatMap tokenAgents

/-- All skills appearing in `M.caps` or explicit updates in `φ.tokens`. -/
@[expose] def mcSkills (M : FinModel) (φ : Formula) : List ℕ :=
  M.caps.flatMap Prod.snd ++ φ.tokens.flatMap tokenSkills

/-- Capability table: for each entry in `allAgents`, a Boolean vector over `allSkills`. -/
abbrev CapTable := List (List Bool)

/-- Initial capability table extracted from `M`. -/
@[expose] def initCapTable (M : FinModel) (allAgents allSkills : List ℕ) : CapTable :=
  allAgents.map fun a => allSkills.map fun s => (M.capSkills a).elem s

/-- Look up the skill bitvector of agent `a` in `cap`. -/
@[expose] def lookupCapRow (allAgents : List ℕ) (numSkills : ℕ) (cap : CapTable) (a : ℕ) :
    List Bool :=
  cap.getD (allAgents.idxOf a) (List.replicate numSkills false)

/-- Check whether the skill set represented by `row` (over `allSkills`) is a subset of `E(w, u)`. -/
@[expose] def rowSubsetEdge (M : FinModel) (allSkills : List ℕ) (row : List Bool) (w u : ℕ) :
    Bool :=
  (List.range allSkills.length).all fun j =>
    !(row.getD j false) || (M.edgeSkills w u).elem (allSkills.getD j 0)

/-- Apply a capability update token (`upskill`, `downskill`, `reskill`, `learn`) to `cap`. -/
@[expose] def applyCapToken (allAgents allSkills : List ℕ) (cap : CapTable)
    (t : FormulaToken) : CapTable :=
  match t.1 with
  | .upskill =>
    (List.range allAgents.length).map fun i =>
      if allAgents.getD i 0 == t.2.1 then
        (List.range allSkills.length).map fun j =>
          (cap.getD i []).getD j false || t.2.2.elem (allSkills.getD j 0)
      else
        cap.getD i (List.replicate allSkills.length false)
  | .downskill =>
    (List.range allAgents.length).map fun i =>
      if allAgents.getD i 0 == t.2.1 then
        (List.range allSkills.length).map fun j =>
          (cap.getD i []).getD j false && !(t.2.2.elem (allSkills.getD j 0))
      else
        cap.getD i (List.replicate allSkills.length false)
  | .reskill =>
    (List.range allAgents.length).map fun i =>
      if allAgents.getD i 0 == t.2.1 then
        allSkills.map fun s => t.2.2.elem s
      else
        cap.getD i (List.replicate allSkills.length false)
  | .learn =>
    let b := t.2.2.headD 0
    let bRow := lookupCapRow allAgents allSkills.length cap b
    (List.range allAgents.length).map fun i =>
      if allAgents.getD i 0 == t.2.1 then bRow
      else cap.getD i (List.replicate allSkills.length false)
  | _ => cap

/-- One-step `G`-reachability test between worlds `w` and `u`. -/
@[expose] def gStepBool (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (G : List ℕ) (w u : ℕ) : Bool :=
  G.any fun a => rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap a) w u

/-- One backward-propagation step for common knowledge `C_G`. -/
@[expose] def commonStep (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (G : List ℕ) (v ok : List Bool) : List Bool :=
  let N := M.numWorlds + 1
  (List.range N).map fun w =>
    (List.range N).all fun u =>
      !gStepBool M allAgents allSkills cap G w u || (v.getD u false && ok.getD u false)

/-- Evaluate a unary operator token `t` on child truth vector `v` under capability table `cap`. -/
@[expose] def evalUnaryToken (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (t : FormulaToken) (v : List Bool) : List Bool :=
  let N := M.numWorlds + 1
  match t.1 with
  | .neg => (List.range N).map fun w => !(v.getD w false)
  | .know =>
    let row := lookupCapRow allAgents allSkills.length cap t.2.1
    (List.range N).map fun w =>
      (List.range N).all fun u => !rowSubsetEdge M allSkills row w u || v.getD u false
  | .common =>
    let G := t.2.1 :: t.2.2
    (commonStep M allAgents allSkills cap G v)^[N] (List.replicate N true)
  | .distrib =>
    let G := t.2.1 :: t.2.2
    let unionRow := (List.range allSkills.length).map fun j =>
      G.any fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
    (List.range N).map fun w =>
      (List.range N).all fun u => !rowSubsetEdge M allSkills unionRow w u || v.getD u false
  | .every =>
    let G := t.2.1 :: t.2.2
    (List.range N).map fun w =>
      (List.range N).all fun u => !gStepBool M allAgents allSkills cap G w u || v.getD u false
  | .field =>
    let G := t.2.1 :: t.2.2
    let interRow := (List.range allSkills.length).map fun j =>
      G.all fun a => (lookupCapRow allAgents allSkills.length cap a).getD j false
    (List.range N).map fun w =>
      (List.range N).all fun u => !rowSubsetEdge M allSkills interRow w u || v.getD u false
  | _ => v

/-- Stack frame for iterative post-order formula evaluation:
`(tag, token, savedCap)` where `tag = 0` is a unary operator, `tag = 1` is `imp` waiting for its
left child, and `tag = 2` is `imp` waiting for its right child. -/
abbrev EvalFrame := ℕ × FormulaToken × CapTable

/-- State of the iterative formula evaluator:
`(remainingTokens, currentCap, frames, valueStack, descendingMode)`. -/
abbrev EvalState := List FormulaToken × CapTable × List EvalFrame × List (List Bool) × Bool

/-- Static parameters passed to each step of the evaluator. -/
abbrev EvalParams := FinModel × List ℕ × List ℕ

/-- One step of the iterative polynomial-time truth-set evaluator. -/
@[expose] def evalStep (par : EvalParams) (st : EvalState) : EvalState :=
  let M := par.1
  let allAgents := par.2.1
  let allSkills := par.2.2
  let N := M.numWorlds + 1
  let rem := st.1
  let cap := st.2.1
  let frames := st.2.2.1
  let vals := st.2.2.2.1
  let mode := st.2.2.2.2
  if mode then
    if rem.isEmpty then st
    else
      let t := rem.headD (.atom, 0, [])
      let rem' := rem.tail
      if t.1 == .atom then
        let v := (List.range N).map fun w => (M.valAtoms w).elem t.2.1
        (rem', cap, frames, v :: vals, false)
      else if t.1 == .imp then
        (rem', cap, (1, t, cap) :: frames, vals, true)
      else
        let cap' := applyCapToken allAgents allSkills cap t
        (rem', cap', (0, t, cap) :: frames, vals, true)
  else
    if frames.isEmpty then st
    else
      let fr := frames.headD (0, (.atom, 0, []), cap)
      let frames' := frames.tail
      let tag := fr.1
      let t := fr.2.1
      let savedCap := fr.2.2
      if tag == 1 then
        (rem, savedCap, (2, t, savedCap) :: frames', vals, true)
      else if tag == 2 then
        let vR := vals.headD []
        let vL := vals.tail.headD []
        let vals' := vals.tail.tail
        let v := (List.range N).map fun w => !(vL.getD w false) || vR.getD w false
        (rem, savedCap, frames', v :: vals', false)
      else
        let v := vals.headD []
        let vals' := vals.tail
        let v' := evalUnaryToken M allAgents allSkills savedCap t v
        (rem, savedCap, frames', v' :: vals', false)

/-- Full polynomial-time truth-set computation for `(M, φ)`. -/
@[expose] def evalTruthVec (M : FinModel) (φ : Formula) : List Bool :=
  let allAgents := mcAgents M φ
  let allSkills := mcSkills M φ
  let initCap := initCapTable M allAgents allSkills
  let initSt : EvalState := (φ.tokens, initCap, [], [], true)
  let finalSt := (evalStep (M, allAgents, allSkills))^[3 * φ.tokens.length] initSt
  finalSt.2.2.2.1.headD []

/-- Polynomial-time decider for `ModelChecking m` when `m ⊆ L_{CDEF+-=≡}`. -/
@[expose] def mcDeciderP (m : LangMask) (x : MCInstance) : Bool :=
  let M := x.1
  let w := x.2.1
  let φ := x.2.2
  decide (w < M.numWorlds + 1) && φ.inLang m && (evalTruthVec M φ).getD w false

/-! ### Semantic correctness of `evalTruthVec` -/

/-- Exact number of `evalStep` transitions taken to evaluate `φ`. -/
@[expose] def evalSteps : Formula → ℕ
  | .atom _ => 1
  | .imp ψ χ => 1 + evalSteps ψ + 1 + evalSteps χ + 1
  | .neg ψ | .know _ ψ | .common _ ψ | .distrib _ ψ | .every _ ψ | .field _ ψ
  | .upskill _ _ ψ | .downskill _ _ ψ | .reskill _ _ ψ | .learn _ _ ψ
  | .boxPlus _ ψ | .boxMinus _ ψ | .boxReskill _ ψ | .univ ψ => 1 + evalSteps ψ + 1

theorem evalSteps_le (φ : Formula) : evalSteps φ ≤ 3 * φ.tokens.length := by
  induction φ with
  | atom _ => simp [evalSteps]
  | imp ψ χ ih₁ ih₂ =>
    simp only [evalSteps, Formula.tokens_imp, List.length_cons, List.length_append]
    omega
  | neg ψ ih | know _ ψ ih | common _ ψ ih | distrib _ ψ ih | every _ ψ ih | field _ ψ ih
  | upskill _ _ ψ ih | downskill _ _ ψ ih | reskill _ _ ψ ih | learn _ _ ψ ih
  | boxPlus _ ψ ih | boxMinus _ ψ ih | boxReskill _ ψ ih | univ ψ ih =>
    simp only [evalSteps, Formula.tokens_neg, Formula.tokens_know, Formula.tokens_common,
      Formula.tokens_distrib, Formula.tokens_every, Formula.tokens_field,
      Formula.tokens_upskill, Formula.tokens_downskill, Formula.tokens_reskill,
      Formula.tokens_learn, Formula.tokens_boxPlus, Formula.tokens_boxMinus,
      Formula.tokens_boxReskill, Formula.tokens_univ, List.length_cons]
    omega

/-- Invariant relating a finite capability table `cap` to a semantic capability function `C`. -/
@[expose] def CapMatches (allAgents allSkills : List ℕ) (C : ℕ → Set ℕ) (cap : CapTable) : Prop :=
  cap.length = allAgents.length ∧
  (∀ i < allAgents.length, (cap.getD i []).length = allSkills.length) ∧
  (∀ (i : ℕ) (hi : i < allAgents.length) (j : ℕ) (hj : j < allSkills.length),
    (cap.getD i []).getD j false = true ↔ allSkills[j] ∈ C allAgents[i]) ∧
  (∀ a, a ∉ allAgents → C a = ∅) ∧
  (∀ a s, s ∈ C a → s ∈ allSkills)

/-- Semantic truth vector of `φ` at all worlds of `M.toWeightedModel.withCap C`. -/
@[expose] def VecMatches {M : FinModel} (C : ℕ → Set ℕ) (φ : Formula) (v : List Bool) : Prop :=
  v.length = M.numWorlds + 1 ∧
  ∀ (w : ℕ) (hw : w < M.numWorlds + 1),
    v.getD w false = true ↔ Models (M.toWeightedModel.withCap C) ⟨w, hw⟩ φ

theorem initCapTable_matches (M : FinModel) (φ : Formula) :
    CapMatches (mcAgents M φ) (mcSkills M φ) M.toWeightedModel.C
      (initCapTable M (mcAgents M φ) (mcSkills M φ)) := by
  refine ⟨by simp [initCapTable], ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [initCapTable, List.getD_eq_getElem?_getD, hi]
  · intro i hi j hj
    simp only [initCapTable, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hj, List.elem_eq_mem, decide_eq_true_eq]
    rfl
  · intro a ha
    ext s
    simp only [FinModel.toWeightedModel_C, FinModel.capSkills_def, Set.mem_ofPred_eq,
      Set.mem_empty_iff_false, iff_false, List.mem_flatMap, List.mem_filter, beq_iff_eq,
      not_exists, not_and]
    rintro e ⟨he, hEq⟩ _
    apply ha
    simp only [mcAgents, List.mem_append, List.mem_map]
    exact Or.inl ⟨e, he, hEq⟩
  · intro a s hs
    simp only [FinModel.toWeightedModel_C, FinModel.capSkills_def, Set.mem_ofPred_eq,
      List.mem_flatMap,
      List.mem_filter, beq_iff_eq] at hs
    rcases hs with ⟨e, ⟨he, _⟩, hse⟩
    simp only [mcSkills, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨e, he, hse⟩

theorem lookupCapRow_spec {allAgents allSkills : List ℕ} {C : ℕ → Set ℕ} {cap : CapTable}
    (hcap : CapMatches allAgents allSkills C cap) (a : ℕ) :
    (lookupCapRow allAgents allSkills.length cap a).length = allSkills.length ∧
    ∀ (j : ℕ) (hj : j < allSkills.length),
      (lookupCapRow allAgents allSkills.length cap a).getD j false = true ↔
        allSkills[j] ∈ C a := by
  rcases hcap with ⟨hlen, hrowlen, hcell, hout, _⟩
  unfold lookupCapRow
  by_cases ha : a ∈ allAgents
  · have hidx : allAgents.idxOf a < allAgents.length := List.idxOf_lt_length_of_mem ha
    have hget : allAgents[allAgents.idxOf a] = a := List.getElem_idxOf hidx
    have heq : cap.getD (allAgents.idxOf a) (List.replicate allSkills.length false) =
        cap.getD (allAgents.idxOf a) [] := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : allAgents.idxOf a < cap.length)]
    rw [heq]
    refine ⟨hrowlen _ hidx, fun j hj => ?_⟩
    simpa [hget] using hcell _ hidx j hj
  · have hidx : allAgents.idxOf a = allAgents.length := List.idxOf_eq_length_iff.mpr ha
    have hge : cap.length ≤ allAgents.idxOf a := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
    refine ⟨List.length_replicate, fun j hj => ?_⟩
    simp [List.getD_eq_getElem?_getD, hj, hout a ha]

theorem rowSubsetEdge_iff {M : FinModel} {allSkills : List ℕ} {S : Set ℕ} {row : List Bool}
    (hS : ∀ s ∈ S, s ∈ allSkills)
    (hrow : ∀ (j : ℕ) (hj : j < allSkills.length), row.getD j false = true ↔ allSkills[j] ∈ S)
    {w u : ℕ} (hw : w < M.numWorlds + 1) (hu : u < M.numWorlds + 1) :
    rowSubsetEdge M allSkills row w u = true ↔
      S ⊆ M.toWeightedModel.E ⟨w, hw⟩ ⟨u, hu⟩ := by
  unfold rowSubsetEdge
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.elem_eq_mem, decide_eq_true_eq]
  constructor
  · intro h s hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hS s hs)
    have h1 := h j hj
    have h2 : row.getD j false = true := (hrow j hj).mpr hs
    have h3 : allSkills.getD j 0 = allSkills[j] := by
      simp [List.getD_eq_getElem?_getD, hj]
    rcases h1 with hfalse | hmem
    · rw [hfalse] at h2; exact absurd h2 (by decide)
    · rwa [h3] at hmem
  · intro h j hj
    cases hb : row.getD j false
    · exact Or.inl rfl
    · right
      have hmem : allSkills[j] ∈ S := (hrow j hj).mp hb
      have h3 : allSkills.getD j 0 = allSkills[j] := by
        simp [List.getD_eq_getElem?_getD, hj]
      rw [h3]
      exact h hmem

theorem gStepBool_iff {M : FinModel} {allAgents allSkills : List ℕ} {C : ℕ → Set ℕ}
    {cap : CapTable} (hcap : CapMatches allAgents allSkills C cap) (G : AgentGroup)
    {w u : ℕ} (hw : w < M.numWorlds + 1) (hu : u < M.numWorlds + 1) :
    gStepBool M allAgents allSkills cap G.toList w u = true ↔
      (M.toWeightedModel.withCap C).gStep G ⟨w, hw⟩ ⟨u, hu⟩ := by
  simp only [gStepBool, WeightedModel.gStep_def]
  simp only [List.any_eq_true, WeightedModel.withCap_C, WeightedModel.withCap_E]
  constructor <;> rintro ⟨a, ha, h⟩
  · exact ⟨a, ha, (rowSubsetEdge_iff (hcap.2.2.2.2 a) (lookupCapRow_spec hcap a).2 hw hu).mp h⟩
  · exact ⟨a, ha, (rowSubsetEdge_iff (hcap.2.2.2.2 a) (lookupCapRow_spec hcap a).2 hw hu).mpr h⟩

theorem commonStep_iterate_spec {M : FinModel} {allAgents allSkills : List ℕ} {C : ℕ → Set ℕ}
    {cap : CapTable} (hcap : CapMatches allAgents allSkills C cap) (G : AgentGroup)
    {ψ : Formula} {v : List Bool} (hv : VecMatches (M := M) C ψ v) (k : ℕ) :
    ((commonStep M allAgents allSkills cap G.toList v)^[k]
        (List.replicate (M.numWorlds + 1) true)).length = M.numWorlds + 1 ∧
    ∀ (w : ℕ) (hw : w < M.numWorlds + 1),
      ((commonStep M allAgents allSkills cap G.toList v)^[k]
          (List.replicate (M.numWorlds + 1) true)).getD w false = true ↔
        ∀ m, 1 ≤ m → m ≤ k → ∀ u : Fin (M.numWorlds + 1),
          GPathN (M.toWeightedModel.withCap C) G m ⟨w, hw⟩ u →
            Models (M.toWeightedModel.withCap C) u ψ := by
  induction k with
  | zero =>
    refine ⟨by simp, fun w hw => ?_⟩
    simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD,
      List.getElem?_replicate, hw, ↓reduceIte, Option.getD_some, true_iff]
    intro m hm1 hm0
    omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨by simp [commonStep], fun w hw => ?_⟩
    simp only [commonStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hw, Option.map_some, Option.getD_some, List.all_eq_true,
      List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
    constructor
    · intro h m hm1 hmk u hpath
      rcases m with _ | m
      · omega
      rcases hpath with ⟨z, hstep, hrest⟩
      have hstep' : gStepBool M allAgents allSkills cap G.toList w z.1 = true :=
        (gStepBool_iff hcap G hw z.2).mpr hstep
      have hz := h z.1 z.2
      rcases hz with hfalse | ⟨hvz, hokz⟩
      · exact absurd hstep' (by simp [hfalse])
      · cases m with
        | zero =>
          rcases hrest with rfl
          exact (hv.2 z.1 z.2).mp hvz
        | succ m =>
          exact (ih.2 z.1 z.2).mp hokz (m + 1) (by omega) (by omega) u hrest
    · intro h u hu
      by_cases hstep : gStepBool M allAgents allSkills cap G.toList w u = true
      · right
        have hstep' : (M.toWeightedModel.withCap C).gStep G ⟨w, hw⟩ ⟨u, hu⟩ :=
          (gStepBool_iff hcap G hw hu).mp hstep
        refine ⟨(hv.2 u hu).mpr (h 1 le_rfl (by omega) ⟨u, hu⟩ ⟨⟨u, hu⟩, hstep', rfl⟩), ?_⟩
        rw [← List.getD_eq_getElem?_getD, ih.2 u hu]
        intro m hm1 hmk y hy
        exact h (m + 1) (by omega) (by omega) y ⟨⟨u, hu⟩, hstep', hy⟩
      · left
        cases hg : gStepBool M allAgents allSkills cap G.toList w u
        · rfl
        · exact absurd hg hstep

private theorem capMatches_update_agent {allAgents allSkills : List ℕ}
    {C C' : ℕ → Set ℕ} {cap : CapTable} {a : ℕ} {newRow : ℕ → List Bool}
    (hcap : CapMatches allAgents allSkills C cap) (ha : a ∈ allAgents)
    (hlen_row : ∀ i < allAgents.length, (newRow i).length = allSkills.length)
    (hmatch_a : ∀ i (hi : i < allAgents.length), allAgents[i]'hi = a →
      ∀ j (hj : j < allSkills.length),
        (newRow i).getD j false = true ↔ allSkills[j]'hj ∈ C' a)
    (hother : ∀ x, x ≠ a → C' x = C x)
    (hin_a : ∀ s ∈ C' a, s ∈ allSkills) :
    CapMatches allAgents allSkills C'
      ((List.range allAgents.length).map fun i =>
        if allAgents.getD i 0 == a then newRow i
        else cap.getD i (List.replicate allSkills.length false)) := by
  rcases hcap with ⟨hlen, hrowlen, hcell, hout, hin⟩
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
    split_ifs
    · exact hlen_row i hi
    · have hi' : i < cap.length := by omega
      have h := hrowlen i hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using h
  · intro i hi j hj
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem hi, beq_iff_eq]
    split_ifs with heq
    · rw [← List.getD_eq_getElem?_getD, heq]
      exact hmatch_a i hi heq j hj
    · have hcap_eq : cap.getD i (List.replicate allSkills.length false) = cap.getD i [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < cap.length)]
      rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hcap_eq, hcell i hi j hj,
        hother _ heq]
  · intro x hx
    have hne : x ≠ a := fun h => hx (h ▸ ha)
    rw [hother x hne]
    exact hout x hx
  · intro x s hs
    by_cases hxa : x = a
    · exact hin_a s (hxa ▸ hs)
    · exact hin x s ((hother x hxa) ▸ hs)

theorem applyCapToken_upskill {allAgents allSkills : List ℕ} {C : ℕ → Set ℕ} {cap : CapTable}
    (hcap : CapMatches allAgents allSkills C cap) {a : ℕ} {S : List ℕ}
    (ha : a ∈ allAgents) (hS : ∀ s ∈ S, s ∈ allSkills) :
    CapMatches allAgents allSkills (updUnion C a {s | s ∈ S})
      (applyCapToken allAgents allSkills cap (.upskill, a, S)) := by
  refine capMatches_update_agent hcap ha (fun _ _ => by simp) (fun i hi heq j hj => ?_)
    (fun x hne => by simp [updUnion_def, hne]) (fun s hs => by
      simp only [updUnion_def, ↓reduceIte] at hs
      rcases hs with hs | hs
      · exact hcap.2.2.2.2 a s hs
      · exact hS s hs)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq,
    List.getElem?_eq_getElem hj, updUnion_def, ↓reduceIte, Set.mem_union, Set.mem_ofPred_eq]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hcap.2.2.1 i hi j hj, heq]

theorem applyCapToken_downskill {allAgents allSkills : List ℕ} {C : ℕ → Set ℕ} {cap : CapTable}
    (hcap : CapMatches allAgents allSkills C cap) {a : ℕ} {S : List ℕ} (ha : a ∈ allAgents) :
    CapMatches allAgents allSkills (updDiff C a {s | s ∈ S})
      (applyCapToken allAgents allSkills cap (.downskill, a, S)) := by
  refine capMatches_update_agent hcap ha (fun _ _ => by simp) (fun i hi heq j hj => ?_)
    (fun x hne => by simp [updDiff_def, hne]) (fun s hs => by
      simp only [updDiff_def, ↓reduceIte] at hs
      exact hcap.2.2.2.2 a s hs.1)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some, Bool.and_eq_true, Bool.not_eq_true', List.elem_eq_mem,
    decide_eq_false_iff_not, List.getElem?_eq_getElem hj, updDiff_def, ↓reduceIte, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, hcap.2.2.1 i hi j hj, heq]

theorem applyCapToken_reskill {allAgents allSkills : List ℕ} {C : ℕ → Set ℕ} {cap : CapTable}
    (hcap : CapMatches allAgents allSkills C cap) {a : ℕ} {S : List ℕ}
    (ha : a ∈ allAgents) (hS : ∀ s ∈ S, s ∈ allSkills) :
    CapMatches allAgents allSkills (updAssign C a {s | s ∈ S})
      (applyCapToken allAgents allSkills cap (.reskill, a, S)) := by
  refine capMatches_update_agent hcap ha (fun _ _ => by simp) (fun _ _ _ j hj => ?_)
    (fun x hne => by simp [updAssign_def, hne]) (fun s hs => by
      simp only [updAssign_def, ↓reduceIte] at hs
      exact hS s hs)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
    Option.map_some, Option.getD_some, List.elem_eq_mem, decide_eq_true_eq,
    updAssign_def, ↓reduceIte,
    Set.mem_ofPred_eq]

theorem applyCapToken_learn {allAgents allSkills : List ℕ} {C : ℕ → Set ℕ} {cap : CapTable}
    (hcap : CapMatches allAgents allSkills C cap) {a b : ℕ} (ha : a ∈ allAgents) :
    CapMatches allAgents allSkills (updLearn C a b)
      (applyCapToken allAgents allSkills cap (.learn, a, [b])) := by
  have hb := lookupCapRow_spec hcap b
  refine capMatches_update_agent hcap ha (fun _ _ => hb.1) (fun _ _ _ j hj => ?_)
    (fun x hne => by simp [updLearn_def, hne]) (fun s hs => by
      simp only [updLearn_def, ↓reduceIte] at hs
      exact hcap.2.2.2.2 b s hs)
  simpa [updLearn_def] using hb.2 j hj

end PolyTimeEval

/-! ### Public equation API -/

section TransEAPI

@[simp] theorem tokenAgents_atom (p : ℕ) (xs : List ℕ) : tokenAgents (.atom, p, xs) = [] := rfl
@[simp] theorem tokenAgents_neg (p : ℕ) (xs : List ℕ) : tokenAgents (.neg, p, xs) = [] := rfl
@[simp] theorem tokenAgents_imp (p : ℕ) (xs : List ℕ) : tokenAgents (.imp, p, xs) = [] := rfl
@[simp] theorem tokenAgents_know (a : ℕ) (xs : List ℕ) : tokenAgents (.know, a, xs) = [a] := rfl
@[simp] theorem tokenAgents_common (a : ℕ) (xs : List ℕ) :
    tokenAgents (.common, a, xs) = a :: xs := rfl
@[simp] theorem tokenAgents_distrib (a : ℕ) (xs : List ℕ) :
    tokenAgents (.distrib, a, xs) = a :: xs := rfl
@[simp] theorem tokenAgents_every (a : ℕ) (xs : List ℕ) :
    tokenAgents (.every, a, xs) = a :: xs := rfl
@[simp] theorem tokenAgents_field (a : ℕ) (xs : List ℕ) :
    tokenAgents (.field, a, xs) = a :: xs := rfl
@[simp] theorem tokenAgents_upskill (a : ℕ) (xs : List ℕ) :
    tokenAgents (.upskill, a, xs) = [a] := rfl
@[simp] theorem tokenAgents_downskill (a : ℕ) (xs : List ℕ) :
    tokenAgents (.downskill, a, xs) = [a] := rfl
@[simp] theorem tokenAgents_reskill (a : ℕ) (xs : List ℕ) :
    tokenAgents (.reskill, a, xs) = [a] := rfl
@[simp] theorem tokenAgents_learn (a : ℕ) (xs : List ℕ) :
    tokenAgents (.learn, a, xs) = a :: xs := rfl
@[simp] theorem tokenAgents_boxPlus (a : ℕ) (xs : List ℕ) :
    tokenAgents (.boxPlus, a, xs) = [a] := rfl
@[simp] theorem tokenAgents_boxMinus (a : ℕ) (xs : List ℕ) :
    tokenAgents (.boxMinus, a, xs) = [a] := rfl
@[simp] theorem tokenAgents_boxReskill (a : ℕ) (xs : List ℕ) :
    tokenAgents (.boxReskill, a, xs) = [a] := rfl
@[simp] theorem tokenAgents_univ (p : ℕ) (xs : List ℕ) : tokenAgents (.univ, p, xs) = [] := rfl

theorem tokenSkills_def (t : FormulaToken) :
    tokenSkills t = match t.1 with | .upskill | .downskill | .reskill => t.2.2 | _ => [] := rfl
theorem mcAgents_def (M : FinModel) (φ : Formula) :
    mcAgents M φ = M.caps.map Prod.fst ++ φ.tokens.flatMap tokenAgents := rfl
theorem mcSkills_def (M : FinModel) (φ : Formula) :
    mcSkills M φ = M.caps.flatMap Prod.snd ++ φ.tokens.flatMap tokenSkills := rfl
theorem initCapTable_def (M : FinModel) (allAgents allSkills : List ℕ) :
    initCapTable M allAgents allSkills =
      allAgents.map fun a => allSkills.map fun s => (M.capSkills a).elem s := rfl
theorem lookupCapRow_def (allAgents : List ℕ) (numSkills : ℕ) (cap : CapTable) (a : ℕ) :
    lookupCapRow allAgents numSkills cap a =
      cap.getD (allAgents.idxOf a) (List.replicate numSkills false) := rfl
theorem rowSubsetEdge_def (M : FinModel) (allSkills : List ℕ) (row : List Bool) (w u : ℕ) :
    rowSubsetEdge M allSkills row w u =
      (List.range allSkills.length).all fun j =>
        !(row.getD j false) || (M.edgeSkills w u).elem (allSkills.getD j 0) := rfl
theorem gStepBool_def (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (G : List ℕ) (w u : ℕ) :
    gStepBool M allAgents allSkills cap G w u =
      G.any fun a =>
        rowSubsetEdge M allSkills (lookupCapRow allAgents allSkills.length cap a) w u := rfl
theorem commonStep_def (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (G : List ℕ) (v ok : List Bool) :
    commonStep M allAgents allSkills cap G v ok =
      (List.range (M.numWorlds + 1)).map fun w =>
        (List.range (M.numWorlds + 1)).all fun u =>
          !gStepBool M allAgents allSkills cap G w u || (v.getD u false && ok.getD u false) := rfl
theorem evalTruthVec_def (M : FinModel) (φ : Formula) :
    evalTruthVec M φ =
      let allAgents := mcAgents M φ
      let allSkills := mcSkills M φ
      let initCap := initCapTable M allAgents allSkills
      ((evalStep (M, allAgents, allSkills))^[3 * φ.tokens.length]
        (φ.tokens, initCap, [], [], true)).2.2.2.1.headD [] := rfl
theorem mcDeciderP_def (m : LangMask) (x : MCInstance) :
    mcDeciderP m x =
      (decide (x.2.1 < x.1.numWorlds + 1) && x.2.2.inLang m &&
        (evalTruthVec x.1 x.2.2).getD x.2.1 false) := rfl

theorem applyCapToken_nonupd {allAgents allSkills : List ℕ} {cap : CapTable} {t : FormulaToken}
    (h1 : t.1 ≠ .upskill) (h2 : t.1 ≠ .downskill) (h3 : t.1 ≠ .reskill) (h4 : t.1 ≠ .learn) :
    applyCapToken allAgents allSkills cap t = cap := by
  cases hk : t.1 <;> simp_all [applyCapToken]

theorem evalUnaryToken_neg (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (a : ℕ) (xs : List ℕ) (v : List Bool) :
    evalUnaryToken M allAgents allSkills cap (.neg, a, xs) v =
      (List.range (M.numWorlds + 1)).map fun w => !(v.getD w false) := rfl
theorem evalUnaryToken_know (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (a : ℕ) (xs : List ℕ) (v : List Bool) :
    evalUnaryToken M allAgents allSkills cap (.know, a, xs) v =
      let row := lookupCapRow allAgents allSkills.length cap a
      (List.range (M.numWorlds + 1)).map fun w =>
        (List.range (M.numWorlds + 1)).all fun u =>
          !rowSubsetEdge M allSkills row w u || v.getD u false := rfl
theorem evalUnaryToken_common (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (a : ℕ) (xs : List ℕ) (v : List Bool) :
    evalUnaryToken M allAgents allSkills cap (.common, a, xs) v =
      (commonStep M allAgents allSkills cap (a :: xs) v)^[M.numWorlds + 1]
        (List.replicate (M.numWorlds + 1) true) := rfl
theorem evalUnaryToken_distrib (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (a : ℕ) (xs : List ℕ) (v : List Bool) :
    evalUnaryToken M allAgents allSkills cap (.distrib, a, xs) v =
      let unionRow := (List.range allSkills.length).map fun j =>
        (a :: xs).any fun b => (lookupCapRow allAgents allSkills.length cap b).getD j false
      (List.range (M.numWorlds + 1)).map fun w =>
        (List.range (M.numWorlds + 1)).all fun u =>
          !rowSubsetEdge M allSkills unionRow w u || v.getD u false := rfl
theorem evalUnaryToken_every (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (a : ℕ) (xs : List ℕ) (v : List Bool) :
    evalUnaryToken M allAgents allSkills cap (.every, a, xs) v =
      (List.range (M.numWorlds + 1)).map fun w =>
        (List.range (M.numWorlds + 1)).all fun u =>
          !gStepBool M allAgents allSkills cap (a :: xs) w u || v.getD u false := rfl
theorem evalUnaryToken_field (M : FinModel) (allAgents allSkills : List ℕ) (cap : CapTable)
    (a : ℕ) (xs : List ℕ) (v : List Bool) :
    evalUnaryToken M allAgents allSkills cap (.field, a, xs) v =
      let interRow := (List.range allSkills.length).map fun j =>
        (a :: xs).all fun b => (lookupCapRow allAgents allSkills.length cap b).getD j false
      (List.range (M.numWorlds + 1)).map fun w =>
        (List.range (M.numWorlds + 1)).all fun u =>
          !rowSubsetEdge M allSkills interRow w u || v.getD u false := rfl
theorem evalUnaryToken_id {M : FinModel} {allAgents allSkills : List ℕ} {cap : CapTable}
    {t : FormulaToken} {v : List Bool}
    (h1 : t.1 ≠ .neg) (h2 : t.1 ≠ .know) (h3 : t.1 ≠ .common) (h4 : t.1 ≠ .distrib)
    (h5 : t.1 ≠ .every) (h6 : t.1 ≠ .field) :
    evalUnaryToken M allAgents allSkills cap t v = v := by
  cases hk : t.1 <;> simp_all [evalUnaryToken]

theorem evalStep_desc_atom (par : EvalParams) (p : ℕ) (xs : List ℕ) (rem : List FormulaToken)
    (cap : CapTable) (frames : List EvalFrame) (vals : List (List Bool)) :
    evalStep par ((.atom, p, xs) :: rem, cap, frames, vals, true) =
      (rem, cap, frames,
        ((List.range (par.1.numWorlds + 1)).map fun w => (par.1.valAtoms w).elem p) :: vals,
        false) := rfl
theorem evalStep_desc_imp (par : EvalParams) (p : ℕ) (xs : List ℕ) (rem : List FormulaToken)
    (cap : CapTable) (frames : List EvalFrame) (vals : List (List Bool)) :
    evalStep par ((.imp, p, xs) :: rem, cap, frames, vals, true) =
      (rem, cap, (1, (.imp, p, xs), cap) :: frames, vals, true) := rfl
theorem evalStep_desc_unary (par : EvalParams) {t : FormulaToken}
    (ha : t.1 ≠ .atom) (hi : t.1 ≠ .imp) (rem : List FormulaToken)
    (cap : CapTable) (frames : List EvalFrame) (vals : List (List Bool)) :
    evalStep par (t :: rem, cap, frames, vals, true) =
      (rem, applyCapToken par.2.1 par.2.2 cap t, (0, t, cap) :: frames, vals, true) := by
  simp [evalStep, ha, hi]
theorem evalStep_asc_nil (par : EvalParams) (rem : List FormulaToken) (cap : CapTable)
    (vals : List (List Bool)) :
    evalStep par (rem, cap, [], vals, false) = (rem, cap, [], vals, false) := rfl
theorem evalStep_asc_tag0 (par : EvalParams) (rem : List FormulaToken) (cap savedCap : CapTable)
    (t : FormulaToken) (frames : List EvalFrame) (v : List Bool) (vals : List (List Bool)) :
    evalStep par (rem, cap, (0, t, savedCap) :: frames, v :: vals, false) =
      (rem, savedCap, frames,
        evalUnaryToken par.1 par.2.1 par.2.2 savedCap t v :: vals, false) := rfl
theorem evalStep_asc_tag1 (par : EvalParams) (rem : List FormulaToken) (cap savedCap : CapTable)
    (t : FormulaToken) (frames : List EvalFrame) (vals : List (List Bool)) :
    evalStep par (rem, cap, (1, t, savedCap) :: frames, vals, false) =
      (rem, savedCap, (2, t, savedCap) :: frames, vals, true) := rfl
theorem evalStep_asc_tag2 (par : EvalParams) (rem : List FormulaToken) (cap savedCap : CapTable)
    (t : FormulaToken) (frames : List EvalFrame) (vR vL : List Bool) (vals : List (List Bool)) :
    evalStep par (rem, cap, (2, t, savedCap) :: frames, vR :: vL :: vals, false) =
      (rem, savedCap, frames,
        ((List.range (par.1.numWorlds + 1)).map fun w =>
          !(vL.getD w false) || vR.getD w false) :: vals, false) := rfl

@[simp] theorem evalSteps_atom (p : ℕ) : evalSteps (.atom p) = 1 := rfl
@[simp] theorem evalSteps_imp (ψ χ : Formula) :
    evalSteps (.imp ψ χ) = 1 + evalSteps ψ + 1 + evalSteps χ + 1 := rfl
@[simp] theorem evalSteps_neg (ψ : Formula) : evalSteps (.neg ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_know (a : ℕ) (ψ : Formula) :
    evalSteps (.know a ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_common (G : AgentGroup) (ψ : Formula) :
    evalSteps (.common G ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_distrib (G : AgentGroup) (ψ : Formula) :
    evalSteps (.distrib G ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_every (G : AgentGroup) (ψ : Formula) :
    evalSteps (.every G ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_field (G : AgentGroup) (ψ : Formula) :
    evalSteps (.field G ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_upskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    evalSteps (.upskill S a ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_downskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    evalSteps (.downskill S a ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_reskill (S : List ℕ) (a : ℕ) (ψ : Formula) :
    evalSteps (.reskill S a ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_learn (b a : ℕ) (ψ : Formula) :
    evalSteps (.learn b a ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_boxPlus (a : ℕ) (ψ : Formula) :
    evalSteps (.boxPlus a ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_boxMinus (a : ℕ) (ψ : Formula) :
    evalSteps (.boxMinus a ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_boxReskill (a : ℕ) (ψ : Formula) :
    evalSteps (.boxReskill a ψ) = 1 + evalSteps ψ + 1 := rfl
@[simp] theorem evalSteps_univ (ψ : Formula) : evalSteps (.univ ψ) = 1 + evalSteps ψ + 1 := rfl

theorem applyCapToken_def (allAgents allSkills : List ℕ) (cap : CapTable) (t : FormulaToken) :
    applyCapToken allAgents allSkills cap t =
      match t.1 with
      | .upskill =>
        (List.range allAgents.length).map fun i =>
          if allAgents.getD i 0 == t.2.1 then
            (List.range allSkills.length).map fun j =>
              (cap.getD i []).getD j false || t.2.2.elem (allSkills.getD j 0)
          else cap.getD i (List.replicate allSkills.length false)
      | .downskill =>
        (List.range allAgents.length).map fun i =>
          if allAgents.getD i 0 == t.2.1 then
            (List.range allSkills.length).map fun j =>
              (cap.getD i []).getD j false && !(t.2.2.elem (allSkills.getD j 0))
          else cap.getD i (List.replicate allSkills.length false)
      | .reskill =>
        (List.range allAgents.length).map fun i =>
          if allAgents.getD i 0 == t.2.1 then allSkills.map fun s => t.2.2.elem s
          else cap.getD i (List.replicate allSkills.length false)
      | .learn =>
        let b := t.2.2.headD 0
        let bRow := lookupCapRow allAgents allSkills.length cap b
        (List.range allAgents.length).map fun i =>
          if allAgents.getD i 0 == t.2.1 then bRow
          else cap.getD i (List.replicate allSkills.length false)
      | _ => cap := rfl

theorem evalStep_def (par : EvalParams) (st : EvalState) :
    evalStep par st =
      let M := par.1
      let allAgents := par.2.1
      let allSkills := par.2.2
      let N := M.numWorlds + 1
      let rem := st.1
      let cap := st.2.1
      let frames := st.2.2.1
      let vals := st.2.2.2.1
      let mode := st.2.2.2.2
      if mode then
        if rem.isEmpty then st
        else
          let t := rem.headD (.atom, 0, [])
          let rem' := rem.tail
          if t.1 == .atom then
            let v := (List.range N).map fun w => (M.valAtoms w).elem t.2.1
            (rem', cap, frames, v :: vals, false)
          else if t.1 == .imp then
            (rem', cap, (1, t, cap) :: frames, vals, true)
          else
            let cap' := applyCapToken allAgents allSkills cap t
            (rem', cap', (0, t, cap) :: frames, vals, true)
      else
        if frames.isEmpty then st
        else
          let fr := frames.headD (0, (.atom, 0, []), cap)
          let frames' := frames.tail
          let tag := fr.1
          let t := fr.2.1
          let savedCap := fr.2.2
          if tag == 1 then
            (rem, savedCap, (2, t, savedCap) :: frames', vals, true)
          else if tag == 2 then
            let vR := vals.headD []
            let vL := vals.tail.headD []
            let vals' := vals.tail.tail
            let v := (List.range N).map fun w => !(vL.getD w false) || vR.getD w false
            (rem, savedCap, frames', v :: vals', false)
          else
            let v := vals.headD []
            let vals' := vals.tail
            let v' := evalUnaryToken M allAgents allSkills savedCap t v
            (rem, savedCap, frames', v' :: vals', false) := rfl

end TransEAPI

end Papers.arxiv_2504_01733
