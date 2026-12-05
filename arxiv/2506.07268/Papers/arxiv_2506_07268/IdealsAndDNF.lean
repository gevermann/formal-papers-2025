module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Rishikesh Gajjala,
   Kuldeep S. Meel, "CNFs and DNFs with Exactly $k$ Solutions", arXiv:2506.07268,
   https://arxiv.org/abs/2506.07268, DOI: https://doi.org/10.4230/LIPIcs.SAT.2025.9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07268.SplittingAndLifting

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Monotone DNF Correspondence and Inclusion-Exclusion Formulas

This module formalizes the monotone DNF correspondence and inclusion-exclusion identities of
Chandran, Gajjala, and Meel (`arXiv:2506.07268`):

1. **Ideals and monotone DNFs**:
   Constructing the monotone DNF `monotoneDNFOfFamily` from the complement family
   $\overline{\mathcal{F}}$, proving
   $|Sol(f_{\overline{\mathcal{F}}})| = |\mathbf{ID}(\mathcal{F})|$
   (`satCountDNF_monotoneDNFOfFamily`, `exists_monotoneDNF_of_family`), realizing $\alpha(k)$ via a
   monotone DNF (`exists_monotoneDNF_of_idealGen_card`), establishing the converse minimality
   characterization (`satCountDNF_eq_card_idealGen_familyOfMonotoneDNF`,
   `alpha_le_of_isMonotoneDNF`, `betaMonotoneDNF_eq_alpha`), and deducing $\beta(k) \le \alpha(k)$
   (`beta_le_alpha`).
2. **Inclusion-exclusion principles**: Inclusion-exclusion for finite sets
(`inclusion_exclusion_finset`),
   DNF satisfying assignments (`satCountDNF_eq_inclusion_exclusion`), and unions of power sets
   (`card_idealGen_eq_inclusion_exclusion`).
3. **Term solution count dichotomy**: Every conjunctive term has either $0$
   or $2^r$ satisfying assignments (`satCountTerm_eq_zero_or_two_pow`).

## Main declarations

- `Papers.arxiv_2506_07268.IsMonotoneDNF`,
  `Papers.arxiv_2506_07268.monotoneDNFOfFamily`,
  `Papers.arxiv_2506_07268.satCountDNF_monotoneDNFOfFamily`,
  `Papers.arxiv_2506_07268.exists_monotoneDNF_of_family`,
  `Papers.arxiv_2506_07268.exists_monotoneDNF_of_idealGen_card`,
  `Papers.arxiv_2506_07268.familyOfMonotoneDNF`,
  `Papers.arxiv_2506_07268.satCountDNF_eq_card_idealGen_familyOfMonotoneDNF`,
  `Papers.arxiv_2506_07268.alpha_le_of_isMonotoneDNF`,
  `Papers.arxiv_2506_07268.betaMonotoneDNF_eq_alpha`,
  `Papers.arxiv_2506_07268.beta_le_alpha`: Theorem 2.4 and Corollary 2.5.
- `Papers.arxiv_2506_07268.inclusion_exclusion_finset`,
  `Papers.arxiv_2506_07268.satCountTerm`,
  `Papers.arxiv_2506_07268.satCountDNF_eq_inclusion_exclusion`,
  `Papers.arxiv_2506_07268.card_idealGen_eq_inclusion_exclusion`: Theorem 3.1, Observation 3.2,
  and Observation 4.1.
- `Papers.arxiv_2506_07268.satCountTerm_eq_zero_or_two_pow`: Observation 3.3.

## Source correspondence

- Section 2.4: `IsMonotoneDNF`, `monotoneDNFOfFamily`,
  `isMonotoneDNF_monotoneDNFOfFamily`, `size_monotoneDNFOfFamily`,
  `eval_monotoneDNFOfFamily_iff`, `satCountDNF_monotoneDNFOfFamily`,
  `exists_monotoneDNF_of_family`, `exists_monotoneDNF_of_idealGen_card`,
  `familyOfMonotoneDNF`, `card_familyOfMonotoneDNF_le`,
  `satCountDNF_eq_card_idealGen_familyOfMonotoneDNF`, `alpha_le_of_isMonotoneDNF`,
  `betaMonotoneDNF_eq_alpha`.
- Section 2.4: `beta_le_alpha`.
- Section 3: `inclusion_exclusion_finset`.
- Section 3: `satCountTerm`, `satCountTerm_def`,
  `satCountDNF_eq_inclusion_exclusion`.
- Section 3: `satCountTerm_eq_zero_or_two_pow`.
- Section 4.1: `card_idealGen_eq_inclusion_exclusion`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_07268

open BooleanFunction

/-! ### Ideals and Monotone DNFs -/

section IdealsToDNF

/-- Predicate stating that a DNF formula uses only positive literals. -/
def IsMonotoneDNF {m : ℕ} (D : DNFFormula m) : Prop :=
  ∀ T ∈ D.terms, ∀ l ∈ T, l.polarity = true

/-- The monotone DNF formula $f_{\overline{\mathcal{F}}}$ associated to a family $\mathcal{F}$ of
subsets of $\mathrm{Fin}\,m$, whose terms correspond to complements $\mathrm{Finset.univ} \setminus
S$ for $S \in \mathcal{F}$. -/
noncomputable def monotoneDNFOfFamily {m : ℕ} (𝒮 : Finset (Finset (Fin m))) : DNFFormula m where
  terms := 𝒮.toList.map fun S ↦ (Finset.univ \ S).image fun i ↦ Literal.mk i true

/-- Every formula produced by `monotoneDNFOfFamily` is monotone. -/
lemma isMonotoneDNF_monotoneDNFOfFamily {m : ℕ} (𝒮 : Finset (Finset (Fin m))) :
    IsMonotoneDNF (monotoneDNFOfFamily 𝒮) := by
  intro T hT l hl
  simp only [monotoneDNFOfFamily, List.mem_map, Finset.mem_toList] at hT
  rcases hT with ⟨S, _, rfl⟩
  rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
  rfl

/-- The number of terms in `monotoneDNFOfFamily 𝒮` equals `𝒮.card`. -/
@[simp]
lemma size_monotoneDNFOfFamily {m : ℕ} (𝒮 : Finset (Finset (Fin m))) :
    (monotoneDNFOfFamily 𝒮).size = 𝒮.card := by
  simp [monotoneDNFOfFamily, DNFFormula.size_def]

/-- An assignment $z : \mathrm{Fin}\,m \to \mathrm{Bool}$ satisfies `monotoneDNFOfFamily 𝒮` iff
the set of variables assigned `false` belongs to $\mathbf{ID}(\mathcal{S})$. -/
lemma eval_monotoneDNFOfFamily_iff {m : ℕ} (𝒮 : Finset (Finset (Fin m))) (z : Fin m → Bool) :
    (monotoneDNFOfFamily 𝒮).eval z = true ↔
      (Finset.univ.filter fun i : Fin m ↦ z i = false) ∈ idealGen 𝒮 := by
  simp only [monotoneDNFOfFamily, DNFFormula.eval_eq_true_iff, List.mem_map, Finset.mem_toList,
    Term.eval_eq_true_iff, mem_idealGen_iff, Finset.subset_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hterm⟩
    refine ⟨S, hS, fun i hi ↦ ?_⟩
    by_contra hiS
    have hmem : Literal.mk i true ∈ (Finset.univ \ S).image fun j ↦ Literal.mk j true :=
      Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
    have htrue := hterm ⟨i, true⟩ hmem
    simp only [Literal.eval_mk_true] at htrue
    rw [htrue] at hi
    exact Bool.noConfusion hi
  · rintro ⟨S, hS, hsub⟩
    refine ⟨(Finset.univ \ S).image fun i ↦ Literal.mk i true, ⟨S, hS, rfl⟩, ?_⟩
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨i, hiS, rfl⟩
    rw [Finset.mem_sdiff] at hiS
    simp only [Literal.eval_mk_true]
    cases hz : z i with
    | true => rfl
    | false => exact False.elim (hiS.2 (hsub hz))

private lemma card_filter_eq_card_of_falseSet_iff {m : ℕ} (P : (Fin m → Bool) → Prop)
    [DecidablePred P] (𝒮 : Finset (Finset (Fin m)))
    (hiff : ∀ z : Fin m → Bool, P z ↔ (Finset.univ.filter fun i : Fin m ↦ z i = false) ∈ 𝒮) :
    (Finset.univ.filter P).card = 𝒮.card := by
  refine Finset.card_bij (fun (z : Fin m → Bool) _ ↦
      Finset.univ.filter fun i : Fin m ↦ z i = false)
    (fun z hz ↦ (hiff z).mp (Finset.mem_filter.mp hz).2) ?_ ?_
  · intro z₁ _ z₂ _ heq
    ext i
    have hi : z₁ i = false ↔ z₂ i = false := by
      have hm : i ∈ Finset.univ.filter (fun j : Fin m ↦ z₁ j = false) ↔
          i ∈ Finset.univ.filter (fun j : Fin m ↦ z₂ j = false) := by rw [heq]
      simpa using hm
    cases hz₁ : z₁ i <;> cases hz₂ : z₂ i <;> simp_all
  · intro A hA
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ decide (i ∉ A) = false) = A := by ext i; simp
    refine ⟨fun i ↦ decide (i ∉ A), ?_, hfilt⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hiff, hfilt]
    exact hA

/-- The number of satisfying assignments of `monotoneDNFOfFamily 𝒮` equals
$|\mathbf{ID}(\mathcal{S})|$. -/
theorem satCountDNF_monotoneDNFOfFamily {m : ℕ} (𝒮 : Finset (Finset (Fin m))) :
    satCountDNF (monotoneDNFOfFamily 𝒮) = (idealGen 𝒮).card := by
  rw [satCountDNF_def]
  exact card_filter_eq_card_of_falseSet_iff _ (idealGen 𝒮) (eval_monotoneDNFOfFamily_iff 𝒮)

/-- Direct family-to-monotone-DNF construction from **Theorem 2.4**:
for any finite family $\mathcal{F}$ over an arbitrary `DecidableEq` ground type, there exists
a monotone DNF formula $D$ with at most $|\mathcal{F}|$ terms and $|\mathbf{ID}(\mathcal{F})|$
satisfying assignments. -/
theorem exists_monotoneDNF_of_family {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    ∃ (m : ℕ) (D : DNFFormula m),
      IsMonotoneDNF D ∧ satCountDNF D = (idealGen ℱ).card ∧ D.size ≤ ℱ.card := by
  classical
  let ground : Finset α := ℱ.biUnion id
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ground
  let toFin : α → Fin (m + 1) := fun a ↦
    if ha : a ∈ ground then (e ⟨a, ha⟩).castSucc else 0
  have hinj : Set.InjOn toFin (ground : Set α) := by
    intro a ha b hb hab
    simp only [toFin, Finset.mem_coe.mp ha, Finset.mem_coe.mp hb, ↓reduceDIte,
      Fin.castSucc_inj] at hab
    exact Subtype.ext_iff.mp (e.injective hab)
  let ℱ' : Finset (Finset (Fin (m + 1))) := ℱ.image (fun S ↦ S.image toFin)
  have hsub : ∀ S ∈ ℱ, (S : Set α) ⊆ (ground : Set α) :=
    fun S hS _ ha ↦ Finset.mem_biUnion.mpr ⟨S, hS, ha⟩
  have hbij : (idealGen ℱ).card = (idealGen ℱ').card := by
    refine Finset.card_bij (fun (T : Finset α) _ ↦ T.image toFin) ?_ ?_ ?_
    · intro T hT
      rcases mem_idealGen_iff.mp hT with ⟨S, hS, hTS⟩
      exact mem_idealGen_iff.mpr ⟨S.image toFin, Finset.mem_image_of_mem _ hS,
        Finset.image_subset_image hTS⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      rcases mem_idealGen_iff.mp hT₁ with ⟨S₁, hS₁, hTS₁⟩
      rcases mem_idealGen_iff.mp hT₂ with ⟨S₂, hS₂, hTS₂⟩
      have h1 : (T₁ : Set α) ⊆ (ground : Set α) := Set.Subset.trans hTS₁ (hsub S₁ hS₁)
      have h2 : (T₂ : Set α) ⊆ (ground : Set α) := Set.Subset.trans hTS₂ (hsub S₂ hS₂)
      ext x; constructor
      · intro hx
        rcases Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem toFin hx) with ⟨y, hy, hyx⟩
        exact hinj (h2 hy) (h1 hx) hyx ▸ hy
      · intro hx
        rcases Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem toFin hx) with ⟨y, hy, hyx⟩
        exact hinj (h1 hy) (h2 hx) hyx ▸ hy
    · intro U hU
      rcases mem_idealGen_iff.mp hU with ⟨S', hS', hUS'⟩
      rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
      refine ⟨S.filter (fun a ↦ toFin a ∈ U),
        mem_idealGen_iff.mpr ⟨S, hS, Finset.filter_subset _ _⟩, ?_⟩
      ext y; simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, h⟩, e⟩ ↦ e ▸ h, fun hy ↦
        let ⟨a, ha, e⟩ := Finset.mem_image.mp (hUS' hy); ⟨a, ⟨ha, e ▸ hy⟩, e⟩⟩
  refine ⟨m + 1, monotoneDNFOfFamily ℱ', isMonotoneDNF_monotoneDNFOfFamily ℱ', ?_, ?_⟩
  · rw [satCountDNF_monotoneDNFOfFamily, ← hbij]
  · rw [size_monotoneDNFOfFamily]
    exact Finset.card_image_le

/-- **Theorem 2.4**: For every $k \in \mathbb{N}$, there exists a
monotone DNF formula with $\alpha(k)$ terms and exactly $k$ satisfying assignments. -/
theorem exists_monotoneDNF_of_idealGen_card (k : ℕ) :
    ∃ (m : ℕ) (D : DNFFormula m), IsMonotoneDNF D ∧ satCountDNF D = k ∧ D.size = alpha k := by
  obtain ⟨𝒮, hid, hcard⟩ := exists_optimal_family k
  let ground : Finset ℕ := 𝒮.biUnion id
  let m : ℕ := ground.sup id + 1
  have hlt : ∀ x ∈ ground, x < m := fun x hx ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  let toFin : ℕ → Fin m := fun x ↦ if hx : x < m then ⟨x, hx⟩ else ⟨0, Nat.succ_pos _⟩
  let 𝒮' : Finset (Finset (Fin m)) := 𝒮.image (fun S ↦ S.image toFin)
  have hsub_ground : ∀ S ∈ 𝒮, (S : Set ℕ) ⊆ (ground : Set ℕ) := fun S hS x hx ↦
    Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, hS, hx⟩)
  have hinj : Set.InjOn toFin (ground : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < m := hlt a (Finset.mem_coe.mp ha)
    have hb' : b < m := hlt b (Finset.mem_coe.mp hb)
    simp only [toFin, ha', hb', ↓reduceDIte, Fin.mk.injEq] at hab
    exact hab
  have hbij : (idealGen 𝒮).card = (idealGen 𝒮').card := by
    refine Finset.card_bij (fun (T : Finset ℕ) _ ↦ T.image toFin) ?_ ?_ ?_
    · intro T hT
      rcases mem_idealGen_iff.mp hT with ⟨S, hS, hTS⟩
      exact mem_idealGen_iff.mpr
        ⟨S.image toFin, Finset.mem_image_of_mem _ hS, Finset.image_subset_image hTS⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      rcases mem_idealGen_iff.mp hT₁ with ⟨S₁, hS₁, hTS₁⟩
      rcases mem_idealGen_iff.mp hT₂ with ⟨S₂, hS₂, hTS₂⟩
      have h1 : (T₁ : Set ℕ) ⊆ (ground : Set ℕ) := Set.Subset.trans hTS₁ (hsub_ground S₁ hS₁)
      have h2 : (T₂ : Set ℕ) ⊆ (ground : Set ℕ) := Set.Subset.trans hTS₂ (hsub_ground S₂ hS₂)
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem toFin hx) with ⟨y, hy, hyx⟩
        exact hinj (h2 hy) (h1 hx) hyx ▸ hy
      · intro hx
        rcases Finset.mem_image.mp (heq.symm ▸ Finset.mem_image_of_mem toFin hx) with ⟨y, hy, hyx⟩
        exact hinj (h1 hy) (h2 hx) hyx ▸ hy
    · intro U hU
      rcases mem_idealGen_iff.mp hU with ⟨S', hS', hUS'⟩
      rcases Finset.mem_image.mp hS' with ⟨S, hS, rfl⟩
      refine ⟨S.filter (fun x ↦ toFin x ∈ U),
        mem_idealGen_iff.mpr ⟨S, hS, Finset.filter_subset _ _⟩, ?_⟩
      ext y
      simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, haU⟩, hy⟩ ↦ hy ▸ haU, fun hyU ↦
        let ⟨a, haS, hay⟩ := Finset.mem_image.mp (hUS' hyU); ⟨a, ⟨haS, hay ▸ hyU⟩, hay⟩⟩
  have hcard_S' : 𝒮'.card = alpha k := by
    refine le_antisymm
      (le_trans (Finset.card_image_le (s := 𝒮) (f := fun S : Finset ℕ ↦ S.image toFin))
        (le_of_eq hcard)) ?_
    have hid' : (idealGen 𝒮').card = k := by rw [← hbij, hid]
    rw [← hid']
    exact alpha_le_of_family 𝒮'
  refine ⟨m, monotoneDNFOfFamily 𝒮', isMonotoneDNF_monotoneDNFOfFamily 𝒮', ?_, ?_⟩
  · rw [satCountDNF_monotoneDNFOfFamily, ← hbij, hid]
  · rw [size_monotoneDNFOfFamily, hcard_S']

/-- The complement family $\overline{\mathcal{F}_D}$ associated to a DNF formula $D$ over $m$
variables, sending each term $T$ to $\mathrm{Finset.univ} \setminus \{l.\mathrm{var} \mid l \in
T\}$.
-/
noncomputable def familyOfMonotoneDNF {m : ℕ} (D : DNFFormula m) : Finset (Finset (Fin m)) :=
  (D.terms.map fun T ↦ Finset.univ \ T.image Literal.var).toFinset

/-- The complement family `familyOfMonotoneDNF D` has at most `D.size` sets. -/
lemma card_familyOfMonotoneDNF_le {m : ℕ} (D : DNFFormula m) :
    (familyOfMonotoneDNF D).card ≤ D.size := by
  rw [familyOfMonotoneDNF, DNFFormula.size_def]
  exact le_trans (List.toFinset_card_le _) (by simp)

private lemma eval_eq_true_iff_mem_idealGen_familyOfMonotoneDNF {m : ℕ} {D : DNFFormula m}
    (hmon : IsMonotoneDNF D) (z : Fin m → Bool) :
    D.eval z = true ↔
      (Finset.univ.filter fun i : Fin m ↦ z i = false) ∈ idealGen (familyOfMonotoneDNF D) := by
  simp only [familyOfMonotoneDNF, DNFFormula.eval_eq_true_iff, Term.eval_eq_true_iff,
    mem_idealGen_iff, List.mem_toFinset, List.mem_map, Finset.subset_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨T, hT, hterm⟩
    refine ⟨Finset.univ \ T.image Literal.var, ⟨T, hT, rfl⟩, fun i hi ↦ ?_⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    rintro ⟨l, hl, rfl⟩
    have hev := hterm l hl
    rw [Literal.eval_eq_true_iff, hmon T hT l hl, hi] at hev
    exact Bool.noConfusion hev
  · rintro ⟨_, ⟨T, hT, rfl⟩, hsub⟩
    refine ⟨T, hT, fun l hl ↦ ?_⟩
    have hnot : ¬ (z l.var = false) := fun hf ↦
      (Finset.mem_sdiff.mp (hsub hf)).2 (Finset.mem_image_of_mem _ hl)
    have htrue : z l.var = true := by cases hz : z l.var <;> simp_all
    rw [Literal.eval_eq_true_iff, hmon T hT l hl, htrue]

/-- For every monotone DNF formula $D$, the number of satisfying assignments $|Sol(D)|$ equals
$|\mathbf{ID}(\overline{\mathcal{F}_D})|$. -/
theorem satCountDNF_eq_card_idealGen_familyOfMonotoneDNF {m : ℕ} {D : DNFFormula m}
    (hmon : IsMonotoneDNF D) :
    satCountDNF D = (idealGen (familyOfMonotoneDNF D)).card := by
  rw [satCountDNF_def]
  exact card_filter_eq_card_of_falseSet_iff _ (idealGen (familyOfMonotoneDNF D))
    (eval_eq_true_iff_mem_idealGen_familyOfMonotoneDNF hmon)

/-- Every monotone DNF formula $D$ satisfies $\alpha(|Sol(D)|) \le D.\mathrm{size}$. -/
theorem alpha_le_of_isMonotoneDNF {m : ℕ} {D : DNFFormula m} (hmon : IsMonotoneDNF D) :
    alpha (satCountDNF D) ≤ D.size := by
  rw [satCountDNF_eq_card_idealGen_familyOfMonotoneDNF hmon]
  exact le_trans (alpha_le_of_family (familyOfMonotoneDNF D)) (card_familyOfMonotoneDNF_le D)

/-- **Theorem 2.4** (, minimality): For every $k \in \mathbb{N}$, the
minimum number of terms of a monotone DNF formula with $k$ satisfying assignments equals
$\alpha(k)$. -/
theorem betaMonotoneDNF_eq_alpha (k : ℕ) :
    sInf {s : ℕ | ∃ (m : ℕ) (D : DNFFormula m),
      IsMonotoneDNF D ∧ satCountDNF D = k ∧ D.size = s} = alpha k := by
  obtain ⟨m, D, hmon, hsat, hsize⟩ := exists_monotoneDNF_of_idealGen_card k
  have hmem : alpha k ∈ {s : ℕ | ∃ (m : ℕ) (D : DNFFormula m),
      IsMonotoneDNF D ∧ satCountDNF D = k ∧ D.size = s} := ⟨m, D, hmon, hsat, hsize⟩
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨alpha k, hmem⟩ ?_)
  rintro s ⟨n, D', hmon', rfl, rfl⟩
  exact alpha_le_of_isMonotoneDNF hmon'

/-- **Corollary 2.5**: For every $k \in \mathbb{N}$,
$\beta(k) \le \beta_{\mathrm{DNF}}(k) \le \alpha(k)$. -/
theorem beta_le_alpha (k : ℕ) : beta k ≤ alpha k := by
  obtain ⟨m, D, _, hsat, hsize⟩ := exists_monotoneDNF_of_idealGen_card k
  calc beta k = beta (satCountDNF D) := by rw [hsat]
    _ ≤ D.size := beta_le_of_dnf D
    _ = alpha k := hsize

end IdealsToDNF

/-! ### Inclusion-Exclusion Principles -/

section InclusionExclusion

/-- **Theorem 3.1**: Inclusion-exclusion principle for the
cardinality of a finite union $\bigcup_{i \in \mathrm{Fin}\,q} V_i$. -/
theorem inclusion_exclusion_finset {α : Type*} [DecidableEq α] {q : ℕ} (V : Fin q → Finset α) :
    ((Finset.univ.biUnion V).card : ℤ) =
      ∑ J : (Finset.univ : Finset (Fin q)).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (J.1.card + 1) * ((J.1.inf' (Finset.mem_filter.mp J.2).2 V).card : ℤ) :=
  Finset.inclusion_exclusion_card_biUnion Finset.univ V

/-- The number of satisfying assignments $|Sol(T)|$ of a conjunctive term $T$. -/
noncomputable def satCountTerm {n : ℕ} (T : Finset (Literal n)) : ℕ :=
  (Finset.univ.filter fun z : Fin n → Bool ↦ Term.eval T z = true).card

/-- Definitional unfolding of `satCountTerm`. -/
lemma satCountTerm_def {n : ℕ} (T : Finset (Literal n)) :
    satCountTerm T = (Finset.univ.filter fun z : Fin n → Bool ↦ Term.eval T z = true).card :=
  rfl

/-- **Observation 3.2**: Inclusion-exclusion expansion of
$|Sol(\mathcal{F})|$ for a DNF formula $\mathcal{F} = T_1 \lor \cdots \lor T_q$. -/
theorem satCountDNF_eq_inclusion_exclusion {n : ℕ} (D : DNFFormula n) :
    (satCountDNF D : ℤ) =
      ∑ J : (Finset.univ : Finset (Fin D.size)).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (J.1.card + 1) *
          (satCountTerm (J.1.biUnion fun j ↦ D.terms[j.1]'(DNFFormula.size_def D ▸ j.2)) : ℤ) := by
  let termAt : Fin D.size → Finset (Literal n) :=
    fun j ↦ D.terms[j.1]'(DNFFormula.size_def D ▸ j.2)
  let V : Fin D.size → Finset (Fin n → Bool) := fun j ↦
    Finset.univ.filter fun z : Fin n → Bool ↦ Term.eval (termAt j) z = true
  have hunion : Finset.univ.biUnion V =
      Finset.univ.filter fun z : Fin n → Bool ↦ D.eval z = true := by
    ext z
    simp only [V, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      DNFFormula.eval_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨termAt j, List.getElem_mem _, hj⟩
    · rintro ⟨T, hT, hTz⟩
      rcases List.mem_iff_getElem.mp hT with ⟨idx, hidx, rfl⟩
      exact ⟨⟨idx, DNFFormula.size_def D ▸ hidx⟩, hTz⟩
  have hinf : ∀ (J : Finset (Fin D.size)) (hJ : J.Nonempty),
      J.inf' hJ V =
        Finset.univ.filter fun z : Fin n → Bool ↦
          Term.eval (J.biUnion termAt) z = true := by
    intro J hJ
    ext z
    simp only [V, Finset.mem_inf', Finset.mem_filter, Finset.mem_univ, true_and,
      Term.eval_eq_true_iff, Finset.mem_biUnion]
    constructor
    · intro h l hl
      rcases hl with ⟨j, hjJ, hlj⟩
      exact h j hjJ l hlj
    · intro h j hjJ l hlj
      exact h l ⟨j, hjJ, hlj⟩
  rw [satCountDNF_def, ← hunion, inclusion_exclusion_finset V]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [hinf J.1 (Finset.mem_filter.mp J.2).2, satCountTerm_def]

/-- **Observation 4.1**: Inclusion-exclusion formula for the
cardinality of $\mathbf{ID}(\{V_1, \dots, V_q\}) = \bigcup_{i=1}^q 2^{V_i}$. -/
theorem card_idealGen_eq_inclusion_exclusion {α : Type*} [DecidableEq α] {q : ℕ}
    (V : Fin q → Finset α) :
    ((idealGen (Finset.univ.image V)).card : ℤ) =
      ∑ J : (Finset.univ : Finset (Fin q)).powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (J.1.card + 1) *
          (2 : ℤ) ^ (J.1.inf' (Finset.mem_filter.mp J.2).2 V).card := by
  let W : Fin q → Finset (Finset α) := fun j ↦ (V j).powerset
  have hunion : Finset.univ.biUnion W = idealGen (Finset.univ.image V) := by
    ext T
    simp only [W, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_powerset,
      mem_idealGen_iff, Finset.mem_image]
    constructor
    · rintro ⟨j, hTV⟩
      exact ⟨V j, ⟨j, rfl⟩, hTV⟩
    · rintro ⟨_, ⟨j, rfl⟩, hTV⟩
      exact ⟨j, hTV⟩
  have hinf : ∀ (J : Finset (Fin q)) (hJ : J.Nonempty),
      (J.inf' hJ W).card = 2 ^ (J.inf' hJ V).card := by
    intro J hJ
    have heq : J.inf' hJ W = (J.inf' hJ V).powerset := by
      ext T
      simp only [W, Finset.mem_inf', Finset.mem_powerset]
      exact ⟨by intro h x hx; rw [Finset.mem_inf']; intro j hj; exact h j hj hx,
        by intro h j hj x hx; exact (Finset.mem_inf' hJ).mp (h hx) j hj⟩
    rw [heq, Finset.card_powerset]
  rw [← hunion, inclusion_exclusion_finset W]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [hinf J.1 (Finset.mem_filter.mp J.2).2]
  norm_cast

end InclusionExclusion

/-! ### Term Conjunction Solution Dichotomy -/

section TermSolutionCount

/-- **Observation 3.3**: For any conjunctive term $T$ over $n$ variables,
$|Sol(T)|$ is either $0$ (if $T$ contains contradictory literals $y$ and $\neg y$) or $2^\alpha$,
where $\alpha = n - |\mathrm{vars}(T)|$ is the number of free variables not appearing in $T$. -/
theorem satCountTerm_eq_zero_or_two_pow {n : ℕ} (T : Finset (Literal n)) :
    satCountTerm T = 0 ∨ ∃ r : ℕ, satCountTerm T = 2 ^ r := by
  by_cases hcontra : ∃ v : Fin n, Literal.mk v true ∈ T ∧ Literal.mk v false ∈ T
  · left
    rcases hcontra with ⟨v, hpos, hneg⟩
    rw [satCountTerm_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ htrue
    rw [Term.eval_eq_true_iff] at htrue
    have h1 := htrue ⟨v, true⟩ hpos
    have h2 := htrue ⟨v, false⟩ hneg
    simp only [Literal.eval_mk_true, Literal.eval_mk_false] at h1 h2
    rw [h1] at h2
    simp at h2
  · right
    push Not at hcontra
    let vars : Finset (Fin n) := T.image Literal.var
    refine ⟨n - vars.card, ?_⟩
    rw [satCountTerm_def]
    have hbij :
        (Finset.univ.filter fun z : Fin n → Bool ↦ Term.eval T z = true).card =
          (Finset.univ : Finset ({v : Fin n // v ∉ vars} → Bool)).card := by
      refine Finset.card_bij
        (fun (z : Fin n → Bool) _ (u : {v : Fin n // v ∉ vars}) ↦ z u.1) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro z₁ hz₁ z₂ hz₂ heq
        rw [Finset.mem_filter, Term.eval_eq_true_iff] at hz₁ hz₂
        ext v
        by_cases hv : v ∈ vars
        · rcases Finset.mem_image.mp hv with ⟨l, hlT, rfl⟩
          have h1 := (Literal.eval_eq_true_iff l z₁).mp (hz₁.2 l hlT)
          have h2 := (Literal.eval_eq_true_iff l z₂).mp (hz₂.2 l hlT)
          rw [h1, h2]
        · exact congr_fun heq ⟨v, hv⟩
      · intro f _
        let z : Fin n → Bool := fun v ↦
          if hv : v ∈ vars then
            decide (Literal.mk v true ∈ T)
          else
            f ⟨v, hv⟩
        refine ⟨z, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Term.eval_eq_true_iff]
          intro l hlT
          have hv : l.var ∈ vars := Finset.mem_image_of_mem _ hlT
          rw [Literal.eval_eq_true_iff]
          simp only [z, hv, ↓reduceDIte]
          cases hp : l.polarity with
          | true =>
            have hmem : Literal.mk l.var true ∈ T := by
              have hl_eq : Literal.mk l.var true = l := by
                cases l; simp_all
              exact hl_eq ▸ hlT
            simp [hmem]
          | false =>
            have hmem_false : Literal.mk l.var false ∈ T := by
              have hl_eq : Literal.mk l.var false = l := by
                cases l; simp_all
              exact hl_eq ▸ hlT
            have hnot_true : Literal.mk l.var true ∉ T := fun htrue ↦ hcontra l.var htrue hmem_false
            simp [hnot_true]
        · ext u
          simp [z, u.2]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    have hcompl : (Finset.univ \ vars).card = n - vars.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ vars), Finset.card_univ, Fintype.card_fin]
    have hsub_eq : {v : Fin n // v ∉ vars} ≃ {v : Fin n // v ∈ Finset.univ \ vars} :=
      Equiv.subtypeEquivRight (fun v ↦ by simp)
    rw [Fintype.card_congr hsub_eq, Fintype.card_coe, hcompl]

end TermSolutionCount

end Papers.arxiv_2506_07268
