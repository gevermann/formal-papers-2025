module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09471.PermEquiv
public import Papers.arxiv_2504_09471.ReflexiveSemigroup
import Mathlib.Tactic.NormNum

/-!
# CSA Embedding into the Disjoint-Union Semigroup and Cayley Table Correspondence

This module formalizes the embedding `Φ` (`phiOfAtoms`) of Complete Sequential Addition (CSA)
over a non-void pairwise atom-disjoint `OIE` basis (`IsCSABasis`) into `DisjointUnionSemigroup n`,
the Cayley table correspondence properties, Full CSA Diagram counts (`n = 5`, `n = 7`), and the
self-referential absorption witness (`oieDrA`) under standard Lean axioms.

## Main declarations

- `IsCSABasis`, `IsGeneratedOIE`, `phiOfAtoms`: basis assumptions on `[α, β]`, generated CSA
  closure, and canonical atom-subset map `OIE T A → DisjointUnionSemigroup n`.
- `phiOfAtoms_basis_elem`, `phiOfAtoms_permEquiv`, `phiOfAtoms_subset_add`, `phiOfAtoms_hom`:
  basis generators, invariance under `PermEquiv`, subset-product embedding, and binary homomorphism.
- `csaSubset`, `phiOfAtoms_csaSubset_bijective`, `phiOfAtoms_csaSubset_table`: canonical subset
  realizations and bijective correspondence with `DisjointUnionSemigroup n` and
  `disjointUnionTable n`.
- `void_absorb_left_add`, `void_absorb_right_add`, `binary_self_add_eq_void`,
  `binary_add_symm_permEquiv`, `csa_cayley_table_correspondence`: Cayley table properties 1–4.
- `fullCSADiagram5_counts`, `fullCSADiagram7_counts`, `oieDrA_self_add_eq_void`: 5- and
  7-dimensional Full CSA Diagram counts and self-referential absorption witness for `"Dr_A"`.

## Source correspondence

- `sections/8fullCsaDiagram/8_1_2specialOIES.tex` & `sections/8fullCsaDiagram/8_1_3bijection.tex`
  (arXiv:2504.09471v8): `Φ`, subset/binary homomorphisms, Cayley table Properties 1–4, and
  Full CSA Diagram counts (`n = 5`, `n = 7`).
- `sections/8fullCsaDiagram/8_2apps.tex` (arXiv:2504.09471v8): referential distinctness (`"Dr.A"`).
-/

@[expose] public section

namespace Papers.arxiv_2504_09471

universe u v

section CSABasisAndEmbedding

/-- Basis assumptions for embedding CSA over `oies : Fin n → OIE T A` on common natural domain
`[α, β]` into `DisjointUnionSemigroup n`. -/
def IsCSABasis {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) : Prop :=
  0 < n ∧ (∀ i : Fin n, HasNaturalBounds (oies i) α β) ∧
    (∀ i : Fin n, (oies i).atoms.Nonempty) ∧
    Set.univ.PairwiseDisjoint (fun i ↦ (oies i).atoms)

/-- Any `(α, β) ∈ o.intervals` with all intervals in `[α, β]` yields `HasNaturalBounds`. -/
lemma hasNaturalBounds_of_mem_intervals {T : Type u} [LinearOrder T] {A : Type v}
    {o : OIE T A} {α β : T} (hne : o ≠ OIE.oieVoid) (hmem : (α, β) ∈ o.intervals)
    (hbd : ∀ p ∈ o.intervals, α ≤ p.1 ∧ p.2 ≤ β) : HasNaturalBounds o α β :=
  ⟨hne, ⟨⟨(α, β), hmem, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact (hbd p hp).1⟩,
    ⟨⟨(α, β), hmem, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact (hbd p hp).2⟩⟩

/-- Positive-length pairwise atom-disjoint families on `[α, β]` yield non-void `completeSeqAdd`
results preserving `HasNaturalBounds _ α β` with union of operand atoms. -/
theorem completeSeqAdd_of_hasNaturalBounds {T : Type u} [LinearOrder T] {A : Type v}
    {m : ℕ} (hm : 0 < m) {f : Fin m → OIE T A} {α β : T}
    (hnb : ∀ k : Fin m, HasNaturalBounds (f k) α β)
    (hdisj : Set.univ.PairwiseDisjoint (fun k ↦ (f k).atoms)) (π : IdxTuple m) :
    completeSeqAdd f ∅ π α β ≠ OIE.oieVoid ∧
      HasNaturalBounds (completeSeqAdd f ∅ π α β) α β ∧
      (completeSeqAdd f ∅ π α β).atoms = ⋃ k : Fin m, (f k).atoms := by
  have h1 : ¬ (HasAtomConflict f ∨ HasVoidOperand f) :=
    not_or.mpr ⟨fun h ↦ h hdisj, fun ⟨k, hk⟩ ↦ (hnb k).1 hk⟩
  have hbd : ∀ k : Fin m, ∀ p ∈ (f k).intervals, α ≤ p.1 ∧ p.2 ≤ β := fun k p hp ↦
    ⟨(hnb k).2.1.2 ⟨p, hp, rfl⟩, (hnb k).2.2.2 ⟨p, hp, rfl⟩⟩
  let pFun : Fin m → T × T := fun k ↦ Classical.choose (hnb (π k)).2.1.1
  let qFun : Fin m → T × T := fun k ↦ Classical.choose (hnb (π k)).2.2.1
  let lMin := List.ofFn pFun
  let lMax := List.ofFn qFun
  have hpMem : ∀ k, pFun k ∈ (f (π k)).intervals :=
    fun k ↦ (Classical.choose_spec (hnb (π k)).2.1.1).1
  have hpFst : ∀ k, (pFun k).1 = α := fun k ↦ (Classical.choose_spec (hnb (π k)).2.1.1).2
  have hqMem : ∀ k, qFun k ∈ (f (π k)).intervals :=
    fun k ↦ (Classical.choose_spec (hnb (π k)).2.2.1).1
  have hqSnd : ∀ k, (qFun k).2 = β := fun k ↦ (Classical.choose_spec (hnb (π k)).2.2.1).2
  have hMkFs : ∀ s : Fin m → T × T, (∀ k, s k ∈ (f (π k)).intervals) →
      List.ofFn s ∈ feasibleTuples f ∅ π ∧ ∀ p ∈ List.ofFn s, α ≤ p.1 ∧ p.2 ≤ β :=
    fun s hs ↦ ⟨⟨(natIsoCP_mem_iff _ _ _).mpr ⟨hm, List.length_ofFn, fun k ↦ by simp [hs k]⟩,
      fun ⟨_, _, h⟩ ↦ h⟩, fun p hp ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp; exact hbd (π k) (s k) (hs k)⟩
  have hlMin := hMkFs pFun hpMem
  have hlMax := hMkFs qFun hqMem
  have hwMin : ∀ k : Fin m, ∃ l ∈ { l ∈ feasibleTuples f ∅ π |
      l.length = m ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β },
      ∃ h : l.length = m, (l[k.1]'(h ▸ k.2)).1 = α := fun k ↦
    ⟨lMin, ⟨hlMin.1, List.length_ofFn, hlMin.2⟩, List.length_ofFn, by simp [lMin, hpFst k]⟩
  have hwMax : ∀ k : Fin m, ∃ l ∈ { l ∈ feasibleTuples f ∅ π |
      l.length = m ∧ ∀ p ∈ l, α ≤ p.1 ∧ p.2 ≤ β },
      ∃ h : l.length = m, (l[k.1]'(h ▸ k.2)).2 = β := fun k ↦
    ⟨lMax, ⟨hlMax.1, List.length_ofFn, hlMax.2⟩, List.length_ofFn, by simp [lMax, hqSnd k]⟩
  have hlMin_flt : lMin ∈ domainFilteredSubset m α β (feasibleTuples f ∅ π) :=
    domainFilteredSubset_mem_iff.mpr ⟨hm, hlMin.1, List.length_ofFn, hlMin.2, hwMin, hwMax⟩
  have hlMax_flt : lMax ∈ domainFilteredSubset m α β (feasibleTuples f ∅ π) :=
    domainFilteredSubset_mem_iff.mpr ⟨hm, hlMax.1, List.length_ofFn, hlMax.2, hwMin, hwMax⟩
  have h2 : ¬ (feasibleTuples f ∅ π = ∅ ∨
      domainFilteredSubset m α β (feasibleTuples f ∅ π) = ∅) := by
    rintro (h | h)
    · rw [h] at hlMin; exact hlMin.1
    · rw [h] at hlMin_flt; exact hlMin_flt
  have hmk := completeSeqAdd_eq_mk f ∅ π α β hm h1 h2
  have hne : completeSeqAdd f ∅ π α β ≠ OIE.oieVoid := fun heq ↦ by
    have hlen := congrArg (fun o : OIE T A ↦ o.components.length) heq
    rw [hmk] at hlen; simp at hlen; omega
  have hlMin_ne : lMin ≠ [] := List.ne_nil_of_length_pos (by simp [lMin, hm])
  have hlMax_ne : lMax ≠ [] := List.ne_nil_of_length_pos (by simp [lMax, hm])
  refine ⟨hne, ⟨hne, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · refine ⟨bound2tuple lMin hlMin_ne, hmk ▸ ⟨lMin, hlMin_flt, hlMin_ne, rfl⟩, ?_⟩
    obtain ⟨_, hp_mem, hp_eq⟩ := exists_mem_fst_eq_listMinFirst lMin hlMin_ne
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp_mem; exact hp_eq.symm.trans (hpFst k)
  · rintro _ ⟨p, hp_int, rfl⟩; rw [hmk] at hp_int
    obtain ⟨l, hl_flt, hl_ne, rfl⟩ := hp_int
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_fst_eq_listMinFirst l hl_ne
    rw [bound2tuple_def, ← hq_eq]
    exact ((domainFilteredSubset_mem_iff.mp hl_flt).2.2.2.1 q hq_mem).1
  · refine ⟨bound2tuple lMax hlMax_ne, hmk ▸ ⟨lMax, hlMax_flt, hlMax_ne, rfl⟩, ?_⟩
    obtain ⟨_, hq_mem, hq_eq⟩ := exists_mem_snd_eq_listMaxSecond lMax hlMax_ne
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq_mem; exact hq_eq.symm.trans (hqSnd k)
  · rintro _ ⟨p, hp_int, rfl⟩; rw [hmk] at hp_int
    obtain ⟨l, hl_flt, hl_ne, rfl⟩ := hp_int
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_mem_snd_eq_listMaxSecond l hl_ne
    rw [bound2tuple_def, ← hq_eq]
    exact ((domainFilteredSubset_mem_iff.mp hl_flt).2.2.2.1 q hq_mem).2
  · rw [hmk]; simp only [OIE.atoms_mk]; ext a; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨π k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨π.symm k, by simpa using hk⟩⟩

private lemma ne_void_of_atom_mem {T : Type u} {A : Type v} {o : OIE T A} {a : A}
    (ha : a ∈ o.atoms) : o ≠ OIE.oieVoid := fun h ↦ by simp [h] at ha

/-- Non-vacuity witness: the Three Doctors family `![oieDrA, oieDrB, oieDrC]` forms a CSA basis
on `[0, 22]`. -/
theorem threeDoctors_isCSABasis : IsCSABasis ![oieDrA, oieDrB, oieDrC] 0 22 := by
  refine ⟨by decide, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i
    · refine ⟨ne_void_of_atom_mem (a := "Dr_A") (Set.mem_singleton _),
        ⟨⟨(0, 1), Or.inl rfl, rfl⟩, ?_⟩, ⟨⟨(21, 22), Or.inr rfl, rfl⟩, ?_⟩⟩ <;>
        · rintro _ ⟨p, (rfl | rfl), rfl⟩ <;> norm_num
    · refine ⟨ne_void_of_atom_mem (a := "Dr_B") (Set.mem_singleton _),
        ⟨⟨(0, 1), Or.inl rfl, rfl⟩, ?_⟩, ⟨⟨(20, 22), Or.inr (Or.inr rfl), rfl⟩, ?_⟩⟩ <;>
        · rintro _ ⟨p, (rfl | rfl | rfl), rfl⟩ <;> norm_num
    · refine ⟨ne_void_of_atom_mem (a := "Dr_C") (Set.mem_singleton _),
        ⟨⟨(0, 1), Or.inl rfl, rfl⟩, ?_⟩, ⟨⟨(19, 22), Or.inr rfl, rfl⟩, ?_⟩⟩ <;>
        · rintro _ ⟨p, (rfl | rfl), rfl⟩ <;> norm_num
  · fin_cases i <;> exact ⟨_, Set.mem_singleton _⟩
  · intro i _ j _ hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact Set.disjoint_singleton.mpr (by decide)

/-- Injectivity of indexed atom unions over nonempty pairwise-disjoint atom sets. -/
theorem iUnion_atoms_injective {T : Type u} {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    (hne : ∀ i : Fin n, (oies i).atoms.Nonempty)
    (hdisj : Set.univ.PairwiseDisjoint (fun i ↦ (oies i).atoms))
    {S₁ S₂ : Finset (Fin n)} (h : (⋃ i ∈ S₁, (oies i).atoms) = ⋃ i ∈ S₂, (oies i).atoms) :
    S₁ = S₂ := by
  have sub : ∀ A₁ A₂ : Finset (Fin n),
      (⋃ i ∈ A₁, (oies i).atoms) ⊆ ⋃ i ∈ A₂, (oies i).atoms → A₁ ⊆ A₂ := fun A₁ A₂ hsub i hi ↦ by
    obtain ⟨a, ha⟩ := hne i
    have ha₂ := hsub (Set.mem_biUnion hi ha); rw [Set.mem_iUnion₂] at ha₂
    obtain ⟨j, hj, haj⟩ := ha₂
    by_cases hij : i = j; · rwa [hij]
    · exact False.elim (Set.disjoint_left.mp (hdisj trivial trivial hij) ha haj)
  exact Finset.Subset.antisymm (sub S₁ S₂ (le_of_eq h)) (sub S₂ S₁ (le_of_eq h.symm))

/-- Canonical mapping `Φ` sending `OIE.oieVoid` to `0` and any non-void `OIE` with atom set
`⋃ i ∈ S, (oies i).atoms` (`S.Nonempty`) to `.elem S hS` in `DisjointUnionSemigroup n`. -/
noncomputable def phiOfAtoms {T : Type u} {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (o : OIE T A) : DisjointUnionSemigroup n := by
  classical
  exact if o = OIE.oieVoid then 0
    else if h : ∃ S : Finset (Fin n), S.Nonempty ∧ o.atoms = ⋃ i ∈ S, (oies i).atoms then
      .elem h.choose h.choose_spec.1
    else 0

/-- `Φ` sends `OIE.oieVoid` to `0` (`v_abs`). -/
@[simp]
theorem phiOfAtoms_void {T : Type u} {A : Type v} {n : ℕ} (oies : Fin n → OIE T A) :
    phiOfAtoms oies OIE.oieVoid = 0 := by
  classical
  unfold phiOfAtoms; simp

/-- Evaluation of `phiOfAtoms` on a non-void `OIE` representing nonempty `S` over a basis. -/
theorem phiOfAtoms_eq_elem {T : Type u} {A : Type v} {n : ℕ} {oies : Fin n → OIE T A}
    (hne_at : ∀ i : Fin n, (oies i).atoms.Nonempty)
    (hdisj : Set.univ.PairwiseDisjoint (fun i ↦ (oies i).atoms))
    {o : OIE T A} (hvoid : o ≠ OIE.oieVoid) {S : Finset (Fin n)} (hS : S.Nonempty)
    (hat : o.atoms = ⋃ i ∈ S, (oies i).atoms) :
    phiOfAtoms oies o = .elem S hS := by
  classical
  have hex : ∃ S' : Finset (Fin n), S'.Nonempty ∧ o.atoms = ⋃ i ∈ S', (oies i).atoms :=
    ⟨S, hS, hat⟩
  unfold phiOfAtoms; simp only [hvoid, ↓reduceIte, hex, ↓reduceDIte]
  rw [DisjointUnionSemigroup.elem_inj]
  exact iUnion_atoms_injective hne_at hdisj (hex.choose_spec.2.symm.trans hat)

/-- `Φ` maps each basis element `oies i` to the canonical generator `duGen n i`. -/
theorem phiOfAtoms_basis_elem {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) (i : Fin n) :
    phiOfAtoms oies (oies i) = duGen n i :=
  phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 (hbasis.2.1 i).1 (Finset.singleton_nonempty i)
    (by simp)

/-- `phiOfAtoms` is invariant under permutational equivalence `PermEquiv`. -/
theorem phiOfAtoms_permEquiv {T : Type u} {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) {o₁ o₂ : OIE T A} (hp : PermEquiv o₁ o₂) :
    phiOfAtoms oies o₁ = phiOfAtoms oies o₂ := by
  classical
  obtain ⟨hv, _, _, hat⟩ := permEquiv_invariants hp
  by_cases h1 : o₁ = OIE.oieVoid
  · rw [h1, hv.mp h1]
  · have h2 : o₂ ≠ OIE.oieVoid := fun h ↦ h1 (hv.mpr h)
    unfold phiOfAtoms; simp only [h1, h2, ↓reduceIte, hat]

/-- Predicate for an `OIE` in the CSA closure generated by basis `oies` on `[α, β]`. -/
def IsGeneratedOIE {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (o : OIE T A) : Prop :=
  o = OIE.oieVoid ∨
    (HasNaturalBounds o α β ∧
      ∃ S : Finset (Fin n), S.Nonempty ∧ o.atoms = ⋃ i ∈ S, (oies i).atoms)

theorem isGeneratedOIE_basis {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) (i : Fin n) :
    IsGeneratedOIE oies α β (oies i) :=
  Or.inr ⟨hbasis.2.1 i, {i}, Finset.singleton_nonempty i, by simp⟩

/-- Applying `completeSeqAdd` to any nonempty subset `S` of a CSA basis produces a generated `OIE`
whose `phiOfAtoms` image equals `subsetProd (duGen n) S`. -/
theorem phiOfAtoms_subset_add {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {S : Finset (Fin n)} (hS : S.Nonempty) (e : Fin S.card ≃ S) (π : IdxTuple S.card) :
    IsGeneratedOIE oies α β (completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β) ∧
      phiOfAtoms oies (completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β) =
        subsetProd (duGen n) S := by
  have hm : 0 < S.card := Finset.card_pos.mpr hS
  have hdisj : Set.univ.PairwiseDisjoint (fun k : Fin S.card ↦ (oies (e k).1).atoms) :=
    fun k₁ _ k₂ _ hk ↦ hbasis.2.2.2 trivial trivial fun heq ↦ hk (e.injective (Subtype.ext heq))
  obtain ⟨hne, hnb_res, hat_res⟩ :=
    completeSeqAdd_of_hasNaturalBounds hm (fun k ↦ hbasis.2.1 (e k).1) hdisj π
  have hat_eq : (completeSeqAdd (fun k ↦ oies (e k).1) ∅ π α β).atoms =
      ⋃ i ∈ S, (oies i).atoms := by
    rw [hat_res]; ext a; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨(e k).1, (e k).2, hk⟩,
      fun ⟨i, hi, ha⟩ ↦ ⟨e.symm ⟨i, hi⟩, by simpa using ha⟩⟩
  refine ⟨Or.inr ⟨hnb_res, S, hS, hat_eq⟩, ?_⟩
  rw [phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 hne hS hat_eq, du_subsetProd_of_nonempty hS]

/-- Canonical CSA subset realization over `S : Finset (Fin n)` (`OIE.oieVoid` when `S = ∅`). -/
noncomputable def csaSubset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (α β : T) (S : Finset (Fin n)) : OIE T A := by
  classical
  exact if S.Nonempty then
    completeSeqAdd (fun k ↦ oies (((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1))
      ∅ 1 α β
  else OIE.oieVoid

theorem isGeneratedOIE_csaSubset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) (S : Finset (Fin n)) :
    IsGeneratedOIE oies α β (csaSubset oies α β S) := by
  classical
  unfold csaSubset; by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte]
    exact (phiOfAtoms_subset_add hbasis hS
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm 1).1
  · simp only [hS, ↓reduceIte]; exact Or.inl rfl

theorem phiOfAtoms_csaSubset {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) (S : Finset (Fin n)) :
    phiOfAtoms oies (csaSubset oies α β S) = subsetProd (duGen n) S := by
  classical
  unfold csaSubset; by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceIte]
    exact (phiOfAtoms_subset_add hbasis hS
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm 1).2
  · simp only [hS, ↓reduceIte, phiOfAtoms_void]
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, subsetProd_empty]

private theorem binary_disjoint_add_spec {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {o₁ o₂ : OIE T A} (hnb₁ : HasNaturalBounds o₁ α β) (hnb₂ : HasNaturalBounds o₂ α β)
    {S₁ S₂ : Finset (Fin n)} (hat₁ : o₁.atoms = ⋃ i ∈ S₁, (oies i).atoms)
    (hat₂ : o₂.atoms = ⋃ i ∈ S₂, (oies i).atoms) (hdisj : Disjoint S₁ S₂) (π : IdxTuple 2) :
    completeSeqAdd ![o₁, o₂] ∅ π α β ≠ OIE.oieVoid ∧
      HasNaturalBounds (completeSeqAdd ![o₁, o₂] ∅ π α β) α β ∧
      (completeSeqAdd ![o₁, o₂] ∅ π α β).atoms = ⋃ i ∈ S₁ ∪ S₂, (oies i).atoms := by
  have hat_disj : Disjoint o₁.atoms o₂.atoms := by
    rw [Set.disjoint_left]; intro a ha₁ ha₂
    rw [hat₁, Set.mem_iUnion₂] at ha₁; rw [hat₂, Set.mem_iUnion₂] at ha₂
    obtain ⟨i, hi, hai⟩ := ha₁; obtain ⟨j, hj, haj⟩ := ha₂
    exact Set.disjoint_left.mp
      (hbasis.2.2.2 trivial trivial fun h : i = j ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj))
      hai haj
  have hnb2 : ∀ k : Fin 2, HasNaturalBounds (![o₁, o₂] k) α β := fun k ↦ by
    fin_cases k <;> assumption
  have hdisj2 : Set.univ.PairwiseDisjoint (fun k : Fin 2 ↦ (![o₁, o₂] k).atoms) := by
    intro i _ j _ hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hat_disj | exact hat_disj.symm
  obtain ⟨hne, hnb_res, hat_res⟩ := completeSeqAdd_of_hasNaturalBounds (by decide) hnb2 hdisj2 π
  refine ⟨hne, hnb_res, ?_⟩
  rw [hat_res]; ext a
  simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hat₁, hat₂, Finset.mem_union]
  exact ⟨by rintro (⟨i, hi, ha⟩ | ⟨j, hj, ha⟩) <;> exact ⟨_, by simp [*], ha⟩,
    fun ⟨i, hi, ha⟩ ↦ by rcases hi with hi | hi <;> [left; right] <;> exact ⟨i, hi, ha⟩⟩

private theorem binary_nonDisjoint_add_void {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {o₁ o₂ : OIE T A} {S₁ S₂ : Finset (Fin n)} (hat₁ : o₁.atoms = ⋃ i ∈ S₁, (oies i).atoms)
    (hat₂ : o₂.atoms = ⋃ i ∈ S₂, (oies i).atoms) (hnd : ¬ Disjoint S₁ S₂) (π : IdxTuple 2) :
    completeSeqAdd ![o₁, o₂] ∅ π α β = OIE.oieVoid := by
  rw [Finset.disjoint_left] at hnd; push Not at hnd
  obtain ⟨k, hk₁, hk₂⟩ := hnd; obtain ⟨a, ha⟩ := hbasis.2.2.1 k
  refine completeSeqAdd_eq_void_of_conflict ![o₁, o₂] ∅ π α β ((hasAtomConflict_iff _).mpr ?_)
  refine ⟨0, 1, by decide, Set.not_disjoint_iff.mpr ⟨a, ?_, ?_⟩⟩
  · rw [Matrix.cons_val_zero, hat₁]; exact Set.mem_biUnion hk₁ ha
  · rw [Matrix.cons_val_one, Matrix.cons_val_zero, hat₂]; exact Set.mem_biUnion hk₂ ha

/-- Binary `completeSeqAdd` preserves `IsGeneratedOIE`. -/
theorem isGeneratedOIE_completeSeqAdd {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {o₁ o₂ : OIE T A} (ho₁ : IsGeneratedOIE oies α β o₁) (ho₂ : IsGeneratedOIE oies α β o₂)
    (π : IdxTuple 2) :
    IsGeneratedOIE oies α β (completeSeqAdd ![o₁, o₂] ∅ π α β) := by
  rcases ho₁ with rfl | ⟨hnb₁, S₁, hS₁, hat₁⟩
  · rw [completeSeqAdd_eq_void_of_void_mem ![OIE.oieVoid, o₂] ∅ π α β ⟨0, rfl⟩]; exact Or.inl rfl
  · rcases ho₂ with rfl | ⟨hnb₂, S₂, _, hat₂⟩
    · rw [completeSeqAdd_eq_void_of_void_mem ![o₁, OIE.oieVoid] ∅ π α β ⟨1, rfl⟩]; exact Or.inl rfl
    · by_cases hdisj : Disjoint S₁ S₂
      · obtain ⟨_, hnb_res, hat_union⟩ :=
          binary_disjoint_add_spec hbasis hnb₁ hnb₂ hat₁ hat₂ hdisj π
        exact Or.inr ⟨hnb_res, S₁ ∪ S₂, Finset.Nonempty.inl hS₁, hat_union⟩
      · rw [binary_nonDisjoint_add_void hbasis hat₁ hat₂ hdisj π]; exact Or.inl rfl

/-- Operation preservation (`Φ(a ⊕ b) = Φ(a) ⊘ Φ(b)`) on generated `OIE`s
(`sections/8fullCsaDiagram/8_1_3bijection.tex`). -/
theorem phiOfAtoms_hom {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    {o₁ o₂ : OIE T A} (ho₁ : IsGeneratedOIE oies α β o₁) (ho₂ : IsGeneratedOIE oies α β o₂)
    (π : IdxTuple 2) :
    phiOfAtoms oies (completeSeqAdd ![o₁, o₂] ∅ π α β) =
      phiOfAtoms oies o₁ * phiOfAtoms oies o₂ := by
  rcases ho₁ with rfl | ⟨hnb₁, S₁, hS₁, hat₁⟩
  · rw [completeSeqAdd_eq_void_of_void_mem ![OIE.oieVoid, o₂] ∅ π α β ⟨0, rfl⟩,
      phiOfAtoms_void, zero_mul]
  · rcases ho₂ with rfl | ⟨hnb₂, S₂, hS₂, hat₂⟩
    · rw [completeSeqAdd_eq_void_of_void_mem ![o₁, OIE.oieVoid] ∅ π α β ⟨1, rfl⟩,
        phiOfAtoms_void, mul_zero]
    · rw [phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 hnb₁.1 hS₁ hat₁,
        phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 hnb₂.1 hS₂ hat₂,
        DisjointUnionSemigroup.elem_mul_elem]
      by_cases hdisj : Disjoint S₁ S₂
      · simp only [hdisj, ↓reduceIte]
        obtain ⟨hne, _, hat_union⟩ :=
          binary_disjoint_add_spec hbasis hnb₁ hnb₂ hat₁ hat₂ hdisj π
        exact phiOfAtoms_eq_elem hbasis.2.2.1 hbasis.2.2.2 hne (Finset.Nonempty.inl hS₁) hat_union
      · simp only [hdisj, ↓reduceIte]
        rw [binary_nonDisjoint_add_void hbasis hat₁ hat₂ hdisj π, phiOfAtoms_void]; rfl

/-- Binary CSA of basis elements `oies i`, `oies j` maps to `duGen n i * duGen n j` and yields
`OIE.oieVoid` iff `i = j`. -/
theorem phiOfAtoms_basis_pair_mul {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    (i j : Fin n) (π : IdxTuple 2) :
    phiOfAtoms oies (completeSeqAdd ![oies i, oies j] ∅ π α β) = duGen n i * duGen n j ∧
      (completeSeqAdd ![oies i, oies j] ∅ π α β = OIE.oieVoid ↔ i = j) := by
  refine ⟨?_, ?_⟩
  · rw [phiOfAtoms_hom hbasis (isGeneratedOIE_basis hbasis i) (isGeneratedOIE_basis hbasis j) π,
      phiOfAtoms_basis_elem hbasis i, phiOfAtoms_basis_elem hbasis j]
  · constructor
    · intro hvoid; by_contra hij
      have hmul : duGen n i * duGen n j = 0 := by
        rw [← phiOfAtoms_basis_elem hbasis i, ← phiOfAtoms_basis_elem hbasis j,
          ← phiOfAtoms_hom hbasis (isGeneratedOIE_basis hbasis i)
            (isGeneratedOIE_basis hbasis j) π, hvoid, phiOfAtoms_void]
      exact hij ((singletonTableEntry_eq_zero_iff n (i, j)).mp hmul)
    · rintro rfl
      exact completeSeqAdd_sameOIE_eq_void ![oies i, oies i] ∅ π α β (i := 0) (j := 1)
        (by decide) rfl (Or.inr (hbasis.2.2.1 i))

end CSABasisAndEmbedding

section CayleyCorrespondenceAndDiagrams

/-- Property 1 (left absorption): `OIE.oieVoid` in column 0 yields `OIE.oieVoid` and maps to `0`. -/
theorem void_absorb_left_add {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (o : OIE T A) (infeas : Set (Fin 2 → T × T))
    (π : IdxTuple 2) (α β : T) :
    completeSeqAdd ![OIE.oieVoid, o] infeas π α β = OIE.oieVoid ∧
      phiOfAtoms oies (completeSeqAdd ![OIE.oieVoid, o] infeas π α β) = 0 := by
  have h := completeSeqAdd_eq_void_of_void_mem ![OIE.oieVoid, o] infeas π α β ⟨0, rfl⟩
  exact ⟨h, by rw [h, phiOfAtoms_void]⟩

/-- Property 1 (right absorption): `OIE.oieVoid` in row 0 yields `OIE.oieVoid` and maps to `0`. -/
theorem void_absorb_right_add {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (o : OIE T A) (infeas : Set (Fin 2 → T × T))
    (π : IdxTuple 2) (α β : T) :
    completeSeqAdd ![o, OIE.oieVoid] infeas π α β = OIE.oieVoid ∧
      phiOfAtoms oies (completeSeqAdd ![o, OIE.oieVoid] infeas π α β) = 0 := by
  have h := completeSeqAdd_eq_void_of_void_mem ![o, OIE.oieVoid] infeas π α β ⟨1, rfl⟩
  exact ⟨h, by rw [h, phiOfAtoms_void]⟩

/-- Property 2 (diagonal reflexive absorption): `a ⊕ a = oieVoid` matching `Φ(a) ⊘ Φ(a) = 0`. -/
theorem binary_self_add_eq_void {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) {o : OIE T A} (ho : o = OIE.oieVoid ∨ o.atoms.Nonempty)
    (infeas : Set (Fin 2 → T × T)) (π : IdxTuple 2) (α β : T) :
    completeSeqAdd ![o, o] infeas π α β = OIE.oieVoid ∧
      phiOfAtoms oies (completeSeqAdd ![o, o] infeas π α β) = 0 ∧
      phiOfAtoms oies o * phiOfAtoms oies o = 0 := by
  have hvoid : completeSeqAdd ![o, o] infeas π α β = OIE.oieVoid :=
    completeSeqAdd_sameOIE_eq_void ![o, o] infeas π α β (i := 0) (j := 1) (by decide) rfl ho
  exact ⟨hvoid, by rw [hvoid, phiOfAtoms_void], ReflexiveAbsorbingSemigroup.mul_self _⟩

/-- Property 3 (symmetry): swapping binary operands produces permutationally equivalent CSA
results and identical semigroup products (`sections/8fullCsaDiagram/8_1_3bijection.tex`). -/
theorem binary_add_symm_permEquiv {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    (oies : Fin n → OIE T A) (o₁ o₂ : OIE T A) (α β : T) :
    PermEquiv (completeSeqAdd ![o₁, o₂] ∅ 1 α β) (completeSeqAdd ![o₂, o₁] ∅ 1 α β) ∧
      phiOfAtoms oies (completeSeqAdd ![o₁, o₂] ∅ 1 α β) =
        phiOfAtoms oies (completeSeqAdd ![o₂, o₁] ∅ 1 α β) ∧
      phiOfAtoms oies o₁ * phiOfAtoms oies o₂ = phiOfAtoms oies o₂ * phiOfAtoms oies o₁ := by
  have hswap : completeSeqAdd ![o₁, o₂] ∅ (Equiv.swap 0 1) α β =
      completeSeqAdd ![o₂, o₁] ∅ 1 α β := by
    have hconf_imp : ∀ x y : OIE T A, HasAtomConflict ![x, y] → HasAtomConflict ![y, x] := by
      intro x y h; rw [hasAtomConflict_iff] at h ⊢; obtain ⟨i, j, hij, hnd⟩ := h
      refine ⟨Equiv.swap 0 1 i, Equiv.swap 0 1 j,
        fun heq ↦ hij ((Equiv.swap 0 1).injective heq), ?_⟩
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simpa [disjoint_comm] using hnd
    have hvoid_imp : ∀ x y : OIE T A, HasVoidOperand ![x, y] → HasVoidOperand ![y, x] :=
      fun x y ⟨k, hk⟩ ↦ ⟨Equiv.swap 0 1 k, by fin_cases k <;> simpa using hk⟩
    have hfs : feasibleTuples ![o₁, o₂] ∅ (Equiv.swap 0 1) = feasibleTuples ![o₂, o₁] ∅ 1 := by
      ext l; constructor <;> rintro ⟨hl, _⟩ <;> refine ⟨?_, fun ⟨_, _, h⟩ ↦ h⟩ <;>
        rw [natIsoCP_mem_iff] at hl ⊢ <;>
        exact ⟨hl.1, hl.2.1, fun k ↦ by have hk := hl.2.2 k; fin_cases k <;> simpa using hk⟩
    by_cases hc : HasAtomConflict ![o₁, o₂] ∨ HasVoidOperand ![o₁, o₂]
    · have hc' := Or.imp (hconf_imp o₁ o₂) (hvoid_imp o₁ o₂) hc
      rcases hc with hc₁ | hv₁ <;> rcases hc' with hc₂ | hv₂
      · rw [completeSeqAdd_eq_void_of_conflict ![o₁, o₂] ∅ _ α β hc₁,
          completeSeqAdd_eq_void_of_conflict ![o₂, o₁] ∅ _ α β hc₂]
      · rw [completeSeqAdd_eq_void_of_conflict ![o₁, o₂] ∅ _ α β hc₁,
          completeSeqAdd_eq_void_of_void_mem ![o₂, o₁] ∅ _ α β hv₂]
      · rw [completeSeqAdd_eq_void_of_void_mem ![o₁, o₂] ∅ _ α β hv₁,
          completeSeqAdd_eq_void_of_conflict ![o₂, o₁] ∅ _ α β hc₂]
      · rw [completeSeqAdd_eq_void_of_void_mem ![o₁, o₂] ∅ _ α β hv₁,
          completeSeqAdd_eq_void_of_void_mem ![o₂, o₁] ∅ _ α β hv₂]
    · have hnc : ¬ (HasAtomConflict ![o₂, o₁] ∨ HasVoidOperand ![o₂, o₁]) :=
        fun h ↦ hc (Or.imp (hconf_imp o₂ o₁) (hvoid_imp o₂ o₁) h)
      by_cases h2 : feasibleTuples ![o₁, o₂] ∅ (Equiv.swap 0 1) = ∅ ∨
          domainFilteredSubset 2 α β (feasibleTuples ![o₁, o₂] ∅ (Equiv.swap 0 1)) = ∅
      · have h2' : feasibleTuples ![o₂, o₁] ∅ 1 = ∅ ∨
            domainFilteredSubset 2 α β (feasibleTuples ![o₂, o₁] ∅ 1) = ∅ := by rwa [← hfs]
        rw [completeSeqAdd_eq_void_of_empty ![o₁, o₂] ∅ _ α β h2,
          completeSeqAdd_eq_void_of_empty ![o₂, o₁] ∅ _ α β h2']
      · have h2' : ¬ (feasibleTuples ![o₂, o₁] ∅ 1 = ∅ ∨
            domainFilteredSubset 2 α β (feasibleTuples ![o₂, o₁] ∅ 1) = ∅) := by rwa [← hfs]
        rw [completeSeqAdd_eq_mk ![o₁, o₂] ∅ _ α β (by decide) hc h2,
          completeSeqAdd_eq_mk ![o₂, o₁] ∅ _ α β (by decide) hnc h2']
        apply OIE.ext
        · simp only [OIE.components_mk]
          exact congrArg List.ofFn (funext fun k ↦ by fin_cases k <;> rfl)
        · simp only [OIE.details_mk, hfs]
        · simp only [OIE.intervals_mk, hfs]
        · simp only [OIE.atoms_mk]; ext a; simp only [Set.mem_iUnion]
          constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by fin_cases k <;> simpa using hk⟩
  have hpe : PermEquiv (completeSeqAdd ![o₁, o₂] ∅ 1 α β) (completeSeqAdd ![o₂, o₁] ∅ 1 α β) := by
    rw [← hswap]; exact completeSeqAdd_permEquiv ![o₁, o₂] ∅ 1 (Equiv.swap 0 1) α β
  exact ⟨hpe, phiOfAtoms_permEquiv oies hpe, mul_comm _ _⟩

/-- `S ↦ phiOfAtoms oies (csaSubset oies α β S)` is a bijection `Finset (Fin n) →
DisjointUnionSemigroup n`. -/
theorem phiOfAtoms_csaSubset_bijective {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β) :
    Function.Bijective (fun S : Finset (Fin n) ↦ phiOfAtoms oies (csaSubset oies α β S)) := by
  have hfun : (fun S : Finset (Fin n) ↦ phiOfAtoms oies (csaSubset oies α β S)) =
      subsetProd (duGen n) := funext fun S ↦ phiOfAtoms_csaSubset hbasis S
  rw [hfun]
  refine ⟨fun A B hab ↦ ?_, fun x ↦ ?_⟩
  · by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · exact du_hasSubsetUniqueness n hA hB hab
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, subsetProd_empty] at hab
      exact False.elim (du_hasNonzeroSubsetProds n A hA hab)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, subsetProd_empty] at hab
      exact False.elim (du_hasNonzeroSubsetProds n B hB hab.symm)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.not_nonempty_iff_eq_empty.mp hB]
  · rcases du_isGeneratedBy n x with rfl | ⟨S, _, hS⟩
    · exact ⟨∅, subsetProd_empty (duGen n)⟩
    · exact ⟨S, hS⟩

/-- Binary CSA on `csaSubset` computes `disjointUnionTable n`. -/
theorem phiOfAtoms_csaSubset_table {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    (S₁ S₂ : Finset (Fin n)) :
    phiOfAtoms oies (completeSeqAdd ![csaSubset oies α β S₁, csaSubset oies α β S₂] ∅ 1 α β) =
      disjointUnionTable n S₁ S₂ := by
  rw [phiOfAtoms_hom hbasis (isGeneratedOIE_csaSubset hbasis S₁)
      (isGeneratedOIE_csaSubset hbasis S₂) 1,
    phiOfAtoms_csaSubset hbasis S₁, phiOfAtoms_csaSubset hbasis S₂]
  rfl

/-- Combined Cayley table correspondence (Properties 1–4 of
`sections/8fullCsaDiagram/8_1_3bijection.tex`) along `headers`. -/
theorem csa_cayley_table_correspondence {T : Type u} [LinearOrder T] {A : Type v} {n : ℕ}
    {oies : Fin n → OIE T A} {α β : T} (hbasis : IsCSABasis oies α β)
    (headers : List (OIE T A)) (hn : 0 < headers.length)
    (h0 : headers[0] = OIE.oieVoid) (hgen : ∀ o ∈ headers, IsGeneratedOIE oies α β o) :
    let phiHeaders := headers.map (phiOfAtoms oies)
    (∀ i j : Fin headers.length,
      phiOfAtoms oies (completeSeqAdd ![headers[i], headers[j]] ∅ 1 α β) =
        cayleyTableEntry phiHeaders ⟨i.1, by simp [phiHeaders]⟩ ⟨j.1, by simp [phiHeaders]⟩) ∧
    (∀ j : Fin headers.length,
      completeSeqAdd ![headers[0], headers[j]] ∅ 1 α β = OIE.oieVoid ∧
      cayleyTableEntry phiHeaders ⟨0, by simp [phiHeaders, hn]⟩ ⟨j.1, by simp [phiHeaders]⟩ = 0) ∧
    (∀ i : Fin headers.length,
      completeSeqAdd ![headers[i], headers[0]] ∅ 1 α β = OIE.oieVoid ∧
      cayleyTableEntry phiHeaders ⟨i.1, by simp [phiHeaders]⟩ ⟨0, by simp [phiHeaders, hn]⟩ = 0) ∧
    (∀ i : Fin headers.length,
      completeSeqAdd ![headers[i], headers[i]] ∅ 1 α β = OIE.oieVoid ∧
      cayleyTableEntry phiHeaders ⟨i.1, by simp [phiHeaders]⟩ ⟨i.1, by simp [phiHeaders]⟩ = 0) ∧
    (∀ i j : Fin headers.length,
      PermEquiv (completeSeqAdd ![headers[i], headers[j]] ∅ 1 α β)
        (completeSeqAdd ![headers[j], headers[i]] ∅ 1 α β) ∧
      cayleyTableEntry phiHeaders ⟨i.1, by simp [phiHeaders]⟩ ⟨j.1, by simp [phiHeaders]⟩ =
        cayleyTableEntry phiHeaders ⟨j.1, by simp [phiHeaders]⟩ ⟨i.1, by simp [phiHeaders]⟩) ∧
    (∀ i j : Fin headers.length,
      IsGeneratedOIE oies α β (completeSeqAdd ![headers[i], headers[j]] ∅ 1 α β)) ∧
    (∀ s : DisjointUnionSemigroup n,
      ∃ o : OIE T A, IsGeneratedOIE oies α β o ∧ phiOfAtoms oies o = s) := by
  have hphi0 : (headers.map (phiOfAtoms oies))[0]'(by simp [hn]) = 0 := by simp [h0]
  have hmem : ∀ k : Fin headers.length, headers[k] ∈ headers := fun k ↦ List.getElem_mem k.isLt
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun s ↦ ?_⟩
  · change phiOfAtoms oies (completeSeqAdd ![headers[i], headers[j]] ∅ 1 α β) =
      (headers.map (phiOfAtoms oies))[i.1] * (headers.map (phiOfAtoms oies))[j.1]
    simp only [List.getElem_map]
    exact phiOfAtoms_hom hbasis (hgen _ (hmem i)) (hgen _ (hmem j)) 1
  · exact ⟨by simpa [h0] using (void_absorb_left_add oies headers[j] ∅ 1 α β).1,
      cayleyTable_first_row _ (by simp [hn]) hphi0 ⟨j.1, by simp⟩⟩
  · exact ⟨by simpa [h0] using (void_absorb_right_add oies headers[i] ∅ 1 α β).1,
      cayleyTable_first_col _ (by simp [hn]) hphi0 ⟨i.1, by simp⟩⟩
  · have hself : headers[i] = OIE.oieVoid ∨ headers[i].atoms.Nonempty := by
      rcases hgen _ (hmem i) with heq | ⟨_, _, ⟨k, hk⟩, hat⟩
      · exact Or.inl heq
      · obtain ⟨a, ha⟩ := hbasis.2.2.1 k; exact Or.inr ⟨a, hat ▸ Set.mem_biUnion hk ha⟩
    exact ⟨(binary_self_add_eq_void oies hself ∅ 1 α β).1, cayleyTable_diag _ ⟨i.1, by simp⟩⟩
  · exact ⟨(binary_add_symm_permEquiv oies headers[i] headers[j] α β).1,
      cayleyTable_symm _ ⟨i.1, by simp⟩ ⟨j.1, by simp⟩⟩
  · exact isGeneratedOIE_completeSeqAdd hbasis (hgen _ (hmem i)) (hgen _ (hmem j)) 1
  · obtain ⟨S, hS⟩ := (phiOfAtoms_csaSubset_bijective hbasis).2 s
    exact ⟨csaSubset oies α β S, isGeneratedOIE_csaSubset hbasis S, hS⟩

/-- Dimensions of the 5-dimensional Full CSA Diagram (`fig:5`, `pics/5.png`). -/
theorem fullCSADiagram5_counts :
    Fintype.card (DisjointUnionSemigroup 5) = 32 ∧
      Fintype.card (DisjointUnionSemigroup 5 × DisjointUnionSemigroup 5) = 1024 ∧
      (∑ k ∈ Finset.range 6, (layerFinsets 5 k).card) = 32 ∧
      (List.range 6).map (fun k ↦ (layerFinsets 5 k).card) = [1, 5, 10, 10, 5, 1] ∧
      (Finset.univ : Finset (Fin 5 × Fin 5)).card = 25 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun p ↦ singletonTableEntry 5 p = .zero)).card = 5 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun p ↦ singletonTableEntry 5 p ≠ .zero)).card = 20 ∧
      (((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun p ↦ singletonTableEntry 5 p ≠ .zero)).image
        (singletonTableEntry 5)).card = 10 := by
  refine ⟨?_, ?_, ?_, ?_, card_singletonTable_total 5, card_singletonTable_zero 5, ?_, ?_⟩
  · rw [DisjointUnionSemigroup.card_eq 5]; norm_num
  · rw [Fintype.card_prod, DisjointUnionSemigroup.card_eq 5]; norm_num
  · rw [sum_card_layerFinsets 5]; norm_num
  · simp_rw [card_layerFinsets]; decide
  · rw [card_singletonTable_nonzero 5]
  · rw [card_singletonTable_distinct_results 5]; decide

/-- Dimensions of the 7-dimensional Full CSA Diagram (`fig:7`, `pics/7.png`). -/
theorem fullCSADiagram7_counts :
    Fintype.card (DisjointUnionSemigroup 7) = 128 ∧
      Fintype.card (DisjointUnionSemigroup 7 × DisjointUnionSemigroup 7) = 16384 ∧
      (∑ k ∈ Finset.range 8, (layerFinsets 7 k).card) = 128 ∧
      (List.range 8).map (fun k ↦ (layerFinsets 7 k).card) = [1, 7, 21, 35, 35, 21, 7, 1] ∧
      (Finset.univ : Finset (Fin 7 × Fin 7)).card = 49 ∧
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun p ↦ singletonTableEntry 7 p = .zero)).card = 7 ∧
      ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun p ↦ singletonTableEntry 7 p ≠ .zero)).card = 42 ∧
      (((Finset.univ : Finset (Fin 7 × Fin 7)).filter
        (fun p ↦ singletonTableEntry 7 p ≠ .zero)).image
        (singletonTableEntry 7)).card = 21 := by
  refine ⟨?_, ?_, ?_, ?_, card_singletonTable_total 7, card_singletonTable_zero 7, ?_, ?_⟩
  · rw [DisjointUnionSemigroup.card_eq 7]; norm_num
  · rw [Fintype.card_prod, DisjointUnionSemigroup.card_eq 7]; norm_num
  · rw [sum_card_layerFinsets 7]; norm_num
  · simp_rw [card_layerFinsets]; decide
  · rw [card_singletonTable_nonzero 7]
  · rw [card_singletonTable_distinct_results 7]; decide

/-- Self-referential absorption witness (`"Dr.A and Dr.A"`, `sections/8fullCsaDiagram/8_2apps.tex`):
`completeSeqAdd ![oieDrA, oieDrA] ∅ 1 0 22 = OIE.oieVoid ≠ oieDrA`. -/
theorem oieDrA_self_add_eq_void :
    completeSeqAdd ![oieDrA, oieDrA] ∅ 1 0 22 = OIE.oieVoid ∧
      (OIE.oieVoid : OIE ℝ String) ≠ oieDrA ∧
      phiOfAtoms ![oieDrA, oieDrB, oieDrC] (completeSeqAdd ![oieDrA, oieDrA] ∅ 1 0 22) = 0 ∧
      phiOfAtoms ![oieDrA, oieDrB, oieDrC] (completeSeqAdd ![oieDrA, oieDrB] ∅ 1 0 22) =
        duGen 3 0 * duGen 3 1 ∧
      duGen 3 0 * duGen 3 1 ≠ 0 := by
  have hself : completeSeqAdd ![oieDrA, oieDrA] ∅ 1 0 22 = OIE.oieVoid :=
    completeSeqAdd_sameOIE_eq_void ![oieDrA, oieDrA] ∅ 1 0 22 (i := 0) (j := 1)
      (by decide) rfl (Or.inr ⟨"Dr_A", Set.mem_singleton _⟩)
  refine ⟨hself, (ne_void_of_atom_mem (a := "Dr_A") (Set.mem_singleton _)).symm,
    by rw [hself, phiOfAtoms_void], ?_, ?_⟩
  · simpa using (phiOfAtoms_basis_pair_mul threeDoctors_isCSABasis 0 1 1).1
  · intro hzero
    exact (by decide : (0 : Fin 3) ≠ 1) ((singletonTableEntry_eq_zero_iff 3 (0, 1)).mp hzero)

end CayleyCorrespondenceAndDiagrams

end Papers.arxiv_2504_09471
