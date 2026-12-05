module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans U. Simon, "RTD-Conjecture and Concept
   Classes Induced by Graphs", arXiv:2502.09453, https://arxiv.org/abs/2502.09453. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09453.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Rat.Defs

/-!
# General Properties of VC-Dimension and Teaching Models

Formalizes Sections 2.2 and 2.3 of `arXiv:2502.09453`:
- Example `ex:powerset-vcd` ($\mathrm{VCD}(2^{\mathcal{X}}) = |\mathcal{X}|$),
- Remark `rem:max-vcd` (disproof without $\emptyset \in \mathcal{C}_i$, repaired version for
  classes containing $\emptyset$, and exact general formula with
  $\mathcal{C}_i \cup \{\emptyset\}$),
- Eq. (`eq:sauer-vcd`), Sauer-Shelah upper bound,
- SM-GK sample and version-space characterization (`main.tex:302-312`),
- Remark `rem:order-teacher` for preference-based teaching,
- Eq. (`eq:rtd-tdmin`) ($\mathrm{RTD}(\mathcal{C}) = \max_{\mathcal{C}_0 \subseteq \mathcal{C}}
  \mathrm{TD}_{\min}(\mathcal{C}_0)$) and the equivalence $\mathrm{RTD}(\mathcal{C}) =
  \mathrm{PBTD}(\mathcal{C})$ on finite concept classes,
- Example `ex:powerset-rtd` ($\mathrm{RTD}(2^{\mathcal{X}}) = |\mathcal{X}|$),
- Remark `rem:max-rtd` ($\max_i \mathrm{RTD}(\mathcal{C}_i) \le \mathrm{RTD}(\bigcup_i
  \mathcal{C}_i) \le 1 + \max_i \mathrm{RTD}(\mathcal{C}_i)$),
- Remark `rem:sauer-rtd` and Eq. (`eq:sauer-rtd`), the RTD Sauer-Shelah bound via linear
  independence of multilinear indicator functions over $\mathbb{Q}$.
-/

public section

namespace Papers.arxiv_2502_09453

section VCDimension

variable {X : Type*}

/-- Example `ex:powerset-vcd` (`main.tex:238-240`): the VC-dimension of the powerset
$2^{\mathcal{X}}$ equals $|\mathcal{X}|$. -/
theorem vcDim_univ [Fintype X] [DecidableEq X] :
    (Finset.univ : Finset (Finset X)).vcDim = Fintype.card X := by
  apply le_antisymm
  · unfold Finset.vcDim
    refine Finset.sup_le fun s _ ↦ Finset.card_le_univ s
  · simpa using (Finset.univ_shatters (s := (Finset.univ : Finset X))).card_le_vcDim

/-- Eq. (`eq:sauer-vcd`, `main.tex:263-265`): the Sauer-Shelah upper bound
$|\mathcal{C}| \le \sum_{i=0}^{\mathrm{VCD}(\mathcal{C})} \binom{|\mathcal{X}|}{i}$. -/
theorem card_le_sum_choose_vcDim [Fintype X] [DecidableEq X] (C : Finset (Finset X)) :
    C.card ≤ ∑ i ∈ Finset.Iic C.vcDim, (Fintype.card X).choose i :=
  (Finset.card_le_card_shatterer C).trans Finset.card_shatterer_le_sum_vcDim

/-- Auxiliary characterization of `Finset.vcDim` via a witness shattered set. -/
theorem exists_shatters_card_eq_vcDim [DecidableEq X] {C : Finset (Finset X)} (hC : C.Nonempty) :
    ∃ s : Finset X, C.Shatters s ∧ s.card = C.vcDim := by
  have hne : C.shatterer.Nonempty := ⟨∅, Finset.mem_shatterer.2 (Finset.shatters_empty.2 hC)⟩
  obtain ⟨s, hs, hcard⟩ := Finset.exists_mem_eq_sup C.shatterer hne Finset.card
  exact ⟨s, Finset.mem_shatterer.1 hs, hcard.symm⟩

/-- Upper bound criterion for `Finset.vcDim`. -/
theorem vcDim_le_iff [DecidableEq X] {C : Finset (Finset X)} {d : ℕ} :
    C.vcDim ≤ d ↔ ∀ s : Finset X, C.Shatters s → s.card ≤ d := by
  unfold Finset.vcDim
  simp only [Finset.sup_le_iff, Finset.mem_shatterer]

/-- Disproof of the literal statement of Remark `rem:max-vcd` (`main.tex:245-252`) without an
empty-set hypothesis: two nonempty concept classes over pairwise disjoint finite domains
$\{0\}$ and $\{1\}$ have $\max_i \mathrm{VCD}(\mathcal{C}_i) = 0$ while
$\mathrm{VCD}(\mathcal{C}_1 \cup \mathcal{C}_2) = 1$. -/
theorem exists_disjoint_union_vcDim_gt_sup :
    ∃ (dom : Fin 2 → Finset (Fin 2)) (C : Fin 2 → Finset (Finset (Fin 2))),
      Pairwise (fun i j ↦ Disjoint (dom i) (dom j)) ∧
      (∀ i, (C i).Nonempty) ∧
      (∀ i, ∀ c ∈ C i, c ⊆ dom i) ∧
      (Finset.univ.biUnion C).vcDim > Finset.univ.sup (fun i ↦ (C i).vcDim) := by
  refine ⟨fun i ↦ {i}, fun i ↦ {{i}}, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Finset.disjoint_singleton.2 hij
  · intro i
    exact ⟨{i}, Finset.mem_singleton_self _⟩
  · intro i c hc
    rw [Finset.mem_singleton.1 hc]
  · change Finset.univ.sup (fun i : Fin 2 ↦ ({{i}} : Finset (Finset (Fin 2))).vcDim) <
      (Finset.univ.biUnion fun i : Fin 2 ↦ ({{i}} : Finset (Finset (Fin 2)))).vcDim
    have hsup : Finset.univ.sup (fun i : Fin 2 ↦ ({{i}} : Finset (Finset (Fin 2))).vcDim) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun i _ ↦ ?_)
      rw [vcDim_le_iff]
      intro s hs
      by_contra hlt
      push Not at hlt
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hlt
      obtain ⟨u, hu, hsu⟩ := hs (Finset.empty_subset s)
      obtain ⟨v, hv, hsv⟩ := hs (Finset.singleton_subset_iff.2 hx)
      rw [Finset.mem_singleton] at hu hv
      subst hu; subst hv
      rw [hsu] at hsv
      exact Finset.singleton_ne_empty x hsv.symm
    have hshat : (Finset.univ.biUnion fun i : Fin 2 ↦ ({{i}} : Finset (Finset (Fin 2)))).Shatters
        {(0 : Fin 2)} := by
      intro t ht
      rcases Finset.subset_singleton_iff.1 ht with rfl | rfl
      · refine ⟨{(1 : Fin 2)}, Finset.mem_biUnion.2 ⟨1, Finset.mem_univ _,
          Finset.mem_singleton_self _⟩, ?_⟩
        ext x
        simp
      · refine ⟨{(0 : Fin 2)}, Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _,
          Finset.mem_singleton_self _⟩, ?_⟩
        simp
    have hge : 1 ≤ (Finset.univ.biUnion fun i : Fin 2 ↦
        ({{i}} : Finset (Finset (Fin 2)))).vcDim := by
      simpa using hshat.card_le_vcDim
    rw [hsup]
    exact hge

/-- Repaired Remark `rem:max-vcd` (`main.tex:245-252`): when $\mathcal{C}_1, \dots, \mathcal{C}_r$
live over pairwise disjoint domains and every $\mathcal{C}_i$ contains $\emptyset$, the VC-dimension
of $\bigcup_i \mathcal{C}_i$ equals $\max_i \mathrm{VCD}(\mathcal{C}_i)$. -/
theorem vcDim_biUnion_disjoint_of_empty_mem [DecidableEq X] {ι : Type*} (I : Finset ι)
    (dom : ι → Finset X) (C : ι → Finset (Finset X))
    (hdisj : (I : Set ι).PairwiseDisjoint dom)
    (hdom : ∀ i ∈ I, ∀ c ∈ C i, c ⊆ dom i)
    (hempty : ∀ i ∈ I, (∅ : Finset X) ∈ C i) :
    (I.biUnion C).vcDim = I.sup (fun i ↦ (C i).vcDim) := by
  apply le_antisymm
  · rw [vcDim_le_iff]
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨u, hu, hsu⟩ := hs (Finset.singleton_subset_iff.2 hx)
      rcases Finset.mem_biUnion.1 hu with ⟨i, hi, hui⟩
      have hxdom : x ∈ dom i := by
        have hxsu : x ∈ s ∩ u := hsu.symm ▸ Finset.mem_singleton_self x
        exact hdom i hi u hui (Finset.mem_inter.1 hxsu).2
      have hsdom : s ⊆ dom i := by
        obtain ⟨w, hw, hsw⟩ := hs.exists_superset
        rcases Finset.mem_biUnion.1 hw with ⟨j, hj, hwj⟩
        have hxj : x ∈ dom j := hdom j hj w hwj (hsw hx)
        have hij : i = j := by
          by_contra hne
          exact Finset.disjoint_left.1 (hdisj hi hj hne) hxdom hxj
        subst hij
        exact hsw.trans (hdom i hi w hwj)
      have hsi : (C i).Shatters s := by
        intro t ht
        rcases t.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
        · exact ⟨∅, hempty i hi, Finset.inter_empty s⟩
        · obtain ⟨v, hv, hsv⟩ := hs ht
          rcases Finset.mem_biUnion.1 hv with ⟨j, hj, hvj⟩
          have hyi : y ∈ dom i := hsdom (ht hy)
          have hyv : y ∈ v := (Finset.mem_inter.1 (hsv.symm ▸ hy)).2
          have hyj : y ∈ dom j := hdom j hj v hvj hyv
          have hij : i = j := by
            by_contra hne
            exact Finset.disjoint_left.1 (hdisj hi hj hne) hyi hyj
          subst hij
          exact ⟨v, hvj, hsv⟩
      exact hsi.card_le_vcDim.trans (Finset.le_sup (f := fun j ↦ (C j).vcDim) hi)
  · refine Finset.sup_le fun i hi ↦ ?_
    exact Finset.vcDim_mono (Finset.subset_biUnion_of_mem C hi)

/-- Exact general form of Remark `rem:max-vcd` for at least two nonempty concept classes over
pairwise disjoint domains: $\mathrm{VCD}(\bigcup_i \mathcal{C}_i) = \max_i
\mathrm{VCD}(\mathcal{C}_i \cup \{\emptyset\})$. -/
theorem vcDim_biUnion_disjoint_eq_sup_insert_empty [DecidableEq X] {ι : Type*} (I : Finset ι)
    (dom : ι → Finset X) (C : ι → Finset (Finset X))
    (hcard : 2 ≤ I.card)
    (hdisj : (I : Set ι).PairwiseDisjoint dom)
    (hdom : ∀ i ∈ I, ∀ c ∈ C i, c ⊆ dom i)
    (hne : ∀ i ∈ I, (C i).Nonempty) :
    (I.biUnion C).vcDim = I.sup (fun i ↦ (insert ∅ (C i)).vcDim) := by
  classical
  apply le_antisymm
  · have hsub : I.biUnion C ⊆ I.biUnion (fun i ↦ insert ∅ (C i)) := by
      intro c hc
      rcases Finset.mem_biUnion.1 hc with ⟨i, hi, hci⟩
      exact Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_insert_of_mem hci⟩
    refine (Finset.vcDim_mono hsub).trans ?_
    rw [vcDim_biUnion_disjoint_of_empty_mem I dom (fun i ↦ insert ∅ (C i)) hdisj]
    · intro i hi c hc
      rcases Finset.mem_insert.1 hc with rfl | hc'
      · exact Finset.empty_subset _
      · exact hdom i hi c hc'
    · intro i _
      exact Finset.mem_insert_self ∅ _
  · refine Finset.sup_le fun i hi ↦ ?_
    rw [vcDim_le_iff]
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨j, hj, hji⟩ : ∃ j ∈ I, j ≠ i := by
        have hpos : 0 < (I.erase i).card := by
          rw [Finset.card_erase_of_mem hi]
          omega
        obtain ⟨j, hj⟩ := Finset.card_pos.1 hpos
        exact ⟨j, Finset.mem_of_mem_erase hj, Finset.ne_of_mem_erase hj⟩
      obtain ⟨cj, hcj⟩ := hne j hj
      have hsdom : s ⊆ dom i := by
        obtain ⟨w, hw, hsw⟩ := hs.exists_superset
        rcases Finset.mem_insert.1 hw with rfl | hwi
        · exact False.elim (by simpa using hsw hx)
        · exact hsw.trans (hdom i hi w hwi)
      have hshat : (I.biUnion C).Shatters s := by
        intro t ht
        obtain ⟨v, hv, hsv⟩ := hs ht
        rcases Finset.mem_insert.1 hv with rfl | hvi
        · refine ⟨cj, Finset.mem_biUnion.2 ⟨j, hj, hcj⟩, ?_⟩
          rw [Finset.inter_empty] at hsv
          rw [← hsv]
          exact Finset.disjoint_iff_inter_eq_empty.1
            ((hdisj hi hj hji.symm).mono hsdom (hdom j hj cj hcj))
        · exact ⟨v, Finset.mem_biUnion.2 ⟨i, hi, hvi⟩, hsv⟩
      exact hshat.card_le_vcDim

end VCDimension

section SMGKAndPBT

variable {X : Type*}

/-- Equivalence (1) $\iff$ (2) of `main.tex:302-312`: `T` is an SM-GK teacher for `C` iff each
`c ∈ C` is the unique concept in `C` consistent with $S_{T, c}$. -/
theorem isSMGKTeacher_iff_unique_consistent {C : Finset (Finset X)} {T : Finset X → Finset X} :
    IsSMGKTeacher C T ↔
      ∀ c ∈ C, ConsistentWithSample (sampleOfTeacher T c) c ∧
        ∀ c' ∈ C, ConsistentWithSample (sampleOfTeacher T c) c' → c' = c := by
  constructor
  · intro hT c hc
    refine ⟨?_, fun c' hc' hcons ↦ ?_⟩
    · exact (mem_versionSpace.1 (mem_versionSpace_sampleOfTeacher.2
        ⟨hc, fun _ _ ↦ Iff.rfl⟩)).2
    · by_contra hne
      obtain ⟨x, hx, hdiff⟩ := hT c hc c' hc' hne
      have hmem : c' ∈ versionSpace C (sampleOfTeacher T c) := mem_versionSpace.2 ⟨hc', hcons⟩
      have hiff := (mem_versionSpace_sampleOfTeacher.1 hmem).2 x hx
      exact hdiff (propext hiff.symm)
  · intro h c hc c' hc' hne
    by_contra hno
    push Not at hno
    have hmem : c' ∈ versionSpace C (sampleOfTeacher T c) :=
      mem_versionSpace_sampleOfTeacher.2 ⟨hc', fun x hx ↦ (hno x hx).symm.to_iff⟩
    exact hne ((h c hc).2 c' hc' (mem_versionSpace.1 hmem).2)

/-- Equivalence (1) $\iff$ (3) of `main.tex:302-312`: `T` is an SM-GK teacher for `C` iff the
version space induced by $S_{T, c}$ is the singleton `{c}` for every `c ∈ C`. -/
theorem isSMGKTeacher_iff_versionSpace_eq_singleton {C : Finset (Finset X)}
    {T : Finset X → Finset X} :
    IsSMGKTeacher C T ↔ ∀ c ∈ C, versionSpace C (sampleOfTeacher T c) = {c} := by
  rw [isSMGKTeacher_iff_unique_consistent]
  constructor
  · intro h c hc
    ext c'
    rw [mem_versionSpace, Finset.mem_singleton]
    exact ⟨fun ⟨hc', hcons⟩ ↦ (h c hc).2 c' hc' hcons,
      fun hEq ↦ by rw [hEq]; exact ⟨hc, (h c hc).1⟩⟩
  · intro h c hc
    have hself : c ∈ versionSpace C (sampleOfTeacher T c) := by
      rw [h c hc]; exact Finset.mem_singleton_self c
    refine ⟨(mem_versionSpace.1 hself).2, fun c' hc' hcons ↦ ?_⟩
    have hmem : c' ∈ versionSpace C (sampleOfTeacher T c) := mem_versionSpace.2 ⟨hc', hcons⟩
    rw [h c hc, Finset.mem_singleton] at hmem
    exact hmem

/-- Second inequality of Remark `rem:order-teacher` (`main.tex:398-399`):
$\mathrm{TD}_{\prec}(\mathcal{C}) \le \mathrm{order}(T)$ for any PB-teacher `(T, r)`. -/
theorem tdPref_le_teacherOrder {C : Finset (Finset X)} {T : Finset X → Finset X}
    {r : Finset X → Finset X → Prop} (hT : IsPBTeacher C T r) :
    tdPref C r ≤ teacherOrder C T :=
  tdPref_le_iff.2 fun c hc ↦ (tdPrefConcept_le_card (hT.2 c hc)).trans (le_teacherOrder hc)

/-- Combined bound of Remark `rem:order-teacher` (`main.tex:398-399`):
$\mathrm{PBTD}(\mathcal{C}) \le \mathrm{order}(T)$. -/
theorem pbtd_le_teacherOrder {C : Finset (Finset X)} {T : Finset X → Finset X}
    {r : Finset X → Finset X → Prop} (hT : IsPBTeacher C T r) :
    pbtd C ≤ teacherOrder C T :=
  (pbtd_le_tdPref hT.1).trans (tdPref_le_teacherOrder hT)

/-- Equivalence in Remark `rem:order-teacher` (`main.tex:400-409`): given a preference relation
`r` on `C`, `(T, r)` is a PB-teacher for `C` iff each `c ∈ C` is the unique most preferred concept
in the version space induced by $S_{T, c}$. -/
theorem isPBTeacher_iff_unique_most_preferred {C : Finset (Finset X)}
    {T : Finset X → Finset X} {r : Finset X → Finset X → Prop} (hr : IsPreferenceRel C r) :
    IsPBTeacher C T r ↔
      ∀ c ∈ C, c ∈ versionSpace C (sampleOfTeacher T c) ∧
        ∀ c' ∈ versionSpace C (sampleOfTeacher T c), c' ≠ c → r c' c := by
  constructor
  · intro hT c hc
    refine ⟨mem_versionSpace_sampleOfTeacher.2 ⟨hc, fun _ _ ↦ Iff.rfl⟩, fun c' hc' hne ↦ ?_⟩
    rcases mem_versionSpace_sampleOfTeacher.1 hc' with ⟨hc'C, hagree⟩
    by_contra hnr
    obtain ⟨x, hx, hdiff⟩ := hT.2 c hc c' hc'C hne hnr
    exact hdiff (propext (hagree x hx).symm)
  · intro h
    refine ⟨hr, fun c hc c' hc' hne hnr ↦ ?_⟩
    by_contra hno
    push Not at hno
    have hmem : c' ∈ versionSpace C (sampleOfTeacher T c) :=
      mem_versionSpace_sampleOfTeacher.2 ⟨hc', fun x hx ↦ (hno x hx).symm.to_iff⟩
    exact hnr ((h c hc).2 c' hmem hne)

end SMGKAndPBT

section RTDEquivalences

variable {X : Type*}

/-- Every nonempty subclass `C₀ ⊆ C` satisfies $\mathrm{TD}_{\min}(\mathcal{C}_0) \le
\mathrm{RTD}(\mathcal{C})$ (direction $\ge$ of Eq. `eq:rtd-tdmin`, `main.tex:418`). -/
theorem tdMin_le_rtd_of_subset {C C₀ : Finset (Finset X)} (hsub : C₀ ⊆ C) :
    tdMin C₀ ≤ rtd C := by
  classical
  induction hn : C.card using Nat.strong_induction_on generalizing C C₀ with
  | ind n ih =>
    rcases C₀.eq_empty_or_nonempty with rfl | hC₀
    · simp [tdMin_empty]
    · have hC : C.Nonempty := hC₀.mono hsub
      rw [rtd_eq_of_nonempty hC]
      by_cases hhit : ∃ c ∈ C₀, c ∈ easiestConcepts C
      · obtain ⟨c, hc₀, hcmin⟩ := hhit
        have htd : tdConcept C c = tdMin C := (mem_easiestConcepts.1 hcmin).2
        have hle : tdMin C₀ ≤ tdMin C := by
          calc tdMin C₀ ≤ tdConcept C₀ c := tdMin_le_tdConcept hc₀
            _ ≤ tdConcept C c := tdConcept_mono_class hsub c
            _ = tdMin C := htd
        split_ifs
        · exact hle
        · exact hle.trans (le_max_left _ _)
      · push Not at hhit
        have hsub' : C₀ ⊆ C \ easiestConcepts C := fun c hc ↦
          Finset.mem_sdiff.2 ⟨hsub hc, hhit c hc⟩
        have hne' : (C \ easiestConcepts C).Nonempty := hC₀.mono hsub'
        have hne_empty : C \ easiestConcepts C ≠ ∅ := hne'.ne_empty
        simp only [hne_empty, ↓reduceIte]
        have hlt : (C \ easiestConcepts C).card < n := hn ▸ card_sdiff_easiestConcepts_lt hC
        exact (ih _ hlt hsub' rfl).trans (le_max_right _ _)

/-- Lower bound $\mathrm{TD}_{\min}(\mathcal{C}) \le \mathrm{RTD}(\mathcal{C})$
(`main.tex:420-421`). -/
theorem tdMin_le_rtd (C : Finset (Finset X)) : tdMin C ≤ rtd C :=
  tdMin_le_rtd_of_subset (Finset.Subset.refl C)

/-- Upper bound direction of Eq. (`eq:rtd-tdmin`): if every nonempty `C₀ ⊆ C` has
$\mathrm{TD}_{\min}(\mathcal{C}_0) \le d$, then $\mathrm{RTD}(\mathcal{C}) \le d$. -/
theorem rtd_le_of_forall_subset_tdMin_le {C : Finset (Finset X)} {d : ℕ}
    (h : ∀ C₀, C₀ ⊆ C → C₀.Nonempty → tdMin C₀ ≤ d) : rtd C ≤ d := by
  classical
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    rcases C.eq_empty_or_nonempty with rfl | hC
    · simp [rtd_empty]
    · rw [rtd_eq_of_nonempty hC]
      have h1 : tdMin C ≤ d := h C (Finset.Subset.refl C) hC
      split_ifs with he
      · exact h1
      · refine max_le h1 (ih _ (hn ▸ card_sdiff_easiestConcepts_lt hC) ?_ rfl)
        intro C₀ hsub hne
        exact h C₀ (hsub.trans Finset.sdiff_subset) hne

/-- Eq. (`eq:rtd-tdmin`, `main.tex:418`, Doliwa et al. 2014):
$\mathrm{RTD}(\mathcal{C}) = \max_{\mathcal{C}_0 \subseteq \mathcal{C}}
\mathrm{TD}_{\min}(\mathcal{C}_0)$. -/
theorem rtd_eq_sup_tdMin (C : Finset (Finset X)) :
    rtd C = C.powerset.sup tdMin := by
  apply le_antisymm
  · refine rtd_le_of_forall_subset_tdMin_le fun C₀ hsub _ ↦ ?_
    exact Finset.le_sup (f := tdMin) (Finset.mem_powerset.2 hsub)
  · refine Finset.sup_le fun C₀ hC₀ ↦ ?_
    exact tdMin_le_rtd_of_subset (Finset.mem_powerset.1 hC₀)

/-- Monotonicity of recursive teaching dimension under taking subclasses. -/
@[gcongr]
theorem rtd_mono {C₁ C₂ : Finset (Finset X)} (h : C₁ ⊆ C₂) : rtd C₁ ≤ rtd C₂ := by
  rw [rtd_eq_sup_tdMin, rtd_eq_sup_tdMin]
  exact Finset.sup_mono (Finset.powerset_mono.2 h)

/-- Every finite nonempty subset of a set equipped with a strict partial order has a minimal
element. -/
private theorem exists_minimal_of_isPreferenceRel {C C₀ : Finset (Finset X)}
    {r : Finset X → Finset X → Prop} (hr : IsPreferenceRel C r)
    (hsub : C₀ ⊆ C) (hC₀ : C₀.Nonempty) :
    ∃ c ∈ C₀, ∀ c' ∈ C₀, ¬ r c' c := by
  classical
  induction hn : C₀.card using Nat.strong_induction_on generalizing C₀ with
  | ind n ih =>
    obtain ⟨a, ha⟩ := hC₀
    let S := C₀.filter (fun c' ↦ r c' a)
    rcases S.eq_empty_or_nonempty with hS | hS
    · refine ⟨a, ha, fun c' hc' hrc ↦ ?_⟩
      have hmem : c' ∈ S := Finset.mem_filter.2 ⟨hc', hrc⟩
      rw [hS] at hmem
      exact False.elim (Finset.notMem_empty c' hmem)
    · have hSsub : S ⊆ C₀ := Finset.filter_subset _ _
      have haS : a ∉ S := fun h ↦ hr.1 a (hsub ha) (Finset.mem_filter.1 h).2
      have hSlt : S.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hSsub, fun heq ↦ haS (heq ▸ ha)⟩)
      obtain ⟨c, hcS, hmin⟩ := ih S.card hSlt (hSsub.trans hsub) hS rfl
      refine ⟨c, hSsub hcS, fun c' hc' hrc'c ↦ ?_⟩
      have hrca : r c a := (Finset.mem_filter.1 hcS).2
      have hrc'a : r c' a := hr.2 c' (hsub hc') c (hsub (hSsub hcS)) a (hsub ha) hrc'c hrca
      exact hmin c' (Finset.mem_filter.2 ⟨hc', hrc'a⟩) hrc'c

/-- Direction $\mathrm{RTD}(\mathcal{C}) \le \mathrm{PBTD}(\mathcal{C})$ of the GRSZ equivalence
(`main.tex:423-424`). -/
theorem rtd_le_pbtd (C : Finset (Finset X)) : rtd C ≤ pbtd C := by
  obtain ⟨r, hr, htd⟩ := exists_isPreferenceRel_tdPref_eq_pbtd C
  rw [← htd]
  refine rtd_le_of_forall_subset_tdMin_le fun C₀ hsub hC₀ ↦ ?_
  obtain ⟨c, hc₀, hmin⟩ := exists_minimal_of_isPreferenceRel hr hsub hC₀
  obtain ⟨D, hD, hcard⟩ := exists_isPrefTeachingSet_card_eq_tdPrefConcept C r c
  have hts : IsTeachingSet C₀ c D := fun c' hc' hne ↦ hD c' (hsub hc') hne (hmin c' hc')
  calc tdMin C₀ ≤ tdConcept C₀ c := tdMin_le_tdConcept hc₀
    _ ≤ D.card := tdConcept_le_card hts
    _ = tdPrefConcept C r c := hcard
    _ ≤ tdPref C r := le_tdPref (hsub hc₀)

/-- Direction $\mathrm{PBTD}(\mathcal{C}) \le \mathrm{RTD}(\mathcal{C})$ of the GRSZ equivalence
(`main.tex:423-424`). -/
theorem pbtd_le_rtd (C : Finset (Finset X)) : pbtd C ≤ rtd C := by
  classical
  suffices h : ∃ (T : Finset X → Finset X) (r : Finset X → Finset X → Prop),
      IsPBTeacher C T r ∧ teacherOrder C T ≤ rtd C by
    obtain ⟨T, r, hT, hord⟩ := h
    exact (pbtd_le_teacherOrder hT).trans hord
  induction hn : C.card using Nat.strong_induction_on generalizing C with
  | ind n ih =>
    rcases C.eq_empty_or_nonempty with rfl | hC
    · refine ⟨fun _ ↦ ∅, fun _ _ ↦ False, ⟨isPreferenceRel_empty_rel ∅, by simp⟩,
        teacherOrder_le_iff.2 (by simp)⟩
    · let Cmin := easiestConcepts C
      let Crem := C \ Cmin
      have hlt : Crem.card < n := hn ▸ card_sdiff_easiestConcepts_lt hC
      obtain ⟨T', r', hT', hord'⟩ := ih Crem.card hlt Crem rfl
      have hts_min : ∀ c ∈ Cmin, ∃ D : Finset X, IsTeachingSet C c D ∧ D.card = tdMin C := by
        intro c hc
        obtain ⟨D, hD, hcard⟩ := exists_isTeachingSet_card_eq_tdConcept C c
        exact ⟨D, hD, hcard.trans (mem_easiestConcepts.1 hc).2⟩
      choose Dmin hDmin_ts hDmin_card using hts_min
      let T : Finset X → Finset X := fun c ↦ if h : c ∈ Cmin then Dmin c h else T' c
      let r : Finset X → Finset X → Prop := fun a b ↦
        (a ∈ Cmin ∧ b ∈ Crem) ∨ (a ∈ Crem ∧ b ∈ Crem ∧ r' a b)
      have hdisj : ∀ c, ¬ (c ∈ Cmin ∧ c ∈ Crem) := fun c ⟨h1, h2⟩ ↦ (Finset.mem_sdiff.1 h2).2 h1
      have hr : IsPreferenceRel C r := by
        refine ⟨fun c _ hrc ↦ ?_, fun a _ b _ c _ hab hbc ↦ ?_⟩
        · rcases hrc with h1 | ⟨hc, _, hrr⟩
          · exact hdisj c h1
          · exact hT'.1.1 c hc hrr
        · rcases hab with ⟨ha, hb⟩ | ⟨ha, hb, hab'⟩
          · rcases hbc with ⟨hb', _⟩ | ⟨_, hc, _⟩
            · exact False.elim (hdisj b ⟨hb', hb⟩)
            · exact Or.inl ⟨ha, hc⟩
          · rcases hbc with ⟨hb', _⟩ | ⟨_, hc, hbc'⟩
            · exact False.elim (hdisj b ⟨hb', hb⟩)
            · exact Or.inr ⟨ha, hc, hT'.1.2 a ha b hb c hc hab' hbc'⟩
      have hpb : IsPBTeacher C T r := by
        refine ⟨hr, fun c hc ↦ ?_⟩
        by_cases hcm : c ∈ Cmin
        · simp only [T, hcm, ↓reduceDIte]
          exact fun c' hc' hne _ ↦ hDmin_ts c hcm c' hc' hne
        · have hcrem : c ∈ Crem := Finset.mem_sdiff.2 ⟨hc, hcm⟩
          simp only [T, hcm, ↓reduceDIte]
          intro c' hc' hne hnr
          by_cases hc'm : c' ∈ Cmin
          · exact False.elim (hnr (Or.inl ⟨hc'm, hcrem⟩))
          · have hc'rem : c' ∈ Crem := Finset.mem_sdiff.2 ⟨hc', hc'm⟩
            exact hT'.2 c hcrem c' hc'rem hne fun hr' ↦ hnr (Or.inr ⟨hc'rem, hcrem, hr'⟩)
      refine ⟨T, r, hpb, teacherOrder_le_iff.2 fun c hc ↦ ?_⟩
      rw [rtd_eq_of_nonempty hC]
      by_cases hcm : c ∈ Cmin
      · simp only [T, hcm, ↓reduceDIte, hDmin_card c hcm]
        split_ifs
        · exact le_rfl
        · exact le_max_left _ _
      · have hcrem : c ∈ Crem := Finset.mem_sdiff.2 ⟨hc, hcm⟩
        have hne_empty : C \ easiestConcepts C ≠ ∅ := Finset.Nonempty.ne_empty ⟨c, hcrem⟩
        simp only [T, hcm, ↓reduceDIte, hne_empty, ↓reduceIte]
        have hle : (T' c).card ≤ teacherOrder Crem T' := le_teacherOrder hcrem
        exact (hle.trans hord').trans (le_max_right _ _)

/-- Theorem (Gao-Ries-Simon-Zilles 2017, `main.tex:423-424`): on every finite concept class
$\mathcal{C}$, $\mathrm{RTD}(\mathcal{C}) = \mathrm{PBTD}(\mathcal{C})$. -/
theorem rtd_eq_pbtd (C : Finset (Finset X)) : rtd C = pbtd C :=
  le_antisymm (rtd_le_pbtd C) (pbtd_le_rtd C)

/-- Upper bound criterion for `rtd`: if `(T, r)` is a PB-teacher for `C`, then
$\mathrm{RTD}(\mathcal{C}) \le \mathrm{order}(T)$ (`main.tex:482-484`). -/
theorem rtd_le_teacherOrder {C : Finset (Finset X)} {T : Finset X → Finset X}
    {r : Finset X → Finset X → Prop} (hT : IsPBTeacher C T r) :
    rtd C ≤ teacherOrder C T := by
  rw [rtd_eq_pbtd]
  exact pbtd_le_teacherOrder hT

/-- Upper bound criterion for `rtd` directly from a pointwise bound `∀ c ∈ C, (T c).card ≤ d`. -/
theorem rtd_le_of_isPBTeacher {C : Finset (Finset X)} {T : Finset X → Finset X}
    {r : Finset X → Finset X → Prop} {d : ℕ} (hT : IsPBTeacher C T r)
    (hcard : ∀ c ∈ C, (T c).card ≤ d) : rtd C ≤ d :=
  (rtd_le_teacherOrder hT).trans (teacherOrder_le_iff.2 hcard)

/-- Shifted-powerset teaching lower bound (used in `ex:powerset-rtd`, `th:star-rtd`, and
`th:con-rtd`): if $\mathcal{C}_0 = \{A \cup S : S \subseteq B\}$ with $A \cap B = \emptyset$,
then $\mathrm{TD}_{\min}(\mathcal{C}_0) = |B|$. -/
theorem tdMin_shifted_powerset [DecidableEq X] {A B : Finset X} (hdisj : Disjoint A B) :
    tdMin (B.powerset.image (fun S ↦ A ∪ S)) = B.card := by
  let C₀ := B.powerset.image (fun S ↦ A ∪ S)
  have hne : C₀.Nonempty := ⟨A, Finset.mem_image.2 ⟨∅, Finset.empty_mem_powerset B, by simp⟩⟩
  apply le_antisymm
  · rw [tdMin_le_iff hne]
    refine ⟨A, Finset.mem_image.2 ⟨∅, Finset.empty_mem_powerset B, by simp⟩, ?_⟩
    refine tdConcept_le_card fun c' hc' hne' ↦ ?_
    rcases Finset.mem_image.1 hc' with ⟨S, hSB, rfl⟩
    have hS : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with rfl | hS
      · exact False.elim (hne' (by simp))
      · exact hS
    obtain ⟨x, hxS⟩ := hS
    have hxB : x ∈ B := Finset.mem_powerset.1 hSB hxS
    have hxA : x ∉ A := Finset.disjoint_right.1 hdisj hxB
    refine ⟨x, hxB, ?_⟩
    simp [hxA, hxS]
  · rw [le_tdMin_iff hne]
    intro c hc
    rw [le_tdConcept_iff]
    intro D hD
    rcases Finset.mem_image.1 hc with ⟨S, hSB, rfl⟩
    have hBD : B ⊆ D := by
      intro x hxB
      have hxA : x ∉ A := Finset.disjoint_right.1 hdisj hxB
      let S' := if x ∈ S then S.erase x else insert x S
      have hS'B : S' ⊆ B := by
        by_cases hxS : x ∈ S
        · simp only [S', hxS, ↓reduceIte]
          exact (Finset.erase_subset x S).trans (Finset.mem_powerset.1 hSB)
        · simp only [S', hxS, ↓reduceIte]
          exact Finset.insert_subset hxB (Finset.mem_powerset.1 hSB)
      have hmem : A ∪ S' ∈ C₀ := Finset.mem_image.2 ⟨S', Finset.mem_powerset.2 hS'B, rfl⟩
      have hne' : A ∪ S' ≠ A ∪ S := by
        intro heq
        have hiff : x ∈ A ∪ S' ↔ x ∈ A ∪ S := by rw [heq]
        by_cases hxS : x ∈ S
        · simp [S', hxS, hxA] at hiff
        · simp [S', hxS, hxA] at hiff
      obtain ⟨y, hyD, hdiff⟩ := hD (A ∪ S') hmem hne'
      have hyx : y = x := by
        by_contra hyne
        apply hdiff
        apply propext
        by_cases hxS : x ∈ S
        · simp [S', hxS, Finset.mem_erase, hyne]
        · simp [S', hxS, Finset.mem_insert, hyne]
      exact hyx ▸ hyD
    exact Finset.card_le_card hBD

/-- Example `ex:powerset-rtd` (`main.tex:427-431`): $\mathrm{TD}_{\min}(2^{\mathcal{X}}) =
|\mathcal{X}|$. -/
theorem tdMin_univ [Fintype X] :
    tdMin (Finset.univ : Finset (Finset X)) = Fintype.card X := by
  classical
  have heq : (Finset.univ : Finset (Finset X)) =
      (Finset.univ : Finset X).powerset.image (fun S ↦ ∅ ∪ S) := by
    ext S
    simp
  rw [heq, tdMin_shifted_powerset (Finset.disjoint_empty_left _), Finset.card_univ]

/-- Example `ex:powerset-rtd` (`main.tex:427-431`): $\mathrm{RTD}(2^{\mathcal{X}}) =
|\mathcal{X}|$. -/
theorem rtd_univ [Fintype X] :
    rtd (Finset.univ : Finset (Finset X)) = Fintype.card X := by
  apply le_antisymm
  · refine rtd_le_of_isPBTeacher (T := fun _ ↦ Finset.univ) (r := fun _ _ ↦ False) ?_ ?_
    · exact ⟨isPreferenceRel_empty_rel _, fun c _ ↦ isPrefTeachingSet_univ _ _ c⟩
    · intro c _
      exact (Finset.card_univ).le
  · rw [← tdMin_univ]
    exact tdMin_le_rtd _

/-- Lower bound of Remark `rem:max-rtd` (`main.tex:436-444`):
$\max_i \mathrm{RTD}(\mathcal{C}_i) \le \mathrm{RTD}(\bigcup_i \mathcal{C}_i)$. -/
theorem sup_rtd_le_rtd_biUnion [DecidableEq X] {ι : Type*} (I : Finset ι)
    (C : ι → Finset (Finset X)) :
    I.sup (fun i ↦ rtd (C i)) ≤ rtd (I.biUnion C) :=
  Finset.sup_le fun _ hi ↦ rtd_mono (Finset.subset_biUnion_of_mem C hi)

/-- Upper bound of Remark `rem:max-rtd` (`main.tex:436-453`): for concept classes over pairwise
disjoint domains, $\mathrm{RTD}(\bigcup_i \mathcal{C}_i) \le 1 +
\max_i \mathrm{RTD}(\mathcal{C}_i)$. -/
theorem rtd_biUnion_le_sup_add_one [DecidableEq X] {ι : Type*} (I : Finset ι)
    (dom : ι → Finset X) (C : ι → Finset (Finset X))
    (hdisj : (I : Set ι).PairwiseDisjoint dom)
    (hdom : ∀ i ∈ I, ∀ c ∈ C i, c ⊆ dom i) :
    rtd (I.biUnion C) ≤ I.sup (fun i ↦ rtd (C i)) + 1 := by
  classical
  have hex : ∀ i ∈ I, ∃ (T : Finset X → Finset X) (r : Finset X → Finset X → Prop),
      IsPBTeacher (C i) T r ∧ ∀ c ∈ C i, (T c).card ≤ rtd (C i) := by
    intro i _
    obtain ⟨r, hr, htd⟩ := exists_isPreferenceRel_tdPref_eq_pbtd (C i)
    rw [← rtd_eq_pbtd] at htd
    have hD : ∀ c ∈ C i, ∃ D : Finset X, IsPrefTeachingSet (C i) r c D ∧
        D.card ≤ rtd (C i) := by
      intro c hc
      obtain ⟨D, hD, hcard⟩ := exists_isPrefTeachingSet_card_eq_tdPrefConcept (C i) r c
      have hle : tdPrefConcept (C i) r c ≤ rtd (C i) := htd ▸ le_tdPref hc
      exact ⟨D, hD, hcard.le.trans hle⟩
    choose D hD_ts hD_le using hD
    exact ⟨fun c ↦ if h : c ∈ C i then D c h else ∅, r,
      ⟨hr, fun c hc ↦ by simp only [hc, ↓reduceDIte]; exact hD_ts c hc⟩,
      fun c hc ↦ by simp only [hc, ↓reduceDIte]; exact hD_le c hc⟩
  choose Ti ri hTi hcard_i using hex
  let U := I.biUnion C
  have huniq : ∀ {i j} (hi : i ∈ I) (hj : j ∈ I) {c : Finset X},
      c.Nonempty → c ∈ C i → c ∈ C j → i = j := by
    intro i j hi hj c ⟨x, hx⟩ hci hcj
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj hi hj hne) (hdom i hi c hci hx) (hdom j hj c hcj hx)
  let r : Finset X → Finset X → Prop := fun a b ↦
    (a.Nonempty ∧ b = ∅) ∨
    (∃ i, ∃ hi : i ∈ I, a.Nonempty ∧ b.Nonempty ∧ a ∈ C i ∧ b ∈ C i ∧ ri i hi a b)
  have hr : IsPreferenceRel U r := by
    refine ⟨fun c _ hrc ↦ ?_, fun a _ b _ c _ hab hbc ↦ ?_⟩
    · rcases hrc with ⟨hne, rfl⟩ | ⟨i, hi, _, _, hc, _, hrr⟩
      · exact (Finset.not_nonempty_empty hne).elim
      · exact (hTi i hi).1.1 c hc hrr
    · rcases hab with ⟨ha, rfl⟩ | ⟨i, hi, ha, hb, hai, hbi, hab'⟩
      · rcases hbc with ⟨hb, _⟩ | ⟨_, _, hb, _, _, _, _⟩
        · exact (Finset.not_nonempty_empty hb).elim
        · exact (Finset.not_nonempty_empty hb).elim
      · rcases hbc with ⟨_, rfl⟩ | ⟨j, hj, _, hc, hbj, hcj, hbc'⟩
        · exact Or.inl ⟨ha, rfl⟩
        · have hij : i = j := huniq hi hj hb hbi hbj
          subst hij
          exact Or.inr ⟨i, hi, ha, hc, hai, hcj, (hTi i hi).1.2 a hai b hbi c hcj hab' hbc'⟩
  have hmem_idx : ∀ c, c ∈ U → c.Nonempty → ∃ i ∈ I, c ∈ C i := fun c hc _ ↦
    Finset.mem_biUnion.1 hc
  let T : Finset X → Finset X := fun c ↦
    if h : c ∈ U ∧ c.Nonempty then
      let i := (hmem_idx c h.1 h.2).choose
      let hi := (hmem_idx c h.1 h.2).choose_spec.1
      insert h.2.choose (Ti i hi c)
    else ∅
  have hpb : IsPBTeacher U T r := by
    refine ⟨hr, fun c hc c' hc' hne hnr ↦ ?_⟩
    rcases c.eq_empty_or_nonempty with rfl | hcne
    · rcases c'.eq_empty_or_nonempty with rfl | hc'ne
      · exact (hne rfl).elim
      · exact False.elim (hnr (Or.inl ⟨hc'ne, rfl⟩))
    · have hcond : c ∈ U ∧ c.Nonempty := ⟨hc, hcne⟩
      set i := (hmem_idx c hc hcne).choose
      have hi : i ∈ I := (hmem_idx c hc hcne).choose_spec.1
      have hci : c ∈ C i := (hmem_idx c hc hcne).choose_spec.2
      have hTc : T c = insert hcne.choose (Ti i hi c) := by
        simp only [T, hcond]
        rfl
      rw [hTc]
      set x₀ := hcne.choose
      have hx₀ : x₀ ∈ c := hcne.choose_spec
      rcases c'.eq_empty_or_nonempty with rfl | hc'ne
      · refine ⟨x₀, Finset.mem_insert_self _ _, ?_⟩
        simp [hx₀]
      · rcases Finset.mem_biUnion.1 hc' with ⟨j, hj, hc'j⟩
        by_cases hij : j = i
        · subst hij
          have hnr' : ¬ ri i hi c' c := fun hri ↦
            hnr (Or.inr ⟨i, hi, hc'ne, hcne, hc'j, hci, hri⟩)
          obtain ⟨x, hx, hdiff⟩ := (hTi i hi).2 c hci c' hc'j hne hnr'
          exact ⟨x, Finset.mem_insert_of_mem hx, hdiff⟩
        · have hx₀_not : x₀ ∉ c' := fun hx₀' ↦
            Finset.disjoint_left.1 (hdisj hi hj (Ne.symm hij))
              (hdom i hi c hci hx₀) (hdom j hj c' hc'j hx₀')
          refine ⟨x₀, Finset.mem_insert_self _ _, ?_⟩
          simp [hx₀, hx₀_not]
  refine rtd_le_of_isPBTeacher hpb fun c hc ↦ ?_
  by_cases hcne : c.Nonempty
  · have hcond : c ∈ U ∧ c.Nonempty := ⟨hc, hcne⟩
    set i := (hmem_idx c hc hcne).choose
    have hi : i ∈ I := (hmem_idx c hc hcne).choose_spec.1
    have hci : c ∈ C i := (hmem_idx c hc hcne).choose_spec.2
    have hTc : T c = insert hcne.choose (Ti i hi c) := by
      simp only [T, hcond]
      rfl
    rw [hTc]
    have h1 : (insert hcne.choose (Ti i hi c)).card ≤ (Ti i hi c).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (Ti i hi c).card ≤ I.sup (fun j ↦ rtd (C j)) :=
      (hcard_i i hi c hci).trans (Finset.le_sup (f := fun j ↦ rtd (C j)) hi)
    omega
  · have hcond : ¬ (c ∈ U ∧ c.Nonempty) := fun h ↦ hcne h.2
    have hTc : T c = ∅ := by simp only [T, hcond, ↓reduceDIte]
    rw [hTc, Finset.card_empty]
    exact Nat.zero_le _

end RTDEquivalences

section SauerRTD

variable {X : Type*}

/-- Multilinear indicator function $g_S(C) = \mathbf{1}_{S \subseteq C}$ over $\mathbb{Q}$. -/
private noncomputable def subsetIndicator (S : Finset X) (c : Finset X) : ℚ := by
  classical
  exact if S ⊆ c then 1 else 0

/-- Characteristic polynomial of `(c, D)` evaluated at `c'`: $\prod_{x \in D}
(\mathbf{1}_{x \in c'} \text{ if } x \in c \text{ else } 1 - \mathbf{1}_{x \in c'})$. -/
private noncomputable def teachIndicator (c D : Finset X) (c' : Finset X) : ℚ := by
  classical
  exact ∏ x ∈ D, if x ∈ c then (if x ∈ c' then (1 : ℚ) else 0)
    else (if x ∈ c' then 0 else 1)

private theorem teachIndicator_self (c D : Finset X) : teachIndicator c D c = 1 := by
  classical
  unfold teachIndicator
  refine Finset.prod_eq_one fun x _ ↦ ?_
  by_cases hx : x ∈ c <;> simp [hx]

private theorem teachIndicator_eq_zero_of_diff {c D c' : Finset X}
    (h : ∃ x ∈ D, (x ∈ c) ≠ (x ∈ c')) : teachIndicator c D c' = 0 := by
  classical
  obtain ⟨x, hxD, hdiff⟩ := h
  unfold teachIndicator
  refine Finset.prod_eq_zero hxD ?_
  by_cases hxc : x ∈ c <;> by_cases hxc' : x ∈ c'
  · exact False.elim (hdiff (propext ⟨fun _ ↦ hxc', fun _ ↦ hxc⟩))
  · simp [hxc, hxc']
  · simp [hxc, hxc']
  · exact False.elim (hdiff (propext ⟨fun h ↦ (hxc h).elim, fun h ↦ (hxc' h).elim⟩))

/-- Every teaching indicator `teachIndicator c D` lies in the $\mathbb{Q}$-span of the monomial
indicators `subsetIndicator S` with `S ⊆ D`. -/
private theorem teachIndicator_mem_span (c D : Finset X) :
    (fun c' : Finset X ↦ teachIndicator c D c') ∈
      Submodule.span ℚ {f : Finset X → ℚ | ∃ S : Finset X, S ⊆ D ∧ f = subsetIndicator S} := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine Submodule.subset_span ⟨∅, Finset.Subset.refl ∅, ?_⟩
    ext c'
    simp [teachIndicator, subsetIndicator]
  | @insert a s ha ih =>
    have hmul : ∀ (g : Finset X → ℚ),
        g ∈ Submodule.span ℚ
          {f : Finset X → ℚ | ∃ S : Finset X, S ⊆ s ∧ f = subsetIndicator S} →
        (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
          else (if a ∈ c' then 0 else 1)) * g c') ∈
        Submodule.span ℚ
          {f : Finset X → ℚ | ∃ S : Finset X, S ⊆ insert a s ∧ f = subsetIndicator S} := by
      intro g hg
      refine Submodule.span_induction (p := fun g _ ↦
        (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
          else (if a ∈ c' then 0 else 1)) * g c') ∈
        Submodule.span ℚ
          {f : Finset X → ℚ | ∃ S : Finset X, S ⊆ insert a s ∧ f = subsetIndicator S})
        ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨S, hSs, rfl⟩
        by_cases hac : a ∈ c
        · have heq : (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
              else (if a ∈ c' then 0 else 1)) * subsetIndicator S c') =
              subsetIndicator (insert a S) := by
            ext c'
            simp only [hac, ↓reduceIte, subsetIndicator, Finset.insert_subset_iff]
            by_cases ha' : a ∈ c' <;> by_cases hS' : S ⊆ c' <;> simp [ha', hS']
          rw [heq]
          exact Submodule.subset_span ⟨insert a S, Finset.insert_subset_insert a hSs, rfl⟩
        · have heq : (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
              else (if a ∈ c' then 0 else 1)) * subsetIndicator S c') =
              subsetIndicator S - subsetIndicator (insert a S) := by
            ext c'
            simp only [hac, ↓reduceIte, Pi.sub_apply, subsetIndicator, Finset.insert_subset_iff]
            by_cases ha' : a ∈ c' <;> by_cases hS' : S ⊆ c' <;> simp [ha', hS']
          rw [heq]
          exact Submodule.sub_mem _
            (Submodule.subset_span ⟨S, hSs.trans (Finset.subset_insert a s), rfl⟩)
            (Submodule.subset_span ⟨insert a S, Finset.insert_subset_insert a hSs, rfl⟩)
      · have hzero : (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
            else (if a ∈ c' then 0 else 1)) * (0 : Finset X → ℚ) c') = 0 := by
          ext c'; simp
        rw [hzero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        have hadd : (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
            else (if a ∈ c' then 0 else 1)) * (x + y) c') =
            (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
              else (if a ∈ c' then 0 else 1)) * x c') +
            (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
              else (if a ∈ c' then 0 else 1)) * y c') := by
          ext c'; simp [mul_add]
        rw [hadd]
        exact Submodule.add_mem _ hx hy
      · intro q x _ hx
        have hsmul : (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
            else (if a ∈ c' then 0 else 1)) * (q • x) c') =
            q • (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
              else (if a ∈ c' then 0 else 1)) * x c') := by
          ext c'; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsmul]
        exact Submodule.smul_mem _ q hx
    have hprod : (fun c' ↦ teachIndicator c (insert a s) c') =
        (fun c' ↦ (if a ∈ c then (if a ∈ c' then (1 : ℚ) else 0)
          else (if a ∈ c' then 0 else 1)) * teachIndicator c s c') := by
      ext c'
      simp [teachIndicator, Finset.prod_insert ha]
    rw [hprod]
    exact hmul _ ih

/-- Remark `rem:sauer-rtd` (`main.tex:458-461`, Samei-Semukhin-Yang-Zilles 2014):
$|\mathcal{C}| \le \sum_{i=0}^{\mathrm{RTD}(\mathcal{C})} \binom{|\mathcal{X}|}{i}$. -/
theorem card_le_sum_choose_rtd [Fintype X] (C : Finset (Finset X)) :
    C.card ≤ ∑ i ∈ Finset.Iic (rtd C), (Fintype.card X).choose i := by
  classical
  set d := rtd C
  obtain ⟨r, hr, htd⟩ := exists_isPreferenceRel_tdPref_eq_pbtd C
  rw [← rtd_eq_pbtd] at htd
  have hD : ∀ c ∈ C, ∃ D : Finset X, IsPrefTeachingSet C r c D ∧ D.card ≤ d := by
    intro c hc
    obtain ⟨D, hD, hcard⟩ := exists_isPrefTeachingSet_card_eq_tdPrefConcept C r c
    have hle : tdPrefConcept C r c ≤ d := (le_tdPref hc).trans htd.le
    exact ⟨D, hD, hcard.le.trans hle⟩
  choose T hT_ts hT_card using hD
  let lowSets : Finset (Finset X) := Finset.univ.filter (fun S : Finset X ↦ S.card ≤ d)
  let gens : Finset (Finset X → ℚ) := lowSets.image subsetIndicator
  let W : Submodule ℚ (Finset X → ℚ) := Submodule.span ℚ (gens : Set (Finset X → ℚ))
  have hmemW : ∀ c : C, (fun c' ↦ teachIndicator c.1 (T c.1 c.2) c') ∈ W := by
    intro c
    have hsub : {f : Finset X → ℚ | ∃ S : Finset X, S ⊆ T c.1 c.2 ∧ f = subsetIndicator S} ⊆
        (gens : Set (Finset X → ℚ)) := by
      rintro f ⟨S, hST, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨S,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.card_le_card hST).trans (hT_card c.1 c.2)⟩,
        rfl⟩)
    exact Submodule.span_mono hsub (teachIndicator_mem_span c.1 (T c.1 c.2))
  let b : C → W := fun c ↦ ⟨fun c' ↦ teachIndicator c.1 (T c.1 c.2) c', hmemW c⟩
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    by_contra hne
    have hsupp_ne : (Finset.univ.filter fun c : C ↦ coeff c ≠ 0).Nonempty := by
      rcases not_forall.1 hne with ⟨c, hc⟩
      exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩⟩
    let C₀ : Finset (Finset X) :=
      (Finset.univ.filter fun c : C ↦ coeff c ≠ 0).image Subtype.val
    have hC₀_sub : C₀ ⊆ C := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨c, _, rfl⟩
      exact c.2
    have hC₀_ne : C₀.Nonempty := hsupp_ne.image _
    have hr_op : IsPreferenceRel C (fun a b ↦ r b a) :=
      ⟨hr.1, fun a ha b hb c hc hab hbc ↦ hr.2 c hc b hb a ha hbc hab⟩
    obtain ⟨x₀, hx₀C₀, hmax⟩ := exists_minimal_of_isPreferenceRel hr_op hC₀_sub hC₀_ne
    have hx₀C : x₀ ∈ C := hC₀_sub hx₀C₀
    let c₀ : C := ⟨x₀, hx₀C⟩
    have hc₀_ne : coeff c₀ ≠ 0 := by
      rcases Finset.mem_image.1 hx₀C₀ with ⟨c, hc, hval⟩
      have hcc₀ : c = c₀ := Subtype.ext hval
      rw [← hcc₀]
      exact (Finset.mem_filter.1 hc).2
    have heval : ∑ c : C, coeff c * teachIndicator c.1 (T c.1 c.2) x₀ = 0 := by
      have h0 := congrFun (congrArg Subtype.val hsum) x₀
      simpa [b, Submodule.coe_sum, Submodule.coe_smul_of_tower] using h0
    have hterm : ∀ c : C, c ≠ c₀ → coeff c * teachIndicator c.1 (T c.1 c.2) x₀ = 0 := by
      intro c hcc₀
      by_cases hcz : coeff c = 0
      · simp [hcz]
      · have hcC₀ : c.1 ∈ C₀ :=
          Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcz⟩, rfl⟩
        have hnr : ¬ r x₀ c.1 := hmax c.1 hcC₀
        have hne_val : x₀ ≠ c.1 := fun h ↦ hcc₀ (Subtype.ext h.symm)
        have hzero := teachIndicator_eq_zero_of_diff (hT_ts c.1 c.2 x₀ hx₀C hne_val hnr)
        rw [hzero, mul_zero]
    rw [Finset.sum_eq_single c₀ (fun c _ hne' ↦ hterm c hne')
      (fun h ↦ (h (Finset.mem_univ _)).elim)] at heval
    have hself : teachIndicator c₀.1 (T c₀.1 c₀.2) x₀ = 1 := teachIndicator_self x₀ _
    rw [hself, mul_one] at heval
    exact hc₀_ne heval
  have _ : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ gens.finite_toSet
  have h1 : Fintype.card C ≤ Module.finrank ℚ W := hli.fintype_card_le_finrank
  have h2 : Module.finrank ℚ W ≤ gens.card := by
    have hle := finrank_span_le_card (R := ℚ) (s := (gens : Set (Finset X → ℚ)))
    simpa [W] using hle
  have h3 : gens.card ≤ lowSets.card := Finset.card_image_le
  have h4 : lowSets.card = ∑ i ∈ Finset.Iic d, (Fintype.card X).choose i := by
    have hdecomp : lowSets = (Finset.Iic d).biUnion
        (fun i ↦ (Finset.univ : Finset X).powersetCard i) := by
      ext S
      simp [lowSets, Finset.mem_biUnion, Finset.mem_Iic, Finset.mem_powersetCard]
    rw [hdecomp, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ]
    · intro i _ j _ hij
      exact Finset.disjoint_left.2 fun S hSi hSj ↦
        hij ((Finset.mem_powersetCard.1 hSi).2.symm.trans (Finset.mem_powersetCard.1 hSj).2)
  have hcardC : Fintype.card C = C.card := Fintype.card_coe C
  omega

/-- Eq. (`eq:sauer-rtd`, `main.tex:466`): contrapositive RTD lower bound weapon
$|\mathcal{C}| > \sum_{i=0}^d \binom{|\mathcal{X}|}{i} \implies \mathrm{RTD}(\mathcal{C}) > d$. -/
theorem lt_rtd_of_sum_choose_lt_card [Fintype X] {C : Finset (Finset X)} {d : ℕ}
    (h : ∑ i ∈ Finset.Iic d, (Fintype.card X).choose i < C.card) :
    d < rtd C := by
  by_contra hle
  push Not at hle
  have hmono : ∑ i ∈ Finset.Iic (rtd C), (Fintype.card X).choose i ≤
      ∑ i ∈ Finset.Iic d, (Fintype.card X).choose i :=
    Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.2 hle)
  exact (not_lt_of_ge ((card_le_sum_choose_rtd C).trans hmono)) h

end SauerRTD

end Papers.arxiv_2502_09453
