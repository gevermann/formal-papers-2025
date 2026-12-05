module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Khaitovich and Aybüke Özgün,
   "Hyperintensional Intention", arXiv:2511.22371 (v1), https://arxiv.org/abs/2511.22371
   (EPTCS 437, 2025, pp. 48–64, doi:10.4204/EPTCS.437.8). Original paper copyright (c) 2025
   Khaitovich & Özgün, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22371.ClosurePrinciples
public import Papers.arxiv_2511_22371.PartitionBridge

/-!
# Example 3: The Train Ticket Clerk and Hyperintensional Resolution

Formalizes Example 3 (`\label{exmpl:focused_clerk}`, Section 3, `main.tex` lines 333–342) of
Daniil Khaitovich and Aybüke Özgün, *"Hyperintensional Intention"* (`arXiv:2511.22371v1`,
EPTCS 437, 2025, pp. 48–64), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Partition-level train-clerk overgeneration** (`trainClerk_subjectMatter_eq`,
  `trainClerk_subjectMatter_eq_inf`, `trainClerk_intends_platform_and_time`,
  `trainClerk_fin2_fin25_witness`): when every train service proposition $r^i_j$ is extensionally
  equivalent to $p_i \land t_j$ and platform tickets cover the same worlds as departure-time
  tickets, the service-choice partition $\Pi = sm(\bigvee_{i,j} r^i_j)$ coincides with
  $sm(\bigvee_{i,j} (p_i \land t_j)) = \Pi_{\mathrm{platform}} \sqcap \Pi_{\mathrm{time}}$,
  forcing a question-sensitive clerk who intends $r^{i_0}_{j_0}$ to intend $p_{i_0}$ and
  $t_{j_0}$ as well.
* **Formula-level and syntactic disjunction overgeneration**
  (`trainClerk_disjList_subjectMatter_eq`,
  `trainClerk_cpl_questionSensitiveIntends_platform_and_time`,
  `trainClerk_cpl_disjList_questionSensitiveIntends_platform_and_time`): syntactic disjunctions
  `CPLFormula.disjList` over all train services and over all platform–time conjunctions yield the
  exact same subject-matter partition and the same unintended platform/time intentions.
* **Hyperintensional resolution under problem-sensitive semantics**
  (`trainClerk_problemSensitive_intends_service_not_platform_or_time`,
  `trainClerk_fin2_fin25_problemSensitive_witness`): in problem-sensitive models where the
  clerk's decision problem is solved by $r^{i_0}_{j_0}$ without being solved by $p_{i_0}$ or
  $t_{j_0}$, the clerk intends $r^{i_0}_{j_0}$ and foresees $\boxplus(r^{i_0}_{j_0}
  \leftrightarrow p_{i_0} \land t_{j_0})$ while intending neither $p_{i_0}$, nor $t_{j_0}$, nor
  $p_{i_0} \land t_{j_0}$.
-/

public section

namespace Papers.arxiv_2511_22371

open Function

/-! ### Partition-Level Train-Clerk Overgeneration (Example 3, Section 3) -/

section PartitionTrainClerk

private lemma finsetSubjectMatter_prod_inf {W Plat Hr : Type*}
    [Fintype Plat] [Fintype Hr] [Nonempty Plat] [Nonempty Hr]
    (f : Plat → DecisionPartition W) (g : Hr → DecisionPartition W) :
    finsetSubjectMatter (Finset.univ : Finset (Plat × Hr)) (fun ij ↦ f ij.1 ⊓ g ij.2) =
      finsetSubjectMatter (Finset.univ : Finset Plat) f ⊓
        finsetSubjectMatter (Finset.univ : Finset Hr) g := by
  apply le_antisymm
  · refine le_inf ?_ ?_
    · rw [finsetSubjectMatter_def, finsetSubjectMatter_def, Finset.le_inf_iff]
      intro i _
      obtain ⟨j₀⟩ := ‹Nonempty Hr›
      exact (Finset.inf_le (Finset.mem_univ (i, j₀))).trans inf_le_left
    · rw [finsetSubjectMatter_def, finsetSubjectMatter_def, Finset.le_inf_iff]
      intro j _
      obtain ⟨i₀⟩ := ‹Nonempty Plat›
      exact (Finset.inf_le (Finset.mem_univ (i₀, j))).trans inf_le_right
  · simp only [finsetSubjectMatter_def, Finset.le_inf_iff]
    rintro ⟨i, j⟩ _
    exact inf_le_inf (Finset.inf_le (Finset.mem_univ i)) (Finset.inf_le (Finset.mem_univ j))

/-- **Partition-level train-clerk subject-matter identity**: whenever each train service
proposition `R i j` equals `P i ∩ T j` and the union of all platform propositions coincides with
the union of all departure-hour propositions, the service-partition subject matter equals the
conjunctive platform–time subject matter. -/
theorem trainClerk_subjectMatter_eq {W Plat Hr : Type*} [Fintype Plat] [Fintype Hr]
    {P : Plat → Set W} {T : Hr → Set W} {R : Plat → Hr → Set W}
    (hR : ∀ i j, R i j = P i ∩ T j)
    (hPT : (⋃ i, P i) = (⋃ j, T j)) :
    finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (R ij.1 ij.2)) =
      finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (P ij.1) ⊓ propSubjectMatter (T ij.2)) := by
  let fR : Plat × Hr → DecisionPartition W := fun ij ↦ propSubjectMatter (R ij.1 ij.2)
  let fPT : Plat × Hr → DecisionPartition W :=
    fun ij ↦ propSubjectMatter (P ij.1) ⊓ propSubjectMatter (T ij.2)
  apply ExtensionalParthood.antisymm
  · rw [extensionalParthood_finsetSubjectMatter_iff]
    rintro ⟨i, j⟩ _
    refine ExtensionalParthood.trans ?_
      (extensionalParthood_finsetSubjectMatter_of_mem fPT (Finset.mem_univ (i, j)))
    rw [extensionalParthood_propSubjectMatter_iff, hR i j]
    exact (isPartialSolution_self_propSubjectMatter (P i)).inter_inf
      (isPartialSolution_self_propSubjectMatter (T j))
  · have hP_eq (i : Plat) : P i = ⋃ j : Hr, R i j := by
      ext w
      simp only [Set.mem_iUnion, hR]
      refine ⟨fun hwP ↦ ?_, fun ⟨_, hwP, _⟩ ↦ hwP⟩
      have hwU : w ∈ ⋃ j : Hr, T j := hPT ▸ Set.mem_iUnion.mpr ⟨i, hwP⟩
      obtain ⟨j, hwT⟩ := Set.mem_iUnion.mp hwU
      exact ⟨j, hwP, hwT⟩
    have hT_eq (j : Hr) : T j = ⋃ i : Plat, R i j := by
      ext w
      simp only [Set.mem_iUnion, hR]
      refine ⟨fun hwT ↦ ?_, fun ⟨_, _, hwT⟩ ↦ hwT⟩
      have hwU : w ∈ ⋃ i : Plat, P i := hPT.symm ▸ Set.mem_iUnion.mpr ⟨j, hwT⟩
      obtain ⟨i, hwP⟩ := Set.mem_iUnion.mp hwU
      exact ⟨i, hwP, hwT⟩
    have hR_ps (i : Plat) (j : Hr) : IsPartialSolution (finsetSubjectMatter Finset.univ fR) (R i j)
      :=
      extensionalParthood_propSubjectMatter_iff.mp
        (extensionalParthood_finsetSubjectMatter_of_mem fR (Finset.mem_univ (i, j)))
    rw [extensionalParthood_finsetSubjectMatter_iff]
    rintro ⟨i, j⟩ _
    rw [extensionalParthood_inf_iff, extensionalParthood_propSubjectMatter_iff,
      extensionalParthood_propSubjectMatter_iff, hP_eq i, hT_eq j]
    exact ⟨IsPartialSolution.iUnion fun j' ↦ hR_ps i j',
      IsPartialSolution.iUnion fun i' ↦ hR_ps i' j⟩

/-- **Product-partition collapse**: for nonempty platform and hour index sets, the train-service
subject-matter partition equals the meet of the platform subject-matter partition and the
departure-time subject-matter partition. -/
theorem trainClerk_subjectMatter_eq_inf {W Plat Hr : Type*}
    [Fintype Plat] [Fintype Hr] [Nonempty Plat] [Nonempty Hr]
    {P : Plat → Set W} {T : Hr → Set W} {R : Plat → Hr → Set W}
    (hR : ∀ i j, R i j = P i ∩ T j)
    (hPT : (⋃ i, P i) = (⋃ j, T j)) :
    finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (R ij.1 ij.2)) =
      finsetSubjectMatter (Finset.univ : Finset Plat) (fun i ↦ propSubjectMatter (P i)) ⊓
        finsetSubjectMatter (Finset.univ : Finset Hr) (fun j ↦ propSubjectMatter (T j)) := by
  rw [trainClerk_subjectMatter_eq hR hPT,
    finsetSubjectMatter_prod_inf (fun i ↦ propSubjectMatter (P i))
      (fun j ↦ propSubjectMatter (T j))]

/-- **Partition-level train-clerk overgeneration**: under Beddor–Goldstein question-sensitive
intention with respect to the ticket-pile partition `D`, intending the train service `R i₀ j₀`
forces the clerk to intend both the departure platform `P i₀` and the departure time `T j₀`. -/
theorem trainClerk_intends_platform_and_time {W Plat Hr : Type*} [Fintype Plat] [Fintype Hr]
    {Con : Set W} {P : Plat → Set W} {T : Hr → Set W} {R : Plat → Hr → Set W}
    (hR : ∀ i j, R i j = P i ∩ T j)
    (hPT : (⋃ i, P i) = (⋃ j, T j))
    (i₀ : Plat) (j₀ : Hr)
    (hint : QuestionSensitiveIntends Con
      (finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (R ij.1 ij.2)))
      (R i₀ j₀) (propSubjectMatter (R i₀ j₀))) :
    QuestionSensitiveIntends Con
      (finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (R ij.1 ij.2)))
      (P i₀) (propSubjectMatter (P i₀)) ∧
    QuestionSensitiveIntends Con
      (finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (R ij.1 ij.2)))
      (T j₀) (propSubjectMatter (T j₀)) := by
  have hConR : Con ⊆ P i₀ ∩ T j₀ := hR i₀ j₀ ▸ (questionSensitiveIntends_iff.mp hint).1
  let fPT : Plat × Hr → DecisionPartition W :=
    fun ij ↦ propSubjectMatter (P ij.1) ⊓ propSubjectMatter (T ij.2)
  have hsm_mem : ExtensionalParthood
      (propSubjectMatter (P i₀) ⊓ propSubjectMatter (T j₀))
      (finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (R ij.1 ij.2))) := by
    rw [trainClerk_subjectMatter_eq hR hPT]
    exact extensionalParthood_finsetSubjectMatter_of_mem fPT (Finset.mem_univ (i₀, j₀))
  obtain ⟨hsmP, hsmT⟩ := extensionalParthood_inf_iff.mp hsm_mem
  exact ⟨questionSensitiveIntends_iff.mpr ⟨hConR.trans Set.inter_subset_left, hsmP⟩,
    questionSensitiveIntends_iff.mpr ⟨hConR.trans Set.inter_subset_right, hsmT⟩⟩

end PartitionTrainClerk

/-! ### Formula-Level & Syntactic Disjunction Overgeneration -/

section FormulaTrainClerk

private lemma finsetSubjectMatter_toFinset_map {α β W : Type*} [DecidableEq α] [DecidableEq β]
    (L : List α) (f : α → β) (g : β → DecisionPartition W) :
    finsetSubjectMatter (L.map f).toFinset g =
      finsetSubjectMatter L.toFinset (fun a ↦ g (f a)) := by
  have hset : (L.map f).toFinset = L.toFinset.image f := by
    ext b
    simp
  rw [hset, finsetSubjectMatter_def, Finset.inf_image]
  rfl

private lemma subjectMatter_disjList_rAtom_eq {Atom W Plat Hr : Type*}
    [DecidableEq Plat] [DecidableEq Hr]
    (V : Atom → Set W) (rAtom : Plat → Hr → Atom) (L : List (Plat × Hr)) :
    (CPLFormula.disjList (L.map fun ij ↦ CPLFormula.var (rAtom ij.1 ij.2))).subjectMatter V =
      finsetSubjectMatter L.toFinset (fun ij ↦ propSubjectMatter (V (rAtom ij.1 ij.2))) := by
  classical
  rw [CPLFormula.subjectMatter_disjList, finsetSubjectMatter_toFinset_map]
  rfl

private lemma subjectMatter_disjList_andAtom_eq {Atom W Plat Hr : Type*}
    [DecidableEq Plat] [DecidableEq Hr]
    (V : Atom → Set W) (pAtom : Plat → Atom) (tAtom : Hr → Atom) (L : List (Plat × Hr)) :
    (CPLFormula.disjList
        (L.map fun ij ↦
          (CPLFormula.var (pAtom ij.1)).and (CPLFormula.var (tAtom ij.2)))).subjectMatter V =
      finsetSubjectMatter L.toFinset
        (fun ij ↦ propSubjectMatter (V (pAtom ij.1)) ⊓ propSubjectMatter (V (tAtom ij.2))) := by
  classical
  rw [CPLFormula.subjectMatter_disjList, finsetSubjectMatter_toFinset_map]
  rfl

/-- **Syntactic disjunction subject-matter identity** (`main.tex` line 341):
$sm(\bigvee_{i,j} r^i_j) = sm(\bigvee_{i,j} (p_i \land t_j))$ for any list `L` enumerating all
`(i, j) : Plat × Hr`. -/
theorem trainClerk_disjList_subjectMatter_eq {Atom W Plat Hr : Type*}
    {V : Atom → Set W} {pAtom : Plat → Atom} {tAtom : Hr → Atom} {rAtom : Plat → Hr → Atom}
    (hR : ∀ i j, V (rAtom i j) = V (pAtom i) ∩ V (tAtom j))
    (hPT : (⋃ i, V (pAtom i)) = (⋃ j, V (tAtom j)))
    (L : List (Plat × Hr)) (hL : ∀ ij : Plat × Hr, ij ∈ L) :
    (CPLFormula.disjList (L.map fun ij ↦ CPLFormula.var (rAtom ij.1 ij.2))).subjectMatter V =
      (CPLFormula.disjList
        (L.map fun ij ↦
          (CPLFormula.var (pAtom ij.1)).and (CPLFormula.var (tAtom ij.2)))).subjectMatter V := by
  classical
  rw [subjectMatter_disjList_rAtom_eq, subjectMatter_disjList_andAtom_eq]
  let fR : Plat × Hr → DecisionPartition W := fun ij ↦ propSubjectMatter (V (rAtom ij.1 ij.2))
  let fPT : Plat × Hr → DecisionPartition W :=
    fun ij ↦ propSubjectMatter (V (pAtom ij.1)) ⊓ propSubjectMatter (V (tAtom ij.2))
  apply ExtensionalParthood.antisymm
  · rw [extensionalParthood_finsetSubjectMatter_iff]
    intro ij hij
    refine ExtensionalParthood.trans ?_ (extensionalParthood_finsetSubjectMatter_of_mem fPT hij)
    rw [extensionalParthood_propSubjectMatter_iff, hR ij.1 ij.2]
    exact (isPartialSolution_self_propSubjectMatter (V (pAtom ij.1))).inter_inf
      (isPartialSolution_self_propSubjectMatter (V (tAtom ij.2)))
  · have hP_eq (i : Plat) : V (pAtom i) = ⋃ j : Hr, V (rAtom i j) := by
      ext w
      simp only [Set.mem_iUnion, hR]
      refine ⟨fun hwP ↦ ?_, fun ⟨_, hwP, _⟩ ↦ hwP⟩
      have hwU : w ∈ ⋃ j : Hr, V (tAtom j) := hPT ▸ Set.mem_iUnion.mpr ⟨i, hwP⟩
      obtain ⟨j, hwT⟩ := Set.mem_iUnion.mp hwU
      exact ⟨j, hwP, hwT⟩
    have hT_eq (j : Hr) : V (tAtom j) = ⋃ i : Plat, V (rAtom i j) := by
      ext w
      simp only [Set.mem_iUnion, hR]
      refine ⟨fun hwT ↦ ?_, fun ⟨_, _, hwT⟩ ↦ hwT⟩
      have hwU : w ∈ ⋃ i : Plat, V (pAtom i) := hPT.symm ▸ Set.mem_iUnion.mpr ⟨j, hwT⟩
      obtain ⟨i, hwP⟩ := Set.mem_iUnion.mp hwU
      exact ⟨i, hwP, hwT⟩
    have hR_ps (i : Plat) (j : Hr) :
        IsPartialSolution (finsetSubjectMatter L.toFinset fR) (V (rAtom i j)) :=
      extensionalParthood_propSubjectMatter_iff.mp
        (extensionalParthood_finsetSubjectMatter_of_mem fR (List.mem_toFinset.mpr (hL (i, j))))
    rw [extensionalParthood_finsetSubjectMatter_iff]
    intro ij _
    rw [extensionalParthood_inf_iff, extensionalParthood_propSubjectMatter_iff,
      extensionalParthood_propSubjectMatter_iff, hP_eq ij.1, hT_eq ij.2]
    exact ⟨IsPartialSolution.iUnion fun j' ↦ hR_ps ij.1 j',
      IsPartialSolution.iUnion fun i' ↦ hR_ps i' ij.2⟩

/-- **Formula-level train-clerk overgeneration**: under `CPLFormula.QuestionSensitiveIntends`
with respect to the service-partition `D`, intending `.var (rAtom i₀ j₀)` forces the clerk to
intend both `.var (pAtom i₀)` and `.var (tAtom j₀)`. -/
theorem trainClerk_cpl_questionSensitiveIntends_platform_and_time {Atom W Plat Hr : Type*}
    [Fintype Plat] [Fintype Hr]
    {Con : Set W} {V : Atom → Set W}
    {pAtom : Plat → Atom} {tAtom : Hr → Atom} {rAtom : Plat → Hr → Atom}
    (hR : ∀ i j, V (rAtom i j) = V (pAtom i) ∩ V (tAtom j))
    (hPT : (⋃ i, V (pAtom i)) = (⋃ j, V (tAtom j)))
    (i₀ : Plat) (j₀ : Hr)
    (hint : (CPLFormula.var (rAtom i₀ j₀)).QuestionSensitiveIntends Con
      (finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (V (rAtom ij.1 ij.2)))) V) :
    (CPLFormula.var (pAtom i₀)).QuestionSensitiveIntends Con
      (finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (V (rAtom ij.1 ij.2)))) V ∧
    (CPLFormula.var (tAtom j₀)).QuestionSensitiveIntends Con
      (finsetSubjectMatter (Finset.univ : Finset (Plat × Hr))
        (fun ij ↦ propSubjectMatter (V (rAtom ij.1 ij.2)))) V :=
  trainClerk_intends_platform_and_time hR hPT i₀ j₀ hint

/-- **Syntactic-disjunction train-clerk overgeneration**: when the clerk's decision problem is
given directly by $\Pi = sm(\bigvee_{i,j} r^i_j)$, intending `.var (rAtom i₀ j₀)` forces the
clerk to intend both `.var (pAtom i₀)` and `.var (tAtom j₀)`. -/
theorem trainClerk_cpl_disjList_questionSensitiveIntends_platform_and_time
    {Atom W Plat Hr : Type*}
    {Con : Set W} {V : Atom → Set W}
    {pAtom : Plat → Atom} {tAtom : Hr → Atom} {rAtom : Plat → Hr → Atom}
    (hR : ∀ i j, V (rAtom i j) = V (pAtom i) ∩ V (tAtom j))
    (hPT : (⋃ i, V (pAtom i)) = (⋃ j, V (tAtom j)))
    (L : List (Plat × Hr)) (hL : ∀ ij : Plat × Hr, ij ∈ L)
    (i₀ : Plat) (j₀ : Hr)
    (hint : (CPLFormula.var (rAtom i₀ j₀)).QuestionSensitiveIntends Con
      ((CPLFormula.disjList
        (L.map fun ij ↦ CPLFormula.var (rAtom ij.1 ij.2))).subjectMatter V) V) :
    (CPLFormula.var (pAtom i₀)).QuestionSensitiveIntends Con
      ((CPLFormula.disjList
        (L.map fun ij ↦ CPLFormula.var (rAtom ij.1 ij.2))).subjectMatter V) V ∧
    (CPLFormula.var (tAtom j₀)).QuestionSensitiveIntends Con
      ((CPLFormula.disjList
        (L.map fun ij ↦ CPLFormula.var (rAtom ij.1 ij.2))).subjectMatter V) V := by
  classical
  have hConR : Con ⊆ V (pAtom i₀) ∩ V (tAtom j₀) :=
    hR i₀ j₀ ▸ (CPLFormula.questionSensitiveIntends_iff.mp hint).1
  let fPT : Plat × Hr → DecisionPartition W :=
    fun ij ↦ propSubjectMatter (V (pAtom ij.1)) ⊓ propSubjectMatter (V (tAtom ij.2))
  have hsm_mem : ExtensionalParthood
      (propSubjectMatter (V (pAtom i₀)) ⊓ propSubjectMatter (V (tAtom j₀)))
      ((CPLFormula.disjList
        (L.map fun ij ↦ CPLFormula.var (rAtom ij.1 ij.2))).subjectMatter V) := by
    rw [trainClerk_disjList_subjectMatter_eq hR hPT L hL, subjectMatter_disjList_andAtom_eq]
    exact extensionalParthood_finsetSubjectMatter_of_mem fPT
      (List.mem_toFinset.mpr (hL (i₀, j₀)))
  obtain ⟨hsmP, hsmT⟩ := extensionalParthood_inf_iff.mp hsm_mem
  exact ⟨CPLFormula.questionSensitiveIntends_iff.mpr ⟨hConR.trans Set.inter_subset_left, hsmP⟩,
    CPLFormula.questionSensitiveIntends_iff.mpr ⟨hConR.trans Set.inter_subset_right, hsmT⟩⟩

end FormulaTrainClerk

/-! ### Hyperintensional Resolution in Problem-Sensitive Semantics -/

section ProblemSensitiveTrainClerk

/-- **Hyperintensional resolution of Example 3**: in a problem-sensitive model where the clerk's
conative alternatives guarantee `rAtom i₀ j₀`, where `rAtom i₀ j₀` is extensionally equivalent
to `pAtom i₀ ∧ tAtom j₀` across all worlds, and where the clerk's current decision problem `f w`
is partially solved by `rAtom i₀ j₀` (`f w ∈ s (rAtom i₀ j₀)`) but not by `pAtom i₀` or
`tAtom j₀`, the clerk intends `rAtom i₀ j₀` and foresees
$\boxplus(r^{i_0}_{j_0} \leftrightarrow p_{i_0} \land t_{j_0})$, yet intends neither
`pAtom i₀`, nor `tAtom j₀`, nor `pAtom i₀ ∧ tAtom j₀`. -/
theorem trainClerk_problemSensitive_intends_service_not_platform_or_time
    {Atom W P Plat Hr : Type*} [SemilatticeSup P]
    {R : SetRel W W} {s : Atom → UpperSet P} {f : W → P} {V : Atom → Set W}
    {pAtom : Plat → Atom} {tAtom : Hr → Atom} {rAtom : Plat → Hr → Atom}
    (hR : ∀ i j, V (rAtom i j) = V (pAtom i) ∩ V (tAtom j))
    (w : W) (i₀ : Plat) (j₀ : Hr)
    (hcon : R.succ w ⊆ V (rAtom i₀ j₀))
    (hsol_r : f w ∈ s (rAtom i₀ j₀))
    (hnot_p : f w ∉ s (pAtom i₀))
    (hnot_t : f w ∉ s (tAtom j₀)) :
    (IntFormula.intend (.var (rAtom i₀ j₀))).Satisfies R s f V w ∧
    (((CPLFormula.var (rAtom i₀ j₀)).toInt.biimp
      ((CPLFormula.var (pAtom i₀)).and (CPLFormula.var (tAtom j₀))).toInt).nec).Satisfies
      R s f V w ∧
    ¬ (IntFormula.intend (.var (pAtom i₀))).Satisfies R s f V w ∧
    ¬ (IntFormula.intend (.var (tAtom j₀))).Satisfies R s f V w ∧
    ¬ (IntFormula.intend ((CPLFormula.var (pAtom i₀)).and (CPLFormula.var (tAtom j₀)))).Satisfies
      R s f V w := by
  refine ⟨⟨by simpa using hcon, by simpa using hsol_r⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [IntFormula.satisfies_biimp, IntFormula.satisfies_toInt, CPLFormula.satisfies_var,
      CPLFormula.satisfies_and, ← Set.mem_inter_iff, ← hR i₀ j₀]
  · intro hp
    exact hnot_p (by simpa using hp.2)
  · intro ht
    exact hnot_t (by simpa using ht.2)
  · intro hpt
    have hsol_pt : f w ∈ ((CPLFormula.var (pAtom i₀)).and (CPLFormula.var (tAtom j₀))).sol s :=
      hpt.2
    rw [CPLFormula.sol_and_eq_inter] at hsol_pt
    exact hnot_p (by simpa using hsol_pt.1)

end ProblemSensitiveTrainClerk

/-! ### Concrete `Fin 2 × Fin 25` Station Model and Witnesses -/

section ConcreteTrainStation

/-- Atomic propositions of the Example 3 train-station model (`Plat = Fin 2`, `Hr = Fin 25`). -/
inductive TrainClerkAtom : Type
  | platform (i : Fin 2) : TrainClerkAtom
  | hour (j : Fin 25) : TrainClerkAtom
  | service (i : Fin 2) (j : Fin 25) : TrainClerkAtom
  deriving DecidableEq

/-- Possible worlds of the train-station model: `some (i, j)` represents a customer receiving
ticket `(i; j)` ($i \in \{0, 1\}$, $0 \le j \le 24$), while `none` represents receiving no ticket.
-/
abbrev TrainClerkWorld : Type := Option (Fin 2 × Fin 25)

/-- Standard valuation mapping `platform i`, `hour j`, and `service i j` to their truth sets. -/
@[expose] def trainClerkVal : TrainClerkAtom → Set TrainClerkWorld
  | .platform i => {w | ∃ j : Fin 25, w = some (i, j)}
  | .hour j => {w | ∃ i : Fin 2, w = some (i, j)}
  | .service i j => {some (i, j)}

/-- Conative alternatives `Con = {some (1, 13)}` representing the clerk's commitment to give the
customer a ticket for service `(2; 13)` (0-indexed `(1, 13)`). -/
@[expose] def trainClerkCon : Set TrainClerkWorld := {some (1, 13)}

/-- Serial accessibility relation with conative alternative set `trainClerkCon` at every world. -/
@[expose] def trainClerkRel : SetRel TrainClerkWorld TrainClerkWorld :=
  {p : TrainClerkWorld × TrainClerkWorld | p.2 = some (1, 13)}

/-- Problem-sensitive solution assignment on `Set TrainClerkAtom` where a decision problem `A` is
partially solved by an atomic proposition `a` iff `a ∈ A`. -/
@[expose] def trainClerkSol : TrainClerkAtom → UpperSet (Set TrainClerkAtom) :=
  mkSolAtom (fun a ↦ {A : Set TrainClerkAtom | a ∈ A}) (fun _ _ _ hAB ha ↦ hAB ha)

/-- Decision-problem assignment focusing the clerk exclusively on `.service 1 13`. -/
@[expose] def trainClerkProb : TrainClerkWorld → Set TrainClerkAtom :=
  fun _ ↦ {.service 1 13}

private lemma trainClerkVal_service_eq_inter (i : Fin 2) (j : Fin 25) :
    trainClerkVal (.service i j) = trainClerkVal (.platform i) ∩ trainClerkVal (.hour j) := by
  ext w
  cases w with
  | none => simp [trainClerkVal]
  | some ij =>
    simp only [trainClerkVal, Set.mem_singleton_iff, Option.some.injEq, Set.mem_inter_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨⟨j, rfl⟩, ⟨i, rfl⟩⟩
    · rintro ⟨⟨j', h1⟩, ⟨i', h2⟩⟩
      ext <;> simp_all

private lemma trainClerkVal_iUnion_platform_eq_hour :
    (⋃ i : Fin 2, trainClerkVal (.platform i)) = (⋃ j : Fin 25, trainClerkVal (.hour j)) := by
  ext w
  simp only [trainClerkVal, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, j, hw⟩ ↦ ⟨j, i, hw⟩, fun ⟨j, i, hw⟩ ↦ ⟨i, j, hw⟩⟩

private lemma trainClerkVal_platform_pairwiseDisjoint :
    Pairwise (Disjoint on fun i : Fin 2 ↦ trainClerkVal (.platform i)) := by
  intro i₁ i₂ hi
  simp only [onFun, Set.disjoint_left]
  rintro w ⟨j₁, rfl⟩ ⟨j₂, h⟩
  exact hi (congrArg Prod.fst (Option.some.inj h))

private lemma trainClerkVal_hour_pairwiseDisjoint :
    Pairwise (Disjoint on fun j : Fin 25 ↦ trainClerkVal (.hour j)) := by
  intro j₁ j₂ hj
  simp only [onFun, Set.disjoint_left]
  rintro w ⟨i₁, rfl⟩ ⟨i₂, h⟩
  exact hj (congrArg Prod.snd (Option.some.inj h))

private lemma trainClerkRel_isSerial : trainClerkRel.IsSerial :=
  fun _ ↦ ⟨some (1, 13), rfl⟩

/-- **Concrete `Fin 2 × Fin 25` witness for partition-level overgeneration**: in the $2$-platform,
$25$-hour ($0 \le j \le 24$) train station with mutually exclusive platforms and departure hours,
nonempty conative alternatives `trainClerkCon = {some (1, 13)}`, and ticket-pile partition `D`,
the clerk question-sensitively intends service `(2; 13)` and is thereby forced to intend both
platform `2` (`1 : Fin 2`) and departure hour `13:00` (`13 : Fin 25`). -/
theorem trainClerk_fin2_fin25_witness :
    let D := finsetSubjectMatter (Finset.univ : Finset (Fin 2 × Fin 25))
      (fun ij ↦ propSubjectMatter (trainClerkVal (.service ij.1 ij.2)))
    trainClerkCon.Nonempty ∧
    Pairwise (Disjoint on fun i : Fin 2 ↦ trainClerkVal (.platform i)) ∧
    Pairwise (Disjoint on fun j : Fin 25 ↦ trainClerkVal (.hour j)) ∧
    (∀ i j, trainClerkVal (.service i j) =
      trainClerkVal (.platform i) ∩ trainClerkVal (.hour j)) ∧
    QuestionSensitiveIntends trainClerkCon D
      (trainClerkVal (.service 1 13)) (propSubjectMatter (trainClerkVal (.service 1 13))) ∧
    QuestionSensitiveIntends trainClerkCon D
      (trainClerkVal (.platform 1)) (propSubjectMatter (trainClerkVal (.platform 1))) ∧
    QuestionSensitiveIntends trainClerkCon D
      (trainClerkVal (.hour 13)) (propSubjectMatter (trainClerkVal (.hour 13))) := by
  intro D
  let fR : Fin 2 × Fin 25 → DecisionPartition TrainClerkWorld :=
    fun ij ↦ propSubjectMatter (trainClerkVal (.service ij.1 ij.2))
  have hint_r : QuestionSensitiveIntends trainClerkCon D
      (trainClerkVal (.service 1 13)) (propSubjectMatter (trainClerkVal (.service 1 13))) :=
    questionSensitiveIntends_iff.mpr
      ⟨subset_rfl, extensionalParthood_finsetSubjectMatter_of_mem fR (Finset.mem_univ (1, 13))⟩
  obtain ⟨hint_p, hint_t⟩ := trainClerk_intends_platform_and_time
    trainClerkVal_service_eq_inter trainClerkVal_iUnion_platform_eq_hour 1 13 hint_r
  exact ⟨⟨some (1, 13), Set.mem_singleton _⟩,
    trainClerkVal_platform_pairwiseDisjoint,
    trainClerkVal_hour_pairwiseDisjoint,
    trainClerkVal_service_eq_inter,
    hint_r, hint_p, hint_t⟩

/-- **Concrete `Fin 2 × Fin 25` witness for problem-sensitive hyperintensional resolution**:
on the same $2$-platform, $25$-hour train station endowed with the unrestricted-fusion problem
lattice `Set TrainClerkAtom` and decision problem `trainClerkProb _ = {.service 1 13}`, at world
`w₀ = some (1, 13)` the clerk intends `.var (.service 1 13)` and foresees
$\boxplus(r^2_{13} \leftrightarrow p_2 \land t_{13})$, yet intends neither `.var (.platform 1)`,
nor `.var (.hour 13)`, nor `(.var (.platform 1)).and (.var (.hour 13))`. -/
theorem trainClerk_fin2_fin25_problemSensitive_witness :
    let w₀ : TrainClerkWorld := some (1, 13)
    HasUnrestrictedFusion (Set TrainClerkAtom) ∧
    trainClerkRel.IsSerial ∧
    (IntFormula.intend (.var (.service 1 13))).Satisfies
      trainClerkRel trainClerkSol trainClerkProb trainClerkVal w₀ ∧
    (((CPLFormula.var (.service 1 13)).toInt.biimp
      ((CPLFormula.var (.platform 1)).and (CPLFormula.var (.hour 13))).toInt).nec).Satisfies
      trainClerkRel trainClerkSol trainClerkProb trainClerkVal w₀ ∧
    ¬ (IntFormula.intend (.var (.platform 1))).Satisfies
      trainClerkRel trainClerkSol trainClerkProb trainClerkVal w₀ ∧
    ¬ (IntFormula.intend (.var (.hour 13))).Satisfies
      trainClerkRel trainClerkSol trainClerkProb trainClerkVal w₀ ∧
    ¬ (IntFormula.intend ((CPLFormula.var (.platform 1)).and (CPLFormula.var (.hour 13)))).Satisfies
      trainClerkRel trainClerkSol trainClerkProb trainClerkVal w₀ := by
  intro w₀
  have hcon : trainClerkRel.succ w₀ ⊆ trainClerkVal (.service 1 13) := fun _ hv ↦ hv
  have hnot_p : trainClerkProb w₀ ∉ trainClerkSol (.platform 1) := by
    simp [trainClerkProb, trainClerkSol]
  have hnot_t : trainClerkProb w₀ ∉ trainClerkSol (.hour 13) := by
    simp [trainClerkProb, trainClerkSol]
  obtain ⟨hr, hnec, hnp, hnt, hnpt⟩ :=
    trainClerk_problemSensitive_intends_service_not_platform_or_time
      trainClerkVal_service_eq_inter w₀ 1 13
      hcon (Set.mem_singleton _) hnot_p hnot_t
  exact ⟨HasUnrestrictedFusion.of_completeLattice (Set TrainClerkAtom),
    trainClerkRel_isSerial, hr, hnec, hnp, hnt, hnpt⟩

end ConcreteTrainStation

end Papers.arxiv_2511_22371
