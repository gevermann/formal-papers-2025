module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetsuya Hattori, "Choquet integration with
   submodular function on measurable space with sigma-algebra generating chain",
   arXiv:2509.11033, https://arxiv.org/abs/2509.11033. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11033.Representation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Recursion Relation Associated with the Fundamental Representation Formula

Formalizes Section 5 of Tetsuya Hattori, *Choquet integration with submodular function on measurable
space with sigma-algebra generating chain* (`arXiv:2509.11033`, lines 2394–2835): `extremalSup`,
`recursion_converges` (**Prop. 5.1**), finite discrete theory (`permChain`, `exists_permChain_eq`,
`finiteRec`), **Prop. 5.2** (`modular_of_trivial_pair`, `finiteRec_submodular_cases`), **Cor. 5.3**
(`finiteRec_card_three`), **Prop. 5.4** (`finiteRec_card_invariant`), and the `m = 4` counterexample
(`ex4Cap₀`, `exists_fin4_finiteRec_one_ne_two`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_11033

/-! ### Recursion Operator and Proposition 5.1 (`\prpa{recursionconv}`) -/

section GeneralRecursion

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- One-step recursion operator `A ↦ sup_{ℐ ∈ 𝔛} μ_{v,ℐ}(A)`
(Eq. `(submodextremeptreprecursion)`). -/
noncomputable def extremalSup (v : Set Ω → ℝ) (hv : IsContinuousCapacity v) (A : Set Ω) : ℝ :=
  sSup {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
    r = (extremalMeasure v hv ℐ hℐ).real A}

/-- Definitional unfolding of `extremalSup`. -/
theorem extremalSup_def (v : Set Ω → ℝ) (hv : IsContinuousCapacity v) (A : Set Ω) :
    extremalSup v hv A = sSup {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      r = (extremalMeasure v hv ℐ hℐ).real A} := by rfl

private lemma extremalSup_eq_zero_of_empty (hne : ¬ (generatingChains Ω).Nonempty)
    (v : Set Ω → ℝ) (hv : IsContinuousCapacity v) (A : Set Ω) : extremalSup v hv A = 0 := by
  rw [extremalSup_def, show {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
    r = (extremalMeasure v hv ℐ hℐ).real A} = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      fun _ ⟨ℐ, hℐ, _⟩ ↦ hne ⟨ℐ, mem_generatingChains.mpr hℐ⟩, Real.sSup_empty]

private lemma bddAbove_extremalSup_set (v : Set Ω → ℝ) (hv : IsContinuousCapacity v) (A : Set Ω) :
    BddAbove {r : ℝ | ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      r = (extremalMeasure v hv ℐ hℐ).real A} := by
  refine ⟨v Set.univ, ?_⟩; rintro r ⟨ℐ, hℐ, rfl⟩
  have := isFiniteMeasure_extremalMeasure hv hℐ
  rw [← extremalMeasure_real_univ hv hℐ]; exact measureReal_mono (Set.subset_univ A)

/-- `extremalSup` vanishes on the empty set. -/
@[simp]
theorem extremalSup_empty (v : Set Ω → ℝ) (hv : IsContinuousCapacity v) :
    extremalSup v hv ∅ = 0 := by
  by_cases hne : (generatingChains Ω).Nonempty
  · obtain ⟨ℐ₀, hℐ₀⟩ := hne; rw [mem_generatingChains] at hℐ₀; rw [extremalSup_def]
    exact le_antisymm (csSup_le ⟨0, ℐ₀, hℐ₀, by simp⟩ fun r ⟨ℐ, hℐ, hr⟩ ↦ by simp [hr])
      (le_csSup (bddAbove_extremalSup_set v hv ∅) ⟨ℐ₀, hℐ₀, by simp⟩)
  · exact extremalSup_eq_zero_of_empty hne v hv ∅

/-- `extremalSup` is nonnegative on every set. -/
theorem extremalSup_nonneg (v : Set Ω → ℝ) (hv : IsContinuousCapacity v) (A : Set Ω) :
    0 ≤ extremalSup v hv A := by
  by_cases hne : (generatingChains Ω).Nonempty
  · obtain ⟨ℐ₀, hℐ₀⟩ := hne; rw [mem_generatingChains] at hℐ₀; rw [extremalSup_def]
    exact le_trans measureReal_nonneg (le_csSup (bddAbove_extremalSup_set v hv A) ⟨ℐ₀, hℐ₀, rfl⟩)
  · rw [extremalSup_eq_zero_of_empty hne]

/-- Every extremal measure is bounded above by `extremalSup`. -/
theorem le_extremalSup {v : Set Ω → ℝ} (hv : IsContinuousCapacity v) {ℐ : Set (Set Ω)}
    (hℐ : IsGeneratingChain ℐ) (A : Set Ω) :
    (extremalMeasure v hv ℐ hℐ).real A ≤ extremalSup v hv A :=
  le_csSup (bddAbove_extremalSup_set v hv A) ⟨ℐ, hℐ, rfl⟩

/-- `v A ≤ extremalSup v hv A` for measurable `A` when `generatingChains Ω` is nonempty. -/
theorem self_le_extremalSup (hX : (generatingChains Ω).Nonempty) {v : Set Ω → ℝ}
    (hv : IsContinuousCapacity v) {A : Set Ω} (hA : MeasurableSet A) :
    v A ≤ extremalSup v hv A := by
  obtain ⟨ℐ₀, hℐ₀⟩ := hX; rw [mem_generatingChains] at hℐ₀
  have hℐA := isGeneratingChain_insertSet hℐ₀ hA
  rw [← extremalMeasure_real_of_mem_chain hv hℐA (mem_insertSet_self hℐ₀ A)]
  exact le_extremalSup hv hℐA A

/-- `extremalSup v hv A` is bounded above by `v Set.univ`. -/
theorem extremalSup_le_univ (v : Set Ω → ℝ) (hv : IsContinuousCapacity v) (A : Set Ω) :
    extremalSup v hv A ≤ v Set.univ := by
  by_cases hne : (generatingChains Ω).Nonempty
  · obtain ⟨ℐ₀, hℐ₀⟩ := hne; rw [mem_generatingChains] at hℐ₀; rw [extremalSup_def]
    exact csSup_le ⟨_, ℐ₀, hℐ₀, rfl⟩ fun _ ⟨ℐ, hℐ, hr⟩ ↦ hr ▸ by
      have := isFiniteMeasure_extremalMeasure hv hℐ
      rw [← extremalMeasure_real_univ hv hℐ]; exact measureReal_mono (Set.subset_univ A)
  · rw [extremalSup_eq_zero_of_empty hne]; exact hv.isMonotoneCapacity.nonneg MeasurableSet.univ

/-- `extremalSup` preserves total mass on `Set.univ` when `generatingChains Ω` is nonempty. -/
theorem extremalSup_univ (hX : (generatingChains Ω).Nonempty) (v : Set Ω → ℝ)
    (hv : IsContinuousCapacity v) : extremalSup v hv Set.univ = v Set.univ :=
  le_antisymm (extremalSup_le_univ v hv Set.univ) (self_le_extremalSup hX hv MeasurableSet.univ)

/-- `extremalSup v hv` is a monotone capacity. -/
theorem isMonotoneCapacity_extremalSup (v : Set Ω → ℝ) (hv : IsContinuousCapacity v) :
    IsMonotoneCapacity (extremalSup v hv) := by
  refine ⟨extremalSup_empty v hv, fun A B _ _ hAB ↦ ?_⟩
  by_cases hne : (generatingChains Ω).Nonempty
  · obtain ⟨ℐ₀, hℐ₀⟩ := hne; rw [mem_generatingChains] at hℐ₀; rw [extremalSup_def]
    exact csSup_le ⟨_, ℐ₀, hℐ₀, rfl⟩ fun _ ⟨ℐ, hℐ, hr⟩ ↦ hr ▸ by
      have := isFiniteMeasure_extremalMeasure hv hℐ
      exact le_trans (measureReal_mono hAB) (le_extremalSup hv hℐ B)
  · rw [extremalSup_eq_zero_of_empty hne, extremalSup_eq_zero_of_empty hne]

/-- A continuous capacity `v` is a fixed point of `extremalSup` iff `v` is submodular. -/
theorem extremalSup_eq_self_iff (hX : (generatingChains Ω).Nonempty) {v : Set Ω → ℝ}
    (hv : IsContinuousCapacity v) :
    (∀ A : Set Ω, MeasurableSet A → extremalSup v hv A = v A) ↔ IsSubmodularCapacity v := by
  have htfae := (submodular_tfae hX hv).out 1 3
  exact ⟨fun h ↦ htfae.mpr fun A hA ↦ (h A hA).symm, fun h A hA ↦ (htfae.mp h A hA).symm⟩

/-- **Proposition 5.1** (`\prpa{recursionconv}`): if `(generatingChains Ω).Nonempty` and every
iterate `v n` is continuous and satisfies `v (n + 1) A = extremalSup (v n) (hv_cont n) A` on
measurable sets, then `n ↦ v n A` increases to `vLim A := ⨆ n, v n A`, and `vLim` is submodular
and upper continuous with `vLim ∅ = 0` and `vLim Set.univ = v 0 Set.univ`. -/
theorem recursion_converges (hX : (generatingChains Ω).Nonempty)
    (v : ℕ → Set Ω → ℝ) (hv_cont : ∀ n, IsContinuousCapacity (v n))
    (hrec : ∀ n A, MeasurableSet A → v (n + 1) A = extremalSup (v n) (hv_cont n) A) :
    let vLim : Set Ω → ℝ := fun A ↦ ⨆ n, v n A
    (∀ A, MeasurableSet A → Monotone (fun n ↦ v n A) ∧ (∀ n, v n A ≤ v 0 Set.univ) ∧
        Tendsto (fun n ↦ v n A) atTop (𝓝 (vLim A))) ∧
    IsSubmodularCapacity vLim ∧ IsUpperContinuous vLim ∧
    vLim ∅ = 0 ∧ vLim Set.univ = v 0 Set.univ := by
  intro vLim
  have huniv : ∀ n, v n Set.univ = v 0 Set.univ := Nat.rec rfl fun k ih ↦ by
    rw [hrec k _ MeasurableSet.univ, extremalSup_univ hX, ih]
  have hmono : ∀ A, MeasurableSet A → Monotone (fun n ↦ v n A) := fun A hA ↦
    monotone_nat_of_le_succ fun n ↦ by rw [hrec n A hA]; exact self_le_extremalSup hX _ hA
  have hbound : ∀ A, MeasurableSet A → ∀ n, v n A ≤ v 0 Set.univ := fun A hA n ↦ by
    rw [← huniv n]; exact (hv_cont n).isMonotoneCapacity.mono hA MeasurableSet.univ (subset_univ A)
  have hconv : ∀ A, MeasurableSet A → Tendsto (fun n ↦ v n A) atTop (𝓝 (vLim A)) := fun A hA ↦
    tendsto_atTop_ciSup (hmono A hA) ⟨v 0 Set.univ, forall_mem_range.mpr (hbound A hA)⟩
  have hLim0 : vLim ∅ = 0 := by simp [vLim, fun n ↦ (hv_cont n).isMonotoneCapacity.map_empty]
  have hLimU : vLim Set.univ = v 0 Set.univ := by simp [vLim, huniv]
  have hLim_mono : IsMonotoneCapacity vLim := ⟨hLim0, fun A B hA hB hAB ↦
    ciSup_mono ⟨v 0 Set.univ, forall_mem_range.mpr (hbound B hB)⟩
      fun n ↦ (hv_cont n).isMonotoneCapacity.mono hA hB hAB⟩
  have hLim_sub : IsSubmodularCapacity vLim := by
    refine ⟨hLim_mono, fun A B hA hB ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
    obtain ⟨ℐ₀, hℐ₀⟩ := hX; rw [mem_generatingChains] at hℐ₀
    let ℐ' := insertSet (insertSet ℐ₀ A) B
    have hℐ' := isGeneratingChain_insertSet (isGeneratingChain_insertSet hℐ₀ hA) hB
    obtain ⟨n, hn⟩ := ((tendsto_order.mp ((hconv _ (hA.union hB)).add
      (hconv _ (hA.inter hB)))).1 (vLim (A ∪ B) + vLim (A ∩ B) - ε) (by linarith)).exists
    let μ := extremalMeasure (v n) (hv_cont n) ℐ' hℐ'
    have := isFiniteMeasure_extremalMeasure (hv_cont n) hℐ'
    have h1 := measureReal_union_add_inter (μ := μ) (s := A) hB
    have hle : ∀ C, MeasurableSet C → μ.real C ≤ vLim C := fun C hC ↦ le_trans
      (by rw [hrec n C hC]; exact le_extremalSup _ hℐ' C)
      (le_ciSup ⟨v 0 Set.univ, forall_mem_range.mpr (hbound C hC)⟩ (n + 1))
    linarith [extremalMeasure_real_of_mem_chain (hv_cont n) hℐ'
      (union_mem_insertSet_insertSet hℐ₀ A B),
      extremalMeasure_real_of_mem_chain (hv_cont n) hℐ'
        (inter_mem_insertSet_insertSet hℐ₀ A B), hle A hA, hle B hB]
  have hLim_upper : IsUpperContinuous vLim := by
    rw [isUpperContinuous_iff]; intro A hAm hAmono; have hU := MeasurableSet.iUnion hAm
    have htend := tendsto_atTop_ciSup (fun i j hij ↦ hLim_mono.mono (hAm i) (hAm j) (hAmono hij))
      ⟨vLim (⋃ n, A n), forall_mem_range.mpr fun n ↦ hLim_mono.mono (hAm n) hU (subset_iUnion A n)⟩
    rwa [← le_antisymm (ciSup_le fun n ↦ hLim_mono.mono (hAm n) hU (subset_iUnion A n))
      (ciSup_le fun k ↦ le_of_tendsto_of_tendsto' (isUpperContinuous_iff.mp
        (isUpperContinuous_and_isLowerContinuous_of_continuous hX (hv_cont k)).1 A hAm hAmono)
        htend fun n ↦ le_ciSup ⟨v 0 Set.univ, forall_mem_range.mpr (hbound (A n) (hAm n))⟩ k)]
  exact ⟨fun A hA ↦ ⟨hmono A hA, hbound A hA, hconv A hA⟩, hLim_sub, hLim_upper, hLim0, hLimU⟩

end GeneralRecursion

/-! ### Finite Discrete Measurable Spaces and Permutation Chains -/

section FiniteChains

/-- Every monotone capacity on a finite measurable space is continuous. -/
theorem isContinuousCapacity_of_fintype {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    {v : Set Ω → ℝ} (hv : IsMonotoneCapacity v) : IsContinuousCapacity v := by
  classical
  have := Fintype.ofFinite Ω; rw [isContinuousCapacity_iff_tendsto_zero hv]
  intro ℐ hℐ s _ hanti hinter
  have hex : ∀ x : Ω, ∃ n : ℕ, x ∉ s n := fun x ↦ by
    by_contra h; push Not at h; exact (hinter ▸ Set.mem_iInter.mpr h : x ∈ (∅ : Set Ω))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun x : Ω ↦ Nat.find (hex x))] with n hn
  have hzero : s n = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ Nat.find_spec (hex x)
    (hanti ((Finset.le_sup (f := fun y : Ω ↦ Nat.find (hex y)) (Finset.mem_univ x)).trans hn) hx)
  rw [hzero, chainPreMeasureReal_empty hℐ]

/-- The maximal chain associated with a bijection `σ : Fin m ≃ Ω` (Eq. `(rearrangementI)`). -/
def permChain {Ω : Type*} {m : ℕ} (σ : Fin m ≃ Ω) : Set (Set Ω) :=
  {s | ∃ k : Fin (m + 1), s = {x | (σ.symm x).1 < k.1}}

/-- Definitional unfolding of `permChain`. -/
theorem permChain_def {Ω : Type*} {m : ℕ} (σ : Fin m ≃ Ω) :
    permChain σ = {s | ∃ k : Fin (m + 1), s = {x | (σ.symm x).1 < k.1}} := by rfl

/-- Membership characterization of `permChain`. -/
@[simp]
theorem mem_permChain {Ω : Type*} {m : ℕ} {σ : Fin m ≃ Ω} {s : Set Ω} :
    s ∈ permChain σ ↔ ∃ k : Fin (m + 1), s = {x | (σ.symm x).1 < k.1} := by rfl

private lemma permChain_level_sdiff {Ω : Type*} {m : ℕ} (σ : Fin m ≃ Ω) (i : Fin m) :
    {x | (σ.symm x).1 < i.1 + 1} \ {x | (σ.symm x).1 < i.1} = {σ i} := by
  ext x; simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, Set.mem_singleton_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ σ.symm_apply_eq.mp (Fin.ext (by omega)), fun h ↦ by subst h; simp⟩

/-- Every `permChain σ` is a generating chain on a discrete finite measurable space. -/
theorem isGeneratingChain_permChain {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    {m : ℕ} (σ : Fin m ≃ Ω) : IsGeneratingChain (permChain σ) := by
  classical
  rw [isGeneratingChain_iff]
  refine ⟨fun _ _ ↦ MeasurableSet.of_discrete, le_antisymm ?_ ?_, ⟨0, by ext x; simp⟩,
    ⟨Fin.last m, by ext x; simp⟩, ?_⟩
  · rw [MeasurableSpace.generateFrom_le_iff]; exact fun _ _ ↦ MeasurableSet.of_discrete
  · intro s _
    have hm : ∀ r : Fin (m + 1), MeasurableSet[MeasurableSpace.generateFrom (permChain σ)]
        {x | (σ.symm x).1 < r.1} :=
      fun r ↦ MeasurableSpace.measurableSet_generateFrom (mem_permChain.mpr ⟨r, rfl⟩)
    have hs : ∀ i : Fin m, MeasurableSet[MeasurableSpace.generateFrom (permChain σ)] {σ i} := by
      intro i; rw [← permChain_level_sdiff σ i]; exact (hm i.succ).diff (hm i.castSucc)
    rw [show s = ⋃ (i : Fin m) (_ : σ i ∈ s), ({σ i} : Set Ω) by
      ext x; simp only [Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
      exact ⟨fun hx ↦ ⟨σ.symm x, by simpa, by simp⟩, fun ⟨_, hi, heq⟩ ↦ heq ▸ hi⟩]
    exact @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom (permChain σ)) _ _ fun i ↦
      @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom (permChain σ)) _ _ fun _ ↦ hs i
  · rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ _; rcases le_total k₁.1 k₂.1 with h | h
    · exact Or.inl fun _ hx ↦ lt_of_lt_of_le hx h
    · exact Or.inr fun _ hx ↦ lt_of_lt_of_le hx h

/-- A finite discrete measurable space always has at least one generating chain. -/
theorem nonempty_generatingChains_of_fintype (Ω : Type*) [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] : (generatingChains Ω).Nonempty := by
  have := Fintype.ofFinite Ω
  exact ⟨permChain (Fintype.equivFin Ω).symm,
    mem_generatingChains.mpr (isGeneratingChain_permChain _)⟩

private lemma exists_strictMono_enum_of_finite_chain {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    {ℐ : Set (Set Ω)} (hℐ : IsGeneratingChain ℐ) :
    ∃ (k : ℕ) (E : Fin (k + 1) → Set Ω), StrictMono E ∧ E 0 = ∅ ∧
      E ⟨k, Nat.lt_succ_self k⟩ = Set.univ ∧ (∀ r, E r ∈ ℐ) ∧ ∀ A ∈ ℐ, ∃ r, E r = A := by
  classical
  let F : Finset (Set Ω) := (Set.toFinite ℐ).toFinset; let k := F.card - 1
  have hF : ∀ A, A ∈ F ↔ A ∈ ℐ := fun _ ↦ (Set.toFinite ℐ).mem_toFinset
  have hk : F.card = k + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr ⟨∅, (hF _).2 hℐ.empty_mem⟩)).symm
  let instLin : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun ⟨_, hA⟩ ⟨_, hB⟩ ↦ hℐ.isChain.total ((hF _).1 hA) ((hF _).1 hB)
    toDecidableLE := Classical.decRel _ }
  let e : Fin (k + 1) ≃o F :=
    @Fintype.orderIsoFinOfCardEq F instLin _ (k + 1) (by rw [Fintype.card_coe, hk])
  let E : Fin (k + 1) → Set Ω := fun i ↦ (e i).1
  have hsurj : ∀ A ∈ ℐ, ∃ i, E i = A := fun A hA ↦ ⟨e.symm ⟨A, (hF _).2 hA⟩, by simp [E]⟩
  refine ⟨k, E, fun _ _ h ↦ e.strictMono h, ?_, ?_, fun i ↦ (hF _).1 (e i).2, hsurj⟩
  · obtain ⟨i0, hi0⟩ := hsurj ∅ hℐ.empty_mem
    exact Set.subset_empty_iff.mp (hi0 ▸ e.strictMono.monotone (Fin.zero_le i0))
  · obtain ⟨iu, hiu⟩ := hsurj Set.univ hℐ.univ_mem
    exact Set.univ_subset_iff.mp (hiu ▸ e.strictMono.monotone (Fin.le_last iu))

/-- Every generating chain on a finite discrete measurable space equals `permChain σ` for some
bijection `σ : Fin (Fintype.card Ω) ≃ Ω` (Eq. `(sgcnfiniteset)`). -/
theorem exists_permChain_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {ℐ : Set (Set Ω)} (hℐ : IsGeneratingChain ℐ) :
    ∃ σ : Fin (Fintype.card Ω) ≃ Ω, ℐ = permChain σ := by
  classical
  obtain ⟨k, E, hE, hE0, hEk, hE_mem, hE_surj⟩ := exists_strictMono_enum_of_finite_chain hℐ
  have hatom_ne : ∀ j : Fin k, (E j.succ \ E j.castSucc).Nonempty := fun j ↦
    Set.nonempty_of_ssubset (hE (by simp [Fin.lt_def]))
  have hatom_sub : ∀ j : Fin k, (E j.succ \ E j.castSucc).Subsingleton := fun j x hx y hy ↦ by
    have hgen : MeasurableSpace.generateFrom ℐ ≤
        ({ MeasurableSet' := fun s ↦ (x ∈ s ↔ y ∈ s), measurableSet_empty := by simp,
           measurableSet_compl := fun s hs ↦ by simp [hs],
           measurableSet_iUnion := fun f hf ↦ by simp [hf] } : MeasurableSpace Ω) := by
      rw [MeasurableSpace.generateFrom_le_iff]; intro I hI; obtain ⟨r, rfl⟩ := hE_surj I hI
      rcases le_or_gt r.1 j.1 with hr | hr
      · exact ⟨fun h ↦ (hx.2 (hE.monotone hr h)).elim, fun h ↦ (hy.2 (hE.monotone hr h)).elim⟩
      · exact ⟨fun _ ↦ hE.monotone hr hy.1, fun _ ↦ hE.monotone hr hx.1⟩
    exact ((hgen _ ((congrArg (fun m : MeasurableSpace Ω ↦ @MeasurableSet Ω m {x})
      hℐ.generateFrom_eq).mpr MeasurableSet.of_discrete)).mp rfl).symm
  have ⟨τ, hτ⟩ : ∃ τ : Fin k ≃ Ω, ∀ j : Fin k, τ j ∈ E j.succ \ E j.castSucc := by
    let a : Fin k → Ω := fun j ↦ (hatom_ne j).some
    have ha : ∀ j : Fin k, a j ∈ E j.succ \ E j.castSucc := fun j ↦ (hatom_ne j).some_mem
    have hinj : Function.Injective a := fun j₁ j₂ heq ↦ by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (ha j₂).2 (hE.monotone (Nat.succ_le_of_lt hlt) (heq ▸ (ha j₁).1))
      · exact (ha j₁).2 (hE.monotone (Nat.succ_le_of_lt hgt) (heq ▸ (ha j₂).1))
    have hsurj : Function.Surjective a := fun x ↦ by
      have hex : ∃ n : ℕ, ∃ hn : n < k + 1, x ∈ E ⟨n, hn⟩ := ⟨k, Nat.lt_succ_self k, hEk ▸ trivial⟩
      rcases Nat.find_spec hex with ⟨hm, hxm⟩
      cases hf : Nat.find hex with
      | zero => exfalso; simp only [hf] at hxm; exact (hE0 ▸ hxm : x ∈ (∅ : Set Ω))
      | succ r => exact ⟨⟨r, by omega⟩, hatom_sub ⟨r, by omega⟩ (ha _)
          ⟨by convert hxm using 2; exact Fin.ext hf.symm,
           fun hxr ↦ Nat.find_min hex (show r < Nat.find hex by omega) ⟨by omega, hxr⟩⟩⟩
    exact ⟨Equiv.ofBijective a ⟨hinj, hsurj⟩, ha⟩
  have hk : k = Fintype.card Ω := by simpa using Fintype.card_congr τ
  subst hk; refine ⟨τ, Set.ext fun I ↦ ?_⟩
  have hE_eq : ∀ r : Fin (Fintype.card Ω + 1), E r = {x | (τ.symm x).1 < r.1} := fun r ↦ by
    ext x; simp only [Set.mem_ofPred_eq]
    have hxa := hτ (τ.symm x); rw [τ.apply_symm_apply] at hxa
    exact ⟨fun h ↦ by by_contra hle; exact hxa.2 (hE.monotone (not_lt.mp hle) h),
      fun h ↦ hE.monotone h hxa.1⟩
  exact ⟨fun hI ↦ let ⟨r, hr⟩ := hE_surj I hI; ⟨r, hr ▸ hE_eq r⟩,
    fun ⟨r, hr⟩ ↦ hr ▸ hE_eq r ▸ hE_mem r⟩

/-- Point-mass formula for an extremal measure on `permChain σ`
(Eq. `(terminalmeasfiniteset)`). -/
theorem extremalMeasure_permChain_singleton {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {v : Set Ω → ℝ} (hv : IsContinuousCapacity v) {m : ℕ}
    (σ : Fin m ≃ Ω) (i : Fin m) :
    (extremalMeasure v hv (permChain σ) (isGeneratingChain_permChain σ)).real {σ i} =
      v {x | (σ.symm x).1 < i.1 + 1} - v {x | (σ.symm x).1 < i.1} := by
  have hℐ := isGeneratingChain_permChain σ; have := isFiniteMeasure_extremalMeasure hv hℐ
  rw [← permChain_level_sdiff σ i,
    measureReal_sdiff (fun _ hx ↦ Nat.lt_succ_of_lt hx) MeasurableSet.of_discrete,
    extremalMeasure_real_of_mem_chain hv hℐ (mem_permChain.mpr ⟨i.succ, by simp⟩),
    extremalMeasure_real_of_mem_chain hv hℐ (mem_permChain.mpr ⟨i.castSucc, by simp⟩)]

/-- Explicit finite sum formula for `(extremalMeasure v hv (permChain σ) _).real A`. -/
theorem extremalMeasure_permChain_real {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {v : Set Ω → ℝ} (hv : IsContinuousCapacity v) {m : ℕ}
    (σ : Fin m ≃ Ω) (A : Set Ω) [DecidablePred (· ∈ A)] :
    (extremalMeasure v hv (permChain σ) (isGeneratingChain_permChain σ)).real A =
      ∑ i : Fin m with σ i ∈ A,
        (v {x | (σ.symm x).1 < i.1 + 1} - v {x | (σ.symm x).1 < i.1}) := by
  have hℐ := isGeneratingChain_permChain σ; have := isFiniteMeasure_extremalMeasure hv hℐ
  conv_lhs => rw [show A = ⋃ i ∈ Finset.univ.filter (fun i : Fin m ↦ σ i ∈ A), ({σ i} : Set Ω) by
    ext x; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨σ.symm x, by simpa using hx, by simp⟩, by rintro ⟨i, hi, rfl⟩; exact hi⟩]
  rw [measureReal_biUnion_finset (fun i _ j _ hne ↦ Set.disjoint_singleton.mpr
    (σ.injective.ne hne)) (fun _ _ ↦ MeasurableSet.of_discrete)]
  exact Finset.sum_congr rfl fun i _ ↦ extremalMeasure_permChain_singleton hv σ i

/-- On a finite discrete measurable space, `extremalSup` is attained by a generating chain
(Eq. `(submodextremeptreprecursion1endprf2)`). -/
theorem exists_extremalMeasure_eq_extremalSup_of_fintype {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {v : Set Ω → ℝ} (hv : IsContinuousCapacity v)
    (A : Set Ω) :
    ∃ (ℐ : Set (Set Ω)) (hℐ : IsGeneratingChain ℐ),
      extremalSup v hv A = (extremalMeasure v hv ℐ hℐ).real A := by
  classical
  have := Fintype.ofFinite Ω
  obtain ⟨σmax, _, hσmax⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Fin (Fintype.card Ω) ≃ Ω ↦
      (extremalMeasure v hv (permChain σ) (isGeneratingChain_permChain σ)).real A)
    ⟨(Fintype.equivFin Ω).symm, Finset.mem_univ _⟩
  refine ⟨permChain σmax, isGeneratingChain_permChain σmax, le_antisymm ?_ (le_extremalSup hv _ A)⟩
  rw [extremalSup_def]
  refine csSup_le ⟨_, permChain σmax, isGeneratingChain_permChain σmax, rfl⟩ ?_
  rintro r ⟨ℐ, hℐ, rfl⟩; obtain ⟨σ, hℐ_eq⟩ := exists_permChain_eq hℐ
  simpa [hℐ_eq] using hσmax σ (Finset.mem_univ σ)

/-- `Finset.sup'` formula over `Equiv.Perm (Fin m)` for `extremalSup` on `Fin m`. -/
theorem extremalSup_eq_sup'_perm {m : ℕ} [MeasurableSpace (Fin m)]
    [DiscreteMeasurableSpace (Fin m)] {v : Set (Fin m) → ℝ} (hv : IsContinuousCapacity v)
    (A : Set (Fin m)) [DecidablePred (· ∈ A)] :
    extremalSup v hv A =
      Finset.univ.sup' Finset.univ_nonempty fun σ : Equiv.Perm (Fin m) ↦
        ∑ i : Fin m with σ i ∈ A,
          (v {x | (σ.symm x).1 < i.1 + 1} - v {x | (σ.symm x).1 < i.1}) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun σ _ ↦ by
    rw [← extremalMeasure_permChain_real hv σ A]; exact le_extremalSup hv _ A)
  obtain ⟨ℐ, hℐ, hsup⟩ := exists_extremalMeasure_eq_extremalSup_of_fintype hv A
  obtain ⟨σ₀, rfl⟩ := exists_permChain_eq hℐ
  let σ : Equiv.Perm (Fin m) := (finCongr (Fintype.card_fin m).symm).trans σ₀
  have hperm : permChain σ₀ = permChain σ := by
    ext s; simp only [mem_permChain]
    constructor <;> rintro ⟨k, rfl⟩ <;> exact ⟨finCongr (by simp) k, by ext x; rfl⟩
  have := isFiniteMeasure_extremalMeasure hv hℐ
  rw [hsup, eq_extremalMeasure_of_real_eq hv (isGeneratingChain_permChain σ) fun I hI ↦
    extremalMeasure_real_of_mem_chain hv hℐ (hperm ▸ hI), extremalMeasure_permChain_real hv σ A]
  exact Finset.le_sup' (fun σ : Equiv.Perm (Fin m) ↦ ∑ i : Fin m with σ i ∈ A,
    (v {x | (σ.symm x).1 < i.1 + 1} - v {x | (σ.symm x).1 < i.1})) (Finset.mem_univ σ)

private noncomputable def finiteRecAux {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (v₀ : Set Ω → ℝ) (hv₀ : IsMonotoneCapacity v₀) : ℕ → {v : Set Ω → ℝ // IsContinuousCapacity v}
  | 0 => ⟨v₀, isContinuousCapacity_of_fintype hv₀⟩
  | n + 1 => let ih := finiteRecAux v₀ hv₀ n
    ⟨extremalSup ih.1 ih.2,
      isContinuousCapacity_of_fintype (isMonotoneCapacity_extremalSup ih.1 ih.2)⟩

/-- Total recursion `v_{n+1} = sup_{ℐ ∈ 𝔛} μ_{v_n,ℐ}` on a finite measurable space. -/
noncomputable def finiteRec {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (v₀ : Set Ω → ℝ) (hv₀ : IsMonotoneCapacity v₀) (n : ℕ) : Set Ω → ℝ :=
  (finiteRecAux v₀ hv₀ n).1

/-- Base case `finiteRec v₀ hv₀ 0 = v₀`. -/
theorem finiteRec_zero {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (v₀ : Set Ω → ℝ) (hv₀ : IsMonotoneCapacity v₀) : finiteRec v₀ hv₀ 0 = v₀ := by rfl

/-- Pointwise evaluation of `finiteRec` at `0`. -/
@[simp]
theorem finiteRec_zero_apply {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (v₀ : Set Ω → ℝ) (hv₀ : IsMonotoneCapacity v₀) (A : Set Ω) :
    finiteRec v₀ hv₀ 0 A = v₀ A := by rfl

/-- Every iterate `finiteRec v₀ hv₀ n` is a continuous capacity. -/
theorem finiteRec_isContinuousCapacity {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (v₀ : Set Ω → ℝ) (hv₀ : IsMonotoneCapacity v₀) (n : ℕ) :
    IsContinuousCapacity (finiteRec v₀ hv₀ n) := (finiteRecAux v₀ hv₀ n).2

/-- Every iterate `finiteRec v₀ hv₀ n` is a monotone capacity. -/
theorem finiteRec_isMonotoneCapacity {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (v₀ : Set Ω → ℝ) (hv₀ : IsMonotoneCapacity v₀) (n : ℕ) :
    IsMonotoneCapacity (finiteRec v₀ hv₀ n) :=
  (finiteRec_isContinuousCapacity v₀ hv₀ n).isMonotoneCapacity

/-- Step identity `finiteRec v₀ hv₀ (n + 1) A = extremalSup (finiteRec v₀ hv₀ n) _ A`. -/
theorem finiteRec_succ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    (v₀ : Set Ω → ℝ) (hv₀ : IsMonotoneCapacity v₀) (n : ℕ) (A : Set Ω) :
    finiteRec v₀ hv₀ (n + 1) A =
      extremalSup (finiteRec v₀ hv₀ n) (finiteRec_isContinuousCapacity v₀ hv₀ n) A := by rfl

/-- Total mass is preserved at every step of `finiteRec`. -/
theorem finiteRec_univ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (v₀ : Set Ω → ℝ) (hv₀ : IsMonotoneCapacity v₀) (n : ℕ) :
    finiteRec v₀ hv₀ n Set.univ = v₀ Set.univ := by
  induction n with | zero => rfl | succ k ih =>
    rw [finiteRec_succ, extremalSup_univ (nonempty_generatingChains_of_fintype Ω), ih]

/-- Once an iterate `finiteRec v₀ hv₀ n` is submodular, all subsequent iterates agree with it. -/
theorem finiteRec_eq_of_isSubmodularCapacity {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {v₀ : Set Ω → ℝ} (hv₀ : IsMonotoneCapacity v₀) {n : ℕ}
    (hsub : IsSubmodularCapacity (finiteRec v₀ hv₀ n)) :
    ∀ k ≥ n, finiteRec v₀ hv₀ k = finiteRec v₀ hv₀ n := by
  intro k hk; induction k, hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    ext A; rw [finiteRec_succ]; conv_rhs => rw [← ih]
    exact (extremalSup_eq_self_iff (nonempty_generatingChains_of_fintype Ω)
      (finiteRec_isContinuousCapacity v₀ hv₀ m)).mpr (ih ▸ hsub) A MeasurableSet.of_discrete

end FiniteChains

/-! ### Proposition 5.2, Corollary 5.3, and Proposition 5.4 -/

section FiniteStabilization

/-- **Proposition 5.2 (i)** (`\prpa{submodextremeptreprecursion1end}`): modularity holds on pairs
where one set is `∅`, `Set.univ`, included in the other, or equal to the other. -/
theorem modular_of_trivial_pair {Ω : Type*} (v : Set Ω → ℝ) {A B : Set Ω}
    (h : A = ∅ ∨ B = ∅ ∨ A = Set.univ ∨ B = Set.univ ∨ A ⊆ B ∨ B ⊆ A ∨ A = B) :
    v (A ∩ B) + v (A ∪ B) = v A + v B := by
  rcases h with rfl | rfl | rfl | rfl | h | h | rfl <;> simp [*, add_comm]

/-- **Proposition 5.2 (ii)** (`\prpa{submodextremeptreprecursion1end}`): for `n ≥ 1`, `finiteRec`
satisfies submodularity when `A ∩ B = ∅`, `A ∪ B = Set.univ`, `A.ncard = 1`, or
`A.ncard + 1 = Fintype.card Ω`. -/
theorem finiteRec_submodular_cases {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {v₀ : Set Ω → ℝ} (hv₀ : IsMonotoneCapacity v₀)
    {n : ℕ} (hn : 1 ≤ n) {A B : Set Ω}
    (h : A ∩ B = ∅ ∨ A ∪ B = Set.univ ∨ A.ncard = 1 ∨ A.ncard + 1 = Fintype.card Ω) :
    finiteRec v₀ hv₀ n (A ∩ B) + finiteRec v₀ hv₀ n (A ∪ B) ≤
      finiteRec v₀ hv₀ n A + finiteRec v₀ hv₀ n B := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let v := finiteRec v₀ hv₀ k; have hv := finiteRec_isContinuousCapacity v₀ hv₀ k
  have hdisj : A ∩ B = ∅ → extremalSup v hv (A ∩ B) + extremalSup v hv (A ∪ B) ≤
      extremalSup v hv A + extremalSup v hv B := fun hAB ↦ by
    obtain ⟨ℐ, hℐ, hsup⟩ := exists_extremalMeasure_eq_extremalSup_of_fintype hv (A ∪ B)
    let μ := extremalMeasure v hv ℐ hℐ; have := isFiniteMeasure_extremalMeasure hv hℐ
    rw [hAB, extremalSup_empty, zero_add, hsup,
      measureReal_union (Set.disjoint_iff_inter_eq_empty.mpr hAB) MeasurableSet.of_discrete]
    exact add_le_add (le_extremalSup hv hℐ A) (le_extremalSup hv hℐ B)
  have hcov : A ∪ B = Set.univ → extremalSup v hv (A ∩ B) + extremalSup v hv (A ∪ B) ≤
      extremalSup v hv A + extremalSup v hv B := fun hAB ↦ by
    obtain ⟨ℐ, hℐ, hsup⟩ := exists_extremalMeasure_eq_extremalSup_of_fintype hv (A ∩ B)
    let μ := extremalMeasure v hv ℐ hℐ; have := isFiniteMeasure_extremalMeasure hv hℐ
    have hadd := measureReal_union_add_inter (μ := μ) (s := A) (t := B) MeasurableSet.of_discrete
    rw [hsup, hAB, extremalSup_univ (nonempty_generatingChains_of_fintype Ω)]
    dsimp only [v]; rw [← extremalMeasure_real_univ hv hℐ, ← hAB]
    linarith [le_extremalSup hv hℐ A, le_extremalSup hv hℐ B]
  rcases h with hAB | hAB | hcard1 | hcardm
  · exact hdisj hAB
  · exact hcov hAB
  · obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hcard1; by_cases ha : a ∈ B
    · exact le_of_eq (modular_of_trivial_pair _ (by simp [Set.singleton_subset_iff, ha]))
    · exact hdisj (Set.singleton_inter_eq_empty.mpr ha)
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (by
      have := Set.ncard_compl_add_ncard A (Set.toFinite A); rw [Nat.card_eq_fintype_card] at this
      omega : Aᶜ.ncard = 1)
    by_cases haB : a ∈ B
    · exact hcov (Set.compl_subset_iff_union.mp (ha ▸ Set.singleton_subset_iff.mpr haB))
    · exact le_of_eq (modular_of_trivial_pair _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        fun x hxB ↦ by_contra fun hxA ↦ haB ((ha ▸ hxA : x ∈ ({a} : Set Ω)) ▸ hxB))))))))

/-- **Corollary 5.3** (`\cora{submodextremeptreprecursion1end}`): when `Fintype.card Ω = 3`,
`finiteRec v₀ hv₀ 1` is submodular and `finiteRec v₀ hv₀ n = finiteRec v₀ hv₀ 1` for `n ≥ 1`. -/
theorem finiteRec_card_three {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (hcard : Fintype.card Ω = 3) {v₀ : Set Ω → ℝ}
    (hv₀ : IsMonotoneCapacity v₀) :
    IsSubmodularCapacity (finiteRec v₀ hv₀ 1) ∧
      ∀ n ≥ 1, finiteRec v₀ hv₀ n = finiteRec v₀ hv₀ 1 := by
  have hsub : IsSubmodularCapacity (finiteRec v₀ hv₀ 1) := by
    refine ⟨finiteRec_isMonotoneCapacity v₀ hv₀ 1, fun A B _ _ ↦ ?_⟩
    rw [add_comm (finiteRec v₀ hv₀ 1 (A ∪ B))]
    have hle : A.ncard ≤ 3 := by
      simpa only [Set.ncard_univ, Nat.card_eq_fintype_card, hcard] using
        Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite Set.univ)
    rcases (by omega : A.ncard = 0 ∨ A.ncard = 1 ∨ A.ncard = 2 ∨ A.ncard = 3) with h | h | h | h
    · exact le_of_eq (modular_of_trivial_pair _
        (Or.inl ((Set.ncard_eq_zero (Set.toFinite A)).mp h)))
    · exact finiteRec_submodular_cases hv₀ le_rfl (Or.inr (Or.inr (Or.inl h)))
    · exact finiteRec_submodular_cases hv₀ le_rfl (Or.inr (Or.inr (Or.inr (by rw [h, hcard]))))
    · have hu : A = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ A)
        (by simp [Nat.card_eq_fintype_card, hcard, h]) (Set.toFinite Set.univ)
      exact le_of_eq (modular_of_trivial_pair _ (Or.inr (Or.inr (Or.inl hu))))
  exact ⟨hsub, finiteRec_eq_of_isSubmodularCapacity hv₀ hsub⟩

private lemma fin_lt_filter_card {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter fun j : Fin m ↦ j.1 < k).card = k := by
  conv_rhs => rw [← Finset.card_range k]
  exact Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
      by simp [Finset.mem_range.mp hr], rfl⟩
private lemma perm_prefix_ncard {Ω : Type*} {m : ℕ} (σ : Fin m ≃ Ω) (k : ℕ) (hk : k ≤ m) :
    {x : Ω | (σ.symm x).1 < k}.ncard = k := by
  let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
  rw [show ({x : Ω | (σ.symm x).1 < k} : Set Ω) = σ '' (S : Set (Fin m)) by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨σ.symm x, hx, σ.apply_symm_apply x⟩, by rintro ⟨j, hj, rfl⟩; simpa using hj⟩,
    Set.ncard_image_of_injective _ σ.injective, Set.ncard_coe_finset, fin_lt_filter_card hk]
private lemma sum_subset_le_sum_sorted {m : ℕ} {f : Fin m → ℝ} (hf : Antitone f)
    (T : Finset (Fin m)) : ∑ j ∈ T, f j ≤ ∑ j : Fin m with j.1 < T.card, f j := by
  let k := T.card; let K : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < k
  have hk_le : k ≤ m := by simpa only [Fintype.card_fin] using T.card_le_univ
  have hK_card : K.card = k := fin_lt_filter_card hk_le
  by_cases hkm : k = m
  · have hT := Finset.eq_univ_of_card T (by simpa using hkm)
    have hK : K = Finset.univ := by ext j; simp [K, hkm]
    change ∑ j ∈ T, f j ≤ ∑ j ∈ K, f j; rw [hT, hK]
  · let pivot : Fin m := ⟨k, lt_of_le_of_ne hk_le hkm⟩
    have hsdiff : (T \ K).card = (K \ T).card := by
      have h1 := Finset.card_sdiff_add_card_inter T K
      have h2 := Finset.card_sdiff_add_card_inter K T; rw [Finset.inter_comm] at h2; omega
    have h1 : ∑ j ∈ T \ K, f j ≤ ((T \ K).card : ℝ) * f pivot :=
      (Finset.sum_le_sum fun j hj ↦ hf (show pivot ≤ j from by
        simp only [Finset.mem_sdiff, K, Finset.mem_filter, Finset.mem_univ, true_and,
          not_lt] at hj; exact hj.2)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have h2 : ((K \ T).card : ℝ) * f pivot ≤ ∑ j ∈ K \ T, f j :=
      le_trans (by rw [Finset.sum_const, nsmul_eq_mul]) (Finset.sum_le_sum fun j hj ↦ hf (by
        simp only [Finset.mem_sdiff, K, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Nat.le_of_lt hj.1))
    have hTs := (Finset.sum_sdiff (s₁ := T ∩ K) (s₂ := T) Finset.inter_subset_left (f := f)).symm
    have hKs := (Finset.sum_sdiff (s₁ := K ∩ T) (s₂ := K) Finset.inter_subset_left (f := f)).symm
    rw [Finset.sdiff_inter_self_left] at hTs hKs; rw [Finset.inter_comm K T] at hKs
    rw [← hsdiff] at h2; change ∑ j ∈ T, f j ≤ ∑ j ∈ K, f j; linarith
private lemma extremalSup_card_invariant_formula {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {v : Set Ω → ℝ} (hv : IsContinuousCapacity v)
    (g : ℕ → ℝ) (hg : ∀ A : Set Ω, v A = g A.ncard) (α : Equiv.Perm (Fin (Fintype.card Ω)))
    (hα : Antitone fun j : Fin (Fintype.card Ω) ↦ g ((α j).1 + 1) - g (α j).1) (A : Set Ω) :
    extremalSup v hv A =
      ∑ j : Fin (Fintype.card Ω) with j.1 < A.ncard, (g ((α j).1 + 1) - g (α j).1) := by
  classical
  let m := Fintype.card Ω; let d : Fin m → ℝ := fun j ↦ g (j.1 + 1) - g j.1
  have hmeas_sum : ∀ (σ : Fin m ≃ Ω),
      (extremalMeasure v hv (permChain σ) (isGeneratingChain_permChain σ)).real A =
        ∑ i : Fin m with σ i ∈ A, d i := fun σ ↦ by
    rw [extremalMeasure_permChain_real hv σ A]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hg, hg, perm_prefix_ncard σ (i.1 + 1) i.isLt, perm_prefix_ncard σ i.1 i.isLt.le]
  have hle : extremalSup v hv A ≤ ∑ j : Fin m with j.1 < A.ncard, d (α j) := by
    obtain ⟨ℐ, hℐ, hsup⟩ := exists_extremalMeasure_eq_extremalSup_of_fintype hv A
    obtain ⟨σ, rfl⟩ := exists_permChain_eq hℐ; rw [hsup, hmeas_sum σ]
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ σ i ∈ A
    have hS_card : S.card = A.ncard := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective (S : Set (Fin m)) σ.injective]
      congr 1; ext x; simp [S]
    rw [show (∑ i : Fin m with σ i ∈ A, d i) = ∑ j ∈ S.image α.symm, d (α j) by
      symm; rw [Finset.sum_image (fun _ _ _ _ h ↦ α.symm.injective h)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp]
    simpa only [Finset.card_image_of_injective S α.symm.injective, hS_card] using
      sum_subset_le_sum_sorted hα (S.image α.symm)
  have hge : ∑ j : Fin m with j.1 < A.ncard, d (α j) ≤ extremalSup v hv A := by
    let K : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ j.1 < A.ncard
    let S_A : Finset Ω := Finset.univ.filter (· ∈ A)
    have hKc : K.card = A.ncard := fin_lt_filter_card (by
      simpa [Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ A) (Set.toFinite Set.univ))
    have hSc : S_A.card = A.ncard := by rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [S_A]
    let e₁ : {x : Fin m // x ∈ K} ≃ {x : Ω // x ∈ S_A} := Fintype.equivOfCardEq (by simp [hKc, hSc])
    let e₂ : {x : Fin m // x ∉ K} ≃ {x : Ω // x ∉ S_A} := Fintype.equivOfCardEq (by
      simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hKc, hSc]; rfl)
    let τ : Fin m ≃ Ω :=
      (Equiv.sumCompl (· ∈ K)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S_A)))
    let σ : Fin m ≃ Ω := α.symm.trans τ
    have hσ_mem : ∀ j : Fin m, σ (α j) ∈ A ↔ j ∈ K := fun j ↦ by
      change τ (α.symm (α j)) ∈ A ↔ j ∈ K; rw [α.symm_apply_apply]
      by_cases hj : j ∈ K
      · rw [show τ j = (e₁ ⟨j, hj⟩).1 by simp [τ, Equiv.sumCompl, hj]]
        simpa [hj] using (Finset.mem_filter.mp (e₁ ⟨j, hj⟩).2).2
      · rw [show τ j = (e₂ ⟨j, hj⟩).1 by simp [τ, Equiv.sumCompl, hj]]
        have hn := (e₂ ⟨j, hj⟩).2
        simp only [S_A, Finset.mem_filter, Finset.mem_univ, true_and] at hn; simp only [hj, hn]
    rw [show (∑ j : Fin m with j.1 < A.ncard, d (α j)) = ∑ j ∈ K, d (α j) from rfl,
      Finset.sum_bij (fun j _ ↦ α j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hσ_mem j).2 hj⟩)
        (fun _ _ _ _ h ↦ α.injective h) (fun i hi ↦ ⟨α.symm i,
          (hσ_mem (α.symm i)).1 (by simpa using (Finset.mem_filter.mp hi).2), α.apply_symm_apply i⟩)
        (fun _ _ ↦ rfl), ← hmeas_sum σ]
    exact le_extremalSup hv (isGeneratingChain_permChain σ) A
  exact le_antisymm hle hge

/-- **Proposition 5.4** (`\prpa{submodextremeptreprecursion1endfiniteuniform}`): if `v₀` depends
only on set cardinality (`v₀ A = g A.ncard`), then `finiteRec v₀ hv₀ 2 = finiteRec v₀ hv₀ 1` and
`finiteRec v₀ hv₀ 1` is submodular. -/
theorem finiteRec_card_invariant {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {v₀ : Set Ω → ℝ} (hv₀ : IsMonotoneCapacity v₀)
    (hg : ∃ g : ℕ → ℝ, ∀ A : Set Ω, v₀ A = g A.ncard) :
    finiteRec v₀ hv₀ 2 = finiteRec v₀ hv₀ 1 ∧ IsSubmodularCapacity (finiteRec v₀ hv₀ 1) := by
  obtain ⟨g, hg⟩ := hg; let m := Fintype.card Ω; let d : Fin m → ℝ := fun j ↦ g (j.1 + 1) - g j.1
  let α : Equiv.Perm (Fin m) := Tuple.sortDesc d
  have hα : Antitone (fun j : Fin m ↦ d (α j)) := Tuple.antitone_sortDesc d
  let g₁ : ℕ → ℝ := fun r ↦ ∑ j : Fin m with j.1 < r, d (α j)
  have hv₁ : ∀ A : Set Ω, finiteRec v₀ hv₀ 1 A = g₁ A.ncard := fun A ↦
    extremalSup_card_invariant_formula (finiteRec_isContinuousCapacity v₀ hv₀ 0) g hg α hα A
  have hg₁_diff : ∀ j : Fin m, g₁ (j.1 + 1) - g₁ j.1 = d (α j) := fun j ↦ by
    dsimp only [g₁]
    rw [show (Finset.univ.filter fun r : Fin m ↦ r.1 < j.1 + 1) =
      insert j (Finset.univ.filter fun r : Fin m ↦ r.1 < j.1) by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega, Finset.sum_insert (by simp)]; ring
  have hv₂_eq : finiteRec v₀ hv₀ 2 = finiteRec v₀ hv₀ 1 := by
    ext A; rw [finiteRec_succ]
    rw [extremalSup_card_invariant_formula (finiteRec_isContinuousCapacity v₀ hv₀ 1) g₁
      hv₁ (Equiv.refl (Fin m)) (fun i j hij ↦ by simp only [hg₁_diff]; exact hα hij) A, hv₁ A]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [hg₁_diff]; rfl
  refine ⟨hv₂_eq, (extremalSup_eq_self_iff (nonempty_generatingChains_of_fintype Ω)
    (finiteRec_isContinuousCapacity v₀ hv₀ 1)).mp fun A _ ↦ ?_⟩
  rw [← finiteRec_succ, hv₂_eq]

end FiniteStabilization

/-! ### Explicit `m = 4` Counterexample (Table L2797–2829) -/

section CounterexampleFin4

private def maskBit (i : Fin 4) : ℕ := match i with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8
private def mask4 (a0 a1 a2 a3 : Bool) : ℕ :=
  (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) + (if a3 then 8 else 0)
private noncomputable def memBool (A : Set (Fin 4)) (i : Fin 4) : Bool := by
  classical exact decide (i ∈ A)
private noncomputable def setMask (A : Set (Fin 4)) : ℕ :=
  mask4 (memBool A 0) (memBool A 1) (memBool A 2) (memBool A 3)
private def ex4Table₀ : ℕ → ℤ
  | 0 => 0 | 1 => 7 | 2 => 13 | 3 => 17 | 4 => 20 | 5 => 24 | 6 => 28 | 7 => 31
  | 8 => 19 | 9 => 30 | 10 => 34 | 11 => 36 | 12 => 41 | 13 => 42 | 14 => 43 | _ => 44
private def ex4Table₁ : ℕ → ℤ
  | 0 => 0 | 1 => 11 | 2 => 15 | 3 => 17 | 4 => 22 | 5 => 24 | 6 => 28 | 7 => 31
  | 8 => 23 | 9 => 30 | 10 => 34 | 11 => 36 | 12 => 41 | 13 => 42 | 14 => 43 | _ => 44
private def ex4Table₂ : ℕ → ℤ
  | 0 => 0 | 1 => 11 | 2 => 15 | 3 => 18 | 4 => 22 | 5 => 25 | 6 => 29 | 7 => 31
  | 8 => 23 | 9 => 30 | 10 => 34 | 11 => 36 | 12 => 41 | 13 => 42 | 14 => 43 | _ => 44
private def perms24 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1),
    (1, 0, 2, 3), (1, 0, 3, 2), (1, 2, 0, 3), (1, 2, 3, 0), (1, 3, 0, 2), (1, 3, 2, 0),
    (2, 0, 1, 3), (2, 0, 3, 1), (2, 1, 0, 3), (2, 1, 3, 0), (2, 3, 0, 1), (2, 3, 1, 0),
    (3, 0, 1, 2), (3, 0, 2, 1), (3, 1, 0, 2), (3, 1, 2, 0), (3, 2, 0, 1), (3, 2, 1, 0) ]
private def tupleMap (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
  match i with | 0 => q.1 | 1 => q.2.1 | 2 => q.2.2.1 | 3 => q.2.2.2
private def isPerm4 (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  q.1.1 != q.2.1.1 && q.1.1 != q.2.2.1.1 && q.1.1 != q.2.2.2.1 &&
    q.2.1.1 != q.2.2.1.1 && q.2.1.1 != q.2.2.2.1 && q.2.2.1.1 != q.2.2.2.1
private def tupleScore (t : ℕ → ℤ) (q : Fin 4 × Fin 4 × Fin 4 × Fin 4) (s : ℕ) : ℤ :=
  let m0 := maskBit q.1; let m1 := maskBit q.2.1
  let m2 := maskBit q.2.2.1; let m3 := maskBit q.2.2.2
  (if (s / m0) % 2 == 1 then t m0 - t 0 else 0) +
  (if (s / m1) % 2 == 1 then t (m0 + m1) - t m0 else 0) +
  (if (s / m2) % 2 == 1 then t (m0 + m1 + m2) - t (m0 + m1) else 0) +
  (if (s / m3) % 2 == 1 then t 15 - t (m0 + m1 + m2) else 0)
private def checkUpper (t t' : ℕ → ℤ) (s : ℕ) : Bool :=
  perms24.all fun q ↦ decide (tupleScore t q s ≤ t' s)
private def checkLower (t t' : ℕ → ℤ) (s : ℕ) : Bool :=
  perms24.any fun q ↦ decide (tupleScore t q s = t' s)
private lemma mem_perms24_of_inj {f : Fin 4 → Fin 4} (hf : Function.Injective f) :
    (f 0, f 1, f 2, f 3) ∈ perms24 :=
  (by decide : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (a, b, c, d) ∈ perms24) _ _ _ _ (hf.ne (by decide)) (hf.ne (by decide))
    (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
private lemma bij_of_isPerm4 {q : Fin 4 × Fin 4 × Fin 4 × Fin 4} (hq : isPerm4 q = true) :
    Function.Bijective (tupleMap q) := by
  refine Finite.injective_iff_bijective.mp fun i j hij ↦ ?_
  simp only [isPerm4, Bool.and_eq_true, bne_iff_ne, ne_eq] at hq
  fin_cases i <;> fin_cases j <;> simp_all only [tupleMap, Fin.ext_iff] <;>
    exact absurd hij.symm (by tauto)
private lemma mask4_prefixes :
    (∀ a : Fin 4, mask4 (0 == a) (1 == a) (2 == a) (3 == a) = maskBit a) ∧
    (∀ a b : Fin 4, a ≠ b →
      mask4 (0 == a || 0 == b) (1 == a || 1 == b) (2 == a || 2 == b) (3 == a || 3 == b) =
        maskBit a + maskBit b) ∧
    (∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      mask4 (0 == a || 0 == b || 0 == c) (1 == a || 1 == b || 1 == c)
        (2 == a || 2 == b || 2 == c) (3 == a || 3 == b || 3 == c) =
        maskBit a + maskBit b + maskBit c) := by decide
private lemma bit_mask_mem : ∀ (a0 a1 a2 a3 : Bool) (i : Fin 4),
    ((mask4 a0 a1 a2 a3 / maskBit i) % 2 == 1) =
      (match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3) := by decide
private lemma bit_mask_props : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
    mask4 (a0 || b0) (a1 || b1) (a2 || b2) (a3 || b3) =
      mask4 a0 a1 a2 a3 ||| mask4 b0 b1 b2 b3 ∧
    mask4 (a0 && b0) (a1 && b1) (a2 && b2) (a3 && b3) =
      mask4 a0 a1 a2 a3 &&& mask4 b0 b1 b2 b3 ∧
    ((a0 → b0) → (a1 → b1) → (a2 → b2) → (a3 → b3) →
      (mask4 a0 a1 a2 a3 &&& mask4 b0 b1 b2 b3) = mask4 a0 a1 a2 a3) := by decide
private lemma memBool_true {A : Set (Fin 4)} {i : Fin 4} : memBool A i = true ↔ i ∈ A := by
  classical exact decide_eq_true_iff
private lemma setMask_eq_of_iff {A : Set (Fin 4)} {f : Fin 4 → Bool}
    (hf : ∀ i : Fin 4, i ∈ A ↔ f i = true) : setMask A = mask4 (f 0) (f 1) (f 2) (f 3) := by
  have h : ∀ i, memBool A i = f i := fun i ↦ Bool.eq_iff_iff.mpr (memBool_true.trans (hf i))
  simp only [setMask, h]
private lemma setMask_mem_bit (A : Set (Fin 4)) (i : Fin 4) :
    (((setMask A / maskBit i) % 2 == 1) = true) ↔ i ∈ A := by
  have h := congrArg (· = true)
    (bit_mask_mem (memBool A 0) (memBool A 1) (memBool A 2) (memBool A 3) i)
  fin_cases i <;> simpa [setMask, memBool_true] using h
private lemma setMask_lt (A : Set (Fin 4)) : setMask A < 16 := by
  dsimp only [setMask, mask4]; split_ifs <;> omega
private lemma setMask_prefix (σ : Equiv.Perm (Fin 4)) :
    setMask {x | (σ.symm x).1 < 0} = 0 ∧ setMask {x | (σ.symm x).1 < 1} = maskBit (σ 0) ∧
    setMask {x | (σ.symm x).1 < 2} = maskBit (σ 0) + maskBit (σ 1) ∧
    setMask {x | (σ.symm x).1 < 3} = maskBit (σ 0) + maskBit (σ 1) + maskBit (σ 2) ∧
    setMask {x | (σ.symm x).1 < 4} = 15 :=
  ⟨(setMask_eq_of_iff (f := fun _ ↦ false) (by simp)).trans rfl,
   (setMask_eq_of_iff (f := fun i ↦ i == σ 0) fun i ↦ by
     simp only [Set.mem_ofPred_eq, beq_iff_eq, ← σ.symm_apply_eq, Fin.ext_iff, Fin.val_zero]
     omega).trans (mask4_prefixes.1 (σ 0)),
   (setMask_eq_of_iff (f := fun i ↦ i == σ 0 || i == σ 1) fun i ↦ by
     simp only [Set.mem_ofPred_eq, Bool.or_eq_true, beq_iff_eq, ← σ.symm_apply_eq, Fin.ext_iff]
     omega).trans (mask4_prefixes.2.1 (σ 0) (σ 1) (σ.injective.ne (by decide))),
   (setMask_eq_of_iff (f := fun i ↦ i == σ 0 || i == σ 1 || i == σ 2) fun i ↦ by
     simp only [Set.mem_ofPred_eq, Bool.or_eq_true, beq_iff_eq, ← σ.symm_apply_eq, Fin.ext_iff]
     omega).trans (mask4_prefixes.2.2 (σ 0) (σ 1) (σ 2)
       (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))),
   (setMask_eq_of_iff (f := fun _ ↦ true) fun _ ↦ by simp).trans rfl⟩

/-- Explicit 4-point monotone capacity `v₀ : Set (Fin 4) → ℝ` from the Section 5 table
(lines 2797–2829), where `v₁` fails submodularity (`v₁ ≠ v₂`) and `v₂ = v₃` is submodular. -/
noncomputable def ex4Cap₀ (A : Set (Fin 4)) : ℝ := (ex4Table₀ (setMask A) : ℝ)

private lemma int_cast_sup'_eq {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℤ) :
    ((s.sup' hs f : ℤ) : ℝ) = s.sup' hs fun a ↦ (f a : ℝ) :=
  le_antisymm (let ⟨_, ha, hm⟩ := Finset.exists_mem_eq_sup' hs f
    hm ▸ Finset.le_sup' (fun a ↦ (f a : ℝ)) ha)
    (Finset.sup'_le hs _ fun _ ha ↦ Int.cast_mono (Finset.le_sup' f ha))
private lemma extremalSup_table_eq {v : Set (Fin 4) → ℝ} (hv : IsContinuousCapacity v)
    {t : ℕ → ℤ} (hvt : ∀ A : Set (Fin 4), v A = (t (setMask A) : ℝ))
    {t' : ℕ → ℤ} (hupper : ∀ s : Fin 16, checkUpper t t' s.1 = true)
    (hlower : ∀ s : Fin 16, checkLower t t' s.1 = true) (A : Set (Fin 4)) :
    extremalSup v hv A = (t' (setMask A) : ℝ) := by
  classical
  rw [extremalSup_eq_sup'_perm hv A]
  let score : Equiv.Perm (Fin 4) → ℤ := fun σ ↦ tupleScore t (σ 0, σ 1, σ 2, σ 3) (setMask A)
  have hscore_eq : ∀ σ : Equiv.Perm (Fin 4),
      (∑ i : Fin 4 with σ i ∈ A,
        (v {x | (σ.symm x).1 < i.1 + 1} - v {x | (σ.symm x).1 < i.1})) = (score σ : ℝ) := by
    intro σ; rw [Finset.sum_filter, Fin.sum_univ_four]; have hp := setMask_prefix σ
    simp only [Fin.val_zero, zero_add, Fin.val_one, Nat.reduceAdd, Fin.val_two,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, hvt, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2,
      ← setMask_mem_bit A]
    dsimp only [score, tupleScore]; push_cast; split_ifs <;> ring
  rw [Finset.sup'_congr Finset.univ_nonempty rfl (fun σ _ ↦ hscore_eq σ), ← int_cast_sup'_eq]
  refine congrArg Int.cast (le_antisymm (Finset.sup'_le _ _ fun σ _ ↦ of_decide_eq_true <|
      List.all_eq_true.mp (hupper ⟨setMask A, setMask_lt A⟩) _ (mem_perms24_of_inj σ.injective)) ?_)
  obtain ⟨q, hq, hqeq⟩ := List.any_eq_true.mp (hlower ⟨setMask A, setMask_lt A⟩)
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective (tupleMap q)
    (bij_of_isPerm4 (List.all_eq_true.mp (by rfl : perms24.all isPerm4 = true) q hq))
  rw [← of_decide_eq_true hqeq, show q = (σ 0, σ 1, σ 2, σ 3) by simp [σ, tupleMap]]
  exact Finset.le_sup' score (Finset.mem_univ σ)
private lemma ex4Table_checks :
    (∀ s₁ s₂ : Fin 16, (s₁.1 &&& s₂.1) = s₁.1 → ex4Table₀ s₁.1 ≤ ex4Table₀ s₂.1) ∧
    (∀ s : Fin 16, checkUpper ex4Table₀ ex4Table₁ s.1 = true) ∧
    (∀ s : Fin 16, checkLower ex4Table₀ ex4Table₁ s.1 = true) ∧
    (∀ s : Fin 16, checkUpper ex4Table₁ ex4Table₂ s.1 = true) ∧
    (∀ s : Fin 16, checkLower ex4Table₁ ex4Table₂ s.1 = true) ∧
    (∀ s₁ s₂ : Fin 16, ex4Table₂ (s₁.1 ||| s₂.1) + ex4Table₂ (s₁.1 &&& s₂.1) ≤
      ex4Table₂ s₁.1 + ex4Table₂ s₂.1) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, by decide⟩ <;> intro s <;> fin_cases s <;> rfl

/-- Monotonicity of `ex4Cap₀`. -/
theorem ex4Cap₀_isMonotoneCapacity : IsMonotoneCapacity ex4Cap₀ :=
  ⟨by simp [ex4Cap₀, setMask, mask4, memBool_true, ex4Table₀], fun A B _ _ hAB ↦
    let hm : ∀ i, memBool A i = true → memBool B i = true :=
      fun _ h ↦ memBool_true.mpr (hAB (memBool_true.mp h))
    Int.cast_mono (ex4Table_checks.1 ⟨setMask A, setMask_lt A⟩ ⟨setMask B, setMask_lt B⟩
      ((bit_mask_props _ _ _ _ _ _ _ _).2.2 (hm 0) (hm 1) (hm 2) (hm 3)))⟩

/-- Explicit `m = 4` counterexample (table at lines 2797–2829): `ex4Cap₀` is monotone,
`v₁ {0, 1} = 17 ≠ 18 = v₂ {0, 1}`, `v₁` is not submodular, and `v₂` is submodular with `v₃ = v₂`. -/
theorem exists_fin4_finiteRec_one_ne_two :
    ∃ (v₀ : Set (Fin 4) → ℝ) (hv₀ : IsMonotoneCapacity v₀),
      finiteRec v₀ hv₀ 1 {0, 1} = 17 ∧ finiteRec v₀ hv₀ 2 {0, 1} = 18 ∧
      finiteRec v₀ hv₀ 1 ≠ finiteRec v₀ hv₀ 2 ∧ ¬ IsSubmodularCapacity (finiteRec v₀ hv₀ 1) ∧
      IsSubmodularCapacity (finiteRec v₀ hv₀ 2) ∧ finiteRec v₀ hv₀ 3 = finiteRec v₀ hv₀ 2 := by
  have hv₀ := ex4Cap₀_isMonotoneCapacity
  have hv₁ : ∀ A : Set (Fin 4), finiteRec ex4Cap₀ hv₀ 1 A = (ex4Table₁ (setMask A) : ℝ) := fun A ↦
    extremalSup_table_eq (finiteRec_isContinuousCapacity ex4Cap₀ hv₀ 0)
      (fun _ ↦ rfl) ex4Table_checks.2.1 ex4Table_checks.2.2.1 A
  have hv₂ : ∀ A : Set (Fin 4), finiteRec ex4Cap₀ hv₀ 2 A = (ex4Table₂ (setMask A) : ℝ) := fun A ↦
    extremalSup_table_eq (finiteRec_isContinuousCapacity ex4Cap₀ hv₀ 1)
      hv₁ ex4Table_checks.2.2.2.1 ex4Table_checks.2.2.2.2.1 A
  have hm01 : setMask ({0, 1} : Set (Fin 4)) = 3 := by simp [setMask, mask4, memBool_true]
  have hv₁_01 : finiteRec ex4Cap₀ hv₀ 1 {0, 1} = 17 := by rw [hv₁, hm01]; norm_num [ex4Table₁]
  have hv₂_01 : finiteRec ex4Cap₀ hv₀ 2 {0, 1} = 18 := by rw [hv₂, hm01]; norm_num [ex4Table₂]
  have hne : finiteRec ex4Cap₀ hv₀ 1 ≠ finiteRec ex4Cap₀ hv₀ 2 := fun h ↦ by
    linarith [congrFun h {0, 1}]
  have hnot_sub₁ : ¬ IsSubmodularCapacity (finiteRec ex4Cap₀ hv₀ 1) := fun hsub ↦ by
    have h := hsub.submodular (MeasurableSet.of_discrete (s := ({0, 1} : Set (Fin 4))))
      (MeasurableSet.of_discrete (s := ({0, 2} : Set (Fin 4))))
    rw [show ({0, 1} : Set (Fin 4)) ∪ {0, 2} = {0, 1, 2} by ext x; fin_cases x <;> decide,
      show ({0, 1} : Set (Fin 4)) ∩ {0, 2} = {0} by ext x; fin_cases x <;> decide,
      hv₁, hv₁, hv₁, hv₁, hm01,
      show setMask ({0} : Set (Fin 4)) = 1 by simp [setMask, mask4, memBool_true],
      show setMask ({0, 2} : Set (Fin 4)) = 5 by simp [setMask, mask4, memBool_true],
      show setMask ({0, 1, 2} : Set (Fin 4)) = 7 by simp [setMask, mask4, memBool_true]] at h
    norm_num [ex4Table₁] at h
  have hsub₂ : IsSubmodularCapacity (finiteRec ex4Cap₀ hv₀ 2) := by
    refine ⟨finiteRec_isMonotoneCapacity ex4Cap₀ hv₀ 2, fun A B _ _ ↦ ?_⟩
    have hU : setMask (A ∪ B) = setMask A ||| setMask B :=
      (setMask_eq_of_iff (A := A ∪ B) (f := fun i ↦ memBool A i || memBool B i)
        (by simp [memBool_true, Bool.or_eq_true])).trans (bit_mask_props _ _ _ _ _ _ _ _).1
    have hI : setMask (A ∩ B) = setMask A &&& setMask B :=
      (setMask_eq_of_iff (A := A ∩ B) (f := fun i ↦ memBool A i && memBool B i)
        (by simp [memBool_true, Bool.and_eq_true])).trans (bit_mask_props _ _ _ _ _ _ _ _).2.1
    simp only [hv₂, hU, hI]
    simpa only [Int.cast_add] using
      Int.cast_mono (R := ℝ) (ex4Table_checks.2.2.2.2.2 ⟨setMask A, setMask_lt A⟩
        ⟨setMask B, setMask_lt B⟩)
  exact ⟨ex4Cap₀, hv₀, hv₁_01, hv₂_01, hne, hnot_sub₁, hsub₂,
    finiteRec_eq_of_isSubmodularCapacity hv₀ hsub₂ 3 (by omega)⟩

end CounterexampleFin4

end Papers.arxiv_2509_11033
