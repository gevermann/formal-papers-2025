module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Arthur Paul Pedersen and Samuel Allen Alexander, "Formal Power Series Representations in
Probability and Expected Utility Theory", arXiv:2508.00294 (v1), https://arxiv.org/abs/2508.00294.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2508_00294/README.md. -/

public import Papers.arxiv_2508_00294.Representability

/-!
# Representability Prose Characterizations and Errata (`arxiv-2508.00294`, Sections 1 & 5)

Prose definition equivalences and formal counterexamples for the statement discrepancies in
Section 1 and Section 5 (`sec:Representability`) of Pedersen and Alexander (`arXiv:2508.00294`):
1. **Archimedean order and completeness**: `archimedean_iff_paper_archimedean` and
   `isArchimedeanComplete_iff_archEquiv`.
2. **Levi–Civita sequence characterization**: `isLeviCivita_iff_finite_or_exists_strictMono_tendsto`
   and `not_exists_strictMono_tendsto_nonLeviCivitaSeries`.
3. **Archimedean equivalence vs. relative infinitesimality**:
   `not_archEquiv_and_archInfinitesimal` and `archEquiv_ne_archInfinitesimal`.
4. **Non-divisibility, non-real-closedness of `Lex ℝ⟦ℤ[u - A]⟧`, and non-algebraicity of
   `Lex ℝ⟦ℚ[u - A]⟧`**: `not_divisible_intSpanNegSub_of_ne`,
   `not_isRealClosed_lexIntSpanNegSub_of_ne`, and `not_isRealClosure_lexRatSpanNegSub_laurent` on
   `laurentTwoSpace = span_ℝ {1, X}`.
5. **Failure of field-extension minimality for `|A| ≥ 3` vs. the Archimedean `|A| = 1` base case**:
   `exists_strictMono_addMonoidHom_of_strictMono_ringHom`, `laurentSeries_embeds_laurentThreeSpace`,
   `hahnRat_embeds_laurentThreeSpace`, `not_exists_strictMono_ringHom_intSpan_to_laurent`,
   `not_exists_strictMono_ringHom_ratSpan_to_hahnRat`,
   `exists_strictMono_ringHom_lexIntSpan_singleton`, and
   `exists_strictMono_ringHom_lexSpans_of_archimedean`.

## Main declarations

- `archimedean_iff_paper_archimedean`, `isArchimedeanComplete_iff_archEquiv`
- `isLeviCivita_iff_finite_or_exists_strictMono_tendsto`,
  `not_exists_strictMono_tendsto_nonLeviCivitaSeries`
- `not_archEquiv_and_archInfinitesimal`, `archEquiv_ne_archInfinitesimal`
- `zsmul_sum_eq_zero_of_isArchimedeanSelection`, `not_divisible_intSpanNegSub_of_ne`,
  `not_isRealClosed_lexIntSpanNegSub_of_ne`, `laurentTwoSpace`, `laurentTwoSelection`,
  `not_isRealClosure_lexRatSpanNegSub_laurent`
- `exists_strictMono_addMonoidHom_of_strictMono_ringHom`, `laurentThreeSpace`,
  `laurentThreeSelection`, `laurentSeries_embeds_laurentThreeSpace`,
  `hahnRat_embeds_laurentThreeSpace`, `not_exists_strictMono_ringHom_intSpan_to_laurent`,
  `not_exists_strictMono_ringHom_ratSpan_to_hahnRat`,
  `exists_strictMono_ringHom_lexIntSpan_singleton`,
  `exists_strictMono_ringHom_lexSpans_of_archimedean`

## Source correspondence & errata

`main.tex` (Section 1, lines 261–263; Section 5
`\label{sec:Representability}`, lines 630–767).

Source discrepancies (statement discrepancies formalized in this module):
1. In the Levi–Civita example, $\sum_{n=0}^\infty s_{r_n}\epsilon^{r_n}$ with $(r_n)$ strictly
   increasing and unbounded characterizes `leviCivitaSubfield` rather than all of `HahnSeries ℚ ℝ`.
2. In the Archimedean equivalence definition, relative infinitesimality is written with $\bowtie$
   where $\iless$ is meant.
3. In Theorem `thm:HH` (HH3) and its concluding sentence, `Lex ℝ⟦ratSpanNegSub A u⟧` is real closed
   but not algebraic over `Lex ℝ⟦intSpanNegSub A u⟧` when `V` has at least two Archimedean classes,
   and `Lex ℝ⟦intSpanNegSub A u⟧` is not real closed whenever `A` has an element distinct from `u`.
4. In Section 1 and Theorem `thm:HH`, the minimality claim holds when `V` is Archimedean
   (`|A| = 1`), whereas for `|A| ≥ 3` an embedding of `V` into an ordered field need not preserve
   `ℤ`-linear independence of `u - A` in the valuation group.
-/

@[expose] public section

open scoped HahnSeries LaurentSeries
open PaperLib

universe u

namespace Papers.arxiv_2508_00294

open scoped Papers.arxiv_2508_00294

/-! ### Prose characterizations of Archimedean order and completeness -/

section ProseEquivalences

/-- Equivalence between Mathlib's `Archimedean V` and the pairwise strict Archimedean condition
`|a₂| < n • |a₁|` for all nonzero `a₁, a₂ : V`. -/
theorem archimedean_iff_paper_archimedean {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] :
    Archimedean V ↔ ∀ a₁ a₂ : V, a₁ ≠ 0 → a₂ ≠ 0 → ∃ n : ℕ, |a₂| < n • |a₁| := by
  constructor
  · intro harch a₁ a₂ ha₁ _
    have hpos : 0 < |a₁| := abs_pos.mpr ha₁
    obtain ⟨n, hn⟩ := harch.arch |a₂| hpos
    refine ⟨n + 1, hn.trans_lt ?_⟩
    rw [succ_nsmul]
    exact lt_add_of_pos_right (n • |a₁|) hpos
  · intro h
    refine ⟨fun x y hy ↦ ?_⟩
    rcases le_or_gt x 0 with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · obtain ⟨n, hn⟩ := h y x hy.ne' hx.ne'
      rw [abs_of_pos hx, abs_of_pos hy] at hn
      exact ⟨n, hn.le⟩

/-- Characterization of `Field.IsArchimedeanComplete K` in terms of `archEquiv`: every strictly
monotone ring homomorphism `f : K →+* K'` into a same-universe strictly ordered field whose image
meets every `archEquiv`-class of `K'` is surjective. -/
theorem isArchimedeanComplete_iff_archEquiv {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    Field.IsArchimedeanComplete K ↔
      ∀ {K' : Type u} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K']
        (f : K →+* K'), StrictMono f →
          (∀ x : K', ∃ a : K, archEquiv x (f a)) →
          Function.Surjective f := by
  rw [Field.isArchimedeanComplete_iff]
  exact ⟨fun h K' _ _ _ f hf harch ↦
      h f hf fun x ↦ let ⟨a, ha⟩ := harch x; ⟨a, archEquiv_iff_mk_eq.mp ha⟩,
    fun h K' _ _ _ f hf harch ↦
      h f hf fun x ↦ let ⟨a, ha⟩ := harch x; ⟨a, archEquiv_iff_mk_eq.mpr ha⟩⟩

end ProseEquivalences

/-! ### Levi–Civita sequence characterization and counterexample -/

section LeviCivitaCharacterization

private lemma nonempty_gt_of_infinite_leftFinite {S : Set ℚ}
    (hlf : ∀ q : ℚ, {r ∈ S | r ≤ q}.Finite) (hinf : S.Infinite) (q : ℚ) :
    {r ∈ S | q < r}.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  refine hinf ((hlf q).subset fun r hr ↦ ⟨hr, ?_⟩)
  by_contra! hgt
  have hmem : r ∈ {x ∈ S | q < x} := ⟨hr, hgt⟩
  rw [hempty] at hmem
  exact hmem

private noncomputable def enumLeftFiniteSet (S : Set ℚ) (hwf : S.IsWF)
    (hlf : ∀ q : ℚ, {r ∈ S | r ≤ q}.Finite) (hinf : S.Infinite) : ℕ → ℚ
  | 0 => hwf.min hinf.nonempty
  | n + 1 =>
      (hwf.mono (Set.sep_subset _ _)).min
        (nonempty_gt_of_infinite_leftFinite hlf hinf (enumLeftFiniteSet S hwf hlf hinf n))

private lemma isLeviCivita_of_support_subset_range {f : HahnSeries ℚ ℝ} {r : ℕ → ℚ}
    (hr_tendsto : Filter.Tendsto r Filter.atTop Filter.atTop)
    (hsub : f.support ⊆ Set.range r) : IsLeviCivita f := by
  intro q
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hr_tendsto) (q + 1)
  refine ((Finset.range N).finite_toSet.image r).subset fun y ⟨hy_supp, hy_le⟩ ↦ ?_
  obtain ⟨n, rfl⟩ := hsub hy_supp
  refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
  by_contra! hn
  linarith [hN n hn]

/-- A rational Hahn series `f : HahnSeries ℚ ℝ` belongs to the Levi–Civita subfield (`IsLeviCivita`)
if and only if either `f.support` is finite or `f.support` is the range of a strictly increasing
unbounded sequence `r : ℕ → ℚ`. -/
theorem isLeviCivita_iff_finite_or_exists_strictMono_tendsto (f : HahnSeries ℚ ℝ) :
    IsLeviCivita f ↔
      f.support.Finite ∨
        ∃ r : ℕ → ℚ, StrictMono r ∧ Filter.Tendsto r Filter.atTop Filter.atTop ∧
          Set.range r = f.support := by
  constructor
  · intro hlc
    by_cases hfin : f.support.Finite
    · exact .inl hfin
    · have hinf : f.support.Infinite := hfin
      let r := enumLeftFiniteSet f.support f.isWF_support hlc hinf
      have hr_mem : ∀ n : ℕ, r n ∈ f.support := fun n ↦ by
        cases n with
        | zero => exact f.isWF_support.min_mem hinf.nonempty
        | succ n =>
          exact ((f.isWF_support.mono (Set.sep_subset _ _)).min_mem
            (nonempty_gt_of_infinite_leftFinite hlc hinf (r n))).1
      have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun n ↦
        ((f.isWF_support.mono (Set.sep_subset _ _)).min_mem
          (nonempty_gt_of_infinite_leftFinite hlc hinf (r n))).2
      have hr_tendsto : Filter.Tendsto r Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro q
        by_contra! hlt
        have hall : ∀ n : ℕ, r n ≤ q := fun n ↦
          let ⟨m, hnm, hmq⟩ := hlt n; (hr_mono.monotone hnm).trans hmq.le
        exact (Set.infinite_range_of_injective hr_mono.injective)
          ((hlc q).subset <| by rintro _ ⟨n, rfl⟩; exact ⟨hr_mem n, hall n⟩)
      refine .inr ⟨r, hr_mono, hr_tendsto, Set.Subset.antisymm ?_ fun x hx ↦ ?_⟩
      · rintro _ ⟨n, rfl⟩; exact hr_mem n
      · by_contra hx_not
        have hlt_all : ∀ n : ℕ, r n < x := fun n ↦ by
          induction n with
          | zero =>
            exact (f.isWF_support.min_le hinf.nonempty hx).lt_of_ne fun heq ↦ hx_not ⟨0, heq⟩
          | succ n ih =>
            exact ((f.isWF_support.mono (Set.sep_subset _ _)).min_le
              (nonempty_gt_of_infinite_leftFinite hlc hinf (r n)) ⟨hx, ih⟩).lt_of_ne
              fun heq ↦ hx_not ⟨n + 1, heq⟩
        obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hr_tendsto) x
        exact (hlt_all N).not_ge (hN N le_rfl)
  · rintro (hfin | ⟨r, _, hr_tendsto, hr_range⟩)
    · exact fun q ↦ hfin.subset (Set.sep_subset _ _)
    · exact isLeviCivita_of_support_subset_range hr_tendsto hr_range.symm.subset

/-- The rational Hahn series `nonLeviCivitaSeries = ∑_{n=0}^∞ ε^{1 - 1/(n+1)}` in `HahnSeries ℚ ℝ`
cannot be written over any strictly increasing unbounded sequence `r : ℕ → ℚ`. -/
theorem not_exists_strictMono_tendsto_nonLeviCivitaSeries :
    ¬ ∃ r : ℕ → ℚ, StrictMono r ∧ Filter.Tendsto r Filter.atTop Filter.atTop ∧
        nonLeviCivitaSeries.support ⊆ Set.range r :=
  fun ⟨_, _, hr_tendsto, hsub⟩ ↦
    not_isLeviCivita_nonLeviCivitaSeries (isLeviCivita_of_support_subset_range hr_tendsto hsub)

end LeviCivitaCharacterization

/-! ### Archimedean equivalence vs. relative infinitesimality -/

section ArchimedeanNotationDiscrepancy

/-- `archEquiv` and `archInfinitesimal` are mutually exclusive on every ordered group `V`. -/
theorem not_archEquiv_and_archInfinitesimal {V : Type*} [AddCommGroup V] [LinearOrder V]
    (u v : V) : ¬ (archEquiv u v ∧ archInfinitesimal u v) :=
  fun ⟨heq, hinf⟩ ↦ heq.1 hinf

/-- Witness on `ℝ` separating `archEquiv` from `archInfinitesimal`: `(1 : ℝ)` is Archimedean
equivalent to `(1 : ℝ)` (`1 ⋈ 1`) and not infinitesimal relative to `(1 : ℝ)` (`¬ (1 ≪ 1)`). -/
theorem archEquiv_ne_archInfinitesimal :
    ∃ u v : ℝ, archEquiv u v ∧ ¬ archInfinitesimal u v := by
  refine ⟨1, 1, equivalence_archEquiv.refl 1, ?_⟩
  rw [archInfinitesimal_iff]
  intro h
  simpa using h 1

end ArchimedeanNotationDiscrepancy

/-! ### Non-divisibility, non-real-closedness of `ℤ[u - A]`, and non-algebraicity of `ℚ[u - A]` -/

section RealClosureDiscrepancies

section IntLinearIndependence

private lemma exists_finset_zsmul_of_mem_closure {V : Type*} [AddCommGroup V] {A : Set V} {y : V}
    (hy : y ∈ AddSubgroup.closure A) :
    ∃ s : Finset V, (s : Set V) ⊆ A ∧ ∃ c : V → ℤ, y = ∑ x ∈ s, c x • x := by
  classical
  let H : AddSubgroup V :=
    { carrier := {z : V | ∃ s : Finset V, (s : Set V) ⊆ A ∧ ∃ c : V → ℤ, z = ∑ x ∈ s, c x • x}
      zero_mem' := ⟨∅, by simp, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨s₁, hs₁, c₁, rfl⟩ ⟨s₂, hs₂, c₂, rfl⟩
        refine ⟨s₁ ∪ s₂, ?_, fun x ↦ (if x ∈ s₁ then c₁ x else 0) + (if x ∈ s₂ then c₂ x else 0),
          ?_⟩
        · rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂
        · simp_rw [add_zsmul, Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_subset Finset.subset_union_left (fun x _ hx ↦ by simp [hx])]
            exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
          · rw [← Finset.sum_subset Finset.subset_union_right (fun x _ hx ↦ by simp [hx])]
            exact Finset.sum_congr rfl fun x hx ↦ by simp [hx]
      neg_mem' := fun ⟨s, hs, c, hc⟩ ↦
        ⟨s, hs, fun x ↦ -c x, by rw [hc, ← Finset.sum_neg_distrib]; simp⟩ }
  have hle : AddSubgroup.closure A ≤ H := by
    rw [AddSubgroup.closure_le]
    exact fun a ha ↦ ⟨{a}, by simp [ha], fun _ ↦ 1, by simp⟩
  exact hle hy

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]

private lemma abs_nsmul_eq (n : ℕ) (x : V) : |n • x| = n • |x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    rcases le_total 0 x with hx | hx
    · have hn0 : 0 ≤ n • x := nsmul_nonneg hx n
      rw [abs_of_nonneg (add_nonneg hn0 hx), abs_of_nonneg hx, ← abs_of_nonneg hn0, ih]
    · have hn0 : n • x ≤ 0 := nsmul_nonpos hx n
      rw [abs_of_nonpos (add_nonpos hn0 hx), neg_add, ← abs_of_nonpos hn0, ih, abs_of_nonpos hx]

private lemma abs_zsmul_eq_natAbs_nsmul (k : ℤ) (x : V) :
    |k • x| = k.natAbs • |x| := by
  cases k with
  | ofNat n => simpa [natCast_zsmul] using abs_nsmul_eq n x
  | negSucc n =>
    rw [negSucc_zsmul, abs_neg]
    exact abs_nsmul_eq (n + 1) x

private lemma mk_zsmul_eq_mk {k : ℤ} (hk : k ≠ 0) (x : V) :
    ArchimedeanClass.mk (k • x) = ArchimedeanClass.mk x := by
  rw [ArchimedeanClass.mk_eq_mk]
  have hpos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
  refine ⟨⟨1, ?_⟩, ⟨k.natAbs, ?_⟩⟩
  · rw [one_smul, abs_zsmul_eq_natAbs_nsmul]
    simpa only [one_smul] using nsmul_le_nsmul_left (abs_nonneg x) hpos
  · rw [abs_zsmul_eq_natAbs_nsmul]

private lemma lt_mk_sum_of_forall_lt {ι : Type*} {s : Finset ι} {f : ι → V}
    {m : ArchimedeanClass V} (hm : m < ⊤)
    (h : ∀ i ∈ s, m < ArchimedeanClass.mk (f i)) :
    m < ArchimedeanClass.mk (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hm
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (lt_min (h a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))).trans_le
      (ArchimedeanClass.min_le_mk_add (f a) _)

/-- Elements of any selection `A` of Archimedean representatives are `ℤ`-linearly independent. -/
theorem zsmul_sum_eq_zero_of_isArchimedeanSelection {A : Set V} (hA : IsArchimedeanSelection A)
    {s : Finset V} (hs : (s : Set V) ⊆ A) {c : V → ℤ}
    (hsum : ∑ x ∈ s, c x • x = 0) : ∀ x ∈ s, c x = 0 := by
  classical
  by_contra! hne
  obtain ⟨w, hw_s, hcw⟩ := hne
  let s' : Finset V := s.filter fun x ↦ c x ≠ 0
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    s'.exists_min_image ArchimedeanClass.mk ⟨w, Finset.mem_filter.mpr ⟨hw_s, hcw⟩⟩
  obtain ⟨hx₀_s, hcx₀⟩ := Finset.mem_filter.mp hx₀_mem
  have hx₀_A : x₀ ∈ A := hs hx₀_s
  have hx₀_lt_top : ArchimedeanClass.mk x₀ < ⊤ :=
    lt_top_iff_ne_top.mpr (ArchimedeanClass.mk_eq_top_iff.not.mpr (hA.1 x₀ hx₀_A))
  have hsplit : c x₀ • x₀ = -∑ y ∈ s.erase x₀, c y • y :=
    eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase s (fun y ↦ c y • y) hx₀_s).trans hsum)
  have hlt_rhs : ArchimedeanClass.mk x₀ < ArchimedeanClass.mk (∑ y ∈ s.erase x₀, c y • y) := by
    refine lt_mk_sum_of_forall_lt hx₀_lt_top fun y hy ↦ ?_
    obtain ⟨hy_ne, hy_s⟩ := Finset.mem_erase.mp hy
    by_cases hcy : c y = 0
    · simpa [hcy] using hx₀_lt_top
    · rw [mk_zsmul_eq_mk hcy]
      refine (hx₀_min y (Finset.mem_filter.mpr ⟨hy_s, hcy⟩)).lt_of_ne fun heq ↦ hy_ne.symm ?_
      exact hA.2.2 x₀ hx₀_A y (hs hy_s) (archEquiv_iff_mk_eq.mpr heq)
  have hmk_eq : ArchimedeanClass.mk (c x₀ • x₀) =
      ArchimedeanClass.mk (∑ y ∈ s.erase x₀, c y • y) := by
    rw [hsplit, ArchimedeanClass.mk_neg]
  rw [mk_zsmul_eq_mk hcx₀] at hmk_eq
  exact hlt_rhs.ne hmk_eq

/-- Whenever `A` is a selection of positive Archimedean representatives, `u ∈ A`, and `A` contains
an element `v ≠ u`, the integer-span subgroup `intSpanNegSub A u` is not `2`-divisible. -/
theorem not_divisible_intSpanNegSub_of_ne {A : Set V} (hA : IsPosArchimedeanSelection A)
    {u : V} (hu : u ∈ A) (hne : ∃ v ∈ A, v ≠ u) :
    ¬ ∀ g : intSpanNegSub A u, ∃ d : intSpanNegSub A u, 2 • d = g := by
  classical
  obtain ⟨v, hv, hvu⟩ := hne
  intro hdiv
  obtain ⟨d, hd⟩ := hdiv ⟨u - v, AddSubgroup.subset_closure ⟨v, hv, rfl⟩⟩
  have hd_cl : d.1 ∈ AddSubgroup.closure A := by
    have hle : intSpanNegSub A u ≤ AddSubgroup.closure A := by
      rw [intSpanNegSub_def, AddSubgroup.closure_le]
      rintro _ ⟨w, hw, rfl⟩
      exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure hu) (AddSubgroup.subset_closure hw)
    exact hle d.2
  obtain ⟨s, hs, c, hdc⟩ := exists_finset_zsmul_of_mem_closure hd_cl
  let t : Finset V := insert u (insert v s)
  have ht : (t : Set V) ⊆ A := by
    intro x hx
    simp only [t, Finset.mem_coe, Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hxs <;> [exact hu; exact hv; exact hs hxs]
  let c' : V → ℤ := fun x ↦
    (if x ∈ s then 2 * c x else 0) - (if x = u then 1 else 0) + (if x = v then 1 else 0)
  have hsum_zero : ∑ x ∈ t, c' x • x = 0 := by
    have hd_val : (2 : ℤ) • d.1 = u - v := by
      simpa [two_zsmul, two_nsmul] using congrArg Subtype.val hd
    have hst : s ⊆ t := (Finset.subset_insert v s).trans (Finset.subset_insert u _)
    have hsum_s : ∑ x ∈ t, (if x ∈ s then 2 * c x else 0) • x = (2 : ℤ) • d.1 := by
      rw [← Finset.sum_subset hst (fun x _ hx ↦ by simp [hx]), hdc, Finset.smul_sum]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [hx, mul_zsmul]
    have hsum_u : ∑ x ∈ t, (if x = u then (1 : ℤ) else 0) • x = u := by
      rw [Finset.sum_eq_single u (fun b _ hbu ↦ by simp [hbu])
        (fun h ↦ (h (Finset.mem_insert_self u _)).elim)]; simp
    have hsum_v : ∑ x ∈ t, (if x = v then (1 : ℤ) else 0) • x = v := by
      rw [Finset.sum_eq_single v (fun b _ hbv ↦ by simp [hbv])
        (fun h ↦ (h (Finset.mem_insert_of_mem (Finset.mem_insert_self v s))).elim)]; simp
    have hexpand : ∑ x ∈ t, c' x • x =
        (∑ x ∈ t, (if x ∈ s then 2 * c x else 0) • x) -
          (∑ x ∈ t, (if x = u then (1 : ℤ) else 0) • x) +
          (∑ x ∈ t, (if x = v then (1 : ℤ) else 0) • x) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by simp only [c', add_zsmul, sub_zsmul]; abel
    rw [hexpand, hsum_s, hsum_u, hsum_v, hd_val]; abel
  have hcv := zsmul_sum_eq_zero_of_isArchimedeanSelection hA.1 ht hsum_zero v
    (Finset.mem_insert_of_mem (Finset.mem_insert_self v s))
  simp only [c', hvu, ite_false, sub_zero, ite_true] at hcv
  by_cases hvs : v ∈ s
  · rw [ite_eq_left hvs] at hcv; omega
  · rw [ite_eq_right hvs] at hcv; omega

/-- Whenever `A` is a selection of positive Archimedean representatives, `u ∈ A`, and `A` contains
an element `v ≠ u`, the Hahn lexical field `Lex ℝ⟦intSpanNegSub A u⟧` is not real closed. -/
theorem not_isRealClosed_lexIntSpanNegSub_of_ne {A : Set V} (hA : IsPosArchimedeanSelection A)
    {u : V} (hu : u ∈ A) (hne : ∃ v ∈ A, v ≠ u) :
    ¬ IsRealClosed (Lex ℝ⟦intSpanNegSub A u⟧) := by
  intro hrc
  let e : Lex ℝ⟦intSpanNegSub A u⟧ ≃+* ℝ⟦intSpanNegSub A u⟧ :=
    RingEquiv.mk ofLex (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have : IsRealClosed ℝ⟦intSpanNegSub A u⟧ := e.isRealClosed
  exact not_divisible_intSpanNegSub_of_ne hA hu hne fun g ↦
    HahnSeries.divisible_of_isRealClosed ℝ g 2 Nat.two_pos

end IntLinearIndependence

section MonomialSubspaces

private lemma coeff_smul_laurent (r : ℝ) (f : ℝ⸨X⸩) (k : ℤ) :
    (r • f).coeff k = r * f.coeff k := by
  rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul]
  change (HahnSeries.ofPowerSeries ℤ ℝ (algebraMap ℝ (PowerSeries ℝ) r) * f).coeff k = _
  rw [PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

private noncomputable def laurentCoeffLinearMap (k : ℤ) : Lex ℝ⸨X⸩ →ₗ[ℝ] ℝ where
  toFun x := (ofLex x).coeff k
  map_add' _ _ := by simp
  map_smul' r x := coeff_smul_laurent r (ofLex x) k

@[simp]
private lemma laurentCoeffLinearMap_apply (k : ℤ) (x : Lex ℝ⸨X⸩) :
    laurentCoeffLinearMap k x = (ofLex x).coeff k := rfl

private lemma isPosArchimedeanSelection_of_monomialSubspace
    (M : Submodule ℝ (Lex ℝ⸨X⸩)) (S : Finset ℤ)
    (hmem : ∀ k ∈ S, toLex (HahnSeries.single k (1 : ℝ)) ∈ M)
    (hsupp : ∀ x ∈ M, (ofLex x).support ⊆ (S : Set ℤ)) :
    IsPosArchimedeanSelection
      {v : M | ∃ k ∈ S, v.1 = toLex (HahnSeries.single k (1 : ℝ))} := by
  have hpos_single (k : ℤ) : (0 : Lex ℝ⸨X⸩) < toLex (HahnSeries.single k (1 : ℝ)) := by
    refine (HahnSeries.lt_iff _ _).mpr ⟨k, fun j hj ↦ ?_, by simp⟩
    simp [HahnSeries.coeff_single_of_ne hj.ne]
  have hsub_equiv {x y : M} : archEquiv x y ↔ archEquiv x.1 y.1 := by
    simp only [archEquiv_iff, archInfinitesimal_iff]; rfl
  rw [isPosArchimedeanSelection_def, isArchimedeanSelection_def]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro v ⟨k, _, hvk⟩ hv0
    exact (hpos_single k).ne' (by simpa [hvk] using congrArg Subtype.val hv0)
  · intro x hx0
    have hx_val : ofLex x.1 ≠ 0 := fun h0 ↦ hx0 (Subtype.ext (ofLex.injective h0))
    let k : ℤ := (ofLex x.1).order
    have hk_S : k ∈ S := hsupp x.1 x.2
      ((HahnSeries.mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hx_val))
    refine ⟨⟨toLex (HahnSeries.single k (1 : ℝ)), hmem k hk_S⟩, ⟨k, hk_S, rfl⟩, ?_⟩
    rw [hsub_equiv, archEquiv_iff_mk_eq, HahnSeries.archimedeanClassMk_eq_archimedeanClassMk_iff]
    refine ⟨?_, ?_⟩
    · rw [ofLex_toLex, HahnSeries.orderTop_single one_ne_zero,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hx_val]
    · have hlc : (ofLex x.1).leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.mpr hx_val
      rw [ofLex_toLex, HahnSeries.leadingCoeff_of_single]
      exact ArchimedeanClass.mk_eq_mk_of_archimedean hlc one_ne_zero
  · rintro u ⟨k₁, _, hu⟩ v ⟨k₂, _, hv⟩ heq
    rw [hsub_equiv, archEquiv_iff_mk_eq, hu, hv,
      HahnSeries.archimedeanClassMk_eq_archimedeanClassMk_iff] at heq
    obtain rfl : k₁ = k₂ := WithTop.coe_inj.mp
      (by simpa [HahnSeries.orderTop_single one_ne_zero] using heq.1)
    exact Subtype.ext (hu.trans hv.symm)
  · rintro v ⟨k, _, hvk⟩
    change (0 : Lex ℝ⸨X⸩) < v.1
    rw [hvk]
    exact hpos_single k

private lemma support_subset_of_mem_span_monomials (T : Set (Lex ℝ⸨X⸩)) (S : Finset ℤ)
    (hT : ∀ t ∈ T, (ofLex t).support ⊆ (S : Set ℤ)) :
    ∀ x ∈ Submodule.span ℝ T, (ofLex x).support ⊆ (S : Set ℤ) := by
  let N : Submodule ℝ (Lex ℝ⸨X⸩) :=
    { carrier := {x : Lex ℝ⸨X⸩ | (ofLex x).support ⊆ (S : Set ℤ)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦
        (HahnSeries.support_add_subset (ofLex a) (ofLex b)).trans (Set.union_subset ha hb)
      smul_mem' := fun r {a} ha z hz ↦ by
        rw [HahnSeries.mem_support, ofLex_smul, coeff_smul_laurent] at hz
        exact ha ((HahnSeries.mem_support _ _).mpr (right_ne_zero_of_mul hz)) }
  have hle : Submodule.span ℝ T ≤ N := Submodule.span_le.mpr hT
  exact fun x hx ↦ hle hx

/-- The two-dimensional non-Archimedean ordered real vector space `span_ℝ {1, X} ⊆ Lex ℝ⸨X⸩`. -/
noncomputable def laurentTwoSpace : Submodule ℝ (Lex ℝ⸨X⸩) :=
  Submodule.span ℝ ({toLex (1 : ℝ⸨X⸩), toLex (HahnSeries.single (1 : ℤ) (1 : ℝ))} : Set (Lex ℝ⸨X⸩))

/-- The unit generator `1` in `laurentTwoSpace`. -/
noncomputable def laurentTwoUnit : laurentTwoSpace :=
  ⟨toLex (1 : ℝ⸨X⸩), Submodule.subset_span (by simp)⟩

/-- The infinitesimal generator `X` in `laurentTwoSpace`. -/
noncomputable def laurentTwoInfinitesimal : laurentTwoSpace :=
  ⟨toLex (HahnSeries.single (1 : ℤ) (1 : ℝ)), Submodule.subset_span (by simp)⟩

/-- Selection `{1, X}` of positive Archimedean representatives for `laurentTwoSpace`. -/
noncomputable def laurentTwoSelection : Set laurentTwoSpace :=
  {laurentTwoUnit, laurentTwoInfinitesimal}

/-- `laurentTwoSelection` is a selection of positive Archimedean representatives of
`laurentTwoSpace`. -/
theorem isPosArchimedeanSelection_laurentTwoSelection :
    IsPosArchimedeanSelection laurentTwoSelection := by
  have hset : laurentTwoSelection =
      {v : laurentTwoSpace |
        ∃ k ∈ ({0, 1} : Finset ℤ), v.1 = toLex (HahnSeries.single k (1 : ℝ))} := by
    ext v
    simp only [laurentTwoSelection, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    exact ⟨by rintro (rfl | rfl); exacts [⟨0, .inl rfl, rfl⟩, ⟨1, .inr rfl, rfl⟩],
      by rintro ⟨k, rfl | rfl, hvk⟩; exacts [.inl (Subtype.ext hvk), .inr (Subtype.ext hvk)]⟩
  rw [hset]
  refine isPosArchimedeanSelection_of_monomialSubspace laurentTwoSpace {0, 1} ?_ ?_
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · exact laurentTwoUnit.2
    · rw [Finset.mem_singleton.mp hk1]; exact laurentTwoInfinitesimal.2
  · refine support_subset_of_mem_span_monomials _ {0, 1} ?_
    rintro t (rfl | rfl) z hz
    · simp [show z = 0 from HahnSeries.support_single_subset hz]
    · simp [show z = 1 from HahnSeries.support_single_subset hz]

/-- `laurentTwoSpace` is non-Archimedean (`X ≪ 1`). -/
theorem not_archimedean_laurentTwoSpace : ¬ Archimedean laurentTwoSpace := by
  intro _
  have hv_mem : laurentTwoInfinitesimal ∈ laurentTwoSelection := .inr rfl
  have hu_mem : laurentTwoUnit ∈ laurentTwoSelection := .inl rfl
  have hmk := ArchimedeanClass.mk_eq_mk_of_archimedean
    (isPosArchimedeanSelection_laurentTwoSelection.2 laurentTwoInfinitesimal hv_mem).ne'
    (isPosArchimedeanSelection_laurentTwoSelection.2 laurentTwoUnit hu_mem).ne'
  have heq := isPosArchimedeanSelection_laurentTwoSelection.1.2.2
    laurentTwoInfinitesimal hv_mem laurentTwoUnit hu_mem (archEquiv_iff_mk_eq.mpr hmk)
  have hc := congrArg (fun x : laurentTwoSpace ↦ (ofLex x.1).coeff 1) heq
  simp [laurentTwoInfinitesimal, laurentTwoUnit] at hc

private lemma smul_lt_smul_laurentTwoDiff {a b : ℝ} (hab : a < b) :
    a • (laurentTwoUnit - laurentTwoInfinitesimal) <
      b • (laurentTwoUnit - laurentTwoInfinitesimal) := by
  refine sub_pos.mp ?_
  rw [← sub_smul]
  refine (HahnSeries.lt_iff _ _).mpr ⟨0, fun j hj ↦ ?_, ?_⟩
  · change 0 = laurentCoeffLinearMap j ((b - a) • (laurentTwoUnit.1 - laurentTwoInfinitesimal.1))
    rw [map_smul, map_sub]
    simp [laurentTwoUnit, laurentTwoInfinitesimal, hj.ne,
      HahnSeries.coeff_single_of_ne (by omega : j ≠ 1)]
  · change 0 < laurentCoeffLinearMap 0 ((b - a) • (laurentTwoUnit.1 - laurentTwoInfinitesimal.1))
    rw [map_smul, map_sub]
    simpa [laurentTwoUnit, laurentTwoInfinitesimal,
      HahnSeries.coeff_single_of_ne (by decide : (0 : ℤ) ≠ 1)] using sub_pos.mpr hab

private lemma mem_intSpan_laurentTwoDiff :
    laurentTwoUnit - laurentTwoInfinitesimal ∈
      intSpanNegSub laurentTwoSelection laurentTwoUnit :=
  AddSubgroup.subset_closure ⟨laurentTwoInfinitesimal, .inr rfl, rfl⟩

private noncomputable def laurentTwoIntToSpan :
    ℤ →+ intSpanNegSub laurentTwoSelection laurentTwoUnit where
  toFun k := ⟨k • (laurentTwoUnit - laurentTwoInfinitesimal),
    AddSubgroup.zsmul_mem _ mem_intSpan_laurentTwoDiff k⟩
  map_zero' := Subtype.ext (zero_zsmul _)
  map_add' a b := Subtype.ext (add_zsmul _ a b)

private lemma laurentTwoIntToSpan_strictMono : StrictMono laurentTwoIntToSpan := fun a b hab ↦ by
  change (a • (laurentTwoUnit - laurentTwoInfinitesimal) : laurentTwoSpace) <
    b • (laurentTwoUnit - laurentTwoInfinitesimal)
  rw [← Int.cast_smul_eq_zsmul ℝ a, ← Int.cast_smul_eq_zsmul ℝ b]
  exact smul_lt_smul_laurentTwoDiff (by exact_mod_cast hab)

private noncomputable def laurentTwoIntOrderIso :
    ℤ ≃+o intSpanNegSub laurentTwoSelection laurentTwoUnit :=
  OrderAddMonoidIso.mk
    (AddEquiv.ofBijective laurentTwoIntToSpan ⟨laurentTwoIntToSpan_strictMono.injective, fun g ↦ by
      let w₀ : laurentTwoSpace := laurentTwoUnit - laurentTwoInfinitesimal
      have hle : intSpanNegSub laurentTwoSelection laurentTwoUnit ≤ AddSubgroup.zmultiples w₀ := by
        rw [intSpanNegSub_def, AddSubgroup.closure_le]
        rintro _ ⟨v, rfl | rfl, rfl⟩ <;> [simp; exact AddSubgroup.mem_zmultiples w₀]
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hle g.2)
      exact ⟨k, Subtype.ext hk⟩⟩)
    (fun {_ _} ↦ laurentTwoIntToSpan_strictMono.le_iff_le)

private lemma mem_ratSpan_laurentTwoDiff (q : ℚ) :
    (q : ℝ) • (laurentTwoUnit - laurentTwoInfinitesimal) ∈
      ratSpanNegSub laurentTwoSelection laurentTwoUnit := by
  let _ : Module ℚ laurentTwoSpace := Module.compHom laurentTwoSpace (algebraMap ℚ ℝ)
  exact Submodule.smul_mem _ q (Submodule.subset_span ⟨laurentTwoInfinitesimal, .inr rfl, rfl⟩)

private noncomputable def laurentTwoRatToSpan :
    ℚ →+ ratSpanNegSub laurentTwoSelection laurentTwoUnit where
  toFun q := ⟨(q : ℝ) • (laurentTwoUnit - laurentTwoInfinitesimal), mem_ratSpan_laurentTwoDiff q⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by push_cast; exact add_smul _ _ _)

private lemma laurentTwoRatToSpan_strictMono : StrictMono laurentTwoRatToSpan :=
  fun _ _ hab ↦ smul_lt_smul_laurentTwoDiff (by exact_mod_cast hab)

private noncomputable def laurentTwoRatOrderIso :
    ℚ ≃+o ratSpanNegSub laurentTwoSelection laurentTwoUnit :=
  OrderAddMonoidIso.mk
    (AddEquiv.ofBijective laurentTwoRatToSpan ⟨laurentTwoRatToSpan_strictMono.injective, fun g ↦ by
      let _ : Module ℚ laurentTwoSpace := Module.compHom laurentTwoSpace (algebraMap ℚ ℝ)
      let w₀ : laurentTwoSpace := laurentTwoUnit - laurentTwoInfinitesimal
      let M : Submodule ℚ laurentTwoSpace :=
        { carrier := {x : laurentTwoSpace | ∃ q : ℚ, (q : ℝ) • w₀ = x}
          zero_mem' := ⟨0, by simp⟩
          add_mem' := fun {_ _} ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦
            ⟨q₁ + q₂, by rw [← h₁, ← h₂]; push_cast; exact add_smul _ _ w₀⟩
          smul_mem' := fun r {_} ⟨q, hq⟩ ↦ ⟨r * q, by
            rw [← hq]; change ((r * q : ℚ) : ℝ) • w₀ = (r : ℝ) • ((q : ℝ) • w₀)
            push_cast; rw [mul_smul]⟩ }
      have hle : ratSpanNegSub laurentTwoSelection laurentTwoUnit ≤ M :=
        Submodule.span_le.mpr
          (by rintro _ ⟨v, rfl | rfl, rfl⟩; exacts [⟨0, by simp⟩, ⟨1, by simp [w₀]⟩])
      obtain ⟨q, hq⟩ := hle g.2
      exact ⟨q, Subtype.ext hq⟩⟩)
    (fun {_ _} ↦ laurentTwoRatToSpan_strictMono.le_iff_le)

private noncomputable def lexHahnOrderRingIsoOfOrderAddIso
    {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂] (e : Γ₁ ≃+o Γ₂) :
    Lex ℝ⟦Γ₁⟧ ≃+*o Lex ℝ⟦Γ₂⟧ :=
  let o₁₂ : Γ₁ ↪o Γ₂ := (e : Γ₁ ≃o Γ₂).toOrderEmbedding
  let o₂₁ : Γ₂ ↪o Γ₁ := (e.symm : Γ₂ ≃o Γ₁).toOrderEmbedding
  let f₁₂ : ℝ⟦Γ₁⟧ →+* ℝ⟦Γ₂⟧ :=
    HahnSeries.embDomainRingHom e.toAddMonoidHom e.injective fun {_ _} ↦ map_le_map_iff e
  let f₂₁ : ℝ⟦Γ₂⟧ →+* ℝ⟦Γ₁⟧ :=
    HahnSeries.embDomainRingHom e.symm.toAddMonoidHom e.symm.injective
      fun {_ _} ↦ map_le_map_iff e.symm
  { toFun := fun x ↦ toLex (f₁₂ (ofLex x))
    invFun := fun y ↦ toLex (f₂₁ (ofLex y))
    left_inv := fun x ↦ ofLex.injective <| by
      ext g
      change (HahnSeries.embDomain o₂₁ (HahnSeries.embDomain o₁₂ (ofLex x))).coeff g = _
      conv_lhs => rw [show g = o₂₁ (o₁₂ g) from (e.symm_apply_apply g).symm]
      rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
    right_inv := fun y ↦ ofLex.injective <| by
      ext g
      change (HahnSeries.embDomain o₁₂ (HahnSeries.embDomain o₂₁ (ofLex y))).coeff g = _
      conv_lhs => rw [show g = o₁₂ (o₂₁ g) from (e.apply_symm_apply g).symm]
      rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
    map_mul' := fun x y ↦ ofLex.injective (f₁₂.map_mul (ofLex x) (ofLex y))
    map_add' := fun x y ↦ ofLex.injective (f₁₂.map_add (ofLex x) (ofLex y))
    map_le_map_iff' := (HahnSeries.embDomainOrderEmbedding (R := ℝ) o₁₂).le_iff_le }

private lemma isAlgebraic_of_commuting_ringEquiv {A B A' B' : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [CommRing A'] [CommRing B'] [Algebra A' B']
    (eA : A ≃+* A') (eB : B ≃+* B')
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A' B' (eA a))
    (halg : Algebra.IsAlgebraic A' B') : Algebra.IsAlgebraic A B := by
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨p, hp0, hpb⟩ := halg.isAlgebraic (eB b)
  refine ⟨p.map eA.symm.toRingHom, (Polynomial.map_ne_zero_iff eA.symm.injective).mpr hp0, ?_⟩
  apply eB.injective
  rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_map]
  have heval := Polynomial.hom_eval₂ p ((algebraMap A B).comp eA.symm.toRingHom) eB.toRingHom b
  change eB (Polynomial.eval₂ ((algebraMap A B).comp eA.symm.toRingHom) b p) = _ at heval
  rw [heval]
  have hcomp : eB.toRingHom.comp ((algebraMap A B).comp eA.symm.toRingHom) = algebraMap A' B' := by
    ext c; simp [hcomm]
  rwa [hcomp, ← Polynomial.aeval_def]

/-- Counterexample on `laurentTwoSpace = span_ℝ {1, X}`: `laurentTwoSpace` is non-Archimedean with
positive Archimedean selection `laurentTwoSelection`, `intSpanNegSub ≃+o ℤ`, and
`ratSpanNegSub ≃+o ℚ`, yet `Lex ℝ⟦ratSpanNegSub⟧` is neither algebraic over nor a real closure of
`Lex ℝ⟦intSpanNegSub⟧`. -/
theorem not_isRealClosure_lexRatSpanNegSub_laurent :
    ¬ Archimedean laurentTwoSpace ∧
      IsPosArchimedeanSelection laurentTwoSelection ∧
      laurentTwoUnit ∈ laurentTwoSelection ∧
      Nonempty (intSpanNegSub laurentTwoSelection laurentTwoUnit ≃+o ℤ) ∧
      Nonempty (ratSpanNegSub laurentTwoSelection laurentTwoUnit ≃+o ℚ) ∧
      ¬ Algebra.IsAlgebraic
        (Lex ℝ⟦intSpanNegSub laurentTwoSelection laurentTwoUnit⟧)
        (Lex ℝ⟦ratSpanNegSub laurentTwoSelection laurentTwoUnit⟧) ∧
      ¬ IsRealClosure
        (Lex ℝ⟦intSpanNegSub laurentTwoSelection laurentTwoUnit⟧)
        (Lex ℝ⟦ratSpanNegSub laurentTwoSelection laurentTwoUnit⟧) := by
  have hnot_alg :
      ¬ Algebra.IsAlgebraic
        (Lex ℝ⟦intSpanNegSub laurentTwoSelection laurentTwoUnit⟧)
        (Lex ℝ⟦ratSpanNegSub laurentTwoSelection laurentTwoUnit⟧) := by
    intro halg
    let eZ : ℝ⸨X⸩ ≃+* Lex ℝ⟦intSpanNegSub laurentTwoSelection laurentTwoUnit⟧ :=
      (RingEquiv.mk toLex (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans
        (lexHahnOrderRingIsoOfOrderAddIso laurentTwoIntOrderIso).toRingEquiv
    let eQ : HahnSeries ℚ ℝ ≃+* Lex ℝ⟦ratSpanNegSub laurentTwoSelection laurentTwoUnit⟧ :=
      (RingEquiv.mk toLex (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans
        (lexHahnOrderRingIsoOfOrderAddIso laurentTwoRatOrderIso).toRingEquiv
    have hi_comm (k : ℤ) :
        intSpanToRatSpanAddMonoidHom laurentTwoSelection laurentTwoUnit
          (laurentTwoIntOrderIso k) = laurentTwoRatOrderIso (k : ℚ) :=
      Subtype.ext (Int.cast_smul_eq_zsmul ℝ k (laurentTwoUnit - laurentTwoInfinitesimal)).symm
    have hcomm (s : ℝ⸨X⸩) :
        eQ (algebraMap ℝ⸨X⸩ (HahnSeries ℚ ℝ) s) =
          algebraMap
            (Lex ℝ⟦intSpanNegSub laurentTwoSelection laurentTwoUnit⟧)
            (Lex ℝ⟦ratSpanNegSub laurentTwoSelection laurentTwoUnit⟧) (eZ s) := by
      apply ofLex.injective
      ext g
      obtain ⟨q, rfl⟩ := laurentTwoRatOrderIso.surjective g
      let oZ : ℤ ↪o intSpanNegSub laurentTwoSelection laurentTwoUnit :=
        (laurentTwoIntOrderIso : ℤ ≃o _).toOrderEmbedding
      let oQ : ℚ ↪o ratSpanNegSub laurentTwoSelection laurentTwoUnit :=
        (laurentTwoRatOrderIso : ℚ ≃o _).toOrderEmbedding
      let ι : intSpanNegSub laurentTwoSelection laurentTwoUnit ↪o
          ratSpanNegSub laurentTwoSelection laurentTwoUnit :=
        ⟨⟨intSpanToRatSpanAddMonoidHom laurentTwoSelection laurentTwoUnit,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, Iff.rfl⟩
      change (HahnSeries.embDomain oQ (LaurentSeries.ramifiedEmbedding ℝ 1 s)).coeff (oQ q) =
        (HahnSeries.embDomain ι (HahnSeries.embDomain oZ s)).coeff (laurentTwoRatOrderIso q)
      rw [HahnSeries.embDomain_coeff]
      by_cases hq_int : q.den = 1
      · rw [← Rat.intCast_num_of_den_eq_one hq_int]
        have hdiv : ((q.num : ℤ) : ℚ) = ((q.num : ℤ) : ℚ) / (1 : ℕ+) := by simp
        rw [hdiv, LaurentSeries.coeff_ramifiedEmbedding_intCast_div, ← hdiv, ← hi_comm q.num]
        change s.coeff q.num =
          (HahnSeries.embDomain ι (HahnSeries.embDomain oZ s)).coeff (ι (oZ q.num))
        rw [HahnSeries.embDomain_coeff, HahnSeries.embDomain_coeff]
      · rw [LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd 1 s
          (fun hdvd ↦ hq_int (Nat.dvd_one.mp hdvd))]
        symm
        refine HahnSeries.embDomain_of_notMem_range fun ⟨z, hz⟩ ↦ ?_
        obtain ⟨k, rfl⟩ := laurentTwoIntOrderIso.surjective z
        obtain rfl : (k : ℚ) = q := laurentTwoRatOrderIso.injective ((hi_comm k).symm.trans hz)
        exact hq_int (Rat.den_intCast k)
    have halg_lr := isAlgebraic_of_commuting_ringEquiv eZ eQ hcomm halg
    obtain ⟨_, _, hlt, heq⟩ := TauCeti.puiseuxField_proper_isRealClosed_hahnSeries ℝ
    refine hlt.ne (eq_top_iff.mpr fun x _ ↦ ?_)
    rw [heq, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
    exact halg_lr.isAlgebraic x
  exact ⟨not_archimedean_laurentTwoSpace, isPosArchimedeanSelection_laurentTwoSelection,
    by simp [laurentTwoSelection], ⟨laurentTwoIntOrderIso.symm⟩,
    ⟨laurentTwoRatOrderIso.symm⟩, hnot_alg, fun hrc ↦ hnot_alg hrc.isAlgebraic⟩

end MonomialSubspaces

end RealClosureDiscrepancies

/-! ### Failure of field-extension minimality for `|A| ≥ 3` and the `|A| = 1` base case -/

section MinimalityAndBaseCase

private lemma strictMono_toRingHom {R₁ R₂ : Type*} [Semiring R₁] [LinearOrder R₁]
    [Semiring R₂] [LinearOrder R₂] (e : R₁ ≃+*o R₂) : StrictMono e.toRingHom :=
  fun _ _ h ↦ (map_lt_map_iff e).mpr h

/-- Every `ℝ`-algebra structure on a strictly ordered field `K'` is automatically strictly
monotone. -/
theorem strictMono_algebraMap_real {K' : Type*} [Field K'] [LinearOrder K']
    [IsStrictOrderedRing K'] [Algebra ℝ K'] :
    StrictMono (algebraMap ℝ K') := by
  refine ((monotone_iff_map_nonneg (algebraMap ℝ K')).mpr fun x hx ↦ ?_).strictMono_of_injective
    (algebraMap ℝ K').injective
  rw [← Real.mul_self_sqrt hx, map_mul]
  exact mul_self_nonneg _

/-- Every strictly monotone ring homomorphism `φ : Lex ℝ⟦Γ₀⟧ →+* Lex ℝ⟦Γ₁⟧` between Hahn lexical
fields induces a strictly monotone additive group homomorphism `θ : Γ₀ →+ Γ₁` sending `g` to
`(ofLex (φ (toLex (HahnSeries.single g 1)))).order`. -/
theorem exists_strictMono_addMonoidHom_of_strictMono_ringHom
    {Γ₀ Γ₁ : Type*} [AddCommGroup Γ₀] [LinearOrder Γ₀] [IsOrderedAddMonoid Γ₀]
    [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    (φ : Lex ℝ⟦Γ₀⟧ →+* Lex ℝ⟦Γ₁⟧) (hφ : StrictMono φ) :
    ∃ θ : Γ₀ →+ Γ₁, StrictMono θ := by
  let m : Γ₀ → Lex ℝ⟦Γ₀⟧ := fun g ↦ toLex (HahnSeries.single g (1 : ℝ))
  have hm_ne (g : Γ₀) : m g ≠ 0 := fun hz ↦
    one_ne_zero (HahnSeries.single_eq_zero_iff.mp (congrArg ofLex hz))
  have hφm_ne (g : Γ₀) : ofLex (φ (m g)) ≠ 0 := fun hz ↦
    hm_ne g (hφ.injective ((ofLex.injective hz).trans (map_zero φ).symm))
  let θ : Γ₀ →+ Γ₁ :=
    { toFun := fun g ↦ (ofLex (φ (m g))).order
      map_zero' := by rw [show m 0 = 1 from rfl, map_one]; exact HahnSeries.order_single one_ne_zero
      map_add' := fun g₁ g₂ ↦ WithTop.coe_inj.mp <| by
        have hmul : m (g₁ + g₂) = m g₁ * m g₂ :=
          ofLex.injective (by simp [m, HahnSeries.single_mul_single])
        rw [HahnSeries.order_eq_orderTop_of_ne_zero (hφm_ne (g₁ + g₂)), hmul, map_mul, ofLex_mul,
          HahnSeries.orderTop_mul, ← HahnSeries.order_eq_orderTop_of_ne_zero (hφm_ne g₁),
          ← HahnSeries.order_eq_orderTop_of_ne_zero (hφm_ne g₂), WithTop.coe_add] }
  refine ⟨θ, fun g₁ g₂ hlt ↦ ?_⟩
  let fadd : Lex ℝ⟦Γ₀⟧ →+o Lex ℝ⟦Γ₁⟧ := ⟨φ.toAddMonoidHom, hφ.monotone⟩
  have hf_strict : StrictMono (ArchimedeanClass.orderHom fadd) :=
    (OrderHomClass.monotone _).strictMono_of_injective
      (ArchimedeanClass.orderHom_injective hφ.injective)
  have hmk_lt : ArchimedeanClass.mk (m g₁) < ArchimedeanClass.mk (m g₂) := by
    rwa [← (HahnSeries.archimedeanClassOrderIsoWithTop Γ₀ ℝ).lt_iff_lt,
      HahnSeries.archimedeanClassOrderIsoWithTop_apply,
      HahnSeries.archimedeanClassOrderIsoWithTop_apply, ofLex_toLex, ofLex_toLex,
      HahnSeries.orderTop_single one_ne_zero, HahnSeries.orderTop_single one_ne_zero,
      WithTop.coe_lt_coe]
  have hφ_mk_lt : ArchimedeanClass.mk (φ (m g₁)) < ArchimedeanClass.mk (φ (m g₂)) := by
    have h := hf_strict hmk_lt
    rwa [ArchimedeanClass.orderHom_mk fadd, ArchimedeanClass.orderHom_mk fadd] at h
  rwa [← (HahnSeries.archimedeanClassOrderIsoWithTop Γ₁ ℝ).lt_iff_lt,
    HahnSeries.archimedeanClassOrderIsoWithTop_apply,
    HahnSeries.archimedeanClassOrderIsoWithTop_apply,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (hφm_ne g₁),
    ← HahnSeries.order_eq_orderTop_of_ne_zero (hφm_ne g₂), WithTop.coe_lt_coe] at hφ_mk_lt

/-- The three-dimensional ordered real vector space `span_ℝ {1, X, X^2} ⊆ Lex ℝ⸨X⸩` with three
Archimedean classes. -/
noncomputable def laurentThreeSpace : Submodule ℝ (Lex ℝ⸨X⸩) :=
  Submodule.span ℝ
    ({toLex (1 : ℝ⸨X⸩), toLex (HahnSeries.single (1 : ℤ) (1 : ℝ)),
      toLex (HahnSeries.single (2 : ℤ) (1 : ℝ))} : Set (Lex ℝ⸨X⸩))

/-- The unit generator `1` in `laurentThreeSpace`. -/
noncomputable def laurentThreeU0 : laurentThreeSpace :=
  ⟨toLex (1 : ℝ⸨X⸩), Submodule.subset_span (by simp)⟩

/-- The first-order infinitesimal generator `X` in `laurentThreeSpace`. -/
noncomputable def laurentThreeV1 : laurentThreeSpace :=
  ⟨toLex (HahnSeries.single (1 : ℤ) (1 : ℝ)), Submodule.subset_span (by simp)⟩

/-- The second-order infinitesimal generator `X^2` in `laurentThreeSpace`. -/
noncomputable def laurentThreeV2 : laurentThreeSpace :=
  ⟨toLex (HahnSeries.single (2 : ℤ) (1 : ℝ)), Submodule.subset_span (by simp)⟩

/-- Selection `{1, X, X^2}` of positive Archimedean representatives for `laurentThreeSpace`. -/
noncomputable def laurentThreeSelection : Set laurentThreeSpace :=
  {laurentThreeU0, laurentThreeV1, laurentThreeV2}

/-- `laurentThreeU0` belongs to `laurentThreeSelection`. -/
theorem mem_laurentThreeSelection_u0 : laurentThreeU0 ∈ laurentThreeSelection := by
  simp [laurentThreeSelection]

/-- `laurentThreeSelection` is a selection of positive Archimedean representatives of
`laurentThreeSpace`. -/
theorem isPosArchimedeanSelection_laurentThreeSelection :
    IsPosArchimedeanSelection laurentThreeSelection := by
  have hset : laurentThreeSelection =
      {v : laurentThreeSpace |
        ∃ k ∈ ({0, 1, 2} : Finset ℤ), v.1 = toLex (HahnSeries.single k (1 : ℝ))} := by
    ext v
    simp only [laurentThreeSelection, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_ofPred_eq]
    exact ⟨by rintro (rfl | rfl | rfl)
              exacts [⟨0, .inl rfl, rfl⟩, ⟨1, .inr (.inl rfl), rfl⟩, ⟨2, .inr (.inr rfl), rfl⟩],
      by rintro ⟨k, rfl | rfl | rfl, hvk⟩
         exacts [.inl (Subtype.ext hvk), .inr (.inl (Subtype.ext hvk)),
           .inr (.inr (Subtype.ext hvk))]⟩
  rw [hset]
  refine isPosArchimedeanSelection_of_monomialSubspace laurentThreeSpace {0, 1, 2} ?_ ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact laurentThreeU0.2
    · exact laurentThreeV1.2
    · exact laurentThreeV2.2
  · refine support_subset_of_mem_span_monomials _ {0, 1, 2} ?_
    rintro t (rfl | rfl | rfl) z hz
    · simp [show z = 0 from HahnSeries.support_single_subset hz]
    · simp [show z = 1 from HahnSeries.support_single_subset hz]
    · simp [show z = 2 from HahnSeries.support_single_subset hz]

/-- `Lex ℝ⸨X⸩` is an Archimedean-complete totally ordered field extension of `ℝ` admitting a
strictly monotone `ℝ`-linear embedding of `laurentThreeSpace`. -/
theorem laurentSeries_embeds_laurentThreeSpace :
    Field.IsArchimedeanComplete (Lex ℝ⸨X⸩) ∧
      StrictMono (algebraMap ℝ (Lex ℝ⸨X⸩)) ∧
      ∃ ι : laurentThreeSpace →ₗ[ℝ] Lex ℝ⸨X⸩, StrictMono ι :=
  ⟨HahnSeries.isArchimedeanComplete_lex ℤ, strictMono_algebraMap_real,
    ⟨laurentThreeSpace.subtype, fun _ _ h ↦ h⟩⟩

/-- `Lex (HahnSeries ℚ ℝ)` is a real-closed Archimedean-complete totally ordered field extension of
`ℝ` admitting a strictly monotone `ℝ`-linear embedding of `laurentThreeSpace`. -/
theorem hahnRat_embeds_laurentThreeSpace :
    IsRealClosed (Lex (HahnSeries ℚ ℝ)) ∧
      Field.IsArchimedeanComplete (Lex (HahnSeries ℚ ℝ)) ∧
      StrictMono (algebraMap ℝ (Lex (HahnSeries ℚ ℝ))) ∧
      ∃ ι : laurentThreeSpace →ₗ[ℝ] Lex (HahnSeries ℚ ℝ), StrictMono ι := by
  let embQ : Lex ℝ⸨X⸩ →ₗ[ℝ] Lex (HahnSeries ℚ ℝ) :=
    { toFun := fun f ↦ toLex (LaurentSeries.ramifiedEmbedding ℝ 1 (ofLex f))
      map_add' := fun f g ↦ ofLex.injective (map_add (LaurentSeries.ramifiedEmbedding ℝ 1) _ _)
      map_smul' := fun r f ↦ ofLex.injective <| by
        change LaurentSeries.ramifiedEmbedding ℝ 1 (r • ofLex f) =
          r • LaurentSeries.ramifiedEmbedding ℝ 1 (ofLex f)
        rw [← TauCeti.laurentSeries_algebraMap_mul_eq_smul, map_mul, AlgHom.commutes]
        change HahnSeries.ofPowerSeries ℚ ℝ (algebraMap ℝ (PowerSeries ℝ) r) * _ = _
        rw [PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul] }
  exact ⟨Lex.instIsRealClosed, HahnSeries.isArchimedeanComplete_lex ℚ, strictMono_algebraMap_real,
    ⟨embQ.comp laurentThreeSpace.subtype, strictMono_laurentToLeviCivita.comp fun _ _ h ↦ h⟩⟩

private lemma zsmul_sub_eq_zero_laurentThree {m n : ℤ}
    (h : m • (laurentThreeU0 - laurentThreeV1) - n • (laurentThreeU0 - laurentThreeV2) = 0) :
    m = 0 ∧ n = 0 := by
  have hc (k : ℤ) : laurentCoeffLinearMap k
      (m • (laurentThreeU0.1 - laurentThreeV1.1) -
        n • (laurentThreeU0.1 - laurentThreeV2.1)) = 0 := by
    simpa only [Submodule.coe_sub, AddSubgroupClass.coe_zsmul, Submodule.coe_zero, map_zero]
      using congrArg (fun x : laurentThreeSpace ↦ laurentCoeffLinearMap k x.1) h
  have hc1 := hc 1; have hc2 := hc 2
  rw [map_sub, map_zsmul, map_zsmul, map_sub, map_sub] at hc1 hc2
  have hv1 : laurentCoeffLinearMap 1 laurentThreeU0.1 = 0 ∧
      laurentCoeffLinearMap 1 laurentThreeV1.1 = 1 ∧
      laurentCoeffLinearMap 1 laurentThreeV2.1 = 0 :=
    ⟨by simp [laurentThreeU0, (by decide : (1 : ℤ) ≠ 0)], by simp [laurentThreeV1],
      by simp [laurentThreeV2, HahnSeries.coeff_single_of_ne (by decide : (1 : ℤ) ≠ 2)]⟩
  have hv2 : laurentCoeffLinearMap 2 laurentThreeU0.1 = 0 ∧
      laurentCoeffLinearMap 2 laurentThreeV1.1 = 0 ∧
      laurentCoeffLinearMap 2 laurentThreeV2.1 = 1 :=
    ⟨by simp [laurentThreeU0, (by decide : (2 : ℤ) ≠ 0)],
      by simp [laurentThreeV1, HahnSeries.coeff_single_of_ne (by decide : (2 : ℤ) ≠ 1)],
      by simp [laurentThreeV2]⟩
  rw [hv1.1, hv1.2.1, hv1.2.2] at hc1; rw [hv2.1, hv2.2.1, hv2.2.2] at hc2
  simp only [zero_sub, zsmul_eq_mul, mul_neg, mul_one, mul_zero, sub_zero, neg_eq_zero, neg_neg,
    Int.cast_eq_zero] at hc1 hc2
  exact ⟨hc1, hc2⟩

private lemma laurentThreeDiff_ne_zero : laurentThreeU0 - laurentThreeV1 ≠ 0 := fun hz ↦
  one_ne_zero (zsmul_sub_eq_zero_laurentThree (m := 1) (n := 0) (by simp [hz])).1

/-- Counterexample to the non-real-closed minimality claim: there is no strictly monotone ring
homomorphism from `Lex ℝ⟦intSpanNegSub laurentThreeSelection laurentThreeU0⟧` into `Lex ℝ⸨X⸩`. -/
theorem not_exists_strictMono_ringHom_intSpan_to_laurent :
    ¬ ∃ φ : Lex ℝ⟦intSpanNegSub laurentThreeSelection laurentThreeU0⟧ →+* Lex ℝ⸨X⸩,
        StrictMono φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨θ, hθ⟩ := exists_strictMono_addMonoidHom_of_strictMono_ringHom φ hφ
  let a : intSpanNegSub laurentThreeSelection laurentThreeU0 :=
    ⟨laurentThreeU0 - laurentThreeV1,
      AddSubgroup.subset_closure ⟨laurentThreeV1, .inr (.inl rfl), rfl⟩⟩
  let b : intSpanNegSub laurentThreeSelection laurentThreeU0 :=
    ⟨laurentThreeU0 - laurentThreeV2,
      AddSubgroup.subset_closure ⟨laurentThreeV2, .inr (.inr rfl), rfl⟩⟩
  have hθa0 : θ a ≠ 0 := fun hz ↦
    laurentThreeDiff_ne_zero (congrArg Subtype.val (hθ.injective (hz.trans θ.map_zero.symm)))
  have hker : θ (θ b • a - θ a • b) = 0 := by
    rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id]; ring
  exact hθa0 (zsmul_sub_eq_zero_laurentThree
    (congrArg Subtype.val (hθ.injective (hker.trans θ.map_zero.symm)))).2

/-- Counterexample to the real-closed minimality claim: there is no strictly monotone ring
homomorphism from `Lex ℝ⟦ratSpanNegSub laurentThreeSelection laurentThreeU0⟧` into
`Lex (HahnSeries ℚ ℝ)`. -/
theorem not_exists_strictMono_ringHom_ratSpan_to_hahnRat :
    ¬ ∃ φ : Lex ℝ⟦ratSpanNegSub laurentThreeSelection laurentThreeU0⟧ →+* Lex (HahnSeries ℚ ℝ),
        StrictMono φ := by
  rintro ⟨φ, hφ⟩
  obtain ⟨θ, hθ⟩ := exists_strictMono_addMonoidHom_of_strictMono_ringHom φ hφ
  let ι := intSpanToRatSpanAddMonoidHom laurentThreeSelection laurentThreeU0
  let a := ι ⟨laurentThreeU0 - laurentThreeV1,
    AddSubgroup.subset_closure ⟨laurentThreeV1, .inr (.inl rfl), rfl⟩⟩
  let b := ι ⟨laurentThreeU0 - laurentThreeV2,
    AddSubgroup.subset_closure ⟨laurentThreeV2, .inr (.inr rfl), rfl⟩⟩
  have hθa0 : θ a ≠ 0 := fun hz ↦
    laurentThreeDiff_ne_zero (congrArg Subtype.val (hθ.injective (hz.trans θ.map_zero.symm)))
  let m : ℤ := (θ b).num * (θ a).den
  let n : ℤ := (θ a).num * (θ b).den
  have hn0 : n ≠ 0 := mul_ne_zero (Rat.num_ne_zero.mpr hθa0)
    (Nat.cast_ne_zero.mpr (Rat.den_pos (θ b)).ne')
  have hker : θ (m • a - n • b) = 0 := by
    rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
    simp only [m, n, Int.cast_mul, Int.cast_natCast, mul_assoc, Rat.den_mul_eq_num]; ring
  exact hn0 (zsmul_sub_eq_zero_laurentThree
    (congrArg Subtype.val (hθ.injective (hker.trans θ.map_zero.symm)))).2

section ArchimedeanBaseCase

/-- Positive base case (`|A| = 1`): for any ordered abelian group `V`, element `u : V`, and
strictly ordered field extension `K'` of `ℝ`, `Lex ℝ⟦intSpanNegSub {u} u⟧` embeds into `K'` via a
strictly monotone ring homomorphism. -/
theorem exists_strictMono_ringHom_lexIntSpan_singleton
    {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] (u : V)
    (K' : Type*) [Field K'] [LinearOrder K'] [IsStrictOrderedRing K'] [Algebra ℝ K'] :
    ∃ φ : Lex ℝ⟦intSpanNegSub ({u} : Set V) u⟧ →+* K', StrictMono φ := by
  have hbot := intSpanNegSub_singleton_eq_bot u
  have : Subsingleton (intSpanNegSub ({u} : Set V) u) := ⟨fun a b ↦ Subtype.ext <| by
    have ha : a.1 = 0 := by simpa [hbot] using a.2
    have hb : b.1 = 0 := by simpa [hbot] using b.2
    exact ha.trans hb.symm⟩
  let e := lexHahnSeriesSubsingletonOrderRingIso (intSpanNegSub ({u} : Set V) u)
  exact ⟨(algebraMap ℝ K').comp e.toRingHom,
    strictMono_algebraMap_real.comp (strictMono_toRingHom e)⟩

/-- Positive Archimedean base case: when `V` is an Archimedean ordered `ℝ`-vector space, any
positive Archimedean selection `A` with `u ∈ A` satisfies `A = {u}`, and both
`Lex ℝ⟦intSpanNegSub A u⟧` and `Lex ℝ⟦ratSpanNegSub A u⟧` admit strictly monotone ring
homomorphisms into every strictly ordered field extension `K'` of `ℝ`. -/
theorem exists_strictMono_ringHom_lexSpans_of_archimedean
    {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [Module ℝ V]
    [Archimedean V] {A : Set V} (hA : IsPosArchimedeanSelection A)
    {u : V} (hu : u ∈ A)
    (K' : Type*) [Field K'] [LinearOrder K'] [IsStrictOrderedRing K'] [Algebra ℝ K'] :
    A = {u} ∧
      (∃ φ : Lex ℝ⟦intSpanNegSub A u⟧ →+* K', StrictMono φ) ∧
      (∃ ψ : Lex ℝ⟦ratSpanNegSub A u⟧ →+* K', StrictMono ψ) := by
  have hA_eq : A = {u} := Set.ext fun v ↦ ⟨fun hv ↦ Set.mem_singleton_iff.mpr <|
    hA.1.2.2 v hv u hu (archEquiv_iff_mk_eq.mpr
      (ArchimedeanClass.mk_eq_mk_of_archimedean (hA.1.1 v hv) (hA.1.1 u hu))),
    fun hv ↦ by rwa [Set.mem_singleton_iff.mp hv]⟩
  have : Subsingleton (ratSpanNegSub A u) := by
    let _ : Module ℚ V := Module.compHom V (algebraMap ℚ ℝ)
    have hbotQ : ratSpanNegSub A u = ⊥ := by
      change Submodule.span ℚ ((fun v ↦ u - v) '' A) = ⊥
      rw [show ((fun v ↦ u - v) '' A) = {(0 : V)} by rw [hA_eq]; ext x; simp,
        Submodule.span_singleton_eq_bot]
    exact ⟨fun a b ↦ Subtype.ext ((by simpa [hbotQ] using a.2 : a.1 = 0).trans
      (by simpa [hbotQ] using b.2 : b.1 = 0).symm)⟩
  let eQ := lexHahnSeriesSubsingletonOrderRingIso (ratSpanNegSub A u)
  exact ⟨hA_eq, hA_eq ▸ exists_strictMono_ringHom_lexIntSpan_singleton u K',
    ⟨(algebraMap ℝ K').comp eQ.toRingHom,
      strictMono_algebraMap_real.comp (strictMono_toRingHom eQ)⟩⟩

end ArchimedeanBaseCase

end MinimalityAndBaseCase

end Papers.arxiv_2508_00294
