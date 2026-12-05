module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Lovász, "Choquet extension of
   non-monotone submodular setfunctions", arXiv:2504.18873, https://arxiv.org/abs/2504.18873.
   Original paper copyright (c) 2025 László Lovász, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Function.BoundedBorelMap
public import Mathlib.MeasureTheory.SetAlgebra
public import TauCeti.MeasureTheory.SetAlgebra

/-!
# Measurable Functions on Set-Algebras

This module formalizes measurable and continuous real-valued functions on an algebra of sets
`(J, ℬ)` and constructs the Banach space `Bd hℬ` of bounded `ℬ`-measurable functions under the
supremum norm.

A function `f : J → ℝ` is `ℬ`-measurable (`IsSetAlgebraMeasurable ℬ f`) if for all real `s < t`,
there exists `A ∈ ℬ` separating the superlevel sets `{x | t ≤ f x} ⊆ A ⊆ {x | s ≤ f x}`. When
`ℬ` is the σ-algebra of measurable sets on a measurable space, this coincides with standard
measurability (`isSetAlgebraMeasurable_measurableSet_iff`). On a mere set-algebra such as the
finite-cofinite algebra on `ℕ` (`finiteCofiniteAlgebra`), `IsSetAlgebraMeasurable` is strictly
weaker than requiring all superlevel sets `{x | t ≤ f x}` to belong to `ℬ`
(`finiteCofiniteGapFun`).

For bounded functions on a set-algebra `ℱ`, `IsSetAlgebraContinuous ℱ f` (requiring finite
`ℱ`-partitions of oscillation `< ε` for every `ε > 0`) is equivalent to `IsSetAlgebraMeasurable`
together with boundedness (`isSetAlgebraContinuous_iff_isSetAlgebraMeasurable_and_bdd`). This
equivalence shows that bounded `ℬ`-measurable functions form a closed real linear subspace
`bdSubmodule hℬ` of `ℓ^∞(J, ℝ)` (`lp (fun _ : J ↦ ℝ) ∞`), giving the Banach space `Bd hℬ`,
an isometric isomorphism `bdEquivBoundedBorelMap` onto `MeasureTheory.BoundedBorelMap J ℝ` when
`ℬ` is a σ-algebra, and uniform approximation of nonnegative elements of `Bd hℬ` by scaled sums of
nested `ℬ`-indicators (`Bd.exists_nested_indicator_approx`).

## Main declarations

- `Papers.arxiv_2504_18873.IsSetAlgebraMeasurable`: set-algebra measurability and basic closure
  properties (`const`, `indicator`, `of_forall_mem`, `comp_preimage`, `of_tendstoUniformly`).
- `Papers.arxiv_2504_18873.isSetAlgebraMeasurable_measurableSet_iff`: equivalence with
  `Measurable` on a `MeasurableSpace`.
- `Papers.arxiv_2504_18873.finiteCofiniteAlgebra`,
  `Papers.arxiv_2504_18873.finiteCofiniteGapFun`: strict separation on the finite-cofinite
  set-algebra on `ℕ`.
- `Papers.arxiv_2504_18873.IsSetAlgebraContinuous`,
  `Papers.arxiv_2504_18873.isSetAlgebraContinuous_iff_isSetAlgebraMeasurable_and_bdd`:
  finite-partition oscillation continuity and equivalence with bounded set-algebra measurability.
- `Papers.arxiv_2504_18873.bdSubmodule`, `Papers.arxiv_2504_18873.Bd`,
  `Papers.arxiv_2504_18873.bdNonneg`, `Papers.arxiv_2504_18873.bdEquivBoundedBorelMap`,
  `Papers.arxiv_2504_18873.Bd.exists_nested_indicator_approx`: Banach space of bounded
  set-algebra measurable functions, lattice/indicator operations, σ-algebra identification, and
  nested indicator approximation.

## Source correspondence

Corresponds to `arXiv:2504.18873` (submitted 2025-04-26), `main.tex` Section 2 ("Choquet
integrals", paragraph "Measurable functions on set-algebras"):
- Definition of `ℬ`-measurability: `IsSetAlgebraMeasurable`.
- Comparison with `{f ≥ t} ∈ ℬ` and σ-algebra coincidence: `IsSetAlgebraMeasurable.of_forall_mem`,
  `isSetAlgebraMeasurable_measurableSet_iff`, `finiteCofiniteAlgebra`, `finiteCofiniteGapFun`.
- `REM:F-CONT` (Rao and Rao, *Theory of Charges*, Section 4.7): `IsSetAlgebraContinuous`,
  `isSetAlgebraContinuous_iff_isSetAlgebraMeasurable_and_bdd`,
  `isSetAlgebraContinuous_iff_isSetAlgebraMeasurable`.
- Banach space `Bd = Bd(ℬ)` and `Bd_+`: `bdSubmodule`, `isClosed_bdSubmodule`, `Bd`,
  `Bd.instCompleteSpace`, `bdNonneg`, `Bd.exists_nested_indicator_approx`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Function NNReal

namespace Papers.arxiv_2504_18873

section SetAlgebraMeasurable

/-- A real-valued function `f : J → ℝ` is `ℬ`-measurable on a family of sets `ℬ : Set (Set J)`
if for every `s < t`, there exists `A ∈ ℬ` separating the superlevel sets
`{x | t ≤ f x} ⊆ A ⊆ {x | s ≤ f x}`. -/
@[expose] def IsSetAlgebraMeasurable {J : Type*} (ℬ : Set (Set J)) (f : J → ℝ) : Prop :=
  ∀ ⦃s t : ℝ⦄, s < t → ∃ A ∈ ℬ, {x : J | t ≤ f x} ⊆ A ∧ A ⊆ {x : J | s ≤ f x}

/-- Definitional characterization of `IsSetAlgebraMeasurable`. -/
theorem isSetAlgebraMeasurable_def {J : Type*} {ℬ : Set (Set J)} {f : J → ℝ} :
    IsSetAlgebraMeasurable ℬ f ↔
      ∀ ⦃s t : ℝ⦄, s < t → ∃ A ∈ ℬ, {x : J | t ≤ f x} ⊆ A ∧ A ⊆ {x : J | s ≤ f x} :=
  Iff.rfl

/-- Characterization of `IsSetAlgebraMeasurable` with explicit threshold quantifiers. -/
@[simp, grind =]
theorem isSetAlgebraMeasurable_iff {J : Type*} {ℬ : Set (Set J)} {f : J → ℝ} :
    IsSetAlgebraMeasurable ℬ f ↔
      ∀ s t : ℝ, s < t → ∃ A ∈ ℬ, {x : J | t ≤ f x} ⊆ A ∧ A ⊆ {x : J | s ≤ f x} :=
  ⟨fun h _ _ hst ↦ h hst, fun h _ _ hst ↦ h _ _ hst⟩

/-- If every superlevel set `{x | t ≤ f x}` lies in `ℬ`, then `f` is `ℬ`-measurable. -/
theorem IsSetAlgebraMeasurable.of_forall_mem {J : Type*} {ℬ : Set (Set J)} {f : J → ℝ}
    (hf : ∀ t : ℝ, {x : J | t ≤ f x} ∈ ℬ) : IsSetAlgebraMeasurable ℬ f :=
  fun _ t hst ↦ ⟨{x : J | t ≤ f x}, hf t, Subset.rfl, fun _ hx ↦ hst.le.trans hx⟩

/-- Set-algebra measurability is monotone in the family of sets. -/
theorem IsSetAlgebraMeasurable.mono {J : Type*} {ℬ 𝒞 : Set (Set J)} {f : J → ℝ}
    (hsub : ℬ ⊆ 𝒞) (hf : IsSetAlgebraMeasurable ℬ f) : IsSetAlgebraMeasurable 𝒞 f := by
  intro s t hst
  obtain ⟨A, hA, ht, hs⟩ := hf hst
  exact ⟨A, hsub hA, ht, hs⟩

/-- Every constant function is `ℬ`-measurable on any set-algebra `ℬ`. -/
theorem IsSetAlgebraMeasurable.const {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (c : ℝ) : IsSetAlgebraMeasurable ℬ (fun _ : J ↦ c) := by
  refine .of_forall_mem fun t ↦ ?_
  by_cases htc : t ≤ c
  · simpa [htc] using hℬ.univ_mem
  · simpa [htc] using hℬ.empty_mem

/-- The indicator function `S.indicator 1` of a set `S ∈ ℬ` is `ℬ`-measurable on any set-algebra
`ℬ`. -/
theorem IsSetAlgebraMeasurable.indicator {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    {S : Set J} (hS : S ∈ ℬ) : IsSetAlgebraMeasurable ℬ (S.indicator (1 : J → ℝ)) := by
  refine .of_forall_mem fun t ↦ ?_
  have hmem : ∀ x : J, t ≤ S.indicator (1 : J → ℝ) x ↔
      (t ≤ 0 ∨ (t ≤ 1 ∧ x ∈ S)) := by
    intro x
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, hx, and_true]
      exact ⟨fun ht1 ↦ Or.inr ht1, fun h ↦ h.elim (fun ht0 ↦ ht0.trans zero_le_one) id⟩
    · simp only [Set.indicator_of_notMem hx, hx, and_false, or_false]
  simp_rw [hmem]
  by_cases ht0 : t ≤ 0
  · simpa [ht0] using hℬ.univ_mem
  · by_cases ht1 : t ≤ 1
    · simpa [ht0, ht1] using hS
    · simpa [ht0, ht1] using hℬ.empty_mem

/-- A constant-valued indicator `S.indicator (fun _ ↦ c)` of a set `S ∈ ℬ` is `ℬ`-measurable on
any set-algebra `ℬ`. -/
theorem IsSetAlgebraMeasurable.indicator_const {J : Type*} {ℬ : Set (Set J)}
    (hℬ : IsSetAlgebra ℬ) {S : Set J} (hS : S ∈ ℬ) (c : ℝ) :
    IsSetAlgebraMeasurable ℬ (S.indicator fun _ ↦ c) := by
  refine .of_forall_mem fun t ↦ ?_
  by_cases htc : t ≤ c <;> by_cases ht0 : t ≤ 0
  · convert hℬ.univ_mem using 1
    ext x; by_cases hx : x ∈ S <;> simp [hx, htc, ht0]
  · convert hS using 1
    ext x; by_cases hx : x ∈ S <;> simp [hx, htc, ht0]
  · convert hℬ.compl_mem hS using 1
    ext x; by_cases hx : x ∈ S <;> simp [hx, htc, ht0]
  · convert hℬ.empty_mem using 1
    ext x; by_cases hx : x ∈ S <;> simp [hx, htc, ht0]

/-- Pulling back a `ℬ`-measurable function along a map whose preimages carry `ℬ` into `𝒞`
yields a `𝒞`-measurable function. -/
theorem IsSetAlgebraMeasurable.comp_preimage {J K : Type*} {ℬ : Set (Set J)} {𝒞 : Set (Set K)}
    {g : K → J} {f : J → ℝ} (hg : ∀ A ∈ ℬ, g ⁻¹' A ∈ 𝒞)
    (hf : IsSetAlgebraMeasurable ℬ f) : IsSetAlgebraMeasurable 𝒞 (f ∘ g) := by
  intro s t hst
  obtain ⟨A, hA, ht, hs⟩ := hf hst
  exact ⟨g ⁻¹' A, hg A hA, fun _ hy ↦ ht hy, fun _ hy ↦ hs hy⟩

/-- A uniform limit of `ℬ`-measurable functions is `ℬ`-measurable. -/
theorem IsSetAlgebraMeasurable.of_tendstoUniformly {ι J : Type*} {ℬ : Set (Set J)}
    {F : ι → J → ℝ} {f : J → ℝ} {l : Filter ι} [l.NeBot]
    (hF : ∀ i, IsSetAlgebraMeasurable ℬ (F i)) (hlim : TendstoUniformly F f l) :
    IsSetAlgebraMeasurable ℬ f := by
  intro s t hst
  let δ : ℝ := (t - s) / 3
  have hδ : 0 < δ := div_pos (sub_pos.2 hst) (by norm_num)
  have hev : ∀ᶠ i in l, ∀ x, dist (f x) (F i x) < δ :=
    Metric.tendstoUniformly_iff.1 hlim δ hδ
  obtain ⟨i, hi⟩ := hev.exists
  have hst' : s + δ < t - δ := by
    dsimp [δ]
    linarith
  obtain ⟨A, hA, ht', hs'⟩ := hF i hst'
  refine ⟨A, hA, fun x hx ↦ ht' ?_, fun x hx ↦ ?_⟩
  · have hfx : t ≤ f x := hx
    have hdist : |f x - F i x| < δ := by simpa [Real.dist_eq] using hi x
    have hlt : f x - F i x < δ := (abs_lt.1 hdist).2
    change t - δ ≤ F i x
    linarith
  · have hsi : s + δ ≤ F i x := hs' hx
    have hdist : |f x - F i x| < δ := by simpa [Real.dist_eq] using hi x
    have hgt : -δ < f x - F i x := (abs_lt.1 hdist).1
    change s ≤ f x
    linarith

end SetAlgebraMeasurable

section SigmaAlgebraEquiv

/-- On the σ-algebra of measurable sets of a `MeasurableSpace`, `IsSetAlgebraMeasurable` is
equivalent to ordinary `Measurable`. -/
theorem isSetAlgebraMeasurable_measurableSet_iff {J : Type*} [MeasurableSpace J] (f : J → ℝ) :
    IsSetAlgebraMeasurable {S : Set J | MeasurableSet S} f ↔ Measurable f := by
  constructor
  · intro hf
    refine measurable_of_Ici fun t ↦ ?_
    have hstep : ∀ n : ℕ, ∃ A : Set J, MeasurableSet A ∧
        {x : J | t ≤ f x} ⊆ A ∧ A ⊆ {x : J | t - ((n : ℝ) + 1)⁻¹ ≤ f x} := by
      intro n
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (Nat.cast_add_one_pos n)
      exact hf (sub_lt_self t hpos)
    choose A hAm htA hAs using hstep
    have heq : f ⁻¹' Set.Ici t = ⋂ n : ℕ, A n := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iInter]
      constructor
      · intro hx n
        exact htA n hx
      · intro hx
        by_contra! hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        have hle : t - ((n : ℝ) + 1)⁻¹ ≤ f x := hAs n (hx n)
        rw [one_div] at hn
        linarith
    rw [heq]
    exact MeasurableSet.iInter hAm
  · intro hf
    exact IsSetAlgebraMeasurable.of_forall_mem fun t ↦ measurableSet_Ici.preimage hf

end SigmaAlgebraEquiv

section FiniteCofiniteCounterexample

/-- The finite-cofinite set-algebra on `ℕ`: subsets that are either finite or have finite
complement. -/
@[expose] def finiteCofiniteAlgebra : Set (Set ℕ) :=
  {S : Set ℕ | S.Finite ∨ Sᶜ.Finite}

/-- `finiteCofiniteAlgebra` is an algebra of sets on `ℕ`. -/
theorem isSetAlgebra_finiteCofiniteAlgebra : IsSetAlgebra finiteCofiniteAlgebra where
  empty_mem := Or.inl Set.finite_empty
  compl_mem _ hS := by
    rcases hS with hfin | hcfin
    · exact Or.inr (by simpa using hfin)
    · exact Or.inl hcfin
  union_mem S T hS hT := by
    rcases hS with hSf | hSc
    · rcases hT with hTf | hTc
      · exact Or.inl (hSf.union hTf)
      · exact Or.inr (hTc.subset (by simp))
    · exact Or.inr (hSc.subset (by simp))

/-- A bounded function on `ℕ` separating `IsSetAlgebraMeasurable` from the naive superlevel-set
condition on `finiteCofiniteAlgebra`. -/
@[expose] def finiteCofiniteGapFun (n : ℕ) : ℝ :=
  if n % 2 = 0 then ((n : ℝ) + 1)⁻¹ else -((n : ℝ) + 1)⁻¹

/-- `finiteCofiniteGapFun` is bounded in absolute value by `1`. -/
theorem abs_finiteCofiniteGapFun_le_one (n : ℕ) : |finiteCofiniteGapFun n| ≤ 1 := by
  dsimp [finiteCofiniteGapFun]
  split_ifs
  · rw [abs_of_nonneg (inv_nonneg.2 (Nat.cast_add_one_pos n).le)]
    exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  · rw [abs_neg, abs_of_nonneg (inv_nonneg.2 (Nat.cast_add_one_pos n).le)]
    exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])

/-- `finiteCofiniteGapFun` is `finiteCofiniteAlgebra`-measurable. -/
theorem isSetAlgebraMeasurable_finiteCofiniteGapFun :
    IsSetAlgebraMeasurable finiteCofiniteAlgebra finiteCofiniteGapFun := by
  intro s t hst
  by_cases ht : 0 < t
  · refine ⟨{n : ℕ | t ≤ finiteCofiniteGapFun n}, Or.inl ?_, Subset.rfl, fun _ hx ↦ hst.le.trans hx⟩
    obtain ⟨M, hM⟩ := exists_nat_gt t⁻¹
    refine (Set.finite_lt_nat M).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, finiteCofiniteGapFun] at hn
    split_ifs at hn with hpar
    · have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have hmul : t * ((n : ℝ) + 1) ≤ 1 := by
        calc t * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right hn hpos.le
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      have hlt : (n : ℝ) + 1 ≤ t⁻¹ := by
        rw [← one_div]
        exact (le_div_iff₀' ht).2 hmul
      have : (n : ℝ) < M := by linarith
      exact_mod_cast this
    · exfalso
      have hneg : -((n : ℝ) + 1)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 (Nat.cast_add_one_pos n))
      linarith
  · have hs : s < 0 := lt_of_lt_of_le hst (not_lt.1 ht)
    refine ⟨{n : ℕ | s ≤ finiteCofiniteGapFun n}, Or.inr ?_, fun _ hx ↦ hst.le.trans hx,
      Subset.rfl⟩
    obtain ⟨M, hM⟩ := exists_nat_gt (-s)⁻¹
    refine (Set.finite_lt_nat M).subset fun n hn ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, finiteCofiniteGapFun] at hn
    split_ifs at hn with hpar
    · exfalso
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 (Nat.cast_add_one_pos n)
      linarith
    · have hs' : 0 < -s := neg_pos.2 hs
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := Nat.cast_add_one_pos n
      have hlt : -s < ((n : ℝ) + 1)⁻¹ := by linarith
      have hmul : (-s) * ((n : ℝ) + 1) < 1 := by
        calc (-s) * ((n : ℝ) + 1) < ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) :=
              mul_lt_mul_of_pos_right hlt hpos
          _ = 1 := inv_mul_cancel₀ hpos.ne'
      have hle : (n : ℝ) + 1 < (-s)⁻¹ := by
        rw [← one_div]
        exact (lt_div_iff₀' hs').2 hmul
      have : (n : ℝ) < M := by linarith
      exact_mod_cast this

/-- At `t = 0`, the superlevel set of `finiteCofiniteGapFun` is the set of even naturals, which is
neither finite nor cofinite, so it does not lie in `finiteCofiniteAlgebra`. -/
theorem not_forall_mem_finiteCofiniteAlgebra_finiteCofiniteGapFun :
    ¬ ∀ t : ℝ, {n : ℕ | t ≤ finiteCofiniteGapFun n} ∈ finiteCofiniteAlgebra := by
  intro h
  have hev : {n : ℕ | 0 ≤ finiteCofiniteGapFun n} = {n : ℕ | n % 2 = 0} := by
    ext n
    simp only [Set.mem_ofPred_eq, finiteCofiniteGapFun]
    split_ifs with hpar
    · have hnonneg : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := inv_nonneg.2 (Nat.cast_add_one_pos n).le
      simp [hpar, hnonneg]
    · have hneg : ¬ (0 : ℝ) ≤ -((n : ℝ) + 1)⁻¹ :=
        not_le.2 (neg_lt_zero.2 (inv_pos.2 (Nat.cast_add_one_pos n)))
      simp [hpar, hneg]
  have hmem := h 0
  rw [hev] at hmem
  rcases hmem with hfin | hcfin
  · set m := hfin.toFinset.sup id
    have hmem2 : 2 * (m + 1) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      simp [Nat.mul_mod_right]
    have hle : 2 * (m + 1) ≤ m := Finset.le_sup (f := id) hmem2
    omega
  · set m := hcfin.toFinset.sup id
    have hmem2 : 2 * (m + 1) + 1 ∈ hcfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      simp [Nat.add_mod]
    have hle : 2 * (m + 1) + 1 ≤ m := Finset.le_sup (f := id) hmem2
    omega

end FiniteCofiniteCounterexample

section SetAlgebraContinuous

/-- A function `f : J → ℝ` is `ℱ`-continuous (in the sense of Rao and Rao) if for every `ε > 0`,
there exists a finite partition of `J` into pairwise disjoint sets in `ℱ` on each of which `f` has
oscillation strictly less than `ε`. -/
@[expose] def IsSetAlgebraContinuous {J : Type*} (ℱ : Set (Set J)) (f : J → ℝ) : Prop :=
  ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ (n : ℕ) (P : Fin n → Set J),
      (∀ i, P i ∈ ℱ) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
        ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, |f x - f y| < ε

/-- Definitional characterization of `IsSetAlgebraContinuous`. -/
theorem isSetAlgebraContinuous_def {J : Type*} {ℱ : Set (Set J)} {f : J → ℝ} :
    IsSetAlgebraContinuous ℱ f ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        ∃ (n : ℕ) (P : Fin n → Set J),
          (∀ i, P i ∈ ℱ) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
            ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, |f x - f y| < ε :=
  Iff.rfl

/-- Characterization of `IsSetAlgebraContinuous` with explicit `ε` quantifier. -/
@[simp, grind =]
theorem isSetAlgebraContinuous_iff {J : Type*} {ℱ : Set (Set J)} {f : J → ℝ} :
    IsSetAlgebraContinuous ℱ f ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (n : ℕ) (P : Fin n → Set J),
          (∀ i, P i ∈ ℱ) ∧ Pairwise (Disjoint on P) ∧ (⋃ i, P i) = Set.univ ∧
            ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, |f x - f y| < ε :=
  ⟨fun h _ hε ↦ h hε, fun h _ hε ↦ h _ hε⟩

/-- Every `ℱ`-continuous function is uniformly bounded. -/
theorem IsSetAlgebraContinuous.bdd {J : Type*} {ℱ : Set (Set J)} {f : J → ℝ}
    (hf : IsSetAlgebraContinuous ℱ f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  classical
  obtain ⟨n, P, _, _, huniv, hosc⟩ := hf zero_lt_one
  let a : Fin n → ℝ := fun i ↦ if h : (P i).Nonempty then |f h.some| + 1 else 0
  refine ⟨∑ i : Fin n, a i, Finset.sum_nonneg fun i _ ↦ ?_, fun x ↦ ?_⟩
  · dsimp [a]
    split_ifs <;> positivity
  · have hx : x ∈ ⋃ i, P i := huniv.symm ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    have hne : (P i).Nonempty := ⟨x, hi⟩
    have hsome : hne.some ∈ P i := hne.some_mem
    have hdiff : |f x - f hne.some| < 1 := hosc i x hi hne.some hsome
    have hle1 : |f x| ≤ |f hne.some| + 1 := by
      calc |f x| = |(f x - f hne.some) + f hne.some| := by ring_nf
        _ ≤ |f x - f hne.some| + |f hne.some| := abs_add_le _ _
        _ ≤ 1 + |f hne.some| := by linarith
        _ = |f hne.some| + 1 := by ring
    have hle2 : a i ≤ ∑ j : Fin n, a j :=
      Finset.single_le_sum (fun j _ ↦ by dsimp [a]; split_ifs <;> positivity) (Finset.mem_univ i)
    have hai : a i = |f hne.some| + 1 := by
      dsimp [a]
      split_ifs
      rfl
    linarith

private theorem exists_common_refinement {J : Type*} {ℱ : Set (Set J)} (hℱ : IsSetAlgebra ℱ)
    {n m : ℕ} {P : Fin n → Set J} {Q : Fin m → Set J}
    (hPmem : ∀ i, P i ∈ ℱ) (hPdisj : Pairwise (Disjoint on P)) (hPun : (⋃ i, P i) = Set.univ)
    (hQmem : ∀ j, Q j ∈ ℱ) (hQdisj : Pairwise (Disjoint on Q)) (hQun : (⋃ j, Q j) = Set.univ) :
    ∃ R : Fin (n * m) → Set J,
      (∀ k, R k ∈ ℱ) ∧ Pairwise (Disjoint on R) ∧ (⋃ k, R k) = Set.univ ∧
        ∀ k, ∃ i j, R k = P i ∩ Q j := by
  let R : Fin (n * m) → Set J := fun k ↦
    P (finProdFinEquiv.symm k).1 ∩ Q (finProdFinEquiv.symm k).2
  refine ⟨R, fun k ↦ hℱ.inter_mem (hPmem _) (hQmem _), ?_, ?_, fun k ↦ ⟨_, _, rfl⟩⟩
  · intro k₁ k₂ hne
    have hpair : (finProdFinEquiv.symm k₁).1 ≠ (finProdFinEquiv.symm k₂).1 ∨
        (finProdFinEquiv.symm k₁).2 ≠ (finProdFinEquiv.symm k₂).2 := by
      by_contra! h
      exact hne (finProdFinEquiv.symm.injective (Prod.ext h.1 h.2))
    rcases hpair with h1 | h2
    · exact (hPdisj h1).mono Set.inter_subset_left Set.inter_subset_left
    · exact (hQdisj h2).mono Set.inter_subset_right Set.inter_subset_right
  · refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hPun.symm ▸ Set.mem_univ x)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hQun.symm ▸ Set.mem_univ x)
    refine Set.mem_iUnion.2 ⟨finProdFinEquiv (i, j), ?_⟩
    dsimp [R]
    rw [Equiv.symm_apply_apply]
    exact ⟨hi, hj⟩

/-- Constant functions are `ℱ`-continuous on any set-algebra `ℱ`. -/
theorem IsSetAlgebraContinuous.const {J : Type*} {ℱ : Set (Set J)} (hℱ : IsSetAlgebra ℱ)
    (c : ℝ) : IsSetAlgebraContinuous ℱ (fun _ : J ↦ c) := by
  intro ε hε
  refine ⟨1, fun _ ↦ Set.univ, fun _ ↦ hℱ.univ_mem, ?_, ?_, fun _ x _ y _ ↦ ?_⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · exact Set.iUnion_const Set.univ
  · simpa using hε

private theorem IsSetAlgebraContinuous.comp₂ {J : Type*} {ℱ : Set (Set J)}
    (hℱ : IsSetAlgebra ℱ) {f g : J → ℝ} (hf : IsSetAlgebraContinuous ℱ f)
    (hg : IsSetAlgebraContinuous ℱ g) (op : ℝ → ℝ → ℝ)
    (hop : ∀ ε > 0, ∃ δ > 0, ∀ a₁ a₂ b₁ b₂,
      |a₁ - a₂| < δ → |b₁ - b₂| < δ → |op a₁ b₁ - op a₂ b₂| < ε) :
    IsSetAlgebraContinuous ℱ (fun x ↦ op (f x) (g x)) := by
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := hop ε hε
  obtain ⟨n, P, hPmem, hPdisj, hPun, hPosc⟩ := hf hδ
  obtain ⟨m, Q, hQmem, hQdisj, hQun, hQosc⟩ := hg hδ
  obtain ⟨R, hRmem, hRdisj, hRun, hReq⟩ :=
    exists_common_refinement hℱ hPmem hPdisj hPun hQmem hQdisj hQun
  refine ⟨n * m, R, hRmem, hRdisj, hRun, fun k x hx y hy ↦ ?_⟩
  obtain ⟨i, j, hRij⟩ := hReq k
  rw [hRij] at hx hy
  exact hmod _ _ _ _ (hPosc i x hx.1 y hy.1) (hQosc j x hx.2 y hy.2)

/-- The sum of two `ℱ`-continuous functions is `ℱ`-continuous on any set-algebra `ℱ`. -/
theorem IsSetAlgebraContinuous.add {J : Type*} {ℱ : Set (Set J)} (hℱ : IsSetAlgebra ℱ)
    {f g : J → ℝ} (hf : IsSetAlgebraContinuous ℱ f) (hg : IsSetAlgebraContinuous ℱ g) :
    IsSetAlgebraContinuous ℱ (f + g) := by
  refine hf.comp₂ hℱ hg (· + ·) fun ε hε ↦ ⟨ε / 2, half_pos hε, fun a₁ a₂ b₁ b₂ ha hb ↦ ?_⟩
  calc |(a₁ + b₁) - (a₂ + b₂)| = |(a₁ - a₂) + (b₁ - b₂)| := by ring_nf
    _ ≤ |a₁ - a₂| + |b₁ - b₂| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add ha hb
    _ = ε := add_halves ε

/-- The negation of an `ℱ`-continuous function is `ℱ`-continuous. -/
theorem IsSetAlgebraContinuous.neg {J : Type*} {ℱ : Set (Set J)} {f : J → ℝ}
    (hf : IsSetAlgebraContinuous ℱ f) : IsSetAlgebraContinuous ℱ (-f) := by
  intro ε hε
  obtain ⟨n, P, hPmem, hPdisj, hPun, hPosc⟩ := hf hε
  refine ⟨n, P, hPmem, hPdisj, hPun, fun i x hx y hy ↦ ?_⟩
  have hsub : (-f) x - (-f) y = f y - f x := by
    simp [Pi.neg_apply]; ring
  rw [hsub]
  exact hPosc i y hy x hx

/-- A scalar multiple of an `ℱ`-continuous function is `ℱ`-continuous on any set-algebra `ℱ`. -/
theorem IsSetAlgebraContinuous.smul {J : Type*} {ℱ : Set (Set J)} (hℱ : IsSetAlgebra ℱ)
    (c : ℝ) {f : J → ℝ} (hf : IsSetAlgebraContinuous ℱ f) :
    IsSetAlgebraContinuous ℱ (c • f) := by
  by_cases hc : c = 0
  · subst hc
    convert IsSetAlgebraContinuous.const hℱ 0 using 1
    ext x; simp
  · intro ε hε
    have hcpos : 0 < |c| := abs_pos.2 hc
    obtain ⟨n, P, hPmem, hPdisj, hPun, hPosc⟩ := hf (div_pos hε hcpos)
    refine ⟨n, P, hPmem, hPdisj, hPun, fun i x hx y hy ↦ ?_⟩
    have hxy := hPosc i x hx y hy
    calc |(c • f) x - (c • f) y| = |c * (f x - f y)| := by
          simp [smul_eq_mul, mul_sub]
      _ = |c| * |f x - f y| := abs_mul c (f x - f y)
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left hxy hcpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hcpos)

/-- The pointwise absolute value of an `ℱ`-continuous function is `ℱ`-continuous. -/
theorem IsSetAlgebraContinuous.abs {J : Type*} {ℱ : Set (Set J)} {f : J → ℝ}
    (hf : IsSetAlgebraContinuous ℱ f) : IsSetAlgebraContinuous ℱ (fun x ↦ |f x|) := by
  intro ε hε
  obtain ⟨n, P, hPmem, hPdisj, hPun, hPosc⟩ := hf hε
  refine ⟨n, P, hPmem, hPdisj, hPun, fun i x hx y hy ↦ ?_⟩
  exact (abs_abs_sub_abs_le_abs_sub (f x) (f y)).trans_lt (hPosc i x hx y hy)

/-- The pointwise maximum of two `ℱ`-continuous functions is `ℱ`-continuous on any set-algebra
`ℱ`. -/
theorem IsSetAlgebraContinuous.max {J : Type*} {ℱ : Set (Set J)} (hℱ : IsSetAlgebra ℱ)
    {f g : J → ℝ} (hf : IsSetAlgebraContinuous ℱ f) (hg : IsSetAlgebraContinuous ℱ g) :
    IsSetAlgebraContinuous ℱ (fun x ↦ Max.max (f x) (g x)) :=
  hf.comp₂ hℱ hg Max.max fun ε hε ↦ ⟨ε, hε, fun _ _ _ _ ha hb ↦
    (abs_max_sub_max_le_max _ _ _ _).trans_lt (max_lt ha hb)⟩

/-- The pointwise minimum of two `ℱ`-continuous functions is `ℱ`-continuous on any set-algebra
`ℱ`. -/
theorem IsSetAlgebraContinuous.min {J : Type*} {ℱ : Set (Set J)} (hℱ : IsSetAlgebra ℱ)
    {f g : J → ℝ} (hf : IsSetAlgebraContinuous ℱ f) (hg : IsSetAlgebraContinuous ℱ g) :
    IsSetAlgebraContinuous ℱ (fun x ↦ Min.min (f x) (g x)) :=
  hf.comp₂ hℱ hg Min.min fun ε hε ↦ ⟨ε, hε, fun _ _ _ _ ha hb ↦
    (abs_min_sub_min_le_max _ _ _ _).trans_lt (max_lt ha hb)⟩

/-- A uniform limit of `ℱ`-continuous functions is `ℱ`-continuous. -/
theorem IsSetAlgebraContinuous.of_tendsto {ι J : Type*} {ℱ : Set (Set J)}
    {F : ι → J → ℝ} {f : J → ℝ} {l : Filter ι} [l.NeBot]
    (hF : ∀ i, IsSetAlgebraContinuous ℱ (F i)) (hlim : TendstoUniformly F f l) :
    IsSetAlgebraContinuous ℱ f := by
  intro ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := div_pos hε (by norm_num)
  have hev : ∀ᶠ i in l, ∀ x, dist (f x) (F i x) < δ :=
    Metric.tendstoUniformly_iff.1 hlim δ hδ
  obtain ⟨i, hi⟩ := hev.exists
  obtain ⟨n, P, hPmem, hPdisj, hPun, hPosc⟩ := hF i hδ
  refine ⟨n, P, hPmem, hPdisj, hPun, fun j x hx y hy ↦ ?_⟩
  have hx' : |f x - F i x| < δ := by simpa [Real.dist_eq] using hi x
  have hy' : |F i y - f y| < δ := by
    rw [abs_sub_comm]
    simpa [Real.dist_eq] using hi y
  have hxy : |F i x - F i y| < δ := hPosc j x hx y hy
  calc |f x - f y| = |(f x - F i x) + (F i x - F i y) + (F i y - f y)| := by ring_nf
    _ ≤ |(f x - F i x) + (F i x - F i y)| + |F i y - f y| := abs_add_le _ _
    _ ≤ |f x - F i x| + |F i x - F i y| + |F i y - f y| := by gcongr; exact abs_add_le _ _
    _ < δ + δ + δ := by linarith
    _ = ε := by dsimp [δ]; ring

/-- For any set-algebra `ℱ`, `ℱ`-continuity is equivalent to `ℱ`-measurability together with
boundedness. -/
theorem isSetAlgebraContinuous_iff_isSetAlgebraMeasurable_and_bdd {J : Type*} {ℱ : Set (Set J)}
    (hℱ : IsSetAlgebra ℱ) (f : J → ℝ) :
    IsSetAlgebraContinuous ℱ f ↔ IsSetAlgebraMeasurable ℱ f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M := by
  classical
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · intro s t hst
      obtain ⟨n, P, hPmem, _, hPun, hPosc⟩ := hf (sub_pos.2 hst)
      let I : Finset (Fin n) := Finset.univ.filter fun i ↦ (P i ∩ {x : J | t ≤ f x}).Nonempty
      refine ⟨⋃ i ∈ I, P i, hℱ.biUnion_mem I fun i _ ↦ hPmem i, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hPun.symm ▸ Set.mem_univ x)
        exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x, hi, hx⟩⟩) hi
      · simp only [Set.mem_iUnion, exists_prop] at hx
        obtain ⟨i, hiI, hxi⟩ := hx
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiI
        obtain ⟨y, hyP, hyf⟩ := hiI
        have hty : t ≤ f y := hyf
        have hdiff : |f y - f x| < t - s := hPosc i y hyP x hxi
        have hlt : f y - f x < t - s := (abs_lt.1 hdiff).2
        change s ≤ f x
        linarith
    · obtain ⟨M, _, hM⟩ := hf.bdd
      exact ⟨M, hM⟩
  · rintro ⟨hf, M, hM⟩ ε hε
    let M₀ : ℝ := Max.max M 0
    have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
    have hM₀ : ∀ x, |f x| ≤ M₀ := fun x ↦ (hM x).trans (le_max_left M 0)
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := half_pos hε
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * M₀ / δ)
    have hm_mul : 2 * M₀ < (m : ℝ) * δ := (div_lt_iff₀ hδ).1 hm
    let t : ℕ → ℝ := fun k ↦ -M₀ + (k : ℝ) * δ
    have ht_lt : ∀ k : ℕ, t k < t (k + 1) := by
      intro k
      simp only [t, Nat.cast_add, Nat.cast_one]
      linarith
    choose B₀ hB₀mem hB₀up hB₀lo using fun k : ℕ ↦ hf (ht_lt k)
    let B : ℕ → Set J := fun k ↦ if k = 0 then Set.univ else if k < m then B₀ k else ∅
    have hm_pos : 0 < m := by
      have : (0 : ℝ) < (m : ℝ) * δ := lt_of_le_of_lt (by linarith) hm_mul
      exact Nat.cast_pos.1 (pos_of_mul_pos_left this hδ.le)
    have hBmem : ∀ k, B k ∈ ℱ := by
      intro k
      dsimp [B]
      split_ifs
      · exact hℱ.univ_mem
      · exact hB₀mem k
      · exact hℱ.empty_mem
    have hBup : ∀ k, {x : J | t (k + 1) ≤ f x} ⊆ B k := by
      intro k x hx
      dsimp [B]
      split_ifs with hk0 hkm
      · exact Set.mem_univ x
      · exact hB₀up k hx
      · have hle := (abs_le.1 (hM₀ x)).2
        have hmk : (m : ℝ) ≤ (k : ℝ) + 1 := by
          have : m ≤ k := not_lt.1 hkm
          exact_mod_cast Nat.le_succ_of_le this
        have htm : M₀ < t (k + 1) := by
          simp only [t, Nat.cast_add, Nat.cast_one]
          nlinarith
        exact False.elim (lt_irrefl M₀ (lt_of_lt_of_le htm (hx.trans hle)))
    have hBlo : ∀ k, B k ⊆ {x : J | t k ≤ f x} := by
      intro k x hx
      dsimp [B] at hx
      split_ifs at hx with hk0 hkm
      · subst hk0
        simpa [t] using (abs_le.1 (hM₀ x)).1
      · exact hB₀lo k hx
      · exact False.elim (Set.notMem_empty x hx)
    have hB_anti : Antitone B := by
      intro k₁ k₂ hk
      induction hk with
      | refl => exact Subset.rfl
      | @step k _ ih => exact Subset.trans (fun x hx ↦ hBup k (hBlo (k + 1) hx)) ih
    have hB0 : B 0 = Set.univ := by simp [B]
    have hBm : B m = ∅ := by simp [B, hm_pos.ne']
    let P : Fin m → Set J := fun i ↦ B i \ B (i + 1)
    refine ⟨m, P, fun i ↦ hℱ.sdiff_mem (hBmem i) (hBmem (i + 1)), ?_, ?_, ?_⟩
    · intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Set.disjoint_left.2 fun x hxi hxj ↦ hxi.2 ?_
        exact hB_anti (Nat.succ_le_of_lt hlt) hxj.1
      · refine Set.disjoint_right.2 fun x hxj hxi ↦ hxj.2 ?_
        exact hB_anti (Nat.succ_le_of_lt hgt) hxi.1
    · refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
      have hex : ∃ k : ℕ, x ∉ B k := ⟨m, by rw [hBm]; exact Set.notMem_empty x⟩
      let k := Nat.find hex
      have hk_not : x ∉ B k := Nat.find_spec hex
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        apply hk_not
        rw [hk0, hB0]
        exact Set.mem_univ x
      have hk_le : k ≤ m := Nat.find_min' hex (by rw [hBm]; exact Set.notMem_empty x)
      have hk_pred_lt : k - 1 < m := by omega
      have hk_pred_in : x ∈ B (k - 1) := by
        by_contra hnot
        have : k ≤ k - 1 := Nat.find_min' hex hnot
        omega
      refine Set.mem_iUnion.2 ⟨⟨k - 1, hk_pred_lt⟩, hk_pred_in, ?_⟩
      simpa [Nat.sub_add_cancel hk_pos] using hk_not
    · intro i x hx y hy
      have hxlo : t i ≤ f x := hBlo i hx.1
      have hylo : t i ≤ f y := hBlo i hy.1
      have hxhi : f x < t (i + 2) := by
        by_contra! hle
        exact hx.2 (hBup (i + 1) hle)
      have hyhi : f y < t (i + 2) := by
        by_contra! hle
        exact hy.2 (hBup (i + 1) hle)
      have hspan : t (i + 2) - t i = ε := by
        simp only [t, Nat.cast_add, Nat.cast_ofNat]
        dsimp [δ]
        ring
      refine abs_sub_lt_iff.2 ⟨?_, ?_⟩ <;> linarith

/-- On any set-algebra `ℱ`, a bounded function is `ℱ`-continuous if and only if it is
`ℱ`-measurable. -/
theorem isSetAlgebraContinuous_iff_isSetAlgebraMeasurable {J : Type*} {ℱ : Set (Set J)}
    (hℱ : IsSetAlgebra ℱ) {f : J → ℝ} (hbdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) :
    IsSetAlgebraContinuous ℱ f ↔ IsSetAlgebraMeasurable ℱ f := by
  rw [isSetAlgebraContinuous_iff_isSetAlgebraMeasurable_and_bdd hℱ f]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hbdd⟩⟩

end SetAlgebraContinuous

section BanachSpaceBd

/-- The closed real vector subspace of `ℓ^∞(J, ℝ)` consisting of bounded `ℬ`-measurable
functions on a set-algebra `(J, ℬ)`. -/
def bdSubmodule {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) :
    Submodule ℝ (lp (fun _ : J ↦ ℝ) ∞) where
  carrier := {f | IsSetAlgebraMeasurable ℬ (f : J → ℝ)}
  zero_mem' := by
    change IsSetAlgebraMeasurable ℬ (fun _ : J ↦ (0 : ℝ))
    exact IsSetAlgebraMeasurable.const hℬ 0
  add_mem' {f g} hf hg := by
    have hfC : IsSetAlgebraContinuous ℬ (f : J → ℝ) :=
      (isSetAlgebraContinuous_iff_isSetAlgebraMeasurable hℬ
        ⟨‖f‖, fun x ↦ by simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero f x⟩).2 hf
    have hgC : IsSetAlgebraContinuous ℬ (g : J → ℝ) :=
      (isSetAlgebraContinuous_iff_isSetAlgebraMeasurable hℬ
        ⟨‖g‖, fun x ↦ by simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero g x⟩).2 hg
    have hfg : ((f + g : lp (fun _ : J ↦ ℝ) ∞) : J → ℝ) = (f : J → ℝ) + (g : J → ℝ) := by
      ext x; simp
    change IsSetAlgebraMeasurable ℬ ((f + g : lp (fun _ : J ↦ ℝ) ∞) : J → ℝ)
    rw [hfg]
    exact ((isSetAlgebraContinuous_iff_isSetAlgebraMeasurable_and_bdd hℬ
      ((f : J → ℝ) + (g : J → ℝ))).1 (hfC.add hℬ hgC)).1
  smul_mem' c {f} hf := by
    have hfC : IsSetAlgebraContinuous ℬ (f : J → ℝ) :=
      (isSetAlgebraContinuous_iff_isSetAlgebraMeasurable hℬ
        ⟨‖f‖, fun x ↦ by simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm ENNReal.top_ne_zero f x⟩).2 hf
    have hcf : ((c • f : lp (fun _ : J ↦ ℝ) ∞) : J → ℝ) = c • (f : J → ℝ) := by
      ext x; simp
    change IsSetAlgebraMeasurable ℬ ((c • f : lp (fun _ : J ↦ ℝ) ∞) : J → ℝ)
    rw [hcf]
    exact ((isSetAlgebraContinuous_iff_isSetAlgebraMeasurable_and_bdd hℬ
      (c • (f : J → ℝ))).1 (hfC.smul hℬ c)).1

/-- An element of `ℓ^∞(J, ℝ)` belongs to `bdSubmodule hℬ` if and only if it is
`ℬ`-measurable. -/
@[simp] theorem mem_bdSubmodule {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ)
    (f : lp (fun _ : J ↦ ℝ) ∞) :
    f ∈ bdSubmodule hℬ ↔ IsSetAlgebraMeasurable ℬ (f : J → ℝ) :=
  Iff.rfl

/-- Since uniform limits of `ℬ`-measurable functions are `ℬ`-measurable, `bdSubmodule hℬ` is
closed in `ℓ^∞(J, ℝ)`. -/
theorem isClosed_bdSubmodule {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) :
    IsClosed (bdSubmodule hℬ : Set (lp (fun _ : J ↦ ℝ) ∞)) := by
  refine IsSeqClosed.isClosed fun F f hF hFf ↦ ?_
  refine IsSetAlgebraMeasurable.of_tendstoUniformly (l := atTop) (fun n ↦ hF n) ?_
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.1 hFf ε hε] with n hn x
  rw [dist_comm, dist_eq_norm] at hn
  rw [Real.dist_eq]
  have hle : |(f - F n) x| ≤ ‖f - F n‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero (f - F n) x
  simpa using hle.trans_lt hn

/-- The Banach space `Bd(ℬ)` of bounded `ℬ`-measurable real-valued functions on `(J, ℬ)`,
equipped with pointwise operations and the uniform supremum norm of `ℓ^∞(J, ℝ)`. -/
abbrev Bd {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) : Type _ :=
  ↥(bdSubmodule hℬ)

namespace Bd

/-- As a closed subspace of the Banach space `ℓ^∞(J, ℝ)`, `Bd hℬ` is complete. -/
instance instCompleteSpace {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) :
    CompleteSpace (Bd hℬ) :=
  (isClosed_bdSubmodule hℬ).completeSpace_coe

variable {J : Type*} {ℬ : Set (Set J)} {hℬ : IsSetAlgebra ℬ}

/-- Coercion of elements of `Bd hℬ` to functions `J → ℝ`. -/
instance instFunLike : FunLike (Bd hℬ) J ℝ where
  coe f := (f : lp (fun _ : J ↦ ℝ) ∞)
  coe_injective _ _ h := Subtype.ext (lp.ext h)

@[simp] theorem coe_val (f : Bd hℬ) : ⇑(f : lp (fun _ : J ↦ ℝ) ∞) = ⇑f := rfl

/-- Coercion to `J → ℝ` is injective on `Bd hℬ`. -/
theorem coe_injective : Function.Injective (DFunLike.coe : Bd hℬ → J → ℝ) :=
  DFunLike.coe_injective

@[simp] theorem coe_zero : ⇑(0 : Bd hℬ) = 0 := rfl

@[simp] theorem coe_add (f g : Bd hℬ) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem coe_neg (f : Bd hℬ) : ⇑(-f) = -⇑f := rfl

@[simp] theorem coe_sub (f g : Bd hℬ) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem coe_smul (c : ℝ) (f : Bd hℬ) : ⇑(c • f) = c • ⇑f := rfl

/-- Two elements of `Bd hℬ` are equal if and only if they agree pointwise. -/
@[ext] theorem ext {f g : Bd hℬ} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] theorem zero_apply (x : J) : (0 : Bd hℬ) x = 0 := rfl

@[simp] theorem add_apply (f g : Bd hℬ) (x : J) : (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : Bd hℬ) (x : J) : (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : Bd hℬ) (x : J) : (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (c : ℝ) (f : Bd hℬ) (x : J) : (c • f) x = c * f x := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (g : ι → Bd hℬ) (x : J) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Every element of `Bd hℬ` is `ℬ`-measurable. -/
theorem measurable (f : Bd hℬ) : IsSetAlgebraMeasurable ℬ f :=
  f.property

/-- Every value of `f : Bd hℬ` is bounded in absolute value by `‖f‖`. -/
theorem abs_apply_le_norm (f : Bd hℬ) (x : J) : |f x| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using
    lp.norm_apply_le_norm ENNReal.top_ne_zero (f : lp (fun _ : J ↦ ℝ) ∞) x

/-- The norm on `Bd hℬ` is the supremum of `|f x|` over `x : J`. -/
theorem norm_eq_iSup_abs (f : Bd hℬ) : ‖f‖ = ⨆ x, |f x| := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_ciSup (f : lp (fun _ : J ↦ ℝ) ∞)

/-- A nonnegative constant bounds `‖f‖` if and only if it bounds `|f x|` for all `x`. -/
theorem norm_le {f : Bd hℬ} {C : ℝ} (hC : 0 ≤ C) : ‖f‖ ≤ C ↔ ∀ x, |f x| ≤ C :=
  ⟨fun h x ↦ (abs_apply_le_norm f x).trans h, fun h ↦
    lp.norm_le_of_forall_le hC fun x ↦ by simpa [Real.norm_eq_abs] using h x⟩

/-- Every element of `Bd hℬ` is `ℬ`-continuous. -/
theorem continuous (f : Bd hℬ) : IsSetAlgebraContinuous ℬ f :=
  (isSetAlgebraContinuous_iff_isSetAlgebraMeasurable hℬ
    ⟨‖f‖, abs_apply_le_norm f⟩).2 f.measurable

/-- Every element of `Bd hℬ` admits a nonnegative uniform pointwise bound. -/
theorem exists_bound (f : Bd hℬ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M :=
  ⟨‖f‖, norm_nonneg f, abs_apply_le_norm f⟩

/-- Convergence in `Bd hℬ` is equivalent to uniform convergence of the underlying functions. -/
theorem tendsto_iff_tendstoUniformly {ι : Type*} {F : ι → Bd hℬ} {f : Bd hℬ} {l : Filter ι} :
    Tendsto F l (𝓝 f) ↔ TendstoUniformly (fun i ↦ ⇑(F i)) f l := by
  refine ⟨fun h ↦ Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_,
    fun h ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  · filter_upwards [Metric.tendsto_nhds.1 h ε hε] with i hi x
    rw [dist_comm, dist_eq_norm] at hi
    rw [Real.dist_eq]
    exact (abs_apply_le_norm (f - F i) x).trans_lt hi
  · filter_upwards [Metric.tendstoUniformly_iff.1 h (ε / 2) (half_pos hε)] with i hi
    rw [dist_comm, dist_eq_norm]
    refine ((norm_le (half_pos hε).le).2 fun x ↦ ?_).trans_lt (half_lt_self hε)
    simpa [Real.dist_eq] using (hi x).le

/-- Bundle a bounded `ℬ`-measurable function `f : J → ℝ` into `Bd hℬ`. -/
def ofFunction (hℬ : IsSetAlgebra ℬ) (f : J → ℝ) (hf : IsSetAlgebraMeasurable ℬ f)
    (hbound : ∃ M : ℝ, ∀ x, |f x| ≤ M) : Bd hℬ :=
  ⟨⟨f, memℓp_infty <| hbound.elim fun M hM ↦
    ⟨M, Set.forall_mem_range.2 fun x ↦ by simpa [Real.norm_eq_abs] using hM x⟩⟩, hf⟩

@[simp] theorem ofFunction_apply (hℬ : IsSetAlgebra ℬ) (f : J → ℝ)
    (hf : IsSetAlgebraMeasurable ℬ f) (hbound : ∃ M : ℝ, ∀ x, |f x| ≤ M) (x : J) :
    ofFunction hℬ f hf hbound x = f x := by rfl

/-- The constant function with value `c : ℝ` as an element of `Bd hℬ`. -/
def const (hℬ : IsSetAlgebra ℬ) (c : ℝ) : Bd hℬ :=
  ofFunction hℬ (fun _ ↦ c) (IsSetAlgebraMeasurable.const hℬ c) ⟨|c|, fun _ ↦ le_rfl⟩

@[simp] theorem const_apply (hℬ : IsSetAlgebra ℬ) (c : ℝ) (x : J) : const hℬ c x = c := by rfl

/-- The norm of a constant element of `Bd hℬ` is at most `|c|`. -/
theorem norm_const_le (hℬ : IsSetAlgebra ℬ) (c : ℝ) : ‖const hℬ c‖ ≤ |c| :=
  (norm_le (abs_nonneg c)).2 fun _ ↦ le_rfl

/-- On a nonempty domain, the norm of a constant element of `Bd hℬ` equals `|c|`. -/
theorem norm_const [Nonempty J] (hℬ : IsSetAlgebra ℬ) (c : ℝ) : ‖const hℬ c‖ = |c| :=
  le_antisymm (norm_const_le hℬ c) <| ‹Nonempty J›.elim fun x ↦ abs_apply_le_norm (const hℬ c) x

/-- On an empty domain, every element of `Bd hℬ` has norm zero. -/
theorem norm_eq_zero_of_empty [IsEmpty J] (f : Bd hℬ) : ‖f‖ = 0 := by
  simp [Subsingleton.elim f 0]

/-- When `J` is nonempty, `Bd hℬ` is nontrivial. -/
instance instNontrivial [Nonempty J] : Nontrivial (Bd hℬ) := by
  refine ⟨⟨const hℬ 1, 0, fun h ↦ ?_⟩⟩
  obtain ⟨x⟩ := ‹Nonempty J›
  have h1 := DFunLike.congr_fun h x
  simp at h1

/-- The indicator function of a set `S ∈ ℬ` as an element of `Bd hℬ`. -/
def indicator (hℬ : IsSetAlgebra ℬ) (S : Set J) (hS : S ∈ ℬ) : Bd hℬ :=
  ofFunction hℬ (S.indicator (1 : J → ℝ)) (IsSetAlgebraMeasurable.indicator hℬ hS)
    ⟨1, fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]⟩

@[simp] theorem indicator_apply (hℬ : IsSetAlgebra ℬ) (S : Set J) (hS : S ∈ ℬ) (x : J) :
    indicator hℬ S hS x = S.indicator (1 : J → ℝ) x := by rfl

/-- The supremum norm of the indicator of any `S ∈ ℬ` is at most `1`. -/
theorem norm_indicator_le_one (hℬ : IsSetAlgebra ℬ) (S : Set J) (hS : S ∈ ℬ) :
    ‖indicator hℬ S hS‖ ≤ 1 :=
  (norm_le zero_le_one).2 fun x ↦ by by_cases hx : x ∈ S <;> simp [hx]

/-- Pointwise absolute value of an element of `Bd hℬ`. -/
def abs (f : Bd hℬ) : Bd hℬ :=
  let hbound : ∃ M : ℝ, ∀ x, |(|f x|)| ≤ M :=
    ⟨‖f‖, fun x ↦ by simpa using abs_apply_le_norm f x⟩
  ofFunction hℬ (fun x ↦ |f x|)
    ((isSetAlgebraContinuous_iff_isSetAlgebraMeasurable hℬ hbound).1 f.continuous.abs) hbound

@[simp] theorem abs_apply (f : Bd hℬ) (x : J) : f.abs x = |f x| := by rfl

/-- Pointwise maximum of two elements of `Bd hℬ`. -/
def max (f g : Bd hℬ) : Bd hℬ :=
  let hbound : ∃ M : ℝ, ∀ x, |Max.max (f x) (g x)| ≤ M :=
    ⟨Max.max ‖f‖ ‖g‖, fun x ↦ by
      rcases le_total (f x) (g x) with h | h
      · rw [max_eq_right h]
        exact (abs_apply_le_norm g x).trans (le_max_right ‖f‖ ‖g‖)
      · rw [max_eq_left h]
        exact (abs_apply_le_norm f x).trans (le_max_left ‖f‖ ‖g‖)⟩
  ofFunction hℬ (fun x ↦ Max.max (f x) (g x))
    ((isSetAlgebraContinuous_iff_isSetAlgebraMeasurable hℬ hbound).1
      (f.continuous.max hℬ g.continuous)) hbound

@[simp] theorem max_apply (f g : Bd hℬ) (x : J) : f.max g x = Max.max (f x) (g x) := by rfl

/-- Pointwise minimum of two elements of `Bd hℬ`. -/
def min (f g : Bd hℬ) : Bd hℬ :=
  let hbound : ∃ M : ℝ, ∀ x, |Min.min (f x) (g x)| ≤ M :=
    ⟨Max.max ‖f‖ ‖g‖, fun x ↦ by
      rcases le_total (f x) (g x) with h | h
      · rw [min_eq_left h]
        exact (abs_apply_le_norm f x).trans (le_max_left ‖f‖ ‖g‖)
      · rw [min_eq_right h]
        exact (abs_apply_le_norm g x).trans (le_max_right ‖f‖ ‖g‖)⟩
  ofFunction hℬ (fun x ↦ Min.min (f x) (g x))
    ((isSetAlgebraContinuous_iff_isSetAlgebraMeasurable hℬ hbound).1
      (f.continuous.min hℬ g.continuous)) hbound

@[simp] theorem min_apply (f g : Bd hℬ) (x : J) : f.min g x = Min.min (f x) (g x) := by rfl

/-- Pointwise positive part `max f 0` of an element of `Bd hℬ`. -/
def posPart (f : Bd hℬ) : Bd hℬ :=
  f.max (const hℬ 0)

@[simp] theorem posPart_apply (f : Bd hℬ) (x : J) : f.posPart x = Max.max (f x) 0 := by rfl

/-- Pointwise negative part `max (-f) 0` of an element of `Bd hℬ`. -/
def negPart (f : Bd hℬ) : Bd hℬ :=
  (-f).max (const hℬ 0)

@[simp] theorem negPart_apply (f : Bd hℬ) (x : J) : f.negPart x = Max.max (-f x) 0 := by rfl

/-- Decomposition of an element of `Bd hℬ` into its positive and negative parts. -/
theorem posPart_sub_negPart (f : Bd hℬ) : f.posPart - f.negPart = f := by
  ext x
  simp only [sub_apply, posPart_apply, negPart_apply, max_def]
  split_ifs <;> linarith

end Bd

/-- The cone `Bd_+(ℬ)` of pointwise nonnegative functions in `Bd hℬ`. -/
@[expose] def bdNonneg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) : Set (Bd hℬ) :=
  {f | ∀ x, 0 ≤ f x}

/-- An element of `Bd hℬ` belongs to `bdNonneg hℬ` if and only if it is pointwise nonnegative. -/
@[simp, grind =]
theorem mem_bdNonneg {J : Type*} {ℬ : Set (Set J)} (hℬ : IsSetAlgebra ℬ) (f : Bd hℬ) :
    f ∈ bdNonneg hℬ ↔ ∀ x, 0 ≤ f x :=
  Iff.rfl

/-- The positive part of any element of `Bd hℬ` lies in `bdNonneg hℬ`. -/
theorem Bd.posPart_mem_bdNonneg {J : Type*} {ℬ : Set (Set J)} {hℬ : IsSetAlgebra ℬ}
    (f : Bd hℬ) : f.posPart ∈ bdNonneg hℬ :=
  fun _ ↦ by simp

/-- The negative part of any element of `Bd hℬ` lies in `bdNonneg hℬ`. -/
theorem Bd.negPart_mem_bdNonneg {J : Type*} {ℬ : Set (Set J)} {hℬ : IsSetAlgebra ℬ}
    (f : Bd hℬ) : f.negPart ∈ bdNonneg hℬ :=
  fun _ ↦ by simp

/-- When `ℬ` is the σ-algebra of measurable sets on a `MeasurableSpace`, `Bd` is linearly
isometrically equivalent to `MeasureTheory.BoundedBorelMap J ℝ`. -/
noncomputable def bdEquivBoundedBorelMap (J : Type*) [MeasurableSpace J] :
    Bd (MeasureTheory.isSetAlgebra_measurableSet (α := J)) ≃ₗᵢ[ℝ]
      MeasureTheory.BoundedBorelMap J ℝ where
  toFun f := MeasureTheory.BoundedBorelMap.ofFunction f
    ((isSetAlgebraMeasurable_measurableSet_iff f).1 f.measurable)
    (by
      obtain ⟨M, hM0, hM⟩ := f.exists_bound
      exact ⟨M, hM0, fun x ↦ by simpa [Real.norm_eq_abs] using hM x⟩)
  invFun g := Bd.ofFunction (MeasureTheory.isSetAlgebra_measurableSet (α := J)) g
    ((isSetAlgebraMeasurable_measurableSet_iff g).2 g.measurable)
    ⟨‖g‖, fun x ↦ by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x⟩
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp
  norm_map' f := by
    rw [MeasureTheory.BoundedBorelMap.norm_eq_iSup_norm, Bd.norm_eq_iSup_abs]
    simp [Real.norm_eq_abs]

@[simp] theorem bdEquivBoundedBorelMap_apply (J : Type*) [MeasurableSpace J]
    (f : Bd (MeasureTheory.isSetAlgebra_measurableSet (α := J))) (x : J) :
    bdEquivBoundedBorelMap J f x = f x := by
  dsimp [bdEquivBoundedBorelMap]
  simp

@[simp] theorem bdEquivBoundedBorelMap_symm_apply (J : Type*) [MeasurableSpace J]
    (g : MeasureTheory.BoundedBorelMap J ℝ) (x : J) :
    (bdEquivBoundedBorelMap J).symm g x = g x := by
  rw [← bdEquivBoundedBorelMap_apply J ((bdEquivBoundedBorelMap J).symm g) x,
    (bdEquivBoundedBorelMap J).apply_symm_apply g]

namespace Bd

/-- Every nonnegative bounded `ℬ`-measurable function can be uniformly approximated within any
`ε > 0` by a scaled sum `(N : ℝ)⁻¹ • ∑ k : Fin M, Bd.indicator hℬ (C k) (hC k)` along an
antitone chain `C : Fin M → Set J` of sets in `ℬ`. -/
theorem exists_nested_indicator_approx {J : Type*} {ℬ : Set (Set J)} {hℬ : IsSetAlgebra ℬ}
    (f : Bd hℬ) (hf : f ∈ bdNonneg hℬ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (M : ℕ) (C : Fin M → Set J) (hC : ∀ k, C k ∈ ℬ),
      0 < N ∧ Antitone C ∧
      ‖((N : ℝ)⁻¹ • ∑ k : Fin M, indicator hℬ (C k) (hC k)) - f‖ ≤ ε := by
  classical
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ε⁻¹
  have hN_pos : 0 < N := Nat.cast_pos.1 ((inv_pos.2 hε).trans hN_gt)
  let δ : ℝ := (N : ℝ)⁻¹
  have hδ_pos : 0 < δ := inv_pos.2 (Nat.cast_pos.2 hN_pos)
  have hδε : δ ≤ ε := (inv_lt_of_inv_lt₀ hε hN_gt).le
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (‖f‖ * (N : ℝ))
  have hM_norm : ‖f‖ < (M : ℝ) * δ := by
    have hN_cast : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
    calc ‖f‖ = (‖f‖ * (N : ℝ)) * δ := by
          dsimp [δ]
          rw [mul_assoc, mul_inv_cancel₀ hN_cast.ne', mul_one]
      _ < (M : ℝ) * δ := mul_lt_mul_of_pos_right hM_gt hδ_pos
  have hstep : ∀ k : Fin M, ∃ A ∈ ℬ,
      {x : J | ((k : ℝ) + 1) * δ ≤ f x} ⊆ A ∧ A ⊆ {x : J | (k : ℝ) * δ ≤ f x} := by
    intro k
    have hlt : (k : ℝ) * δ < ((k : ℝ) + 1) * δ := by nlinarith
    exact f.measurable hlt
  choose C hC hCup hClo using hstep
  have hanti : Antitone C := by
    intro k₁ k₂ hk x hx
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hx
    · have hk1 : ((k₁ : ℝ) + 1) * δ ≤ (k₂ : ℝ) * δ := by
        have hnat : (k₁ : ℕ) + 1 ≤ (k₂ : ℕ) := Nat.succ_le_of_lt hlt
        have hreal : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hnat
        exact mul_le_mul_of_nonneg_right hreal hδ_pos.le
      exact hCup k₁ (hk1.trans (hClo k₂ hx))
  refine ⟨N, M, C, hC, hN_pos, hanti, (norm_le hε.le).2 fun x ↦ ?_⟩
  let S : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ x ∈ C k
  let r : ℕ := S.card
  have hr_le : r ≤ M := by
    simpa [r] using S.card_le_univ
  have hsum : ((N : ℝ)⁻¹ • ∑ k : Fin M, indicator hℬ (C k) (hC k)) x = (r : ℝ) * δ := by
    simp only [smul_apply, sum_apply, indicator_apply]
    have hcard : (∑ k : Fin M, (C k).indicator (1 : J → ℝ) x) = (r : ℝ) := by
      simp [S, r, Set.indicator_apply, Finset.sum_boole]
    rw [hcard, mul_comm]
  rw [sub_apply, hsum]
  have hlo : (r : ℝ) * δ - δ ≤ f x := by
    by_cases hr0 : r = 0
    · rw [hr0, Nat.cast_zero, zero_mul, zero_sub]
      exact (neg_nonpos.2 hδ_pos.le).trans (hf x)
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hr_sub_lt : r - 1 < M := by omega
      have hx_mem : x ∈ C ⟨r - 1, hr_sub_lt⟩ := by
        by_contra hnot
        have hsub : S.image Fin.val ⊆ Finset.range (r - 1) := by
          intro m hm
          rcases Finset.mem_image.1 hm with ⟨k, hkS, rfl⟩
          rw [Finset.mem_range]
          by_contra! hge
          have hle : ⟨r - 1, hr_sub_lt⟩ ≤ k := Fin.mk_le_mk.2 hge
          exact hnot (hanti hle (Finset.mem_filter.1 hkS).2)
        have hcard_le : (S.image Fin.val).card ≤ (Finset.range (r - 1)).card :=
          Finset.card_le_card hsub
        rw [Finset.card_image_of_injective S Fin.val_injective, Finset.card_range] at hcard_le
        change r ≤ r - 1 at hcard_le
        omega
      have hfx : ((⟨r - 1, hr_sub_lt⟩ : Fin M) : ℝ) * δ ≤ f x := hClo ⟨r - 1, hr_sub_lt⟩ hx_mem
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub hr_pos, Nat.cast_one]
      have hfx' : ((r : ℝ) - 1) * δ ≤ f x := by
        simpa [hcast] using hfx
      linarith
  have hhi : f x ≤ (r : ℝ) * δ + δ := by
    by_cases hrM : r = M
    · have hfx_norm : f x ≤ ‖f‖ := (abs_le.1 (abs_apply_le_norm f x)).2
      rw [hrM]
      linarith
    · have hr_lt : r < M := lt_of_le_of_ne hr_le hrM
      have hx_not : x ∉ C ⟨r, hr_lt⟩ := by
        intro hx
        have hsub : Finset.range (r + 1) ⊆ S.image Fin.val := by
          intro m hm
          rw [Finset.mem_range] at hm
          have hmM : m < M := by omega
          refine Finset.mem_image.2 ⟨⟨m, hmM⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hanti (Fin.mk_le_mk.2 (Nat.lt_succ_iff.1 hm)) hx⟩
        have hcard_le : (Finset.range (r + 1)).card ≤ (S.image Fin.val).card :=
          Finset.card_le_card hsub
        rw [Finset.card_range, Finset.card_image_of_injective S Fin.val_injective] at hcard_le
        change r + 1 ≤ r at hcard_le
        omega
      have hlt : f x < (((⟨r, hr_lt⟩ : Fin M) : ℝ) + 1) * δ := by
        by_contra! hle
        exact hx_not (hCup ⟨r, hr_lt⟩ hle)
      have hlt' : f x < ((r : ℝ) + 1) * δ := by simpa using hlt
      linarith
  have habs : |(r : ℝ) * δ - f x| ≤ δ := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  exact habs.trans hδε

/-- Pointwise consequence of `Bd.exists_nested_indicator_approx`. -/
theorem exists_nested_indicator_approx_pointwise {J : Type*} {ℬ : Set (Set J)}
    {hℬ : IsSetAlgebra ℬ} (f : Bd hℬ) (hf : f ∈ bdNonneg hℬ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (M : ℕ) (C : Fin M → Set J),
      (∀ k, C k ∈ ℬ) ∧ 0 < N ∧ Antitone C ∧
      ∀ x, |(N : ℝ)⁻¹ * ∑ k : Fin M, (C k).indicator (1 : J → ℝ) x - f x| ≤ ε := by
  obtain ⟨N, M, C, hC, hN, hanti, hnorm⟩ := f.exists_nested_indicator_approx hf hε
  refine ⟨N, M, C, hC, hN, hanti, fun x ↦ ?_⟩
  have hx := (abs_apply_le_norm (((N : ℝ)⁻¹ • ∑ k : Fin M, indicator hℬ (C k) (hC k)) - f) x).trans
    hnorm
  simpa [sub_apply, smul_apply, sum_apply, indicator_apply] using hx

end Bd

end BanachSpaceBd

end Papers.arxiv_2504_18873
