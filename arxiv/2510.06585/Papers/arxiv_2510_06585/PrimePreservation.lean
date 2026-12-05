module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Aubert, Jean Krivine, "Reversible
   Computations are Computations", arXiv:2510.06585, https://arxiv.org/abs/2510.06585, DOI:
   https://doi.org/10.46298/entics.16677 (ENTICS, Vol. 5, Proc. MFPS XLI, 2025). Original paper
   copyright (c) 2025-2026 C. Aubert, J. Krivine, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Papers.arxiv_2510_06585.StableOrbits

/-!
# Mapping Prime Elements Through Symmetric Residuation

Prime derivatives, event introduction and unicity of introducers, the bijective symmetric
residuation map on complete prime configurations, and the algebraic transformation of
orthogonality, causality, and conflict under symmetric residuation from Clément Aubert and Jean
Krivine, *Reversible Computations are Computations*, arXiv:2510.06585 (ENTICS, Vol. 5, Proc.
MFPS XLI, 2025), under standard Lean axioms.

## Main declarations

* `ultrafilterMap`, `ultrafilterConf`, `isStable_ultrafilterConf`,
  `setNatOrderIsoUltrafilterConf`, `isPrimeAlgebraicDomain_ultrafilterConf`,
  `not_exists_completePrime_none_mem_ultrafilterConf`: countable non-principal ultrafilter
  configuration structure showing event introduction requires finitary event support.
* `isCompletePrime_configs_iff_exists_immPreds_singleton`, `IsPrimeDeriv`,
  `existsUnique_isPrimeDeriv`, `primeDeriv`, `prime_subset_iff_primeDeriv_mem`: unrestricted
  unique-predecessor characterization on configurations and prime derivatives $\delta_{\mathbb{C}}$.
* `mem_iff_exists_primeDeriv`, `existsUnique_primeDeriv_eq`, `primeDeriv_injective`,
  `primeDerivActiveEquiv`, `configEquiv_configOfES_esOfConf_activeRestriction`, `primeDerivEquiv`,
  `configEquiv_configOfES_esOfConf`: event introduction, unicity of introducers, and Winskel
  equivalence $\mathsf{C}(\mathsf{E}(\mathbb{C})) \sim \mathbb{C}$.
* `existsUnique_primeDeriv_symmResiduation`, `resMapEquiv`, `primeDeriv_resMapEquiv`,
  `resMapEquiv_eq_iff`, `resMapEquiv_subset_iff_primeDeriv_mem`: symmetric residuation bijection
  $\sigma_x : \mathsf{Pr}(\mathbb{C}) \simeq \mathsf{Pr}(x \odot \mathbb{C})$.
* `PosetOrthogonal`, `posetOrthogonal_configs_iff`, `orthogonal_resMapEquiv`,
  `subset_resMapEquiv_of_subset_subset`, `subset_resMapEquiv_of_subset_not_subset`,
  `not_compatible_resMapEquiv_of_subset_not_subset`, `subset_resMapEquiv_of_not_compatible_subset`,
  `not_compatible_resMapEquiv_of_not_compatible_not_subset`, `effects_of_symmResiduation`,
  `exists_effect_premise_of_ne`: effects of symmetric residuation on causal structure.
* `FourEvent`, `recConf`, `recConfAfterBC`, `conflictToCauseConf`, `conflictToCauseAfterAC`:
  worked four-event examples verifying the action of $\sigma_x$ on complete primes.

## Source correspondence

* `\label{sec:prime-preserving}`, `\label{prop:Bal_etal17}` / `\label{prop:prime-complete-pred}`:
  `isCompletePrime_configs_iff_exists_immPreds_singleton`,
  `ConfigurationStructure.IsStable.isCompletePrime_configs_iff_exists_immPreds_singleton`,
  `IsPrimeDeriv`, `existsUnique_isPrimeDeriv`, `primeDeriv`, `prime_subset_iff_primeDeriv_mem`.
* `\label{prop:prime-prop}`, `\label{prop:unicity}`: `mem_iff_exists_primeDeriv`,
  `ConfigurationStructure.IsStable.mem_iff_exists_primeDeriv`, `existsUnique_primeDeriv_eq`,
  `primeDeriv_injective`, `primeDerivActiveEquiv`, `configEquiv_configOfES_esOfConf`.
* Corollary to `\label{prop:unicity}` and `\label{def:res-map}`:
  `existsUnique_primeDeriv_symmResiduation`, `resMapEquiv`, `primeDeriv_resMapEquiv`,
  `resMapEquiv_eq_iff`, `resMapEquiv_subset_iff_primeDeriv_mem`.
* `\label{thm:effect}` (`\label{eq:preserve-ort}`–`\label{eq:preserve-conflict}`):
  `PosetOrthogonal`, `posetOrthogonal_configs_iff`, `orthogonal_resMapEquiv`,
  `subset_resMapEquiv_of_subset_subset`, `subset_resMapEquiv_of_subset_not_subset`,
  `not_compatible_resMapEquiv_of_subset_not_subset`, `subset_resMapEquiv_of_not_compatible_subset`,
  `not_compatible_resMapEquiv_of_not_compatible_not_subset`, `effects_of_symmResiduation`,
  `orthogonal_or_subset_or_not_compatible`, `exists_effect_premise_of_ne`.
* `\label{ex:rec1}` (`figures/ex-residuation.tex`) and `figures/conflict-to-cause.tex`:
  `FourEvent`, `recConf`, `recConfAfterBC`, `symmResiduation_bc_recConf`,
  `resMapEquiv_recConf_a`, `resMapEquiv_recConf_b`, `resMapEquiv_recConf_bc`,
  `resMapEquiv_recConf_bcd`, `conflictToCauseConf`, `conflictToCauseAfterAC`,
  `symmResiduation_ac_conflictToCauseConf`, `conflictToCause_effect_a_bd`.

## Formalization Notes

Self-contained discrepancy witnesses in `arXiv:2510.06585` (see `README.md#formalization-notes`):
1. `\label{prop:prime-prop}`: without `IsFinitaryConfig`, an event in an infinite configuration
   need not belong to any complete prime even when `C.IsStable` and
   `IsPrimeAlgebraicDomain C.configs` both hold (`ultrafilterConf`, `isStable_ultrafilterConf`,
   `isPrimeAlgebraicDomain_ultrafilterConf`, `not_exists_completePrime_none_mem_ultrafilterConf`).
2. `figures/conflict-to-cause.tex` (accompanying `\label{eq:conflict-to-cause}`): for
   `conflictToCauseConf` and $x = \{a, c\}$, $\delta_{\mathbb{C}}(\{a\}) = a$ whereas in
   $x \odot \mathbb{C}$ one has $\delta_{x \odot \mathbb{C}}(\{c\}) = c$ and
   $\delta_{x \odot \mathbb{C}}(\{a, c\}) = a$; hence $\sigma_{\{a, c\}}(\{a\}) = \{a, c\}$ rather
   than $\{c\} = \sigma_{\{a, c\}}(\{a, c\})$, while
   $\sigma_{\{a, c\}}(\{a\}) = \{a, c\} \subseteq \{a, b, c, d\} = \sigma_{\{a, c\}}(\{b, d\})$
   holds (`resMapEquiv_conflictToCause_a`, `resMapEquiv_conflictToCause_ac`,
   `resMapEquiv_conflictToCause_a_ne_singleton_c`, `conflictToCause_effect_a_bd`).
-/

@[expose] public section

open scoped symmDiff

namespace Papers.arxiv_2510_06585

/-! ### Ultrafilter discrepancy witness for event introduction -/

section UltrafilterWitness

/-- Embeds `S : Set ℕ` into `Set (Option ℕ)` by mapping `S` via `some` and adjoining `none`
precisely when `S` belongs to the ultrafilter `U`. -/
def ultrafilterMap (U : Ultrafilter ℕ) (S : Set ℕ) : Set (Option ℕ) :=
  (Option.some '' S) ∪ {x | x = none ∧ S ∈ U}

theorem ultrafilterMap_def (U : Ultrafilter ℕ) (S : Set ℕ) :
    ultrafilterMap U S = (Option.some '' S) ∪ {x | x = none ∧ S ∈ U} := rfl

@[simp, grind =] theorem mem_ultrafilterMap_some_iff {U : Ultrafilter ℕ} {S : Set ℕ} {n : ℕ} :
    some n ∈ ultrafilterMap U S ↔ n ∈ S := by simp [ultrafilterMap]

@[simp, grind =] theorem mem_ultrafilterMap_none_iff {U : Ultrafilter ℕ} {S : Set ℕ} :
    none ∈ ultrafilterMap U S ↔ S ∈ U := by simp [ultrafilterMap]

theorem ultrafilterMap_subset_iff {U : Ultrafilter ℕ} {S T : Set ℕ} :
    ultrafilterMap U S ⊆ ultrafilterMap U T ↔ S ⊆ T := by
  refine ⟨fun h n hn => mem_ultrafilterMap_some_iff.mp (h (mem_ultrafilterMap_some_iff.mpr hn)),
    fun hST x hx => ?_⟩
  cases x with
  | none =>
    exact mem_ultrafilterMap_none_iff.mpr
      (Filter.mem_of_superset (mem_ultrafilterMap_none_iff.mp hx) hST)
  | some n =>
    exact mem_ultrafilterMap_some_iff.mpr (hST (mem_ultrafilterMap_some_iff.mp hx))

theorem ultrafilterMap_injective (U : Ultrafilter ℕ) : Function.Injective (ultrafilterMap U) :=
  fun _ _ h => Set.Subset.antisymm (ultrafilterMap_subset_iff.mp h.subset)
    (ultrafilterMap_subset_iff.mp h.symm.subset)

@[simp] theorem ultrafilterMap_empty (U : Ultrafilter ℕ) : ultrafilterMap U ∅ = ∅ := by
  ext x; cases x <;> simp

@[simp] theorem ultrafilterMap_univ (U : Ultrafilter ℕ) : ultrafilterMap U Set.univ = Set.univ := by
  ext x; cases x
  · simp only [mem_ultrafilterMap_none_iff, Set.mem_univ, iff_true, ← Ultrafilter.mem_coe]
    exact Filter.univ_mem
  · simp

theorem ultrafilterMap_union (U : Ultrafilter ℕ) (S T : Set ℕ) :
    ultrafilterMap U (S ∪ T) = ultrafilterMap U S ∪ ultrafilterMap U T := by
  ext x; cases x <;> simp [Ultrafilter.union_mem_iff]

theorem ultrafilterMap_inter (U : Ultrafilter ℕ) (S T : Set ℕ) :
    ultrafilterMap U (S ∩ T) = ultrafilterMap U S ∩ ultrafilterMap U T := by
  ext x; cases x
  · simp only [mem_ultrafilterMap_none_iff, Set.mem_inter_iff, ← Ultrafilter.mem_coe,
      Filter.inter_mem_iff]
  · simp

/-- Countable configuration structure on `Option ℕ` induced by a non-principal ultrafilter
extending `Filter.cofinite`. -/
noncomputable def ultrafilterConf : ConfigurationStructure (Option ℕ) :=
  ⟨Set.range (ultrafilterMap (Ultrafilter.of Filter.cofinite))⟩

theorem ultrafilterConf_def :
    ultrafilterConf = ⟨Set.range (ultrafilterMap (Ultrafilter.of Filter.cofinite))⟩ := rfl

@[simp, grind =] theorem mem_ultrafilterConf_iff {x : Set (Option ℕ)} :
    x ∈ ultrafilterConf ↔ ∃ S : Set ℕ, ultrafilterMap (Ultrafilter.of Filter.cofinite) S = x :=
  Iff.rfl

private theorem finite_notMem_cofiniteUltrafilter {S : Set ℕ} (hS : S.Finite) :
    S ∉ Ultrafilter.of (@Filter.cofinite ℕ) :=
  Ultrafilter.compl_mem_iff_notMem.mp (Ultrafilter.of_le Filter.cofinite hS.compl_mem_cofinite)

private theorem singleton_notMem_cofiniteUltrafilter (n : ℕ) :
    ({n} : Set ℕ) ∉ Ultrafilter.of (@Filter.cofinite ℕ) :=
  finite_notMem_cofiniteUltrafilter (Set.finite_singleton n)

/-- `ultrafilterConf` satisfies all five axioms of literal stability. -/
theorem isStable_ultrafilterConf : ultrafilterConf.IsStable := by
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.cofinite
  rw [ConfigurationStructure.isStable_iff]
  refine ⟨ConfigurationStructure.isRooted_iff.mpr ⟨∅, ultrafilterMap_empty U⟩,
    ConfigurationStructure.isConnected_iff.mpr ?_,
    ConfigurationStructure.isBoundedUnionClosed_iff.mpr ?_,
    ConfigurationStructure.isInterClosed_iff.mpr ?_,
    ConfigurationStructure.isTernaryCoherent_iff.mpr ?_⟩
  · rintro _ ⟨S, rfl⟩ hne
    have hSne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h0 =>
      hne (h0 ▸ ultrafilterMap_empty U)
    rcases hSne with ⟨n, hnS⟩
    refine ⟨some n, mem_ultrafilterMap_some_iff.mpr hnS, S \ {n}, ?_⟩
    ext x; cases x with
    | none =>
      simp only [mem_ultrafilterMap_none_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        reduceCtorEq, not_false_eq_true, and_true, Ultrafilter.sdiff_mem_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, singleton_notMem_cofiniteUltrafilter n⟩⟩
    | some _ => simp
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _ _ _; exact ⟨S ∪ T, ultrafilterMap_union U S T⟩
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩; exact ⟨S ∩ T, ultrafilterMap_inter U S T⟩
  · rintro _ ⟨S, rfl⟩ _ ⟨T, rfl⟩ _ ⟨W, rfl⟩ _ _ _
    exact ⟨S ∪ T ∪ W, by rw [ultrafilterMap_union, ultrafilterMap_union]⟩

/-- Order isomorphism between the powerset lattice `Set ℕ` and `ultrafilterConf.configs`. -/
noncomputable def setNatOrderIsoUltrafilterConf : Set ℕ ≃o ultrafilterConf.configs where
  toFun S := ⟨ultrafilterMap (Ultrafilter.of Filter.cofinite) S, ⟨S, rfl⟩⟩
  invFun x := {n : ℕ | some n ∈ x.1}
  left_inv S := by ext n; simp
  right_inv x := by
    rcases x.2 with ⟨S, hxS⟩; apply Subtype.ext; dsimp only
    have hS : {n : ℕ | some n ∈ x.1} = S := by ext n; rw [← hxS]; simp
    rw [hS, hxS]
  map_rel_iff' := ultrafilterMap_subset_iff

@[simp] theorem setNatOrderIsoUltrafilterConf_apply_coe (S : Set ℕ) :
    (setNatOrderIsoUltrafilterConf S).1 =
      ultrafilterMap (Ultrafilter.of Filter.cofinite) S := rfl

private theorem isLUB_ultrafilterConf (Y' : Set ultrafilterConf.configs) :
    IsLUB Y' (setNatOrderIsoUltrafilterConf
      (⋃ x ∈ Y', setNatOrderIsoUltrafilterConf.symm x)) := by
  let e := setNatOrderIsoUltrafilterConf
  refine ⟨fun x hx => ?_, fun z hz => ?_⟩
  · have hsub : e.symm x ⊆ ⋃ y ∈ Y', e.symm y := fun n hn => Set.mem_iUnion₂.mpr ⟨x, hx, hn⟩
    exact e.symm.map_rel_iff.mp (by rw [e.symm_apply_apply]; exact hsub)
  · have hsub : (⋃ x ∈ Y', e.symm x) ⊆ e.symm z :=
      Set.iUnion₂_subset fun x hx => e.symm.map_rel_iff.mpr (hz hx)
    exact e.symm.map_rel_iff.mp (by rw [e.symm_apply_apply]; exact hsub)

private theorem isCompletePrime_ultrafilterConf_iff {p : ultrafilterConf.configs} :
    IsCompletePrime p ↔ ∃ n : ℕ, p = setNatOrderIsoUltrafilterConf {n} := by
  let e := setNatOrderIsoUltrafilterConf
  rw [isCompletePrime_def]
  constructor
  · intro hp
    let Y' : Set ultrafilterConf.configs := (fun n : ℕ => e {n}) '' (e.symm p)
    have hpc : IsPairwiseConsistent Y' := (isPairwiseConsistent_def Y').mpr fun a _ b _ =>
      (isConsistentSet_def _).mpr ⟨_, isLUB_ultrafilterConf {a, b}⟩
    have hU : (⋃ x ∈ Y', e.symm x) = e.symm p := by ext n; simp [Y']
    have hlub : IsLUB Y' p := by simpa [e, hU] using isLUB_ultrafilterConf Y'
    rcases hp Y' hpc p hlub le_rfl with ⟨_, ⟨n, hn, rfl⟩, hpn⟩
    have hsub : e.symm p ⊆ {n} := by simpa [e] using e.symm.map_rel_iff.mpr hpn
    exact ⟨n, by simpa [Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hn)] using
      (e.apply_symm_apply p).symm⟩
  · rintro ⟨n, rfl⟩ Y' _ s hs hns
    have hs_eq := hs.unique (isLUB_ultrafilterConf Y')
    have hle : e.symm (e {n}) ⊆ e.symm (e (⋃ x ∈ Y', e.symm x)) :=
      e.symm.map_rel_iff.mpr (hs_eq ▸ hns)
    rw [e.symm_apply_apply, e.symm_apply_apply] at hle
    rcases Set.mem_iUnion₂.mp (hle (Set.mem_singleton n)) with ⟨y, hyY', hny⟩
    exact ⟨y, hyY', e.symm.map_rel_iff.mp
      (by rw [e.symm_apply_apply]; exact Set.singleton_subset_iff.mpr hny)⟩

/-- `ultrafilterConf.configs` is a full prime algebraic domain (finitary, coherent, and prime
algebraic). -/
theorem isPrimeAlgebraicDomain_ultrafilterConf :
    IsPrimeAlgebraicDomain ultrafilterConf.configs := by
  let e := setNatOrderIsoUltrafilterConf
  rw [isPrimeAlgebraicDomain_def, isFinitaryPoset_def, isCoherentPoset_def,
    isPrimeAlgebraicPoset_def]
  refine ⟨fun x hx => ?_,
    fun Y' _ => (isConsistentSet_def Y').mpr ⟨_, isLUB_ultrafilterConf Y'⟩,
    fun x => ⟨fun _ hp => (mem_primeDecompSet_iff.mp hp).1, fun z hz => ?_⟩⟩
  · let Y' : Set ultrafilterConf.configs := e '' {F : Set ℕ | F ⊆ e.symm x ∧ F.Finite}
    have hdir : IsDirectedSubset Y' := (isDirectedSubset_def Y').mpr
      ⟨⟨e ∅, ∅, ⟨Set.empty_subset _, Set.finite_empty⟩, rfl⟩, by
        rintro _ ⟨F₁, ⟨h₁x, h₁f⟩, rfl⟩ _ ⟨F₂, ⟨h₂x, h₂f⟩, rfl⟩
        exact ⟨e (F₁ ∪ F₂), ⟨F₁ ∪ F₂, ⟨Set.union_subset h₁x h₂x, h₁f.union h₂f⟩, rfl⟩,
          e.map_rel_iff.mpr Set.subset_union_left, e.map_rel_iff.mpr Set.subset_union_right⟩⟩
    have hU : (⋃ y ∈ Y', e.symm y) = e.symm x := Set.Subset.antisymm
      (Set.iUnion₂_subset fun _ ⟨F, hF, hyF⟩ => by simpa [← hyF] using hF.1)
      fun n hn => Set.mem_iUnion₂.mpr
        ⟨e {n}, ⟨{n}, ⟨Set.singleton_subset_iff.mpr hn, Set.finite_singleton n⟩, rfl⟩, by simp [e]⟩
    have hlub : IsLUB Y' x := by simpa [e, hU] using isLUB_ultrafilterConf Y'
    rcases isCompactElement_iff_forall_isDirectedSubset.mp hx Y' hdir x hlub le_rfl with
      ⟨_, ⟨F, ⟨hFx, hFfin⟩, rfl⟩, hxF⟩
    have hx_eq : e.symm x = F :=
      Set.Subset.antisymm (by simpa [e] using e.symm.map_rel_iff.mpr hxF) hFx
    refine ((hx_eq ▸ hFfin).finite_subsets.image e).subset fun y hy =>
      ⟨e.symm y, e.symm.map_rel_iff.mpr hy, e.apply_symm_apply y⟩
  · refine e.symm.map_rel_iff.mp (fun n hn => ?_)
    have hle : e {n} ≤ x :=
      e.symm.map_rel_iff.mp (by simpa [e] using Set.singleton_subset_iff.mpr hn)
    have hnz : e {n} ≤ z := hz (mem_primeDecompSet_iff.mpr
      ⟨hle, isCompletePrime_ultrafilterConf_iff.mpr ⟨n, rfl⟩⟩)
    exact (by simpa [e] using e.symm.map_rel_iff.mpr hnz : {n} ⊆ e.symm z) (Set.mem_singleton n)

/-- Complete primes of `ultrafilterConf.configs` are exclusively the singletons `{some n}`. -/
theorem eq_singleton_some_of_mem_completePrimes_ultrafilterConf
    (p : CompletePrimes ultrafilterConf.configs) : ∃ n : ℕ, p.1.1 = {some n} := by
  rcases isCompletePrime_ultrafilterConf_iff.mp p.2 with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [congrArg Subtype.val hn, setNatOrderIsoUltrafilterConf_apply_coe]
  ext x; cases x
  · simp [singleton_notMem_cofiniteUltrafilter n]
  · simp

/-- `none` never belongs to any complete prime of `ultrafilterConf.configs`. -/
theorem none_notMem_completePrime_ultrafilterConf (p : CompletePrimes ultrafilterConf.configs) :
    none ∉ p.1.1 := by
  rcases eq_singleton_some_of_mem_completePrimes_ultrafilterConf p with ⟨n, hp⟩; rw [hp]; simp

/-- `(Set.univ : Set (Option ℕ))` belongs to `ultrafilterConf` and contains `none`, yet no complete
prime of `ultrafilterConf.configs` contains `none`. -/
theorem not_exists_completePrime_none_mem_ultrafilterConf :
    (Set.univ : Set (Option ℕ)) ∈ ultrafilterConf ∧
      none ∈ (Set.univ : Set (Option ℕ)) ∧
      ¬ ∃ p : CompletePrimes ultrafilterConf.configs, none ∈ p.1.1 :=
  ⟨⟨Set.univ, ultrafilterMap_univ _⟩, trivial,
    fun ⟨p, hp⟩ => none_notMem_completePrime_ultrafilterConf p hp⟩

/-- `ultrafilterConf` fails `IsFinitaryConfig` at `none ∈ Set.univ`. -/
theorem not_isFinitaryConfig_ultrafilterConf : ¬ ultrafilterConf.IsFinitaryConfig := by
  rw [ConfigurationStructure.isFinitaryConfig_iff]; intro hfin
  rcases hfin Set.univ ⟨Set.univ, ultrafilterMap_univ _⟩ none trivial with
    ⟨_, ⟨S, rfl⟩, hyfin, hnone, _⟩
  exact finite_notMem_cofiniteUltrafilter
    ((hyfin.subset Set.subset_union_left).of_finite_image (Option.some_injective ℕ).injOn)
    (mem_ultrafilterMap_none_iff.mp hnone)

end UltrafilterWitness

/-! ### Unique immediate predecessor on configurations and prime derivatives -/

section PrimeDerivatives

variable {E : Type*}

private theorem isConsistentSet_pair_of_le_configs {C : ConfigurationStructure E}
    (hbdd : C.IsBoundedUnionClosed) (a b z : C.configs) (haz : a ≤ z) (hbz : b ≤ z) :
    IsConsistentSet ({a, b} : Set C.configs) :=
  (ConfigurationStructure.isConsistentSet_pair_configs_iff a b).mpr <|
    ConfigurationStructure.compatible_of_union_mem <|
      (ConfigurationStructure.isBoundedUnionClosed_iff.mp hbdd)
        a.1 a.2 b.1 b.2 z.1 z.2 (Set.union_subset haz hbz)

private theorem sdiff_singleton_mem_immPreds {C : ConfigurationStructure E} {x : C.configs}
    {a : E} (hax : a ∈ x.1) (hrem : x.1 \ {a} ∈ C) :
    (⟨x.1 \ {a}, hrem⟩ : C.configs) ∈ immPreds x := by
  rw [mem_immPreds_iff]
  have hlt : (⟨x.1 \ {a}, hrem⟩ : C.configs) < x := lt_of_le_of_ne Set.sdiff_subset fun heq => by
    have hval : x.1 \ {a} = x.1 := congrArg Subtype.val heq; exact (hval.symm ▸ hax).2 rfl
  refine ⟨hlt, fun z hle hzlt => Subtype.ext (Set.Subset.antisymm (fun e hez => ?_) hle)⟩
  refine ⟨hzlt.1 hez, fun hea => ne_of_lt hzlt (Subtype.ext (Set.Subset.antisymm hzlt.1 ?_))⟩
  intro u hux; by_cases hua : u = a
  · exact hua ▸ Set.mem_singleton_iff.mp hea ▸ hez
  · exact hle ⟨hux, hua⟩

/-- Every complete prime of a domain-stable configuration structure is a finite set of events. -/
theorem ConfigurationStructure.IsDomainStable.finite_of_isCompletePrime
    {C : ConfigurationStructure E} (hC : C.IsDomainStable) (p : CompletePrimes C.configs) :
    p.1.1.Finite :=
  (ConfigurationStructure.isCompactElement_configs_iff_finite hC p.1).mp
    (p.2.isCompactElement_of_bdd_pair
      (isConsistentSet_pair_of_le_configs hC.isStable.isBoundedUnionClosed))

/-- Unrestricted unique immediate predecessor characterization on `C.configs`: in any domain-stable
configuration structure `C`, an arbitrary configuration `x` is a complete prime if and only if its
set of immediate predecessors in `C.configs` is a singleton. -/
theorem isCompletePrime_configs_iff_exists_immPreds_singleton {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (x : C.configs) :
    IsCompletePrime x ↔ ∃ y : C.configs, immPreds x = {y} := by
  have hbdd := isConsistentSet_pair_of_le_configs hC.isStable.isBoundedUnionClosed
  refine ⟨fun hx => (isCompletePrime_iff_of_isCompactElement hC.isPrimeAlgebraicDomain hbdd
      (hx.isCompactElement_of_bdd_pair hbdd)).mp hx, ?_⟩
  rintro ⟨y, himm⟩
  have hyx : y < x := (mem_immPreds_iff.mp (himm ▸ Set.mem_singleton y)).1
  have hxne : x.1 ≠ ∅ := fun h0 => not_le_of_gt hyx (show x.1 ⊆ y.1 from h0 ▸ Set.empty_subset _)
  rcases (ConfigurationStructure.isConnected_iff.mp hC.isStable.isConnected) x.1 x.2 hxne with
    ⟨a, hax, hxaC⟩
  have hya : (⟨x.1 \ {a}, hxaC⟩ : C.configs) = y :=
    Set.mem_singleton_iff.mp (himm ▸ sdiff_singleton_mem_immPreds hax hxaC)
  rcases ConfigurationStructure.exists_least_config_of_mem hC x.2 hax with
    ⟨p, hpC, hpfin, hap, hmin⟩
  have hxp : x.1 ⊆ p := by
    by_contra hnot
    rcases ConfigurationStructure.exists_sdiff_singleton_mem_of_not_subset_finite
      hC.isStable x.2 hpC hpfin hnot with ⟨b, ⟨hbx, hbnp⟩, hxbC⟩
    have hyb : (⟨x.1 \ {b}, hxbC⟩ : C.configs) = y :=
      Set.mem_singleton_iff.mp (himm ▸ sdiff_singleton_mem_immPreds hbx hxbC)
    have heq : x.1 \ {b} = x.1 \ {a} := congrArg Subtype.val (hyb.trans hya.symm)
    have ha_mem : a ∈ x.1 \ {b} := ⟨hax, fun h => hbnp (h ▸ hap)⟩
    rw [heq] at ha_mem; exact ha_mem.2 rfl
  have hxeq : x = ⟨p, hpC⟩ := Subtype.ext (Set.Subset.antisymm hxp ((hmin x.1 x.2).mp hax))
  exact hxeq ▸ ConfigurationStructure.isCompletePrime_of_forall_mem_iff_subset
    hC.isStable.isBoundedUnionClosed hC.isPairwiseUnionClosed hpC hap hmin

/-- Over a finite event alphabet `E`, literal stability suffices for the unique immediate
predecessor characterization of complete primes on `C.configs`. -/
theorem ConfigurationStructure.IsStable.isCompletePrime_configs_iff_exists_immPreds_singleton
    [Finite E] {C : ConfigurationStructure E} (hC : C.IsStable) (x : C.configs) :
    IsCompletePrime x ↔ ∃ y : C.configs, immPreds x = {y} :=
  Papers.arxiv_2510_06585.isCompletePrime_configs_iff_exists_immPreds_singleton
    hC.isDomainStable x

/-- Predicate stating that `a : E` is the derivative $\delta_{\mathbb{C}}(p)$ of a complete prime
`p` in `C`, meaning `p` has a unique immediate predecessor `y` in `C.configs` with `p \ y = {a}`. -/
def IsPrimeDeriv (C : ConfigurationStructure E) (p : CompletePrimes C.configs) (a : E) : Prop :=
  ∃ y : C.configs, immPreds p.1 = {y} ∧ p.1.1 \ y.1 = {a}

theorem isPrimeDeriv_def (C : ConfigurationStructure E) (p : CompletePrimes C.configs) (a : E) :
    IsPrimeDeriv C p a = (∃ y : C.configs, immPreds p.1 = {y} ∧ p.1.1 \ y.1 = {a}) := rfl

@[simp, grind =] theorem isPrimeDeriv_iff {C : ConfigurationStructure E}
    {p : CompletePrimes C.configs} {a : E} :
    IsPrimeDeriv C p a ↔ ∃ y : C.configs, immPreds p.1 = {y} ∧ p.1.1 \ y.1 = {a} := Iff.rfl

/-- Prime derivatives are unique whenever they exist. -/
theorem IsPrimeDeriv.unique {C : ConfigurationStructure E} {p : CompletePrimes C.configs}
    {a₁ a₂ : E} (h₁ : IsPrimeDeriv C p a₁) (h₂ : IsPrimeDeriv C p a₂) : a₁ = a₂ := by
  rcases h₁ with ⟨y₁, hy₁, ha₁⟩; rcases h₂ with ⟨y₂, hy₂, ha₂⟩
  have hy : y₁ = y₂ := Set.singleton_eq_singleton_iff.mp (hy₁.symm.trans hy₂)
  exact Set.singleton_eq_singleton_iff.mp (ha₁.symm.trans (hy ▸ ha₂))

/-- Every complete prime in a domain-stable configuration structure admits a unique derivative. -/
theorem existsUnique_isPrimeDeriv {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (p : CompletePrimes C.configs) : ∃! a : E, IsPrimeDeriv C p a := by
  rcases (isCompletePrime_configs_iff_exists_immPreds_singleton hC p.1).mp p.2 with ⟨y, himm⟩
  have hy : y ∈ immPreds p.1 := himm ▸ Set.mem_singleton y
  have hyp : y < p.1 := (mem_immPreds_iff.mp hy).1
  have hpne : p.1.1 ≠ ∅ := fun h0 =>
    not_le_of_gt hyp (show p.1.1 ⊆ y.1 from h0 ▸ Set.empty_subset _)
  rcases (ConfigurationStructure.isConnected_iff.mp hC.isStable.isConnected) p.1.1 p.1.2 hpne with
    ⟨a, hap, hpaC⟩
  have hya : (⟨p.1.1 \ {a}, hpaC⟩ : C.configs) = y :=
    Set.mem_singleton_iff.mp (himm ▸ sdiff_singleton_mem_immPreds hap hpaC)
  have hsdiff : p.1.1 \ y.1 = {a} := by
    rw [← congrArg Subtype.val hya]; ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h => Classical.byContradiction fun hne => h.2 ⟨h.1, hne⟩,
      fun h => ⟨h ▸ hap, fun h' => h'.2 h⟩⟩
  exact ⟨a, ⟨y, himm, hsdiff⟩, fun _ hb => hb.unique ⟨y, himm, hsdiff⟩⟩

/-- The derivative $\delta_{\mathbb{C}}(p) \in E$ of a complete prime configuration `p` in a
domain-stable configuration structure `C`. -/
noncomputable def primeDeriv {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (p : CompletePrimes C.configs) : E := (existsUnique_isPrimeDeriv hC p).choose

theorem primeDeriv_def {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (p : CompletePrimes C.configs) :
    primeDeriv hC p = (existsUnique_isPrimeDeriv hC p).choose := rfl

theorem isPrimeDeriv_primeDeriv {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (p : CompletePrimes C.configs) : IsPrimeDeriv C p (primeDeriv hC p) :=
  (existsUnique_isPrimeDeriv hC p).choose_spec.1

theorem primeDeriv_eq_iff {C : ConfigurationStructure E} {hC : C.IsDomainStable}
    {p : CompletePrimes C.configs} {a : E} : primeDeriv hC p = a ↔ IsPrimeDeriv C p a :=
  ⟨fun h => h ▸ isPrimeDeriv_primeDeriv hC p, fun h => (isPrimeDeriv_primeDeriv hC p).unique h⟩

/-- Every complete prime configuration contains its own derivative. -/
theorem primeDeriv_mem {C : ConfigurationStructure E} {hC : C.IsDomainStable}
    (p : CompletePrimes C.configs) : primeDeriv hC p ∈ p.1.1 := by
  rcases isPrimeDeriv_primeDeriv hC p with ⟨y, _, hsdiff⟩
  exact (hsdiff ▸ Set.mem_singleton _ : primeDeriv hC p ∈ p.1.1 \ y.1).1

/-- Removing the derivative of `p` from `p` yields a configuration in `C`. -/
theorem sdiff_singleton_primeDeriv_mem {C : ConfigurationStructure E} {hC : C.IsDomainStable}
    (p : CompletePrimes C.configs) : p.1.1 \ {primeDeriv hC p} ∈ C := by
  rcases isPrimeDeriv_primeDeriv hC p with ⟨y, himm, hsdiff⟩
  have hy : y ∈ immPreds p.1 := himm ▸ Set.mem_singleton y
  have hyp : y.1 ⊆ p.1.1 := le_of_lt (mem_immPreds_iff.mp hy).1
  have heq : p.1.1 \ {primeDeriv hC p} = y.1 := by
    ext e; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hep, hne⟩ => ?_, fun hey => ⟨hyp hey, fun heq => ?_⟩⟩
    · by_contra hny; exact hne (Set.mem_singleton_iff.mp (hsdiff ▸ ⟨hep, hny⟩))
    · exact (hsdiff.symm ▸ Set.mem_singleton_iff.mpr heq : e ∈ p.1.1 \ y.1).2 hey
  exact heq ▸ y.2

/-- Explicit formula for the unique immediate predecessor of a complete prime `p` in `C.configs`. -/
theorem immPreds_completePrime_eq_sdiff_primeDeriv {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (p : CompletePrimes C.configs) :
    immPreds p.1 = {⟨p.1.1 \ {primeDeriv hC p}, sdiff_singleton_primeDeriv_mem p⟩} := by
  rcases isPrimeDeriv_primeDeriv hC p with ⟨y, himm, _⟩
  have hmem := sdiff_singleton_mem_immPreds (primeDeriv_mem (hC := hC) p)
    (sdiff_singleton_primeDeriv_mem p)
  have hy : (⟨p.1.1 \ {primeDeriv hC p}, sdiff_singleton_primeDeriv_mem p⟩ : C.configs) = y :=
    Set.mem_singleton_iff.mp (himm ▸ hmem)
  exact hy ▸ himm

/-- Fundamental introducer equivalence: for any complete prime `p` and any configuration `z ∈ C`,
`p` is contained in `z` if and only if the derivative `primeDeriv hC p` belongs to `z`. -/
theorem prime_subset_iff_primeDeriv_mem {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (p : CompletePrimes C.configs) {z : Set E} (hz : z ∈ C) :
    p.1.1 ⊆ z ↔ primeDeriv hC p ∈ z := by
  refine ⟨fun hpz => hpz (primeDeriv_mem p), fun haz => ?_⟩
  by_contra hnot
  have hwC : p.1.1 ∩ z ∈ C :=
    (ConfigurationStructure.isInterClosed_iff.mp hC.isStable.isInterClosed) p.1.1 p.1.2 z hz
  have hwlt : (⟨p.1.1 ∩ z, hwC⟩ : C.configs) < p.1 := lt_of_le_of_ne Set.inter_subset_left
    fun heq => hnot ((congrArg Subtype.val heq).symm ▸ Set.inter_subset_right)
  have hfin : {u : C.configs | u ≤ p.1}.Finite :=
    (hC.finite_of_isCompletePrime p).finite_subsets.preimage Subtype.coe_injective.injOn
  rcases exists_le_mem_immPreds_of_lt hfin hwlt with ⟨m, hm, hwm⟩
  rw [immPreds_completePrime_eq_sdiff_primeDeriv hC p, Set.mem_singleton_iff] at hm
  rw [hm] at hwm; exact (hwm ⟨primeDeriv_mem p, haz⟩).2 rfl

/-- If `p` is contained in every configuration of `C` containing `a ∈ p`, then `a` is the
derivative of `p`. -/
theorem primeDeriv_of_forall_mem_imp_subset {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (p : CompletePrimes C.configs) {a : E} (hap : a ∈ p.1.1)
    (hmin : ∀ z ∈ C, a ∈ z → p.1.1 ⊆ z) : primeDeriv hC p = a := by
  by_contra hne
  exact (hmin (p.1.1 \ {primeDeriv hC p}) (sdiff_singleton_primeDeriv_mem p)
    ⟨hap, Ne.symm hne⟩ (primeDeriv_mem p)).2 rfl

/-- Constructor bundling a least configuration `p₀ ∈ C` containing `a` as a complete prime. -/
def mkCompletePrimeOfLeast {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (p₀ : Set E) (hp₀ : p₀ ∈ C) (a : E) (hap : a ∈ p₀) (hmin : ∀ z ∈ C, a ∈ z → p₀ ⊆ z) :
    CompletePrimes C.configs :=
  ⟨⟨p₀, hp₀⟩, ConfigurationStructure.isCompletePrime_of_forall_mem_iff_subset
    hC.isStable.isBoundedUnionClosed hC.isPairwiseUnionClosed hp₀ hap
      fun z hz => ⟨hmin z hz, fun h => h hap⟩⟩

theorem mkCompletePrimeOfLeast_def {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (p₀ : Set E) (hp₀ : p₀ ∈ C) (a : E) (hap : a ∈ p₀) (hmin : ∀ z ∈ C, a ∈ z → p₀ ⊆ z) :
    mkCompletePrimeOfLeast hC p₀ hp₀ a hap hmin =
      ⟨⟨p₀, hp₀⟩, ConfigurationStructure.isCompletePrime_of_forall_mem_iff_subset
        hC.isStable.isBoundedUnionClosed hC.isPairwiseUnionClosed hp₀ hap
          fun z hz => ⟨hmin z hz, fun h => h hap⟩⟩ := rfl

@[simp, grind =] theorem mkCompletePrimeOfLeast_coe {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (p₀ : Set E) (hp₀ : p₀ ∈ C) (a : E) (hap : a ∈ p₀)
    (hmin : ∀ z ∈ C, a ∈ z → p₀ ⊆ z) :
    (mkCompletePrimeOfLeast hC p₀ hp₀ a hap hmin).1.1 = p₀ := rfl

@[simp, grind =] theorem primeDeriv_mkCompletePrimeOfLeast {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (p₀ : Set E) (hp₀ : p₀ ∈ C) (a : E) (hap : a ∈ p₀)
    (hmin : ∀ z ∈ C, a ∈ z → p₀ ⊆ z) :
    primeDeriv hC (mkCompletePrimeOfLeast hC p₀ hp₀ a hap hmin) = a :=
  primeDeriv_of_forall_mem_imp_subset hC _ hap hmin

end PrimeDerivatives

/-! ### Event introduction, unicity of introducers, and full Winskel configuration equivalence -/

section EventIntroductionAndUnicity

variable {E : Type*}

/-- Event introduction: in a domain-stable configuration structure `C`, an event `a` belongs to a
configuration `x ∈ C` if and only if some complete prime `p` with derivative `a` satisfies
`p ⊆ x`. -/
theorem mem_iff_exists_primeDeriv {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (a : E) :
    a ∈ x ↔ ∃ p : CompletePrimes C.configs, primeDeriv hC p = a ∧ p.1.1 ⊆ x := by
  refine ⟨fun hax => ?_, fun ⟨p, hp, hpx⟩ => hp ▸ hpx (primeDeriv_mem p)⟩
  rcases ConfigurationStructure.exists_least_config_of_mem hC hx hax with
    ⟨p₀, hp₀, _, hap₀, hmin⟩
  exact ⟨mkCompletePrimeOfLeast hC p₀ hp₀ a hap₀ (fun z hz => (hmin z hz).mp),
    primeDeriv_mkCompletePrimeOfLeast hC p₀ hp₀ a hap₀ (fun z hz => (hmin z hz).mp),
    (hmin x hx).mp hax⟩

/-- Specialization of event introduction to finite event alphabets under literal stability. -/
theorem ConfigurationStructure.IsStable.mem_iff_exists_primeDeriv [Finite E]
    {C : ConfigurationStructure E} (hC : C.IsStable) {x : Set E} (hx : x ∈ C) (a : E) :
    a ∈ x ↔ ∃ p : CompletePrimes C.configs, primeDeriv hC.isDomainStable p = a ∧ p.1.1 ⊆ x :=
  Papers.arxiv_2510_06585.mem_iff_exists_primeDeriv hC.isDomainStable hx a

/-- The prime derivative map `primeDeriv hC` is injective. -/
theorem primeDeriv_injective {C : ConfigurationStructure E} (hC : C.IsDomainStable) :
    Function.Injective (primeDeriv hC) := fun p q hpq =>
  Subtype.ext <| Subtype.ext <| Set.Subset.antisymm
    ((prime_subset_iff_primeDeriv_mem hC p q.1.2).mpr (hpq ▸ primeDeriv_mem q))
    ((prime_subset_iff_primeDeriv_mem hC q p.1.2).mpr (hpq.symm ▸ primeDeriv_mem p))

theorem ConfigurationStructure.IsStable.primeDeriv_injective [Finite E]
    {C : ConfigurationStructure E} (hC : C.IsStable) :
    Function.Injective (primeDeriv hC.isDomainStable) :=
  Papers.arxiv_2510_06585.primeDeriv_injective hC.isDomainStable

/-- Unicity of event introducer: every event `a` occurring in some configuration `x ∈ C` of a
domain-stable configuration structure `C` is introduced by a unique complete prime of `C`. -/
theorem existsUnique_primeDeriv_eq {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) {a : E} (ha : a ∈ x) :
    ∃! p : CompletePrimes C.configs, primeDeriv hC p = a := by
  rcases (mem_iff_exists_primeDeriv hC hx a).mp ha with ⟨p, rfl, _⟩
  exact ⟨p, rfl, fun _ hq => primeDeriv_injective hC hq⟩

theorem ConfigurationStructure.IsStable.existsUnique_primeDeriv_eq [Finite E]
    {C : ConfigurationStructure E} (hC : C.IsStable) {x : Set E} (hx : x ∈ C) {a : E}
    (ha : a ∈ x) : ∃! p : CompletePrimes C.configs, primeDeriv hC.isDomainStable p = a :=
  Papers.arxiv_2510_06585.existsUnique_primeDeriv_eq hC.isDomainStable hx ha

/-- The range of `primeDeriv hC` is precisely the set `⋃₀ C.configs` of active events of `C`. -/
@[simp] theorem range_primeDeriv {C : ConfigurationStructure E} (hC : C.IsDomainStable) :
    Set.range (primeDeriv hC) = ⋃₀ C.configs := by
  ext a; simp only [Set.mem_range, Set.mem_sUnion, ConfigurationStructure.mem_configs_iff]
  exact ⟨fun ⟨p, hp⟩ => ⟨p.1.1, p.1.2, hp ▸ primeDeriv_mem p⟩,
    fun ⟨_, hx, ha⟩ => let ⟨p, hpa, _⟩ := (mem_iff_exists_primeDeriv hC hx a).mp ha; ⟨p, hpa⟩⟩

/-- Canonical bijection between complete primes of `C.configs` and active events `⋃₀ C.configs`. -/
noncomputable def primeDerivActiveEquiv {C : ConfigurationStructure E} (hC : C.IsDomainStable) :
    CompletePrimes C.configs ≃ {a : E // a ∈ ⋃₀ C.configs} :=
  Equiv.ofBijective (fun p => ⟨primeDeriv hC p, ⟨p.1.1, p.1.2, primeDeriv_mem p⟩⟩)
    ⟨fun _ _ h => primeDeriv_injective hC (congrArg Subtype.val h), fun ⟨a, _, hx, ha⟩ =>
      let ⟨p, hpa, _⟩ := (mem_iff_exists_primeDeriv hC hx a).mp ha; ⟨p, Subtype.ext hpa⟩⟩

@[simp, grind =] theorem primeDerivActiveEquiv_apply_coe {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (p : CompletePrimes C.configs) :
    (primeDerivActiveEquiv hC p : E) = primeDeriv hC p := rfl

@[simp, grind =] theorem primeDeriv_primeDerivActiveEquiv_symm {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (a : {a : E // a ∈ ⋃₀ C.configs}) :
    primeDeriv hC ((primeDerivActiveEquiv hC).symm a) = a.1 :=
  congrArg Subtype.val ((primeDerivActiveEquiv hC).apply_symm_apply a)

/-- When every event of `E` occurs in some configuration of `C`, `primeDeriv hC` upgrades to a
bijection `CompletePrimes C.configs ≃ E`. -/
noncomputable def primeDerivEquiv {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (hsupp : ⋃₀ C.configs = Set.univ) : CompletePrimes C.configs ≃ E :=
  Equiv.ofBijective (primeDeriv hC) ⟨primeDeriv_injective hC, fun a => by
    have ha : a ∈ ⋃₀ C.configs := hsupp.symm ▸ Set.mem_univ a
    rcases ha with ⟨x, hx, hax⟩
    rcases (mem_iff_exists_primeDeriv hC hx a).mp hax with ⟨p, hpa, _⟩; exact ⟨p, hpa⟩⟩

@[simp, grind =] theorem primeDerivEquiv_apply {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (hsupp : ⋃₀ C.configs = Set.univ) (p : CompletePrimes C.configs) :
    primeDerivEquiv hC hsupp p = primeDeriv hC p := rfl

/-- Restriction of a configuration structure `C` to its active event support `⋃₀ C.configs`. -/
def ConfigurationStructure.activeRestriction (C : ConfigurationStructure E) :
    ConfigurationStructure {a : E // a ∈ ⋃₀ C.configs} := ⟨{X | Subtype.val '' X ∈ C}⟩

@[simp, grind =] theorem ConfigurationStructure.mem_activeRestriction_iff
    {C : ConfigurationStructure E} {X : Set {a : E // a ∈ ⋃₀ C.configs}} :
    X ∈ C.activeRestriction ↔ Subtype.val '' X ∈ C := Iff.rfl

/-- Unconditional event-bijection equivalence `IsConfigEquiv` between `configOfES (esOfConf C)` and
`C.activeRestriction` mediated by `primeDerivActiveEquiv`. -/
theorem isConfigEquiv_primeDerivActiveEquiv {C : ConfigurationStructure E} (hC : C.IsDomainStable) :
    IsConfigEquiv (primeDerivActiveEquiv hC) (configOfES (esOfConf C)) C.activeRestriction := by
  rw [isConfigEquiv_iff]; intro X
  rw [ConfigurationStructure.mem_activeRestriction_iff, Set.image_image, mem_configOfES_iff]
  change X ∈ (esOfConf C).configs ↔ primeDeriv hC '' X ∈ C
  constructor
  · intro hX
    let z : C.configs := esOfConfConfigsOrderIso hC ⟨X, hX⟩
    have hX_back : (esOfConfConfigsOrderIso hC).symm z = ⟨X, hX⟩ :=
      (esOfConfConfigsOrderIso hC).symm_apply_apply ⟨X, hX⟩
    have hX_mem : ∀ p : CompletePrimes C.configs, p ∈ X ↔ p.1.1 ⊆ z.1 := fun p =>
      (Set.ext_iff.mp (congrArg Subtype.val hX_back) p).symm.trans mem_primeBelow_iff
    have heq : primeDeriv hC '' X = z.1 := Set.Subset.antisymm
      (by rintro _ ⟨p, hpX, rfl⟩; exact (hX_mem p).mp hpX (primeDeriv_mem p))
      fun a haz => let ⟨p, hpa, hpz⟩ := (mem_iff_exists_primeDeriv hC z.2 a).mp haz
        ⟨p, (hX_mem p).mpr hpz, hpa⟩
    exact heq ▸ z.2
  · intro hz
    have hX_eq : ∀ p : CompletePrimes C.configs, p ∈ X ↔ p.1.1 ⊆ primeDeriv hC '' X := fun p =>
      ⟨fun hpX => (prime_subset_iff_primeDeriv_mem hC p hz).mpr ⟨p, hpX, rfl⟩,
       fun hpz => let ⟨_, hqX, hqp⟩ := hpz (primeDeriv_mem p); primeDeriv_injective hC hqp ▸ hqX⟩
    rw [EventStructure.mem_configs_iff]
    refine ⟨fun p hp q hq hc => (esOfConf_conflicts_iff p q).mp hc <|
      ConfigurationStructure.compatible_of_union_mem <|
        (ConfigurationStructure.isBoundedUnionClosed_iff.mp hC.isStable.isBoundedUnionClosed)
          p.1.1 p.1.2 q.1.1 q.1.2 _ hz (Set.union_subset ((hX_eq p).mp hp) ((hX_eq q).mp hq)),
      fun p q hq hpq => (hX_eq p).mpr (((esOfConf_causes_iff p q).mp hpq).trans ((hX_eq q).mp hq))⟩

/-- Unconditional Winskel configuration equivalence $\mathsf{C}(\mathsf{E}(\mathbb{C})) \sim
\mathbb{C}|_{\bigcup \mathbb{C}}$ on active events for any domain-stable `C`. -/
theorem configEquiv_configOfES_esOfConf_activeRestriction {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) : ConfigEquiv (configOfES (esOfConf C)) C.activeRestriction :=
  configEquiv_iff.mpr ⟨primeDerivActiveEquiv hC, isConfigEquiv_primeDerivActiveEquiv hC⟩

/-- Explicit event-bijection equivalence `IsConfigEquiv` between `configOfES (esOfConf C)` and `C`
mediated by `primeDerivEquiv` when `⋃₀ C.configs = Set.univ`. -/
theorem isConfigEquiv_primeDerivEquiv {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (hsupp : ⋃₀ C.configs = Set.univ) :
    IsConfigEquiv (primeDerivEquiv hC hsupp) (configOfES (esOfConf C)) C := fun X => by
  have himg : (primeDerivEquiv hC hsupp) '' X = primeDeriv hC '' X :=
    congrArg (· '' X) (funext (primeDerivEquiv_apply hC hsupp))
  simpa [ConfigurationStructure.mem_activeRestriction_iff, Set.image_image, himg] using
    isConfigEquiv_primeDerivActiveEquiv hC X

/-- Full Winskel configuration equivalence $\mathsf{C}(\mathsf{E}(\mathbb{C})) \sim \mathbb{C}$ for
any domain-stable configuration structure `C` with full event support `⋃₀ C.configs = Set.univ`. -/
theorem configEquiv_configOfES_esOfConf {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    (hsupp : ⋃₀ C.configs = Set.univ) : ConfigEquiv (configOfES (esOfConf C)) C :=
  configEquiv_iff.mpr ⟨primeDerivEquiv hC hsupp, isConfigEquiv_primeDerivEquiv hC hsupp⟩

/-- Rooted configuration structure on `Unit` with no active events (`configs = {∅}`), witnessing
that ambient event-bijection equivalence requires `⋃₀ C.configs = Set.univ`. -/
def emptyUnitConf : ConfigurationStructure Unit := ⟨{∅}⟩

/-- `emptyUnitConf` is domain-stable yet not `ConfigEquiv` to `configOfES (esOfConf emptyUnitConf)`
because `esOfConf emptyUnitConf` has empty event carrier while `Unit` is inhabited. -/
theorem not_configEquiv_configOfES_esOfConf_emptyUnitConf :
    emptyUnitConf.IsDomainStable ∧
      ¬ ConfigEquiv (configOfES (esOfConf emptyUnitConf)) emptyUnitConf := by
  refine ⟨ConfigurationStructure.isDomainStable_iff_isStable.mpr ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ rfl hne; exact absurd rfl hne
  · rintro _ rfl _ rfl _ rfl _; change (∅ ∪ ∅ : Set Unit) = ∅; simp
  · rintro _ rfl _ rfl; change (∅ ∩ ∅ : Set Unit) = ∅; simp
  · rintro _ rfl _ rfl _ rfl _ _ _; change (∅ ∪ ∅ ∪ ∅ : Set Unit) = ∅; simp
  · rintro ⟨φ, _⟩
    exact not_isCompletePrime_of_forall_le (b := (φ.symm ()).1)
      (fun x => by change (φ.symm ()).1.1 ⊆ x.1; rw [(φ.symm ()).1.2]; exact Set.empty_subset _)
      (φ.symm ()).2

end EventIntroductionAndUnicity

/-! ### Symmetric residuation map on complete primes -/

section SymmetricResiduationMap

variable {E : Type*}

/-- For every finite configuration `x ∈ C` of a domain-stable configuration structure `C` and every
complete prime `p` of `C`, there is a unique complete prime `q` of `symmResiduation x C` sharing the
same derivative. -/
theorem existsUnique_primeDeriv_symmResiduation {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    (p : CompletePrimes C.configs) :
    ∃! q : CompletePrimes (symmResiduation x C).configs,
      primeDeriv hC p = primeDeriv (hC.symmResiduation hx hxfin) q := by
  have ha_mem : primeDeriv hC p ∈ ⋃₀ C.configs := ⟨p.1.1, p.1.2, primeDeriv_mem p⟩
  rw [← sUnion_symmResiduation hC.isStable.isRooted hx] at ha_mem
  rcases ha_mem with ⟨z, hz, haz⟩
  rcases existsUnique_primeDeriv_eq (hC.symmResiduation hx hxfin) hz haz with ⟨q, hq, huniq⟩
  exact ⟨q, hq.symm, fun q' hq' => huniq q' hq'.symm⟩

theorem ConfigurationStructure.IsStable.existsUnique_primeDeriv_symmResiduation [Finite E]
    {C : ConfigurationStructure E} (hC : C.IsStable) {x : Set E} (hx : x ∈ C)
    (p : CompletePrimes C.configs) :
    ∃! q : CompletePrimes (Papers.arxiv_2510_06585.symmResiduation x C).configs,
      primeDeriv hC.isDomainStable p =
        primeDeriv (hC.isDomainStable.symmResiduation hx (Set.toFinite x)) q :=
  Papers.arxiv_2510_06585.existsUnique_primeDeriv_symmResiduation
    hC.isDomainStable hx (Set.toFinite x) p

/-- The bijective symmetric residuation map
$\sigma_x : \mathsf{Pr}(\mathbb{C}) \simeq \mathsf{Pr}(x \odot \mathbb{C})$ matching complete
primes with identical derivatives. -/
noncomputable def resMapEquiv {C : ConfigurationStructure E} (hC : C.IsDomainStable) {x : Set E}
    (hx : x ∈ C) (hxfin : x.Finite) :
    CompletePrimes C.configs ≃ CompletePrimes (symmResiduation x C).configs :=
  Equiv.ofBijective (fun p => (existsUnique_primeDeriv_symmResiduation hC hx hxfin p).choose)
    ⟨fun p₁ p₂ h => by
      dsimp only at h
      have h₁ := (existsUnique_primeDeriv_symmResiduation hC hx hxfin p₁).choose_spec.1
      have h₂ := (existsUnique_primeDeriv_symmResiduation hC hx hxfin p₂).choose_spec.1
      exact primeDeriv_injective hC (h₁.trans ((congrArg _ h).trans h₂.symm)),
     fun q => by
      have ha_mem : primeDeriv (hC.symmResiduation hx hxfin) q ∈ ⋃₀ (symmResiduation x C).configs :=
        ⟨q.1.1, q.1.2, primeDeriv_mem q⟩
      rw [sUnion_symmResiduation hC.isStable.isRooted hx] at ha_mem
      rcases ha_mem with ⟨z, hz, haz⟩
      rcases (mem_iff_exists_primeDeriv hC hz _).mp haz with ⟨p, hpa, _⟩
      exact ⟨p, primeDeriv_injective (hC.symmResiduation hx hxfin)
        (((existsUnique_primeDeriv_symmResiduation hC hx hxfin p).choose_spec.1).symm.trans hpa)⟩⟩

@[simp, grind =] theorem primeDeriv_resMapEquiv {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    (p : CompletePrimes C.configs) :
    primeDeriv (hC.symmResiduation hx hxfin) (resMapEquiv hC hx hxfin p) = primeDeriv hC p :=
  ((existsUnique_primeDeriv_symmResiduation hC hx hxfin p).choose_spec.1).symm

@[simp, grind =] theorem primeDeriv_resMapEquiv_symm {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    (q : CompletePrimes (symmResiduation x C).configs) :
    primeDeriv hC ((resMapEquiv hC hx hxfin).symm q) =
      primeDeriv (hC.symmResiduation hx hxfin) q := by
  have h := (primeDeriv_resMapEquiv hC hx hxfin ((resMapEquiv hC hx hxfin).symm q)).symm
  rwa [Equiv.apply_symm_apply] at h

/-- Defining equivalence for $\sigma_x$: $\sigma_x(p) = q \iff
\delta_{\mathbb{C}}(p) = \delta_{x \odot \mathbb{C}}(q)$. -/
theorem resMapEquiv_eq_iff {C : ConfigurationStructure E} {hC : C.IsDomainStable} {x : Set E}
    {hx : x ∈ C} {hxfin : x.Finite} {p : CompletePrimes C.configs}
    {q : CompletePrimes (symmResiduation x C).configs} :
    resMapEquiv hC hx hxfin p = q ↔
      primeDeriv hC p = primeDeriv (hC.symmResiduation hx hxfin) q :=
  ⟨fun h => h ▸ (primeDeriv_resMapEquiv hC hx hxfin p).symm, fun h =>
    primeDeriv_injective (hC.symmResiduation hx hxfin)
      ((primeDeriv_resMapEquiv hC hx hxfin p).trans h)⟩

theorem primeDeriv_mem_resMapEquiv {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) (p : CompletePrimes C.configs) :
    primeDeriv hC p ∈ (resMapEquiv hC hx hxfin p).1.1 :=
  primeDeriv_resMapEquiv hC hx hxfin p ▸ primeDeriv_mem (resMapEquiv hC hx hxfin p)

/-- Introducer equivalence for `resMapEquiv`: for any configuration `z ∈ symmResiduation x C`,
`(resMapEquiv hC hx hxfin p).1.1 ⊆ z` holds if and only if `primeDeriv hC p ∈ z`. -/
theorem resMapEquiv_subset_iff_primeDeriv_mem {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    (p : CompletePrimes C.configs) {z : Set E} (hz : z ∈ symmResiduation x C) :
    (resMapEquiv hC hx hxfin p).1.1 ⊆ z ↔ primeDeriv hC p ∈ z :=
  (prime_subset_iff_primeDeriv_mem (hC.symmResiduation hx hxfin)
    (resMapEquiv hC hx hxfin p) hz).trans (by rw [primeDeriv_resMapEquiv])

end SymmetricResiduationMap

/-! ### Poset orthogonality and effects of symmetric residuation on causal structure -/

section EffectsOfResiduation

/-- Two elements `x` and `y` of a partial order `P` are orthogonal ($x \perp_P y$) when `{x, y}` is
consistent in `P` and `x, y` are incomparable. -/
def PosetOrthogonal {P : Type*} [PartialOrder P] (x y : P) : Prop :=
  IsConsistentSet ({x, y} : Set P) ∧ ¬ x ≤ y ∧ ¬ y ≤ x

theorem posetOrthogonal_def {P : Type*} [PartialOrder P] (x y : P) :
    PosetOrthogonal x y = (IsConsistentSet ({x, y} : Set P) ∧ ¬ x ≤ y ∧ ¬ y ≤ x) := rfl

@[simp, grind =] theorem posetOrthogonal_iff {P : Type*} [PartialOrder P] {x y : P} :
    PosetOrthogonal x y ↔ IsConsistentSet ({x, y} : Set P) ∧ ¬ x ≤ y ∧ ¬ y ≤ x := Iff.rfl

theorem PosetOrthogonal.symm {P : Type*} [PartialOrder P] {x y : P} (h : PosetOrthogonal x y) :
    PosetOrthogonal y x := ⟨(isConsistentSet_pair_comm x y).mp h.1, h.2.2, h.2.1⟩

theorem posetOrthogonal_comm {P : Type*} [PartialOrder P] {x y : P} :
    PosetOrthogonal x y ↔ PosetOrthogonal y x := ⟨PosetOrthogonal.symm, PosetOrthogonal.symm⟩

theorem PosetOrthogonal.ne {P : Type*} [PartialOrder P] {x y : P} (h : PosetOrthogonal x y) :
    x ≠ y := fun heq => h.2.1 (heq ▸ le_rfl)

/-- Poset orthogonality on `C.configs` coincides with `ConfigurationStructure.Orthogonal`. -/
@[grind =] theorem posetOrthogonal_configs_iff {E : Type*} {C : ConfigurationStructure E}
    (x y : C.configs) : PosetOrthogonal x y ↔ C.Orthogonal x.1 y.1 := by
  rw [posetOrthogonal_iff, ConfigurationStructure.orthogonal_iff,
    ConfigurationStructure.isConsistentSet_pair_configs_iff]; rfl

variable {E : Type*}

private theorem compatible_primes_iff_exists_mem {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) (p q : CompletePrimes C.configs) :
    C.Compatible p.1.1 q.1.1 ↔ ∃ z ∈ C, primeDeriv hC p ∈ z ∧ primeDeriv hC q ∈ z := by
  refine ⟨fun hcomp => ?_, fun ⟨z, hz, hap, haq⟩ => ?_⟩
  · rcases hcomp.exists_mem_superset with ⟨z, hz, hpz, hqz⟩
    exact ⟨z, hz, hpz (primeDeriv_mem p), hqz (primeDeriv_mem q)⟩
  · exact ConfigurationStructure.compatible_of_union_mem <|
      (ConfigurationStructure.isBoundedUnionClosed_iff.mp hC.isStable.isBoundedUnionClosed)
        p.1.1 p.1.2 q.1.1 q.1.2 z hz <| Set.union_subset
          ((prime_subset_iff_primeDeriv_mem hC p hz).mpr hap)
          ((prime_subset_iff_primeDeriv_mem hC q hz).mpr haq)

private theorem compatible_resMapEquiv_iff {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) (p q : CompletePrimes C.configs) :
    (symmResiduation x C).Compatible
        (resMapEquiv hC hx hxfin p).1.1 (resMapEquiv hC hx hxfin q).1.1 ↔
      ∃ z ∈ C, primeDeriv hC p ∈ z ∆ x ∧ primeDeriv hC q ∈ z ∆ x := by
  rw [compatible_primes_iff_exists_mem (hC.symmResiduation hx hxfin),
    primeDeriv_resMapEquiv, primeDeriv_resMapEquiv]
  refine ⟨fun ⟨w, hw, ha, hb⟩ => ⟨w ∆ x, mem_symmResiduation_iff.mp hw, ?_⟩,
    fun ⟨z, hz, ha, hb⟩ => ⟨z ∆ x, mem_symmResiduation_iff.mpr (by simpa [symmDiff_assoc] using hz),
      ha, hb⟩⟩
  rw [symmDiff_symmDiff_cancel_right]; exact ⟨ha, hb⟩

private theorem subset_resMapEquiv_iff {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) (p q : CompletePrimes C.configs) :
    (resMapEquiv hC hx hxfin p).1.1 ⊆ (resMapEquiv hC hx hxfin q).1.1 ↔
      ∀ z ∈ C, primeDeriv hC q ∈ z ∆ x → primeDeriv hC p ∈ z ∆ x := by
  constructor
  · intro hsub z hz hbz
    have hw : z ∆ x ∈ symmResiduation x C :=
      mem_symmResiduation_iff.mpr (by simpa [symmDiff_assoc] using hz)
    exact (resMapEquiv_subset_iff_primeDeriv_mem hC hx hxfin p hw).mp
      (hsub.trans ((resMapEquiv_subset_iff_primeDeriv_mem hC hx hxfin q hw).mpr hbz))
  · intro hall
    let q' := resMapEquiv hC hx hxfin q
    have hbq' : primeDeriv hC q ∈ (q'.1.1 ∆ x) ∆ x := by
      rw [symmDiff_symmDiff_cancel_right]; exact primeDeriv_mem_resMapEquiv hC hx hxfin q
    have haq' : primeDeriv hC p ∈ q'.1.1 := by
      have := hall (q'.1.1 ∆ x) (mem_symmResiduation_iff.mp q'.1.2) hbq'
      rwa [symmDiff_symmDiff_cancel_right] at this
    exact (resMapEquiv_subset_iff_primeDeriv_mem hC hx hxfin p q'.1.2).mpr haq'

private theorem not_subset_resMapEquiv_of_orthogonal {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    {p q : CompletePrimes C.configs} (hort : C.Orthogonal p.1.1 q.1.1) :
    ¬ (resMapEquiv hC hx hxfin p).1.1 ⊆ (resMapEquiv hC hx hxfin q).1.1 := by
  rw [subset_resMapEquiv_iff, ConfigurationStructure.orthogonal_iff] at *
  rcases hort with ⟨hcomp, hnpq, hnqp⟩
  let a := primeDeriv hC p; let b := primeDeriv hC q
  have hap : a ∈ p.1.1 := primeDeriv_mem p
  have hbq : b ∈ q.1.1 := primeDeriv_mem q
  have hanq : a ∉ q.1.1 := fun h => hnpq ((prime_subset_iff_primeDeriv_mem hC p q.1.2).mpr h)
  have hbnp : b ∉ p.1.1 := fun h => hnqp ((prime_subset_iff_primeDeriv_mem hC q p.1.2).mpr h)
  have hpqC : p.1.1 ∪ q.1.1 ∈ C :=
    hC.isStable.isBoundedUnionClosed.union_mem_of_compatible p.1.2 q.1.2 hcomp
  intro hall
  by_cases hax : a ∈ x <;> by_cases hbx : b ∈ x
  · exact (hall p.1.1 p.1.2 (Or.inr ⟨hbx, hbnp⟩)).elim (fun h => h.2 hax) (fun h => h.2 hap)
  · exact (hall (p.1.1 ∪ q.1.1) hpqC (Or.inl ⟨Or.inr hbq, hbx⟩)).elim
      (fun h => h.2 hax) (fun h => h.2 (Or.inl hap))
  · have hpxC : p.1.1 ∩ x ∈ C :=
      (ConfigurationStructure.isInterClosed_iff.mp hC.isStable.isInterClosed) p.1.1 p.1.2 x hx
    exact (hall (p.1.1 ∩ x) hpxC (Or.inr ⟨hbx, fun h => hbnp h.1⟩)).elim
      (fun h => hax h.1.2) (fun h => hax h.1)
  · exact (hall q.1.1 q.1.2 (Or.inl ⟨hbq, hbx⟩)).elim (fun h => hanq h.1) (fun h => hax h.1)

/-- Preservation of orthogonality under symmetric residuation. -/
theorem orthogonal_resMapEquiv {C : ConfigurationStructure E} (hC : C.IsDomainStable) {x : Set E}
    (hx : x ∈ C) (hxfin : x.Finite) {p q : CompletePrimes C.configs}
    (hort : C.Orthogonal p.1.1 q.1.1) :
    (symmResiduation x C).Orthogonal
      (resMapEquiv hC hx hxfin p).1.1 (resMapEquiv hC hx hxfin q).1.1 := by
  rw [ConfigurationStructure.orthogonal_iff]
  refine ⟨?_, not_subset_resMapEquiv_of_orthogonal hC hx hxfin hort,
    not_subset_resMapEquiv_of_orthogonal hC hx hxfin hort.symm⟩
  rcases ConfigurationStructure.orthogonal_iff.mp hort with ⟨hcomp, hnpq, hnqp⟩
  let a := primeDeriv hC p; let b := primeDeriv hC q
  have hap : a ∈ p.1.1 := primeDeriv_mem p
  have hbq : b ∈ q.1.1 := primeDeriv_mem q
  have hanq : a ∉ q.1.1 := fun h => hnpq ((prime_subset_iff_primeDeriv_mem hC p q.1.2).mpr h)
  have hbnp : b ∉ p.1.1 := fun h => hnqp ((prime_subset_iff_primeDeriv_mem hC q p.1.2).mpr h)
  have hpqC : p.1.1 ∪ q.1.1 ∈ C :=
    hC.isStable.isBoundedUnionClosed.union_mem_of_compatible p.1.2 q.1.2 hcomp
  rw [compatible_resMapEquiv_iff]
  by_cases hax : a ∈ x <;> by_cases hbx : b ∈ x
  · exact ⟨∅, ConfigurationStructure.isRooted_iff.mp hC.isStable.isRooted,
      Or.inr ⟨hax, Set.notMem_empty a⟩, Or.inr ⟨hbx, Set.notMem_empty b⟩⟩
  · exact ⟨q.1.1, q.1.2, Or.inr ⟨hax, hanq⟩, Or.inl ⟨hbq, hbx⟩⟩
  · exact ⟨p.1.1, p.1.2, Or.inl ⟨hap, hax⟩, Or.inr ⟨hbx, hbnp⟩⟩
  · exact ⟨p.1.1 ∪ q.1.1, hpqC, Or.inl ⟨Or.inl hap, hax⟩, Or.inl ⟨Or.inr hbq, hbx⟩⟩

/-- Causal reversal inside `x`: `p ⊆ q` and `q ⊆ x` imply `σ_x(q) ⊆ σ_x(p)`. -/
theorem subset_resMapEquiv_of_subset_subset {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) {p q : CompletePrimes C.configs}
    (hpq : p.1.1 ⊆ q.1.1) (hqx : q.1.1 ⊆ x) :
    (resMapEquiv hC hx hxfin q).1.1 ⊆ (resMapEquiv hC hx hxfin p).1.1 := by
  rw [subset_resMapEquiv_iff]
  have hax : primeDeriv hC p ∈ x := hqx (hpq (primeDeriv_mem p))
  have hbx : primeDeriv hC q ∈ x := hqx (primeDeriv_mem q)
  intro z hz ha_mem
  have hanz : primeDeriv hC p ∉ z := ha_mem.elim (fun h => absurd hax h.2) And.right
  exact Or.inr ⟨hbx, fun hbz =>
    hanz (((prime_subset_iff_primeDeriv_mem hC q hz).mpr hbz) (hpq (primeDeriv_mem p)))⟩

/-- Causal preservation outside `x`: `p ⊆ q`, `¬ p ⊆ x`, `¬ q ⊆ x` imply `σ_x(p) ⊆ σ_x(q)`. -/
theorem subset_resMapEquiv_of_subset_not_subset {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    {p q : CompletePrimes C.configs} (hpq : p.1.1 ⊆ q.1.1) (hnp : ¬ p.1.1 ⊆ x)
    (hnq : ¬ q.1.1 ⊆ x) :
    (resMapEquiv hC hx hxfin p).1.1 ⊆ (resMapEquiv hC hx hxfin q).1.1 := by
  rw [subset_resMapEquiv_iff]
  have hanx : primeDeriv hC p ∉ x := fun h => hnp ((prime_subset_iff_primeDeriv_mem hC p hx).mpr h)
  have hbnx : primeDeriv hC q ∉ x := fun h => hnq ((prime_subset_iff_primeDeriv_mem hC q hx).mpr h)
  intro z hz hb_mem
  have hbz : primeDeriv hC q ∈ z := hb_mem.elim And.left (fun h => absurd h.1 hbnx)
  exact Or.inl ⟨((prime_subset_iff_primeDeriv_mem hC q hz).mpr hbz) (hpq (primeDeriv_mem p)), hanx⟩

/-- Cause-to-conflict across `x`: `p ⊆ q`, `p ⊆ x`, `¬ q ⊆ x` imply incompatibility of `σ_x(p)` and
`σ_x(q)` in `symmResiduation x C`. -/
theorem not_compatible_resMapEquiv_of_subset_not_subset {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    {p q : CompletePrimes C.configs} (hpq : p.1.1 ⊆ q.1.1) (hpx : p.1.1 ⊆ x)
    (hnq : ¬ q.1.1 ⊆ x) :
    ¬ (symmResiduation x C).Compatible
      (resMapEquiv hC hx hxfin p).1.1 (resMapEquiv hC hx hxfin q).1.1 := by
  rw [compatible_resMapEquiv_iff]
  have hax : primeDeriv hC p ∈ x := hpx (primeDeriv_mem p)
  have hbnx : primeDeriv hC q ∉ x := fun h => hnq ((prime_subset_iff_primeDeriv_mem hC q hx).mpr h)
  rintro ⟨z, hz, ha_mem, hb_mem⟩
  have hanz : primeDeriv hC p ∉ z := ha_mem.elim (fun h => absurd hax h.2) And.right
  have hbz : primeDeriv hC q ∈ z := hb_mem.elim And.left (fun h => absurd h.1 hbnx)
  exact hanz (((prime_subset_iff_primeDeriv_mem hC q hz).mpr hbz) (hpq (primeDeriv_mem p)))

/-- Conflict-to-cause when `p ⊆ x`: incompatibility of `p, q` and `p ⊆ x` imply
`σ_x(p) ⊆ σ_x(q)`. -/
theorem subset_resMapEquiv_of_not_compatible_subset {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    {p q : CompletePrimes C.configs} (hnc : ¬ C.Compatible p.1.1 q.1.1) (hpx : p.1.1 ⊆ x) :
    (resMapEquiv hC hx hxfin p).1.1 ⊆ (resMapEquiv hC hx hxfin q).1.1 := by
  rw [subset_resMapEquiv_iff]
  have hax : primeDeriv hC p ∈ x := hpx (primeDeriv_mem p)
  have hbnx : primeDeriv hC q ∉ x := fun hbx => hnc <|
    (compatible_primes_iff_exists_mem hC p q).mpr ⟨x, hx, hax, hbx⟩
  intro z hz hb_mem
  have hbz : primeDeriv hC q ∈ z := hb_mem.elim And.left (fun h => absurd h.1 hbnx)
  exact Or.inr
    ⟨hax, fun haz => hnc ((compatible_primes_iff_exists_mem hC p q).mpr ⟨z, hz, haz, hbz⟩)⟩

/-- Preservation of conflict outside `x`: incompatibility of `p, q` with `¬ p ⊆ x` and `¬ q ⊆ x`
implies incompatibility of `σ_x(p), σ_x(q)` in `symmResiduation x C`. -/
theorem not_compatible_resMapEquiv_of_not_compatible_not_subset {C : ConfigurationStructure E}
    (hC : C.IsDomainStable) {x : Set E} (hx : x ∈ C) (hxfin : x.Finite)
    {p q : CompletePrimes C.configs} (hnc : ¬ C.Compatible p.1.1 q.1.1) (hnp : ¬ p.1.1 ⊆ x)
    (hnq : ¬ q.1.1 ⊆ x) :
    ¬ (symmResiduation x C).Compatible
      (resMapEquiv hC hx hxfin p).1.1 (resMapEquiv hC hx hxfin q).1.1 := by
  rw [compatible_resMapEquiv_iff]
  have hanx : primeDeriv hC p ∉ x := fun h => hnp ((prime_subset_iff_primeDeriv_mem hC p hx).mpr h)
  have hbnx : primeDeriv hC q ∉ x := fun h => hnq ((prime_subset_iff_primeDeriv_mem hC q hx).mpr h)
  rintro ⟨z, hz, ha_mem, hb_mem⟩
  have haz : primeDeriv hC p ∈ z := ha_mem.elim And.left (fun h => absurd h.1 hanx)
  have hbz : primeDeriv hC q ∈ z := hb_mem.elim And.left (fun h => absurd h.1 hbnx)
  exact hnc ((compatible_primes_iff_exists_mem hC p q).mpr ⟨z, hz, haz, hbz⟩)

/-- Bundled theorem characterizing all six algebraic effects of symmetric residuation on pairs of
complete primes of a domain-stable configuration structure. -/
theorem effects_of_symmResiduation {C : ConfigurationStructure E} (hC : C.IsDomainStable)
    {x : Set E} (hx : x ∈ C) (hxfin : x.Finite) (p q : CompletePrimes C.configs) :
    (C.Orthogonal p.1.1 q.1.1 →
      (symmResiduation x C).Orthogonal
        (resMapEquiv hC hx hxfin p).1.1 (resMapEquiv hC hx hxfin q).1.1) ∧
    (p.1.1 ⊆ q.1.1 → q.1.1 ⊆ x →
      (resMapEquiv hC hx hxfin q).1.1 ⊆ (resMapEquiv hC hx hxfin p).1.1) ∧
    (p.1.1 ⊆ q.1.1 → ¬ p.1.1 ⊆ x → ¬ q.1.1 ⊆ x →
      (resMapEquiv hC hx hxfin p).1.1 ⊆ (resMapEquiv hC hx hxfin q).1.1) ∧
    (p.1.1 ⊆ q.1.1 → p.1.1 ⊆ x → ¬ q.1.1 ⊆ x →
      ¬ (symmResiduation x C).Compatible
        (resMapEquiv hC hx hxfin p).1.1 (resMapEquiv hC hx hxfin q).1.1) ∧
    (¬ C.Compatible p.1.1 q.1.1 → p.1.1 ⊆ x →
      (resMapEquiv hC hx hxfin p).1.1 ⊆ (resMapEquiv hC hx hxfin q).1.1) ∧
    (¬ C.Compatible p.1.1 q.1.1 → ¬ p.1.1 ⊆ x → ¬ q.1.1 ⊆ x →
      ¬ (symmResiduation x C).Compatible
        (resMapEquiv hC hx hxfin p).1.1 (resMapEquiv hC hx hxfin q).1.1) :=
  ⟨orthogonal_resMapEquiv hC hx hxfin,
   subset_resMapEquiv_of_subset_subset hC hx hxfin,
   subset_resMapEquiv_of_subset_not_subset hC hx hxfin,
   not_compatible_resMapEquiv_of_subset_not_subset hC hx hxfin,
   subset_resMapEquiv_of_not_compatible_subset hC hx hxfin,
   not_compatible_resMapEquiv_of_not_compatible_not_subset hC hx hxfin⟩

/-- Specialization of `effects_of_symmResiduation` to finite event alphabets under literal
stability. -/
theorem ConfigurationStructure.IsStable.effects_of_symmResiduation [Finite E]
    {C : ConfigurationStructure E} (hC : C.IsStable) {x : Set E} (hx : x ∈ C)
    (p q : CompletePrimes C.configs) :
    (C.Orthogonal p.1.1 q.1.1 →
      (Papers.arxiv_2510_06585.symmResiduation x C).Orthogonal
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) p).1.1
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) q).1.1) ∧
    (p.1.1 ⊆ q.1.1 → q.1.1 ⊆ x →
      (resMapEquiv hC.isDomainStable hx (Set.toFinite x) q).1.1 ⊆
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) p).1.1) ∧
    (p.1.1 ⊆ q.1.1 → ¬ p.1.1 ⊆ x → ¬ q.1.1 ⊆ x →
      (resMapEquiv hC.isDomainStable hx (Set.toFinite x) p).1.1 ⊆
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) q).1.1) ∧
    (p.1.1 ⊆ q.1.1 → p.1.1 ⊆ x → ¬ q.1.1 ⊆ x →
      ¬ (Papers.arxiv_2510_06585.symmResiduation x C).Compatible
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) p).1.1
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) q).1.1) ∧
    (¬ C.Compatible p.1.1 q.1.1 → p.1.1 ⊆ x →
      (resMapEquiv hC.isDomainStable hx (Set.toFinite x) p).1.1 ⊆
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) q).1.1) ∧
    (¬ C.Compatible p.1.1 q.1.1 → ¬ p.1.1 ⊆ x → ¬ q.1.1 ⊆ x →
      ¬ (Papers.arxiv_2510_06585.symmResiduation x C).Compatible
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) p).1.1
        (resMapEquiv hC.isDomainStable hx (Set.toFinite x) q).1.1) :=
  Papers.arxiv_2510_06585.effects_of_symmResiduation hC.isDomainStable hx (Set.toFinite x) p q

/-- Exact trichotomy of base relations between any two configurations `u, v ∈ C`: orthogonality,
comparability under inclusion, and incompatibility are mutually exclusive and exhaustive. -/
theorem orthogonal_or_subset_or_not_compatible {C : ConfigurationStructure E} {u v : Set E}
    (hu : u ∈ C) (hv : v ∈ C) :
    (C.Orthogonal u v ∨ (u ⊆ v ∨ v ⊆ u) ∨ ¬ C.Compatible u v) ∧
    ¬ (C.Orthogonal u v ∧ (u ⊆ v ∨ v ⊆ u)) ∧
    ¬ (C.Orthogonal u v ∧ ¬ C.Compatible u v) ∧
    ¬ ((u ⊆ v ∨ v ⊆ u) ∧ ¬ C.Compatible u v) := by
  have hcomp_of_sub : u ⊆ v ∨ v ⊆ u → C.Compatible u v := by
    rintro (huv | hvu)
    · exact ConfigurationStructure.compatible_of_union_mem
        ((Set.union_eq_self_of_subset_left huv).symm ▸ hv)
    · exact ConfigurationStructure.compatible_of_union_mem
        ((Set.union_eq_self_of_subset_right hvu).symm ▸ hu)
  rw [ConfigurationStructure.orthogonal_iff]
  refine ⟨?_, fun ⟨⟨_, h1, h2⟩, hsub⟩ => hsub.elim h1 h2,
    fun ⟨⟨hc, _⟩, hnc⟩ => hnc hc, fun ⟨hsub, hnc⟩ => hnc (hcomp_of_sub hsub)⟩
  by_cases hc : C.Compatible u v
  · by_cases huv : u ⊆ v
    · exact Or.inr (Or.inl (Or.inl huv))
    · by_cases hvu : v ⊆ u
      · exact Or.inr (Or.inl (Or.inr hvu))
      · exact Or.inl ⟨hc, huv, hvu⟩
  · exact Or.inr (Or.inr hc)

/-- Disjunction of the six ordered causal-transformation premises on `(p, q)` relative to `x`. -/
def EffectPremise (C : ConfigurationStructure E) (x : Set E)
    (p q : CompletePrimes C.configs) : Prop :=
  C.Orthogonal p.1.1 q.1.1 ∨
  (p.1.1 ⊆ q.1.1 ∧ q.1.1 ⊆ x) ∨
  (p.1.1 ⊆ q.1.1 ∧ ¬ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x) ∨
  (p.1.1 ⊆ q.1.1 ∧ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x) ∨
  (¬ C.Compatible p.1.1 q.1.1 ∧ p.1.1 ⊆ x) ∨
  (¬ C.Compatible p.1.1 q.1.1 ∧ ¬ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x)

theorem effectPremise_def (C : ConfigurationStructure E) (x : Set E)
    (p q : CompletePrimes C.configs) :
    EffectPremise C x p q =
      (C.Orthogonal p.1.1 q.1.1 ∨
      (p.1.1 ⊆ q.1.1 ∧ q.1.1 ⊆ x) ∨
      (p.1.1 ⊆ q.1.1 ∧ ¬ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x) ∨
      (p.1.1 ⊆ q.1.1 ∧ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x) ∨
      (¬ C.Compatible p.1.1 q.1.1 ∧ p.1.1 ⊆ x) ∨
      (¬ C.Compatible p.1.1 q.1.1 ∧ ¬ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x)) := rfl

@[simp, grind =] theorem effectPremise_iff {C : ConfigurationStructure E} {x : Set E}
    {p q : CompletePrimes C.configs} :
    EffectPremise C x p q ↔
      C.Orthogonal p.1.1 q.1.1 ∨
      (p.1.1 ⊆ q.1.1 ∧ q.1.1 ⊆ x) ∨
      (p.1.1 ⊆ q.1.1 ∧ ¬ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x) ∨
      (p.1.1 ⊆ q.1.1 ∧ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x) ∨
      (¬ C.Compatible p.1.1 q.1.1 ∧ p.1.1 ⊆ x) ∨
      (¬ C.Compatible p.1.1 q.1.1 ∧ ¬ p.1.1 ⊆ x ∧ ¬ q.1.1 ⊆ x) := Iff.rfl

/-- Premise exhaustiveness: in any bounded-union-closed configuration structure `C`, for any
configuration `x ∈ C` and any two distinct complete primes `p', q'`, at least one of the six
causal-transformation premises holds for `(p', q')` or `(q', p')`, and both hold simultaneously
only in the two symmetric cases. -/
theorem exists_effect_premise_of_ne {C : ConfigurationStructure E}
    (hbdd : C.IsBoundedUnionClosed) {x : Set E} (hx : x ∈ C)
    {p' q' : CompletePrimes C.configs} (hne : p' ≠ q') :
    (EffectPremise C x p' q' ∨ EffectPremise C x q' p') ∧
    (EffectPremise C x p' q' ∧ EffectPremise C x q' p' ↔
      C.Orthogonal p'.1.1 q'.1.1 ∨
        (¬ C.Compatible p'.1.1 q'.1.1 ∧ ¬ p'.1.1 ⊆ x ∧ ¬ q'.1.1 ⊆ x)) := by
  have htri := orthogonal_or_subset_or_not_compatible p'.1.2 q'.1.2
  have hno_sub : p'.1.1 ⊆ q'.1.1 → EffectPremise C x q' p' → False := by
    intro hpq h2
    rcases h2 with hort | ⟨hqp, _⟩ | ⟨hqp, _⟩ | ⟨hqp, _⟩ | ⟨hnc, _⟩ | ⟨hnc, _⟩
    · exact htri.2.1 ⟨hort.symm, Or.inl hpq⟩
    · exact hne (Subtype.ext (Subtype.ext (Set.Subset.antisymm hpq hqp)))
    · exact hne (Subtype.ext (Subtype.ext (Set.Subset.antisymm hpq hqp)))
    · exact hne (Subtype.ext (Subtype.ext (Set.Subset.antisymm hpq hqp)))
    · exact htri.2.2.2 ⟨Or.inl hpq, fun hc => hnc hc.symm⟩
    · exact htri.2.2.2 ⟨Or.inl hpq, fun hc => hnc hc.symm⟩
  constructor
  · rcases htri.1 with hort | (hpq | hqp) | hnc
    · exact Or.inl (Or.inl hort)
    · by_cases hqx : q'.1.1 ⊆ x
      · exact Or.inl (Or.inr (Or.inl ⟨hpq, hqx⟩))
      · by_cases hpx : p'.1.1 ⊆ x
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hpq, hpx, hqx⟩))))
        · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hpq, hpx, hqx⟩)))
    · by_cases hpx : p'.1.1 ⊆ x
      · exact Or.inr (Or.inr (Or.inl ⟨hqp, hpx⟩))
      · by_cases hqx : q'.1.1 ⊆ x
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hqp, hqx, hpx⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hqp, hqx, hpx⟩)))
    · by_cases hpx : p'.1.1 ⊆ x
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hnc, hpx⟩)))))
      · by_cases hqx : q'.1.1 ⊆ x
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨fun hc => hnc hc.symm, hqx⟩)))))
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnc, hpx, hqx⟩)))))
  · refine ⟨fun ⟨h1, h2⟩ => ?_, fun hsym => ?_⟩
    · rcases h1 with hort | ⟨hpq, _⟩ | ⟨hpq, _⟩ | ⟨hpq, _⟩ | ⟨hnc, hpx⟩ | ⟨hnc, hnpx, hnqx⟩
      · exact Or.inl hort
      · exact False.elim (hno_sub hpq h2)
      · exact False.elim (hno_sub hpq h2)
      · exact False.elim (hno_sub hpq h2)
      · rcases h2 with hort | ⟨hqp, _⟩ | ⟨hqp, _⟩ | ⟨hqp, _⟩ | ⟨_, hqx⟩ | ⟨_, _, hnpx⟩
        · exact False.elim (htri.2.2.1 ⟨hort.symm, hnc⟩)
        · exact False.elim (htri.2.2.2 ⟨Or.inr hqp, hnc⟩)
        · exact False.elim (htri.2.2.2 ⟨Or.inr hqp, hnc⟩)
        · exact False.elim (htri.2.2.2 ⟨Or.inr hqp, hnc⟩)
        · exact False.elim (hnc (ConfigurationStructure.compatible_of_union_mem
            ((ConfigurationStructure.isBoundedUnionClosed_iff.mp hbdd)
              p'.1.1 p'.1.2 q'.1.1 q'.1.2 x hx (Set.union_subset hpx hqx))))
        · exact False.elim (hnpx hpx)
      · exact Or.inr ⟨hnc, hnpx, hnqx⟩
    · rcases hsym with hort | ⟨hnc, hnpx, hnqx⟩
      · exact ⟨Or.inl hort, Or.inl hort.symm⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hnc, hnpx, hnqx⟩)))),
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨fun hc => hnc hc.symm, hnqx, hnpx⟩))))⟩

end EffectsOfResiduation

/-! ### Worked four-event configuration structures and residuation maps -/

section FourEventExamples

/-- Four-element event alphabet `{a, b, c, d}` used in the worked residuation examples. -/
inductive FourEvent : Type | a | b | c | d deriving DecidableEq

/-- Finite enumeration of `FourEvent`. -/
instance : Fintype FourEvent where
  elems := {.a, .b, .c, .d}
  complete e := by cases e <;> simp

/-- Countability of `FourEvent`. -/
instance : Countable FourEvent := Finite.to_countable

private theorem mem_fourEvent_set_iff (s t : Set FourEvent) :
    s = t ↔ (.a ∈ s ↔ .a ∈ t) ∧ (.b ∈ s ↔ .b ∈ t) ∧
      (.c ∈ s ↔ .c ∈ t) ∧ (.d ∈ s ↔ .d ∈ t) := by
  refine ⟨by rintro rfl; simp, fun ⟨ha, hb, hc, hd⟩ => ?_⟩
  ext e; cases e; exacts [ha, hb, hc, hd]

private theorem forall_fourEvent {P : FourEvent → Prop} :
    (∀ e : FourEvent, P e) ↔ P .a ∧ P .b ∧ P .c ∧ P .d :=
  ⟨fun h => ⟨h .a, h .b, h .c, h .d⟩, fun ⟨ha, hb, hc, hd⟩ e => by cases e; exacts [ha, hb, hc, hd]⟩

private theorem fourConf_eq_of_bool (C₁ C₂ : ConfigurationStructure FourEvent)
    (h : ∀ b₁ b₂ b₃ b₄ : Bool,
      ({e : FourEvent | FourEvent.casesOn e (b₁ = true) (b₂ = true) (b₃ = true) (b₄ = true)} ∈ C₁ ↔
        {e : FourEvent | FourEvent.casesOn e (b₁ = true) (b₂ = true)
          (b₃ = true) (b₄ = true)} ∈ C₂)) : C₁ = C₂ := by
  classical
  rw [ConfigurationStructure.ext_iff_mem]; intro s
  have hs : s = {e : FourEvent | FourEvent.casesOn e
      (decide (.a ∈ s) = true) (decide (.b ∈ s) = true)
      (decide (.c ∈ s) = true) (decide (.d ∈ s) = true)} := by
    ext e; cases e <;> simp
  rw [hs]; exact h _ _ _ _

private def recES : EventStructure FourEvent where
  causality := {pq | pq.1 = pq.2 ∨ (pq.1 = .b ∧ pq.2 = .c) ∨
    (pq.1 = .b ∧ pq.2 = .d) ∨ (pq.1 = .c ∧ pq.2 = .d)}
  conflict := {pq | (pq.1 = .a ∧ (pq.2 = .c ∨ pq.2 = .d)) ∨
    ((pq.1 = .c ∨ pq.1 = .d) ∧ pq.2 = .a)}

private theorem isPrimeEventStructure_recES : recES.IsPrimeEventStructure := by
  rw [EventStructure.isPrimeEventStructure_def]
  refine ⟨fun e => (recES.causes_iff e e).mpr (Or.inl rfl),
    fun e₁ e₂ => ?_, fun e₁ e₂ e₃ => ?_, fun e => ?_, fun e₁ e₂ => ?_, fun e₁ e₂ e₃ => ?_⟩
  · cases e₁ <;> cases e₂ <;> simp [EventStructure.causes_iff, recES]
  · cases e₁ <;> cases e₂ <;> cases e₃ <;> simp [EventStructure.causes_iff, recES]
  · cases e <;> simp [EventStructure.conflicts_iff, recES]
  · cases e₁ <;> cases e₂ <;> simp [EventStructure.conflicts_iff, recES]
  · cases e₁ <;> cases e₂ <;> cases e₃ <;>
      simp [EventStructure.conflicts_iff, EventStructure.causes_iff, recES]

/-- Four-event configuration structure `{∅, {a}, {b}, {a, b}, {b, c}, {b, c, d}}` illustrating
symmetric residuation of complete primes. -/
def recConf : ConfigurationStructure FourEvent :=
  ⟨{∅, {.a}, {.b}, {.a, .b}, {.b, .c}, {.b, .c, .d}}⟩

theorem recConf_def :
    recConf = ⟨{∅, {.a}, {.b}, {.a, .b}, {.b, .c}, {.b, .c, .d}}⟩ := rfl

@[simp] theorem mem_recConf_iff {s : Set FourEvent} :
    s ∈ recConf ↔ s ∈ ({∅, {.a}, {.b}, {.a, .b}, {.b, .c}, {.b, .c, .d}} : Set (Set FourEvent)) :=
  Iff.rfl

/-- Symmetric residual `{b, c} ⊙ recConf = {∅, {d}, {c}, {a, c}, {b, c}, {a, b, c}}`. -/
def recConfAfterBC : ConfigurationStructure FourEvent :=
  ⟨{∅, {.d}, {.c}, {.a, .c}, {.b, .c}, {.a, .b, .c}}⟩

theorem recConfAfterBC_def :
    recConfAfterBC = ⟨{∅, {.d}, {.c}, {.a, .c}, {.b, .c}, {.a, .b, .c}}⟩ := rfl

@[simp] theorem mem_recConfAfterBC_iff {s : Set FourEvent} :
    s ∈ recConfAfterBC ↔
      s ∈ ({∅, {.d}, {.c}, {.a, .c}, {.b, .c}, {.a, .b, .c}} : Set (Set FourEvent)) := Iff.rfl

private theorem configOfES_recES : configOfES recES = recConf := by
  apply fourConf_eq_of_bool; intro b₁ b₂ b₃ b₄
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
    simp [mem_configOfES_iff, EventStructure.mem_configs_iff, forall_fourEvent,
      EventStructure.conflicts_iff, EventStructure.causes_iff, recES, mem_fourEvent_set_iff]

/-- `recConf` is domain-stable (and stable). -/
theorem isDomainStable_recConf : recConf.IsDomainStable :=
  configOfES_recES ▸ isDomainStable_configOfES_of_finite isPrimeEventStructure_recES

theorem isStable_recConf : recConf.IsStable := isDomainStable_recConf.isStable

theorem bc_mem_recConf : ({.b, .c} : Set FourEvent) ∈ recConf := by simp

/-- Computation of `{b, c} ⊙ recConf = recConfAfterBC`. -/
theorem symmResiduation_bc_recConf : symmResiduation {.b, .c} recConf = recConfAfterBC := by
  apply fourConf_eq_of_bool; intro b₁ b₂ b₃ b₄
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
    simp [mem_symmResiduation_iff, mem_recConf_iff, mem_recConfAfterBC_iff,
      mem_fourEvent_set_iff, Set.mem_symmDiff]

/-- Complete prime `{a}` of `recConf`. -/
def recPrimeA : CompletePrimes recConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_recConf {.a} (by simp) .a (by simp)
    (by rintro z (rfl | rfl | rfl | rfl | rfl | rfl) ha e he; all_goals (cases e <;> simp_all))

/-- Complete prime `{b}` of `recConf`. -/
def recPrimeB : CompletePrimes recConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_recConf {.b} (by simp) .b (by simp)
    (by rintro z (rfl | rfl | rfl | rfl | rfl | rfl) hb e he; all_goals (cases e <;> simp_all))

/-- Complete prime `{b, c}` of `recConf`. -/
def recPrimeBC : CompletePrimes recConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_recConf {.b, .c} (by simp) .c (by simp)
    (by rintro z (rfl | rfl | rfl | rfl | rfl | rfl) hc e he; all_goals (cases e <;> simp_all))

/-- Complete prime `{b, c, d}` of `recConf`. -/
def recPrimeBCD : CompletePrimes recConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_recConf {.b, .c, .d} (by simp) .d (by simp)
    (by rintro z (rfl | rfl | rfl | rfl | rfl | rfl) hd e he; all_goals (cases e <;> simp_all))

@[simp] theorem recPrimeA_coe : recPrimeA.1.1 = {.a} := rfl
@[simp] theorem recPrimeB_coe : recPrimeB.1.1 = {.b} := rfl
@[simp] theorem recPrimeBC_coe : recPrimeBC.1.1 = {.b, .c} := rfl
@[simp] theorem recPrimeBCD_coe : recPrimeBCD.1.1 = {.b, .c, .d} := rfl

private theorem resMapEquiv_eval_eq {C C' : ConfigurationStructure FourEvent}
    (hC : C.IsDomainStable) {x : Set FourEvent} (hx : x ∈ C) (hCe : symmResiduation x C = C')
    (p : CompletePrimes C.configs) (q₀ : Set FourEvent) (hq₀ : q₀ ∈ C')
    (hqp : primeDeriv hC p ∈ q₀) (hmin : ∀ z ∈ C', primeDeriv hC p ∈ z → q₀ ⊆ z) :
    (resMapEquiv hC hx (Set.toFinite x) p).1.1 = q₀ := by
  let hC' := hC.symmResiduation hx (Set.toFinite x)
  have hq₀' : q₀ ∈ symmResiduation x C := hCe.symm ▸ hq₀
  have hmin' : ∀ z ∈ symmResiduation x C, primeDeriv hC p ∈ z → q₀ ⊆ z :=
    fun z hz => hmin z (hCe ▸ hz)
  let q := mkCompletePrimeOfLeast hC' q₀ hq₀' (primeDeriv hC p) hqp hmin'
  have heq : resMapEquiv hC hx (Set.toFinite x) p = q :=
    resMapEquiv_eq_iff.mpr (primeDeriv_mkCompletePrimeOfLeast hC' q₀ hq₀' _ hqp hmin').symm
  exact congrArg (fun r => r.1.1) heq

/-- Under `σ_{{b, c}}` on `recConf`, `{a} ↦ {a, c}` (conflict-to-cause). -/
theorem resMapEquiv_recConf_a :
    (resMapEquiv isDomainStable_recConf bc_mem_recConf (Set.toFinite _) recPrimeA).1.1 =
      {.a, .c} := by
  refine resMapEquiv_eval_eq isDomainStable_recConf bc_mem_recConf symmResiduation_bc_recConf
    recPrimeA {.a, .c} (by simp) (by simp [recPrimeA]) ?_
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) h e he <;> simp [recPrimeA] at h <;>
    (cases e <;> simp_all)

/-- Under `σ_{{b, c}}` on `recConf`, `{b} ↦ {b, c}` (causal reversal with `{b, c}`). -/
theorem resMapEquiv_recConf_b :
    (resMapEquiv isDomainStable_recConf bc_mem_recConf (Set.toFinite _) recPrimeB).1.1 =
      {.b, .c} := by
  refine resMapEquiv_eval_eq isDomainStable_recConf bc_mem_recConf symmResiduation_bc_recConf
    recPrimeB {.b, .c} (by simp) (by simp [recPrimeB]) ?_
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) h e he <;> simp [recPrimeB] at h <;>
    (cases e <;> simp_all)

/-- Under `σ_{{b, c}}` on `recConf`, `{b, c} ↦ {c}` (causal reversal with `{b}`). -/
theorem resMapEquiv_recConf_bc :
    (resMapEquiv isDomainStable_recConf bc_mem_recConf (Set.toFinite _) recPrimeBC).1.1 =
      {.c} := by
  refine resMapEquiv_eval_eq isDomainStable_recConf bc_mem_recConf symmResiduation_bc_recConf
    recPrimeBC {.c} (by simp) (by simp [recPrimeBC]) ?_
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) h e he <;> simp [recPrimeBC] at h <;>
    (cases e <;> simp_all)

/-- Under `σ_{{b, c}}` on `recConf`, `{b, c, d} ↦ {d}` (cause-to-conflict across `{b, c}`). -/
theorem resMapEquiv_recConf_bcd :
    (resMapEquiv isDomainStable_recConf bc_mem_recConf (Set.toFinite _) recPrimeBCD).1.1 =
      {.d} := by
  refine resMapEquiv_eval_eq isDomainStable_recConf bc_mem_recConf symmResiduation_bc_recConf
    recPrimeBCD {.d} (by simp) (by simp [recPrimeBCD]) ?_
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) h e he <;> simp [recPrimeBCD] at h
  cases e <;> simp_all

private def conflictToCauseES : EventStructure FourEvent where
  causality := {pq | pq.1 = pq.2 ∨ (pq.1 = .a ∧ pq.2 = .c) ∨ (pq.1 = .b ∧ pq.2 = .d)}
  conflict := {pq | (pq.1 = .a ∧ pq.2 = .d) ∨ (pq.1 = .d ∧ pq.2 = .a) ∨
    (pq.1 = .b ∧ pq.2 = .c) ∨ (pq.1 = .c ∧ pq.2 = .b) ∨
    (pq.1 = .c ∧ pq.2 = .d) ∨ (pq.1 = .d ∧ pq.2 = .c)}

private theorem isPrimeEventStructure_conflictToCauseES :
    conflictToCauseES.IsPrimeEventStructure := by
  rw [EventStructure.isPrimeEventStructure_def]
  refine ⟨fun e => (conflictToCauseES.causes_iff e e).mpr (Or.inl rfl),
    fun e₁ e₂ => ?_, fun e₁ e₂ e₃ => ?_, fun e => ?_, fun e₁ e₂ => ?_, fun e₁ e₂ e₃ => ?_⟩
  · cases e₁ <;> cases e₂ <;> simp [EventStructure.causes_iff, conflictToCauseES]
  · cases e₁ <;> cases e₂ <;> cases e₃ <;> simp [EventStructure.causes_iff, conflictToCauseES]
  · cases e <;> simp [EventStructure.conflicts_iff, conflictToCauseES]
  · cases e₁ <;> cases e₂ <;> simp [EventStructure.conflicts_iff, conflictToCauseES]
  · cases e₁ <;> cases e₂ <;> cases e₃ <;>
      simp [EventStructure.conflicts_iff, EventStructure.causes_iff, conflictToCauseES]

/-- Four-event configuration structure `{∅, {a}, {b}, {a, b}, {a, c}, {b, d}}` illustrating
conflict-to-cause transformation under symmetric residuation by `{a, c}`. -/
def conflictToCauseConf : ConfigurationStructure FourEvent :=
  ⟨{∅, {.a}, {.b}, {.a, .b}, {.a, .c}, {.b, .d}}⟩

theorem conflictToCauseConf_def :
    conflictToCauseConf = ⟨{∅, {.a}, {.b}, {.a, .b}, {.a, .c}, {.b, .d}}⟩ := rfl

@[simp] theorem mem_conflictToCauseConf_iff {s : Set FourEvent} :
    s ∈ conflictToCauseConf ↔
      s ∈ ({∅, {.a}, {.b}, {.a, .b}, {.a, .c}, {.b, .d}} : Set (Set FourEvent)) := Iff.rfl

/-- Symmetric residual `{a, c} ⊙ conflictToCauseConf =
{∅, {c}, {b, c}, {a, c}, {a, b, c}, {a, b, c, d}}`. -/
def conflictToCauseAfterAC : ConfigurationStructure FourEvent :=
  ⟨{∅, {.c}, {.b, .c}, {.a, .c}, {.a, .b, .c}, {.a, .b, .c, .d}}⟩

theorem conflictToCauseAfterAC_def :
    conflictToCauseAfterAC = ⟨{∅, {.c}, {.b, .c}, {.a, .c}, {.a, .b, .c}, {.a, .b, .c, .d}}⟩ := rfl

@[simp] theorem mem_conflictToCauseAfterAC_iff {s : Set FourEvent} :
    s ∈ conflictToCauseAfterAC ↔
      s ∈ ({∅, {.c}, {.b, .c}, {.a, .c}, {.a, .b, .c}, {.a, .b, .c, .d}} : Set (Set FourEvent)) :=
  Iff.rfl

private theorem configOfES_conflictToCauseES :
    configOfES conflictToCauseES = conflictToCauseConf := by
  apply fourConf_eq_of_bool; intro b₁ b₂ b₃ b₄
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
    simp [mem_configOfES_iff, EventStructure.mem_configs_iff, forall_fourEvent,
      EventStructure.conflicts_iff, EventStructure.causes_iff, conflictToCauseES,
      mem_fourEvent_set_iff]

/-- `conflictToCauseConf` is domain-stable (and stable). -/
theorem isDomainStable_conflictToCauseConf : conflictToCauseConf.IsDomainStable :=
  configOfES_conflictToCauseES ▸ isDomainStable_configOfES_of_finite
    isPrimeEventStructure_conflictToCauseES

theorem isStable_conflictToCauseConf : conflictToCauseConf.IsStable :=
  isDomainStable_conflictToCauseConf.isStable

theorem ac_mem_conflictToCauseConf : ({.a, .c} : Set FourEvent) ∈ conflictToCauseConf := by simp

/-- Computation of `{a, c} ⊙ conflictToCauseConf = conflictToCauseAfterAC`. -/
theorem symmResiduation_ac_conflictToCauseConf :
    symmResiduation {.a, .c} conflictToCauseConf = conflictToCauseAfterAC := by
  apply fourConf_eq_of_bool; intro b₁ b₂ b₃ b₄
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;>
    simp [mem_symmResiduation_iff, mem_conflictToCauseConf_iff, mem_conflictToCauseAfterAC_iff,
      mem_fourEvent_set_iff, Set.mem_symmDiff]

/-- Complete prime `{a}` of `conflictToCauseConf`. -/
def ctcPrimeA : CompletePrimes conflictToCauseConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_conflictToCauseConf {.a} (by simp) .a (by simp)
    (by rintro z (rfl | rfl | rfl | rfl | rfl | rfl) ha e he; all_goals (cases e <;> simp_all))

/-- Complete prime `{b}` of `conflictToCauseConf`. -/
def ctcPrimeB : CompletePrimes conflictToCauseConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_conflictToCauseConf {.b} (by simp) .b (by simp)
    (by rintro z (rfl | rfl | rfl | rfl | rfl | rfl) hb e he; all_goals (cases e <;> simp_all))

/-- Complete prime `{a, c}` of `conflictToCauseConf`. -/
def ctcPrimeAC : CompletePrimes conflictToCauseConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_conflictToCauseConf {.a, .c} (by simp) .c (by simp)
    (by rintro z (rfl | rfl | rfl | rfl | rfl | rfl) hc e he; all_goals (cases e <;> simp_all))

/-- Complete prime `{b, d}` of `conflictToCauseConf`. -/
def ctcPrimeBD : CompletePrimes conflictToCauseConf.configs :=
  mkCompletePrimeOfLeast isDomainStable_conflictToCauseConf {.b, .d} (by simp) .d (by simp)
    (by rintro z (rfl | rfl | rfl | rfl | rfl | rfl) hd e he; all_goals (cases e <;> simp_all))

@[simp] theorem ctcPrimeA_coe : ctcPrimeA.1.1 = {.a} := rfl
@[simp] theorem ctcPrimeB_coe : ctcPrimeB.1.1 = {.b} := rfl
@[simp] theorem ctcPrimeAC_coe : ctcPrimeAC.1.1 = {.a, .c} := rfl
@[simp] theorem ctcPrimeBD_coe : ctcPrimeBD.1.1 = {.b, .d} := rfl

/-- In `conflictToCauseConf`, `{a}` and `{b, d}` are incompatible. -/
theorem not_compatible_a_bd_conflictToCauseConf :
    ¬ conflictToCauseConf.Compatible {.a} {.b, .d} := by
  intro hcomp; rcases hcomp.exists_mem_superset with ⟨z, hz, haz, hbdz⟩
  have ha : FourEvent.a ∈ z := haz rfl; have hd : FourEvent.d ∈ z := hbdz (Or.inr rfl)
  rcases mem_conflictToCauseConf_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- Under `σ_{{a, c}}` on `conflictToCauseConf`, `{a} ↦ {a, c}` (both have derivative `a`). -/
theorem resMapEquiv_conflictToCause_a :
    (resMapEquiv isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
      (Set.toFinite _) ctcPrimeA).1.1 = {.a, .c} := by
  refine resMapEquiv_eval_eq isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
    symmResiduation_ac_conflictToCauseConf ctcPrimeA {.a, .c} (by simp) (by simp [ctcPrimeA]) ?_
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) h e he <;> simp [ctcPrimeA] at h <;>
    (cases e <;> simp_all)

/-- Under `σ_{{a, c}}` on `conflictToCauseConf`, `{a, c} ↦ {c}` (both have derivative `c`), whereas
`σ_{{a, c}}({a}) ≠ {c}`. -/
theorem resMapEquiv_conflictToCause_ac :
    (resMapEquiv isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
      (Set.toFinite _) ctcPrimeAC).1.1 = {.c} := by
  refine resMapEquiv_eval_eq isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
    symmResiduation_ac_conflictToCauseConf ctcPrimeAC {.c} (by simp) (by simp [ctcPrimeAC]) ?_
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) h e he <;> simp [ctcPrimeAC] at h <;>
    (cases e <;> simp_all)

theorem resMapEquiv_conflictToCause_a_ne_singleton_c :
    (resMapEquiv isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
      (Set.toFinite _) ctcPrimeA).1.1 ≠ {.c} := by
  rw [resMapEquiv_conflictToCause_a]; intro h
  have : FourEvent.a ∈ ({.c} : Set FourEvent) := h ▸ Or.inl rfl; simp at this

/-- Under `σ_{{a, c}}` on `conflictToCauseConf`, `{b} ↦ {b, c}` (both have derivative `b`). -/
theorem resMapEquiv_conflictToCause_b :
    (resMapEquiv isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
      (Set.toFinite _) ctcPrimeB).1.1 = {.b, .c} := by
  refine resMapEquiv_eval_eq isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
    symmResiduation_ac_conflictToCauseConf ctcPrimeB {.b, .c} (by simp) (by simp [ctcPrimeB]) ?_
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) h e he <;> simp [ctcPrimeB] at h <;>
    (cases e <;> simp_all)

/-- Under `σ_{{a, c}}` on `conflictToCauseConf`, `{b, d} ↦ {a, b, c, d}` (both have derivative
`d`). -/
theorem resMapEquiv_conflictToCause_bd :
    (resMapEquiv isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
      (Set.toFinite _) ctcPrimeBD).1.1 = {.a, .b, .c, .d} := by
  refine resMapEquiv_eval_eq isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
    symmResiduation_ac_conflictToCauseConf ctcPrimeBD {.a, .b, .c, .d} (by simp)
    (by simp [ctcPrimeBD]) ?_
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) h e he <;> simp [ctcPrimeBD] at h
  cases e <;> simp_all

/-- Verification of conflict-to-cause on `conflictToCauseConf`: `{a}` and `{b, d}` are incompatible,
`{a} ⊆ {a, c}`, and `{a, c} = σ_{{a, c}}({a}) ⊆ σ_{{a, c}}({b, d}) = {a, b, c, d}`. -/
theorem conflictToCause_effect_a_bd :
    ¬ conflictToCauseConf.Compatible ctcPrimeA.1.1 ctcPrimeBD.1.1 ∧
      ctcPrimeA.1.1 ⊆ {.a, .c} ∧
      (resMapEquiv isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
        (Set.toFinite _) ctcPrimeA).1.1 ⊆
      (resMapEquiv isDomainStable_conflictToCauseConf ac_mem_conflictToCauseConf
        (Set.toFinite _) ctcPrimeBD).1.1 := by
  refine ⟨not_compatible_a_bd_conflictToCauseConf, by simp, ?_⟩
  rw [resMapEquiv_conflictToCause_a, resMapEquiv_conflictToCause_bd]
  intro e he; rcases he with rfl | rfl <;> simp

end FourEventExamples

end Papers.arxiv_2510_06585
