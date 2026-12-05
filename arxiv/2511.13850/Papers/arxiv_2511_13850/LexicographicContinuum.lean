module

public import PaperLib.Topology.Order.LinearContinuum
public import Mathlib.Order.PiLex
public import Papers.arxiv_2511_13850.NondiscreteSpaces

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.CompleteLattice.PiLex
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.WithTopology

/-!
# Uncountable Discrete One-Point Powers and the Lexicographic Unit Cube Continuum

Lean 4 formalization with standard Lean axioms of the general uncountable discrete one-point
compactification power family and the first-countable linearly orderable nowhere-separable
continuum from Section 4.2 ("Nondiscrete spaces") of István Juhász, Jan van Mill, and Lajos
Soukup, *Condensations with extra properties* (`arXiv:2511.13850v1`,
`Condensations_4.tex`, public-domain dedication `CC0 1.0`).

## Main declarations

- `Papers.arxiv_2511_13850.not_isOpen_singleton_pi_onePoint`,
  `Papers.arxiv_2511_13850.topologicalWeight_pi_onePoint_discrete_le`,
  `Papers.arxiv_2511_13850.topologicalWeight_pi_onePoint_discrete_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_pi_onePoint_discrete`,
  `Papers.arxiv_2511_13850.sigma_nat_pi_onePoint_discrete_counterexample`,
  `Papers.arxiv_2511_13850.witness_sigma_nat_pi_onePoint_discrete_counterexample`:
  for any uncountable discrete space $\alpha$ with $\#\alpha \le \mathfrak{c}$, the countable
  infinite power $\mathbb{N} \to \mathrm{OnePoint}\,\alpha$ is compact, Hausdorff, Tychonoff,
  crowded, nowhere separable, and of weight at most $\mathfrak{c}$, so
  $\bigoplus_{n \in \mathbb{N}} (\mathbb{N} \to \mathrm{OnePoint}\,\alpha)$ condenses onto an
  infinite separable Tychonoff space of weight at most $\mathfrak{c}$ yet onto no Hausdorff Baire
  separable space, with an unconditional intended-domain witness realized by discrete $\mathbb{R}$.
- `Papers.arxiv_2511_13850.LexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexIso`,
  `Papers.arxiv_2511_13850.LexUnitIntervalCube.orderDualIso`,
  `Papers.arxiv_2511_13850.forall_exists_isLUB_lexUnitIntervalCube`:
  the lexicographic cube $[0, 1]^{\mathbb{N}}_{\mathrm{lex}}$ equipped with its lexicographic
  linear order, order-reversing coordinatewise involution, order topology, unconditional least
  upper bounds, and induced linear-continuum, compact, connected, completely normal, Tychonoff,
  and infinite instances.
- `Papers.arxiv_2511_13850.firstCountableTopology_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.instFirstCountableTopologyLexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.cardinalMk_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.topologicalWeight_lexUnitIntervalCube_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_lexUnitIntervalCube`:
  first-countability, cardinality $\mathfrak{c}$, topological weight at most $\mathfrak{c}$, and
  nowhere-separability of `Papers.arxiv_2511_13850.LexUnitIntervalCube`.
- `Papers.arxiv_2511_13850.sigma_nat_lexUnitIntervalCube_counterexample`,
  `Papers.arxiv_2511_13850.exists_firstCountable_linearOrder_continuum_counterexample`:
  negative answer via the countable topological sum of copies of the first-countable linearly
  ordered continuum `Papers.arxiv_2511_13850.LexUnitIntervalCube`.

## Source correspondence

In `Condensations_4.tex` (`arXiv:2511.13850v1`):

- Section 4.2 (`line 267`, countable infinite product of copies of the 1-point compactification of
  an arbitrary uncountable discrete space of size at most $\mathfrak{c}$):
  `Papers.arxiv_2511_13850.not_isOpen_singleton_pi_onePoint`,
  `Papers.arxiv_2511_13850.topologicalWeight_pi_onePoint_discrete_le`,
  `Papers.arxiv_2511_13850.topologicalWeight_pi_onePoint_discrete_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_pi_onePoint_discrete`,
  `Papers.arxiv_2511_13850.sigma_nat_pi_onePoint_discrete_counterexample`,
  `Papers.arxiv_2511_13850.witness_sigma_nat_pi_onePoint_discrete_counterexample`.
- Section 4.2 (`line 268`, first-countable, compact linearly orderable spaces that are nowhere
  separable, even continua):
  `Papers.arxiv_2511_13850.LexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexEquiv`,
  `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexIso`,
  `Papers.arxiv_2511_13850.LexUnitIntervalCube.orderDualIso`,
  `Papers.arxiv_2511_13850.forall_exists_isLUB_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.firstCountableTopology_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.instFirstCountableTopologyLexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.cardinalMk_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.topologicalWeight_lexUnitIntervalCube_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.not_separableSpace_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.not_secondCountableTopology_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.not_metrizableSpace_lexUnitIntervalCube`,
  `Papers.arxiv_2511_13850.sigma_nat_lexUnitIntervalCube_counterexample`,
  `Papers.arxiv_2511_13850.exists_firstCountable_linearOrder_continuum_counterexample`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_13850

open TopologicalSpace Cardinal Filter Function OrderDual Set Topology
open scoped OnePoint

/-! ### General uncountable discrete one-point compactification powers -/

section UncountableDiscreteOnePointPower

universe u v

private lemma topologicalWeight_onePoint_le_card_of_discrete (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] [Infinite α] :
    topologicalWeight (OnePoint α) ≤ #α := by
  let coeMap : α → OnePoint α := fun a ↦ (a : OnePoint α)
  let ℬ₁ : Set (Set (OnePoint α)) := Set.range fun a : α ↦ ({(a : OnePoint α)} : Set (OnePoint α))
  let ℬ₂ : Set (Set (OnePoint α)) := Set.range fun F : Finset α ↦ (coeMap '' (F : Set α))ᶜ
  have hbasis : IsTopologicalBasis (ℬ₁ ∪ ℬ₂) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro U (⟨a, rfl⟩ | ⟨F, rfl⟩)
      · rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
        exact isOpen_discrete _
      · exact (F.finite_toSet.image coeMap).isClosed.isOpen_compl
    · intro p U hpU hUopen
      cases p with
      | coe a =>
        exact ⟨{(a : OnePoint α)}, Or.inl ⟨a, rfl⟩, Set.mem_singleton _,
          Set.singleton_subset_iff.mpr hpU⟩
      | infty =>
        have hfin : (coeMap ⁻¹' U : Set α)ᶜ.Finite :=
          isCompact_iff_finite.mp ((OnePoint.isOpen_iff_of_mem hpU).mp hUopen).2
        classical
        let F : Finset α := hfin.toFinset
        refine ⟨(coeMap '' (F : Set α))ᶜ, Or.inr ⟨F, rfl⟩,
          fun ⟨a, _, ha⟩ ↦ OnePoint.coe_ne_infty a ha, fun q hq ↦ ?_⟩
        cases q with
        | infty => exact hpU
        | coe a => by_contra haU; exact hq ⟨a, hfin.mem_toFinset.mpr haU, rfl⟩
  calc
    topologicalWeight (OnePoint α) ≤ #(ℬ₁ ∪ ℬ₂ : Set (Set (OnePoint α))) :=
      topologicalWeight_le_card_of_isTopologicalBasis hbasis
    _ ≤ #ℬ₁ + #ℬ₂ := Cardinal.mk_union_le _ _
    _ ≤ #α + #(Finset α) := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ = #α + #α := by rw [Cardinal.mk_finset_of_infinite α]
    _ = #α := Cardinal.add_eq_self (Cardinal.aleph0_le_mk α)

private lemma topologicalWeight_pi_nat_le_max_aleph0 (X : Type u) [TopologicalSpace X] :
    topologicalWeight (ℕ → X) ≤ max Cardinal.aleph0 (topologicalWeight X) := by
  obtain ⟨B, hB_basis, hB_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  have hbasis : IsTopologicalBasis (Set.range (listNatPiCylinder (X := X) (B := B))) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨l, rfl⟩
      induction l with
      | nil => rw [listNatPiCylinder_nil]; exact isOpen_univ
      | cons p l ih =>
        rw [listNatPiCylinder_cons]
        exact ((hB_basis.isOpen p.2.2).preimage (continuous_apply p.1)).inter ih
    · intro g W hgW hWo
      obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hWo g hgW
      choose b hbB hgb hbsub using fun i : I ↦
        hB_basis.exists_subset_of_mem_open (hU i.1 i.2).2 (hU i.1 i.2).1
      let l : List (ℕ × ↥B) := I.attach.toList.map fun i ↦ (i.1, ⟨b i, hbB i⟩)
      refine ⟨listNatPiCylinder l, Set.mem_range_self l, ?_, ?_⟩
      · intro p hp
        rcases List.mem_map.mp hp with ⟨i, -, rfl⟩
        exact hgb i
      · intro h hh
        refine hsub fun i hiI ↦ ?_
        let iSub : I := ⟨i, Finset.mem_coe.mp hiI⟩
        have hmem_l : (i, (⟨b iSub, hbB iSub⟩ : ↥B)) ∈ l :=
          List.mem_map.mpr ⟨iSub, Finset.mem_toList.mpr (Finset.mem_attach I iSub), rfl⟩
        exact hbsub iSub (hh _ hmem_l)
  have hle₁ : topologicalWeight (ℕ → X) ≤ #(List (ℕ × ↥B)) :=
    (topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans Cardinal.mk_range_le
  have hle₂ : #(List (ℕ × ↥B)) ≤ max Cardinal.aleph0 #(ℕ × ↥B) :=
    Cardinal.mk_list_le_max (ℕ × ↥B)
  have hprod : #(ℕ × ↥B) ≤ max Cardinal.aleph0 #↥B := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    calc
      Cardinal.aleph0 * #↥B ≤ Cardinal.aleph0 * max Cardinal.aleph0 #↥B :=
        mul_le_mul' le_rfl (le_max_right Cardinal.aleph0 #↥B)
      _ = max Cardinal.aleph0 #↥B :=
        Cardinal.mul_eq_right (le_max_left Cardinal.aleph0 #↥B) (le_max_left Cardinal.aleph0 #↥B)
          Cardinal.aleph0_pos.ne'
  rw [← hB_card]
  exact hle₁.trans (hle₂.trans (max_le (le_max_left Cardinal.aleph0 #↥B) hprod))

/-- For any nonempty topological space `α`, the countable infinite product `ℕ → OnePoint α` has no
isolated points. -/
theorem not_isOpen_singleton_pi_onePoint (α : Type u) [TopologicalSpace α] [Nonempty α]
    (x : ℕ → OnePoint α) : ¬ IsOpen ({x} : Set (ℕ → OnePoint α)) := by
  intro hopen
  obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hopen x rfl
  let m : ℕ := I.sup id + 1
  have hm : m ∉ I := fun hmI ↦ Nat.not_succ_le_self (I.sup id) (Finset.le_sup (f := id) hmI)
  have hne : ∃ y : OnePoint α, y ≠ x m := by
    let a : α := Classical.arbitrary α
    rcases eq_or_ne (x m) ∞ with hx | hx
    · exact ⟨(a : OnePoint α), by rw [hx]; exact OnePoint.coe_ne_infty a⟩
    · exact ⟨∞, hx.symm⟩
  obtain ⟨y, hy⟩ := hne
  classical
  let g : ℕ → OnePoint α := Function.update x m y
  have hg_mem : g ∈ {z : ℕ → OnePoint α | ∀ i ∈ I, z i ∈ U i} := by
    intro i hiI
    have him : i ≠ m := fun heq ↦ hm (heq ▸ hiI)
    change Function.update x m y i ∈ U i
    rw [Function.update_of_ne him]
    exact (hU i hiI).2
  have hgx : g = x := Set.mem_singleton_iff.mp (hsub hg_mem)
  have hgx_m := congrFun hgx m
  exact hy (by simpa [g] using hgx_m)

/-- For any infinite discrete space `α`, the countable infinite power `ℕ → OnePoint α` has
topological weight at most `#α`. -/
theorem topologicalWeight_pi_onePoint_discrete_le (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] [Infinite α] :
    topologicalWeight (ℕ → OnePoint α) ≤ #α :=
  (topologicalWeight_pi_nat_le_max_aleph0 (OnePoint α)).trans
    (max_le (Cardinal.aleph0_le_mk α) (topologicalWeight_onePoint_le_card_of_discrete α))

/-- For any infinite discrete space `α` of cardinality at most $\mathfrak{c}$, the countable
infinite power `ℕ → OnePoint α` has topological weight at most $\mathfrak{c}$. -/
theorem topologicalWeight_pi_onePoint_discrete_le_continuum (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] [Infinite α] (hcard : #α ≤ (𝔠 : Cardinal.{u})) :
    topologicalWeight (ℕ → OnePoint α) ≤ (𝔠 : Cardinal.{u}) :=
  (topologicalWeight_pi_onePoint_discrete_le α).trans hcard

/-- For any uncountable discrete space `α`, the countable infinite power `ℕ → OnePoint α` of its
one-point compactification is nowhere separable. -/
theorem isNowhereSeparable_pi_onePoint_discrete (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] [Uncountable α] :
    IsNowhereSeparable (ℕ → OnePoint α) := by
  rw [isNowhereSeparable_iff]
  intro U hUo ⟨g₀, hg₀⟩ hsepU
  obtain ⟨I, V, hV, hsub⟩ := isOpen_pi_iff.mp hUo g₀ hg₀
  let m : ℕ := I.sup id + 1
  have hm : m ∉ I := fun hmI ↦ Nat.not_succ_le_self (I.sup id) (Finset.le_sup (f := id) hmI)
  let proj : U → OnePoint α := fun u ↦ u.1 m
  have hproj_cont : Continuous proj := (continuous_apply m).comp continuous_subtype_val
  have hproj_surj : Function.Surjective proj := fun y ↦ by
    classical
    have hyU : Function.update g₀ m y ∈ U := by
      refine hsub fun i hiI ↦ ?_
      have him : i ≠ m := fun heq ↦ hm (heq ▸ hiI)
      simpa [him] using (hV i hiI).2
    exact ⟨⟨Function.update g₀ m y, hyU⟩, by simp [proj]⟩
  have hsep_factor : SeparableSpace (OnePoint α) := hproj_surj.denseRange.separableSpace hproj_cont
  obtain ⟨D, hD_cnt, hD_dense⟩ := @exists_countable_dense (OnePoint α) _ hsep_factor
  have hcoe_mem : ∀ a : α, (a : OnePoint α) ∈ D := fun a ↦ by
    have hopen_a : IsOpen ({(a : OnePoint α)} : Set (OnePoint α)) := by
      rw [OnePoint.isOpen_iff_of_notMem (by simp [OnePoint.infty_ne_coe])]
      exact isOpen_discrete _
    obtain ⟨_, hya, hyD⟩ :=
      hD_dense.inter_open_nonempty {(a : OnePoint α)} hopen_a (Set.singleton_nonempty _)
    rwa [← Set.mem_singleton_iff.mp hya]
  let φ : α → D := fun a ↦ ⟨(a : OnePoint α), hcoe_mem a⟩
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ OnePoint.coe_injective (congrArg Subtype.val h)
  have hle : #α ≤ Cardinal.aleph0.{u} :=
    (Cardinal.mk_le_of_injective hφ_inj).trans (Cardinal.le_aleph0_iff_set_countable.mpr hD_cnt)
  exact not_lt_of_ge hle (Cardinal.aleph0_lt_mk)

/-- For any uncountable discrete space `α` of cardinality at most $\mathfrak{c}$, the countable
infinite power `ℕ → OnePoint α` is compact, Hausdorff, Tychonoff, crowded, nowhere separable, and
of weight at most $\mathfrak{c}$, and its countable topological sum `Σ _ : ℕ, (ℕ → OnePoint α)` is
an infinite locally compact Tychonoff space that condenses onto an infinite separable Tychonoff
space of weight at most $\max(\aleph_0, w(\mathbb{N} \to \mathrm{OnePoint}\,\alpha)) \le
\mathfrak{c}$ yet condenses onto no Hausdorff Baire separable space. -/
theorem sigma_nat_pi_onePoint_discrete_counterexample (α : Type u) [TopologicalSpace α]
    [DiscreteTopology α] [Uncountable α] (hcard : #α ≤ (𝔠 : Cardinal.{u})) :
    CompactSpace (ℕ → OnePoint α) ∧
      T2Space (ℕ → OnePoint α) ∧
      T35Space (ℕ → OnePoint α) ∧
      (∀ x : ℕ → OnePoint α, ¬ IsOpen ({x} : Set (ℕ → OnePoint α))) ∧
      topologicalWeight (ℕ → OnePoint α) ≤ (𝔠 : Cardinal.{u}) ∧
      IsNowhereSeparable (ℕ → OnePoint α) ∧
      LocallyCompactSpace (Σ _ : ℕ, (ℕ → OnePoint α)) ∧
      T35Space (Σ _ : ℕ, (ℕ → OnePoint α)) ∧
      Infinite (Σ _ : ℕ, (ℕ → OnePoint α)) ∧
      (∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, (ℕ → OnePoint α)) Y ∧
          topologicalWeight Y ≤ max Cardinal.aleph0 (topologicalWeight (ℕ → OnePoint α)) ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{u})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, (ℕ → OnePoint α)) Z) := by
  have hw : topologicalWeight (ℕ → OnePoint α) ≤ (𝔠 : Cardinal.{u}) :=
    topologicalWeight_pi_onePoint_discrete_le_continuum α hcard
  have hnowhere : IsNowhereSeparable (ℕ → OnePoint α) :=
    isNowhereSeparable_pi_onePoint_discrete α
  obtain ⟨hLC, hT35, hInf, hex, hno⟩ :=
    sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable.{u, v}
      (ℕ → OnePoint α) hw hnowhere
  exact ⟨inferInstance, inferInstance, inferInstance,
    not_isOpen_singleton_pi_onePoint α, hw, hnowhere, hLC, hT35, hInf, hex, hno⟩

/-- Unconditional intended-domain non-vacuity witness for
`Papers.arxiv_2511_13850.sigma_nat_pi_onePoint_discrete_counterexample`, realized by `ℝ` equipped
with the discrete topology (cardinality $\mathfrak{c} > \aleph_0$). -/
theorem witness_sigma_nat_pi_onePoint_discrete_counterexample :
    ∃ (α : Type) (_ : TopologicalSpace α),
      DiscreteTopology α ∧
      Uncountable α ∧
      Cardinal.aleph0 < #α ∧
      #α ≤ (𝔠 : Cardinal.{0}) ∧
      LocallyCompactSpace (Σ _ : ℕ, (ℕ → OnePoint α)) ∧
      T2Space (Σ _ : ℕ, (ℕ → OnePoint α)) ∧
      T35Space (Σ _ : ℕ, (ℕ → OnePoint α)) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y),
        CondensesOnto (Σ _ : ℕ, (ℕ → OnePoint α)) Y) ∧
      (¬ ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y)
        (_ : SeparableSpace Y), CondensesOnto (Σ _ : ℕ, (ℕ → OnePoint α)) Y) := by
  let α : Type := WithTopology ℝ ⊥
  have hcard_eq : #α = (𝔠 : Cardinal.{0}) :=
    (Cardinal.mk_congr (WithTopology.equiv ℝ ⊥)).trans Cardinal.mk_real
  have hgt : Cardinal.aleph0 < #α := hcard_eq ▸ Cardinal.aleph0_lt_continuum
  have hunc : Uncountable α := Cardinal.aleph0_lt_mk_iff.mp hgt
  have hle : #α ≤ (𝔠 : Cardinal.{0}) := hcard_eq.le
  obtain ⟨-, -, -, -, -, -, hLC, hT35, -, ⟨Y, tY, hT35Y, hsepY, -, hcond, -, -⟩, hno⟩ :=
    sigma_nat_pi_onePoint_discrete_counterexample.{0, 0} α hle
  refine ⟨α, inferInstance, inferInstance, hunc, hgt, hle, hLC, inferInstance, hT35,
    ⟨Y, tY, hT35Y, hsepY, hcond⟩, ?_⟩
  rintro ⟨Z, tZ, hCompZ, hT2Z, hSepZ, hcondZ⟩
  have _ : BaireSpace Z := BaireSpace.of_t2Space_locallyCompactSpace
  exact hno Z hcondZ

end UncountableDiscreteOnePointPower

/-! ### The lexicographic unit cube continuum `[0, 1]^ℕ_lex` -/

/-- The *lexicographic unit cube* $[0, 1]^{\mathbb{N}}_{\mathrm{lex}}$, whose points are sequences
`coords : ℕ → unitInterval` ordered lexicographically (`Pi.Lex`) and equipped with the induced
order topology. -/
@[ext]
structure LexUnitIntervalCube : Type where
  /-- Coordinate sequence in `[0, 1]^ℕ`. -/
  coords : ℕ → unitInterval

namespace LexUnitIntervalCube

/-- Canonical equivalence between `Papers.arxiv_2511_13850.LexUnitIntervalCube` and
`Lex (ℕ → unitInterval)`. -/
@[expose] def toPiLexEquiv : LexUnitIntervalCube ≃ Lex (ℕ → unitInterval) where
  toFun x := toLex x.coords
  invFun x := ⟨ofLex x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexEquiv`. -/
lemma toPiLexEquiv_def :
    toPiLexEquiv =
      ⟨fun x ↦ toLex x.coords, fun x ↦ ⟨ofLex x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  rfl

/-- Forward evaluation of `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexEquiv`. -/
@[simp, grind =]
theorem toPiLexEquiv_apply (x : LexUnitIntervalCube) :
    toPiLexEquiv x = toLex x.coords :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexEquiv`. -/
@[simp, grind =]
theorem toPiLexEquiv_symm_apply (x : Lex (ℕ → unitInterval)) :
    toPiLexEquiv.symm x = ⟨ofLex x⟩ :=
  rfl

end LexUnitIntervalCube

/-- Lexicographic linear order on `Papers.arxiv_2511_13850.LexUnitIntervalCube` pulled back from
`Lex (ℕ → unitInterval)`. -/
noncomputable instance instLinearOrderLexUnitIntervalCube : LinearOrder LexUnitIntervalCube :=
  LinearOrder.lift' LexUnitIntervalCube.toPiLexEquiv LexUnitIntervalCube.toPiLexEquiv.injective

namespace LexUnitIntervalCube

/-- Canonical order isomorphism between `Papers.arxiv_2511_13850.LexUnitIntervalCube` and
`Lex (ℕ → unitInterval)`. -/
@[expose] noncomputable def toPiLexIso : LexUnitIntervalCube ≃o Lex (ℕ → unitInterval) where
  toEquiv := toPiLexEquiv
  map_rel_iff' := Iff.rfl

/-- Definitional unfolding of `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexIso`. -/
lemma toPiLexIso_def :
    toPiLexIso = { toEquiv := toPiLexEquiv, map_rel_iff' := Iff.rfl } :=
  rfl

/-- Forward evaluation of `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexIso`. -/
@[simp, grind =]
theorem toPiLexIso_apply (x : LexUnitIntervalCube) :
    toPiLexIso x = toLex x.coords :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2511_13850.LexUnitIntervalCube.toPiLexIso`. -/
@[simp, grind =]
theorem toPiLexIso_symm_apply (x : Lex (ℕ → unitInterval)) :
    toPiLexIso.symm x = ⟨ofLex x⟩ :=
  rfl

/-- Coordinate characterization of strict lexicographic inequality `<` on
`Papers.arxiv_2511_13850.LexUnitIntervalCube`. -/
theorem lt_iff {x y : LexUnitIntervalCube} :
    x < y ↔ ∃ n : ℕ, (∀ k < n, x.coords k = y.coords k) ∧ x.coords n < y.coords n :=
  Iff.rfl

/-- Coordinate characterization of non-strict lexicographic inequality `≤` on
`Papers.arxiv_2511_13850.LexUnitIntervalCube`. -/
theorem le_iff {x y : LexUnitIntervalCube} :
    x ≤ y ↔ x = y ∨ ∃ n : ℕ, (∀ k < n, x.coords k = y.coords k) ∧ x.coords n < y.coords n := by
  rw [le_iff_eq_or_lt, lt_iff]

end LexUnitIntervalCube

/-- Bounded order on `Papers.arxiv_2511_13850.LexUnitIntervalCube` with bottom sequence `0` and
top sequence `1`. -/
noncomputable instance instBoundedOrderLexUnitIntervalCube : BoundedOrder LexUnitIntervalCube where
  top := ⟨1⟩
  le_top _ := Pi.toLex_monotone fun _ ↦ unitInterval.le_one _
  bot := ⟨0⟩
  bot_le _ := Pi.toLex_monotone fun _ ↦ unitInterval.nonneg _

namespace LexUnitIntervalCube

/-- Definitional characterization of `⊥ : Papers.arxiv_2511_13850.LexUnitIntervalCube`. -/
theorem bot_def : (⊥ : LexUnitIntervalCube) = ⟨0⟩ := rfl

/-- Definitional characterization of `⊤ : Papers.arxiv_2511_13850.LexUnitIntervalCube`. -/
theorem top_def : (⊤ : LexUnitIntervalCube) = ⟨1⟩ := rfl

/-- Every coordinate of `⊥ : Papers.arxiv_2511_13850.LexUnitIntervalCube` is `0`. -/
@[simp, grind =]
theorem coords_bot (n : ℕ) : (⊥ : LexUnitIntervalCube).coords n = 0 := rfl

/-- Every coordinate of `⊤ : Papers.arxiv_2511_13850.LexUnitIntervalCube` is `1`. -/
@[simp, grind =]
theorem coords_top (n : ℕ) : (⊤ : LexUnitIntervalCube).coords n = 1 := rfl

end LexUnitIntervalCube

/-- Default element `⊥` on `Papers.arxiv_2511_13850.LexUnitIntervalCube`. -/
noncomputable instance instInhabitedLexUnitIntervalCube : Inhabited LexUnitIntervalCube := ⟨⊥⟩

/-- Nonemptiness of `Papers.arxiv_2511_13850.LexUnitIntervalCube`. -/
instance instNonemptyLexUnitIntervalCube : Nonempty LexUnitIntervalCube := ⟨⟨0⟩⟩

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialLexUnitIntervalCube : Nontrivial LexUnitIntervalCube :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one <| congrArg (fun x : LexUnitIntervalCube ↦ (x.coords 0 : ℝ)) h⟩⟩

/-- Order topology on `Papers.arxiv_2511_13850.LexUnitIntervalCube` induced by its lexicographic
linear order. -/
noncomputable instance instTopologicalSpaceLexUnitIntervalCube :
    TopologicalSpace LexUnitIntervalCube :=
  Preorder.topology LexUnitIntervalCube

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` carries the order topology of its lexicographic
linear order. -/
instance instOrderTopologyLexUnitIntervalCube : OrderTopology LexUnitIntervalCube := ⟨rfl⟩

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is densely ordered. -/
instance instDenselyOrderedLexUnitIntervalCube : DenselyOrdered LexUnitIntervalCube where
  dense x y hxy := by
    obtain ⟨n, hpre, hlt⟩ := LexUnitIntervalCube.lt_iff.mp hxy
    obtain ⟨c, hxc, hcy⟩ := exists_between hlt
    classical
    refine ⟨⟨Function.update x.coords n c⟩, ?_, ?_⟩
    · change toLex x.coords < toLex (Function.update x.coords n c)
      exact Pi.lt_toLex_update_self_iff.mpr hxc
    · refine LexUnitIntervalCube.lt_iff.mpr ⟨n, fun k hk ↦ ?_, ?_⟩
      · simpa [hk.ne] using hpre k hk
      · simpa using hcy

/-- Every subset of `Papers.arxiv_2511_13850.LexUnitIntervalCube` admits a least upper bound. -/
theorem forall_exists_isLUB_lexUnitIntervalCube (s : Set LexUnitIntervalCube) :
    ∃ b : LexUnitIntervalCube, IsLUB s b := by
  have : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let b : Lex (ℕ → unitInterval) := sSup (LexUnitIntervalCube.toPiLexIso '' s)
  have hb : IsLUB (LexUnitIntervalCube.toPiLexIso '' s) b := isLUB_sSup _
  refine ⟨LexUnitIntervalCube.toPiLexIso.symm b, fun x hx ↦ ?_, fun u hu ↦ ?_⟩
  · exact LexUnitIntervalCube.toPiLexIso.le_symm_apply.mpr (hb.1 ⟨x, hx, rfl⟩)
  · refine LexUnitIntervalCube.toPiLexIso.symm_apply_le.mpr (hb.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact LexUnitIntervalCube.toPiLexIso.map_rel_iff.mpr (hu hx)

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is a linear continuum
(`Order.IsLinearContinuum`). -/
instance instIsLinearContinuumLexUnitIntervalCube :
    Order.IsLinearContinuum LexUnitIntervalCube where
  denselyOrdered := inferInstance
  exists_isLUB A _ _ := forall_exists_isLUB_lexUnitIntervalCube A

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is compact by the Haar--König compactness
theorem. -/
instance instCompactSpaceLexUnitIntervalCube : CompactSpace LexUnitIntervalCube :=
  OrderTopology.compactSpace_iff_forall_exists_isLUB.mpr forall_exists_isLUB_lexUnitIntervalCube

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is preconnected. -/
instance instPreconnectedSpaceLexUnitIntervalCube : PreconnectedSpace LexUnitIntervalCube :=
  inferInstance

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is connected. -/
instance instConnectedSpaceLexUnitIntervalCube : ConnectedSpace LexUnitIntervalCube :=
  OrderTopology.connectedSpace_iff_nonempty_and_isLinearContinuum.mpr ⟨inferInstance, inferInstance⟩

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is completely normal Hausdorff (`T5Space`). -/
instance instT5SpaceLexUnitIntervalCube : T5Space LexUnitIntervalCube := inferInstance

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is Hausdorff (`T2Space`). -/
instance instT2SpaceLexUnitIntervalCube : T2Space LexUnitIntervalCube := inferInstance

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is Tychonoff (`T35Space`). -/
instance instT35SpaceLexUnitIntervalCube : T35Space LexUnitIntervalCube := inferInstance

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is infinite. -/
instance instInfiniteLexUnitIntervalCube : Infinite LexUnitIntervalCube := by
  refine Infinite.of_injective (fun n : ℕ ↦ (⟨Function.update 0 n 1⟩ : LexUnitIntervalCube)) ?_
  intro m n hmn
  by_contra hne
  have hm := congrArg (fun x : LexUnitIntervalCube ↦ (x.coords m : ℝ)) hmn
  simp [hne] at hm

namespace LexUnitIntervalCube

/-- Coordinatewise reflection `(x_n)_n ↦ (1 - x_n)_n` as an order isomorphism from
`Papers.arxiv_2511_13850.LexUnitIntervalCube` onto its order dual
`Papers.arxiv_2511_13850.LexUnitIntervalCubeᵒᵈ`. -/
@[expose] noncomputable def orderDualIso : LexUnitIntervalCube ≃o LexUnitIntervalCubeᵒᵈ where
  toFun x := toDual ⟨fun n ↦ unitInterval.symm (x.coords n)⟩
  invFun x := ⟨fun n ↦ unitInterval.symm ((ofDual x).coords n)⟩
  left_inv x := by ext n; simp
  right_inv x := ofDual.injective (by ext n; simp)
  map_rel_iff' := @fun x y ↦ by
    refine StrictAnti.le_iff_ge (f := fun z : LexUnitIntervalCube ↦
      (⟨fun n ↦ unitInterval.symm (z.coords n)⟩ : LexUnitIntervalCube)) ?_
    intro u v huv
    obtain ⟨n, hpre, hlt⟩ := lt_iff.mp huv
    refine lt_iff.mpr ⟨n, fun k hk ↦ ?_, ?_⟩
    · simp [hpre k hk]
    · change unitInterval.symm (v.coords n) < unitInterval.symm (u.coords n)
      rw [← Subtype.coe_lt_coe, unitInterval.coe_symm_eq, unitInterval.coe_symm_eq]
      exact sub_lt_sub_left (Subtype.coe_lt_coe.mpr hlt) 1

/-- Forward evaluation of `Papers.arxiv_2511_13850.LexUnitIntervalCube.orderDualIso`. -/
@[simp, grind =]
theorem orderDualIso_apply (x : LexUnitIntervalCube) :
    orderDualIso x = toDual ⟨fun n ↦ unitInterval.symm (x.coords n)⟩ :=
  rfl

/-- Inverse evaluation of `Papers.arxiv_2511_13850.LexUnitIntervalCube.orderDualIso`. -/
@[simp, grind =]
theorem orderDualIso_symm_apply (x : LexUnitIntervalCubeᵒᵈ) :
    orderDualIso.symm x = ⟨fun n ↦ unitInterval.symm ((ofDual x).coords n)⟩ :=
  rfl

private lemma exists_countable_coinitial_gt_of_lt_top {p : LexUnitIntervalCube} (hp : p < ⊤) :
    ∃ u : ℕ → LexUnitIntervalCube,
      (∀ m : ℕ, p < u m) ∧ ∀ y : LexUnitIntervalCube, p < y → ∃ m : ℕ, u m ≤ y := by
  classical
  let S : Set ℕ := {k : ℕ | p.coords k < 1}
  have hS_ne : S.Nonempty := by
    obtain ⟨n, -, hn⟩ := lt_iff.mp hp
    exact ⟨n, hn⟩
  by_cases hS_inf : S.Infinite
  · choose k hkS hmk using fun m : ℕ ↦ hS_inf.exists_gt m
    let u : ℕ → LexUnitIntervalCube := fun m ↦ ⟨Function.update p.coords (k m) 1⟩
    refine ⟨u, fun m ↦ ?_, fun y hpy ↦ ?_⟩
    · change toLex p.coords < toLex (Function.update p.coords (k m) 1)
      exact Pi.lt_toLex_update_self_iff.mpr (hkS m)
    · obtain ⟨n, hpre, hlt⟩ := lt_iff.mp hpy
      refine ⟨n, (lt_iff.mpr ⟨n, fun j hj ↦ ?_, ?_⟩).le⟩
      · have hjk : j ≠ k n := (hj.trans (hmk n)).ne
        simpa [u, hjk] using hpre j hj
      · have hnk : n ≠ k n := (hmk n).ne
        simpa [u, hnk] using hlt
  · have hS_fin : S.Finite := Set.not_infinite.mp hS_inf
    let F : Finset ℕ := hS_fin.toFinset
    have hF_ne : F.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
    let N : ℕ := F.max' hF_ne
    have hN_mem : N ∈ S := hS_fin.mem_toFinset.mp (F.max'_mem hF_ne)
    have hle_N : ∀ n : ℕ, p.coords n < 1 → n ≤ N := fun n hn ↦
      F.le_max' n (hS_fin.mem_toFinset.mpr hn)
    let x₀ : ℝ := p.coords N
    have hx₀_nonneg : 0 ≤ x₀ := (p.coords N).2.1
    have hx₀_lt_one : x₀ < 1 := Subtype.coe_lt_coe.mpr hN_mem
    let c : ℕ → unitInterval := fun m ↦
      ⟨x₀ + (1 - x₀) / ((m : ℝ) + 1), by
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hdiv_nonneg : 0 ≤ (1 - x₀) / ((m : ℝ) + 1) :=
          div_nonneg (sub_nonneg.mpr hx₀_lt_one.le) hm_pos.le
        have hdiv_le : (1 - x₀) / ((m : ℝ) + 1) ≤ 1 - x₀ :=
          div_le_self (sub_nonneg.mpr hx₀_lt_one.le) hm_ge
        exact ⟨by linarith, by linarith⟩⟩
    have hc_gt : ∀ m : ℕ, p.coords N < c m := fun m ↦ by
      rw [← Subtype.coe_lt_coe]
      change x₀ < x₀ + (1 - x₀) / ((m : ℝ) + 1)
      have hpos : 0 < (1 - x₀) / ((m : ℝ) + 1) :=
        div_pos (sub_pos.mpr hx₀_lt_one) (by positivity)
      linarith
    let u : ℕ → LexUnitIntervalCube := fun m ↦ ⟨Function.update p.coords N (c m)⟩
    refine ⟨u, fun m ↦ ?_, fun y hpy ↦ ?_⟩
    · change toLex p.coords < toLex (Function.update p.coords N (c m))
      exact Pi.lt_toLex_update_self_iff.mpr (hc_gt m)
    · obtain ⟨n, hpre, hlt⟩ := lt_iff.mp hpy
      have hn_le_N : n ≤ N := hle_N n (hlt.trans_le (unitInterval.le_one _))
      rcases hn_le_N.lt_or_eq with hn_lt | hn_eq
      · refine ⟨0, (lt_iff.mpr ⟨n, fun j hj ↦ ?_, ?_⟩).le⟩
        · have hjN : j ≠ N := (hj.trans hn_lt).ne
          simpa [u, hjN] using hpre j hj
        · simpa [u, hn_lt.ne] using hlt
      · have hy_gt : x₀ < (y.coords N : ℝ) := Subtype.coe_lt_coe.mpr (hn_eq ▸ hlt)
        have hδ_pos : 0 < (y.coords N : ℝ) - x₀ := sub_pos.mpr hy_gt
        obtain ⟨m, hm⟩ := exists_nat_gt ((1 - x₀) / ((y.coords N : ℝ) - x₀))
        have hm1 : (1 - x₀) / ((y.coords N : ℝ) - x₀) < (m : ℝ) + 1 := by linarith
        have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hdiv_lt : (1 - x₀) / ((m : ℝ) + 1) < (y.coords N : ℝ) - x₀ := by
          rw [div_lt_iff₀ hm_pos]
          have hmul := (div_lt_iff₀ hδ_pos).mp hm1
          linarith
        have hcm_lt : c m < y.coords N := by
          rw [← Subtype.coe_lt_coe]
          change x₀ + (1 - x₀) / ((m : ℝ) + 1) < (y.coords N : ℝ)
          linarith
        refine ⟨m, (lt_iff.mpr ⟨N, fun j hj ↦ ?_, ?_⟩).le⟩
        · simpa [u, hj.ne] using hpre j (hn_eq ▸ hj)
        · simpa [u] using hcm_lt

private lemma isCountablyGenerated_nhdsGE (p : LexUnitIntervalCube) :
    (𝓝[≥] p).IsCountablyGenerated := by
  rcases (le_top : p ≤ ⊤).lt_or_eq with hp | rfl
  · obtain ⟨u, hpu, hcoinit⟩ := exists_countable_coinitial_gt_of_lt_top hp
    have hbasis : (𝓝[≥] p).HasBasis (fun _ : ℕ ↦ True) (fun m ↦ Set.Ico p (u m)) := by
      refine (nhdsGE_basis_of_exists_gt ⟨⊤, hp⟩).to_hasBasis
        (fun y hpy ↦ ?_) (fun m _ ↦ ⟨u m, hpu m, Subset.rfl⟩)
      obtain ⟨m, hum⟩ := hcoinit y hpy
      exact ⟨m, trivial, Set.Ico_subset_Ico_right hum⟩
    exact hbasis.isCountablyGenerated
  · rw [Ici_top, nhdsWithin_singleton]
    exact isCountablyGenerated_pure ⊤

private lemma isCountablyGenerated_nhdsLE (p : LexUnitIntervalCube) :
    (𝓝[≤] p).IsCountablyGenerated := by
  let e : LexUnitIntervalCube ≃ₜ LexUnitIntervalCubeᵒᵈ := orderDualIso.toHomeomorph
  have h1 : 𝓝[≤] p = Filter.comap e (𝓝[≤] (e p)) := by
    rw [nhdsWithin, nhdsWithin, e.isInducing.nhds_eq_comap, Filter.comap_inf, comap_principal]
    congr 2
    ext q
    exact orderDualIso.le_iff_le.symm
  rw [h1]
  have : (𝓝[≤] (e p)).IsCountablyGenerated := isCountablyGenerated_nhdsGE (ofDual (e p))
  exact Filter.comap.isCountablyGenerated _ _

end LexUnitIntervalCube

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is first-countable: every point admits countable
left and right neighborhood bases in the lexicographic order topology. -/
theorem firstCountableTopology_lexUnitIntervalCube :
    FirstCountableTopology LexUnitIntervalCube where
  nhds_generated_countable p := by
    rw [← nhdsLE_sup_nhdsGE]
    have := LexUnitIntervalCube.isCountablyGenerated_nhdsLE p
    have := LexUnitIntervalCube.isCountablyGenerated_nhdsGE p
    infer_instance

/-- Canonical `FirstCountableTopology` instance on
`Papers.arxiv_2511_13850.LexUnitIntervalCube`. -/
instance instFirstCountableTopologyLexUnitIntervalCube :
    FirstCountableTopology LexUnitIntervalCube :=
  firstCountableTopology_lexUnitIntervalCube

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` has cardinality $\mathfrak{c}$. -/
theorem cardinalMk_lexUnitIntervalCube : #LexUnitIntervalCube = (𝔠 : Cardinal.{0}) := by
  have heq : #LexUnitIntervalCube = #(ℕ → unitInterval) :=
    Cardinal.mk_congr ⟨LexUnitIntervalCube.coords, LexUnitIntervalCube.mk,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [heq, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_unitInterval, Cardinal.mk_nat,
    Cardinal.lift_id, Cardinal.lift_id, Cardinal.continuum_power_aleph0]

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` has topological weight at most
$\mathfrak{c}$. -/
theorem topologicalWeight_lexUnitIntervalCube_le_continuum :
    topologicalWeight LexUnitIntervalCube ≤ (𝔠 : Cardinal.{0}) := by
  choose b hxb hbb using fun x : LexUnitIntervalCube ↦
    (nhds_basis_opens x).exists_antitone_subbasis
  have hbasis : IsTopologicalBasis (Set.range (Function.uncurry b)) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨⟨x, n⟩, rfl⟩
      exact (hxb x n).2
    · intro x U hxU hUo
      obtain ⟨n, hnU⟩ := (hbb x).mem_iff.mp (hUo.mem_nhds hxU)
      exact ⟨b x n, ⟨(x, n), rfl⟩, (hxb x n).1, hnU⟩
  calc
    topologicalWeight LexUnitIntervalCube ≤ #(Set.range (Function.uncurry b)) :=
      topologicalWeight_le_card_of_isTopologicalBasis hbasis
    _ ≤ #(LexUnitIntervalCube × ℕ) := Cardinal.mk_range_le
    _ = #LexUnitIntervalCube * #ℕ := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    _ = (𝔠 : Cardinal.{0}) * Cardinal.aleph0 := by
      rw [cardinalMk_lexUnitIntervalCube, Cardinal.mk_nat]
    _ = (𝔠 : Cardinal.{0}) :=
      Cardinal.mul_eq_left Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
        Cardinal.aleph0_pos.ne'

namespace LexUnitIntervalCube

private lemma exists_Ioo_subset_of_isOpen_nonempty {U : Set LexUnitIntervalCube}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ a b : LexUnitIntervalCube, a < b ∧ Set.Ioo a b ⊆ U := by
  obtain ⟨x, hxU⟩ := hUne
  have hx_nhds : U ∈ 𝓝 x := hUo.mem_nhds hxU
  rcases (bot_le : (⊥ : LexUnitIntervalCube) ≤ x).eq_or_lt with rfl | hbot
  · have hnhds : 𝓝[≥] (⊥ : LexUnitIntervalCube) = 𝓝 ⊥ := by simp
    rw [← hnhds] at hx_nhds
    obtain ⟨u, hu_gt, hu_sub⟩ :=
      (nhdsGE_basis_of_exists_gt ⟨⊤, bot_lt_top⟩).mem_iff.mp hx_nhds
    exact ⟨⊥, u, hu_gt, Set.Ioo_subset_Ico_self.trans hu_sub⟩
  · rcases (le_top : x ≤ (⊤ : LexUnitIntervalCube)).eq_or_lt with rfl | htop
    · have hnhds : 𝓝[≤] (⊤ : LexUnitIntervalCube) = 𝓝 ⊤ := by simp
      rw [← hnhds] at hx_nhds
      obtain ⟨l, hl_lt, hl_sub⟩ :=
        (nhdsLE_basis_of_exists_lt ⟨⊥, bot_lt_top⟩).mem_iff.mp hx_nhds
      exact ⟨l, ⊤, hl_lt, Set.Ioo_subset_Ioc_self.trans hl_sub⟩
    · obtain ⟨⟨l, u⟩, ⟨hlx, hxu⟩, hsub⟩ :=
        (nhds_basis_Ioo' ⟨⊥, hbot⟩ ⟨⊤, htop⟩).mem_iff.mp hx_nhds
      exact ⟨l, u, hlx.trans hxu, hsub⟩

private lemma coords_eq_of_le_of_le_of_prefix_eq {u x v : LexUnitIntervalCube} {K : ℕ}
    (hux : u ≤ x) (hxv : x ≤ v) (huv : ∀ j ≤ K, u.coords j = v.coords j) :
    ∀ j ≤ K, x.coords j = u.coords j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hjK
    have hpre_u : ∀ i < j, u.coords i = x.coords i := fun i hij ↦
      (ih i hij (hij.le.trans hjK)).symm
    have hpre_v : ∀ i < j, x.coords i = v.coords i := fun i hij ↦
      (ih i hij (hij.le.trans hjK)).trans (huv i (hij.le.trans hjK))
    have h1 : u.coords j ≤ x.coords j := Pi.apply_le_of_toLex hux hpre_u
    have h2 : x.coords j ≤ v.coords j := Pi.apply_le_of_toLex hxv hpre_v
    exact le_antisymm (h2.trans_eq (huv j hjK).symm) h1

end LexUnitIntervalCube

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is nowhere separable: every nonempty open
subset contains a family of $\mathfrak{c}$ pairwise disjoint nonempty open intervals. -/
theorem isNowhereSeparable_lexUnitIntervalCube : IsNowhereSeparable LexUnitIntervalCube := by
  rw [isNowhereSeparable_iff]
  intro U hUo hUne hsepU
  obtain ⟨a, b, hab, hab_sub⟩ :=
    LexUnitIntervalCube.exists_Ioo_subset_of_isOpen_nonempty hUo hUne
  obtain ⟨n, hpre, hlt⟩ := LexUnitIntervalCube.lt_iff.mp hab
  obtain ⟨c, hac, hcb⟩ := exists_between hlt
  let p : unitInterval → LexUnitIntervalCube := fun t ↦
    ⟨fun k ↦ if k < n then a.coords k else if k = n then c else if k = n + 1 then t else 0⟩
  let q : unitInterval → LexUnitIntervalCube := fun t ↦
    ⟨fun k ↦ if k < n then a.coords k else if k = n then c else if k = n + 1 then t else 1⟩
  let mid : unitInterval → LexUnitIntervalCube := fun t ↦
    ⟨fun k ↦ if k < n then a.coords k else if k = n then c else if k = n + 1 then t
      else ⟨1 / 2, by norm_num⟩⟩
  have hap : ∀ t : unitInterval, a < p t := fun t ↦
    LexUnitIntervalCube.lt_iff.mpr ⟨n, fun k hk ↦ by simp [p, hk], by simp [p, hac]⟩
  have hqb : ∀ t : unitInterval, q t < b := fun t ↦
    LexUnitIntervalCube.lt_iff.mpr ⟨n, fun k hk ↦ by simp [q, hk, hpre k hk], by simp [q, hcb]⟩
  have hpm : ∀ t : unitInterval, p t < mid t := fun t ↦ by
    refine LexUnitIntervalCube.lt_iff.mpr ⟨n + 2, fun k hk ↦ ?_, ?_⟩
    · by_cases hkn : k < n
      · simp [p, mid, hkn]
      · by_cases hkeq : k = n
        · simp [p, mid, hkeq]
        · have hk1 : k = n + 1 := by omega
          simp [p, mid, hk1]
    · have h1 : ¬ (n + 2 < n) := by omega
      have h2 : n + 2 ≠ n := by omega
      have h3 : n + 2 ≠ n + 1 := by omega
      simp only [p, mid, h1, ↓reduceIte, h2, h3]
      exact Subtype.mk_lt_mk.mpr (by norm_num)
  have hmq : ∀ t : unitInterval, mid t < q t := fun t ↦ by
    refine LexUnitIntervalCube.lt_iff.mpr ⟨n + 2, fun k hk ↦ ?_, ?_⟩
    · by_cases hkn : k < n
      · simp [mid, q, hkn]
      · by_cases hkeq : k = n
        · simp [mid, q, hkeq]
        · have hk1 : k = n + 1 := by omega
          simp [mid, q, hk1]
    · have h1 : ¬ (n + 2 < n) := by omega
      have h2 : n + 2 ≠ n := by omega
      have h3 : n + 2 ≠ n + 1 := by omega
      simp only [mid, q, h1, ↓reduceIte, h2, h3]
      exact Subtype.mk_lt_mk.mpr (by norm_num)
  have hsub_U : ∀ t : unitInterval, Set.Ioo (p t) (q t) ⊆ U := fun t x hx ↦
    hab_sub ⟨(hap t).trans hx.1, hx.2.trans (hqb t)⟩
  let V : unitInterval → Set U := fun t ↦ (Subtype.val : U → LexUnitIntervalCube) ⁻¹'
    Set.Ioo (p t) (q t)
  have hV_open : ∀ t ∈ (Set.univ : Set unitInterval), IsOpen (V t) := fun t _ ↦
    isOpen_Ioo.preimage continuous_subtype_val
  have hV_ne : ∀ t ∈ (Set.univ : Set unitInterval), (V t).Nonempty := fun t _ ↦
    ⟨⟨mid t, hsub_U t ⟨hpm t, hmq t⟩⟩, hpm t, hmq t⟩
  have hV_disj : Set.PairwiseDisjoint (Set.univ : Set unitInterval) V := by
    intro t₁ _ t₂ _ ht
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ht ?_
    have hcoord {t : unitInterval} (hx : x ∈ V t) : x.1.coords (n + 1) = t := by
      have hpq : ∀ j ≤ n + 1, (p t).coords j = (q t).coords j := fun j hj ↦ by
        by_cases hjn : j < n
        · simp [p, q, hjn]
        · by_cases hjeq : j = n
          · simp [p, q, hjeq]
          · have hj1 : j = n + 1 := by omega
            simp [p, q, hj1]
      have hx_eq := LexUnitIntervalCube.coords_eq_of_le_of_le_of_prefix_eq hx.1.le hx.2.le hpq
        (n + 1) le_rfl
      have h1 : ¬ (n + 1 < n) := by omega
      have h2 : n + 1 ≠ n := by omega
      simpa [p, h1, h2] using hx_eq
    exact (hcoord hx₁).symm.trans (hcoord hx₂)
  have hcnt_univ : (Set.univ : Set unitInterval).Countable :=
    hV_disj.countable_of_isOpen hV_open hV_ne
  have : Countable unitInterval := countable_univ_iff.mp hcnt_univ
  have hle : #unitInterval ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_unitInterval] at hle
  exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is not separable. -/
theorem not_separableSpace_lexUnitIntervalCube : ¬ SeparableSpace LexUnitIntervalCube := by
  intro hsep
  have hsep_univ : SeparableSpace (Set.univ : Set LexUnitIntervalCube) :=
    (Homeomorph.Set.univ LexUnitIntervalCube).symm.surjective.denseRange.separableSpace
      (Homeomorph.Set.univ LexUnitIntervalCube).symm.continuous
  exact isNowhereSeparable_lexUnitIntervalCube Set.univ isOpen_univ Set.univ_nonempty hsep_univ

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is not second-countable. -/
theorem not_secondCountableTopology_lexUnitIntervalCube :
    ¬ SecondCountableTopology LexUnitIntervalCube :=
  fun h ↦ not_separableSpace_lexUnitIntervalCube (@SecondCountableTopology.to_separableSpace _ _ h)

/-- `Papers.arxiv_2511_13850.LexUnitIntervalCube` is not metrizable. -/
theorem not_metrizableSpace_lexUnitIntervalCube : ¬ MetrizableSpace LexUnitIntervalCube := by
  intro _
  exact not_secondCountableTopology_lexUnitIntervalCube inferInstance

section LexUnitIntervalCubeCounterexample

universe v

/-- The countable topological sum
$\bigoplus_{n \in \mathbb{N}} \mathrm{Papers.\text{«}arxiv-2511.13850\text{»}.LexUnitIntervalCube}$
of copies of the first-countable linearly ordered continuum $[0, 1]^{\mathbb{N}}_{\mathrm{lex}}$
is infinite, locally compact, and Tychonoff, condenses onto an infinite separable Tychonoff space
of weight at most $\max(\aleph_0, w([0, 1]^{\mathbb{N}}_{\mathrm{lex}})) \le \mathfrak{c}$, and
condenses onto no Hausdorff Baire separable space (in particular, onto no compact Hausdorff
separable space). -/
theorem sigma_nat_lexUnitIntervalCube_counterexample :
    LocallyCompactSpace (Σ _ : ℕ, LexUnitIntervalCube) ∧
      T35Space (Σ _ : ℕ, LexUnitIntervalCube) ∧
      Infinite (Σ _ : ℕ, LexUnitIntervalCube) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, LexUnitIntervalCube) Y ∧
          topologicalWeight Y ≤ max Cardinal.aleph0 (topologicalWeight LexUnitIntervalCube) ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{0})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, LexUnitIntervalCube) Z) :=
  sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable.{0, v}
    LexUnitIntervalCube topologicalWeight_lexUnitIntervalCube_le_continuum
    isNowhereSeparable_lexUnitIntervalCube

/-- There exists a first-countable, compact, connected, infinite linearly ordered topological space
(linear continuum) `K` of weight at most $\mathfrak{c}$ that is nowhere separable and whose
countable topological sum `Σ _ : ℕ, K` is locally compact and Tychonoff, condenses onto an infinite
separable Tychonoff space of weight at most $\mathfrak{c}$, and condenses onto no Hausdorff Baire
separable space. -/
theorem exists_firstCountable_linearOrder_continuum_counterexample :
    ∃ (K : Type) (_ : LinearOrder K) (_ : TopologicalSpace K),
      OrderTopology K ∧
      Order.IsLinearContinuum K ∧
      CompactSpace K ∧
      ConnectedSpace K ∧
      T2Space K ∧
      T35Space K ∧
      FirstCountableTopology K ∧
      Infinite K ∧
      topologicalWeight K ≤ (𝔠 : Cardinal.{0}) ∧
      IsNowhereSeparable K ∧
      LocallyCompactSpace (Σ _ : ℕ, K) ∧
      T35Space (Σ _ : ℕ, K) ∧
      Infinite (Σ _ : ℕ, K) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, K) Y ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{0})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, K) Z) := by
  obtain ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, -, hwYc⟩, hno⟩ :=
    sigma_nat_lexUnitIntervalCube_counterexample.{v}
  exact ⟨LexUnitIntervalCube, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    topologicalWeight_lexUnitIntervalCube_le_continuum, isNowhereSeparable_lexUnitIntervalCube,
    hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, hwYc⟩, hno⟩

end LexUnitIntervalCubeCounterexample

end Papers.arxiv_2511_13850
