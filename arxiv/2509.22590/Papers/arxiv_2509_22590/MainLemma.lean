module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Dow, Hayden Pecoraro, "New examples in
   the study of selectively separable spaces", arXiv:2509.22590,
   https://arxiv.org/abs/2509.22590. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.ElementaryChain
public import Papers.arxiv_2509_22590.Defs

import Mathlib.SetTheory.Cardinal.Cofinality.Basic

/-!
# Elementary Submodel Selection, Ring Rule, Main Extension Lemma, and Non-$H$-Separability

Formalization of Propositions 2, 3, and 4 and Lemmas 5 and 6 of Dow and Pecoraro
(`arXiv:2509.22590`):

- `exists_elementarySubmodel_hereditarilyLt_continuum_succ` (Proposition `\label{getModels}`):
  for any uncountable regular cardinal $\kappa \le \mathfrak{c}$ and any
  $S \subseteq H(\mathfrak{c}^+)$ of cardinality $< \kappa$, there exists an elementary submodel
  $M$ of $H(\mathfrak{c}^+)$ with $S \subseteq M$, $|M| < \kappa$, and $M \cap \kappa \in \kappa$.
- `dense_selector_of_card_lt_boundingNumber` (Proposition, Section 2): for any descending sequence
  $\{D_n : n \in \omega\}$ of $\tau$-dense subsets of $\mathbb{Q}$ where $|\tau| < \mathfrak{b}$,
  there exists $f \in \omega^\omega$ such that $W \cap H^q_n \neq \emptyset$ for all but finitely
  many $n$ whenever $q \in W \in \tau$.
- `closure_of_ringRule` (Proposition `\label{ringRule}`): branch-tree characterization of when $q$
  remains in the $\sigma$-closure of $A \subseteq I(q, f)$.
- `exists_extension_mainLemma` (Lemma `\label{mainLemma}` and its Claim): the main countable
  partition extension lemma preserving converging sequences, making an almost-disjoint set $B$
  closed and discrete, separating $r \notin A^{(1)}$ from $A$, and controlling intersections with
  $I(q, f)$.
- `not_isHSeparableSpace_of_dense_Q_part` (Lemma `\label{notH}`): criterion ensuring
  $(\mathbb{Q}, \tau_{\mathfrak{b}})$ is not $H$-separable.

## Formalization Notes

- `prop2_false_at_aleph0`: counterexample at $\kappa = \aleph_0$, $S = \emptyset$ showing literal
  Proposition 2 (`\label{getModels}`, `Hseparable.tex:201-206`) requires $\kappa > \aleph_0$.
-/

public section

open Filter TopologicalSpace
open scoped Cardinal Function

namespace Papers.arxiv_2509_22590

/-! ### Encoding rationals, subsets of $\mathbb{Q}$, and sequences into `ZFSet.{0}` -/

/-- Canonical ZFC encoding of a natural number as a finite von Neumann ordinal. -/
noncomputable def natToZF (n : ℕ) : ZFSet.{0} :=
  (n : Ordinal.{0}).toZFSet

/-- Canonical ZFC encoding of a rational number via `enumRat.symm`. -/
noncomputable def ratToZF (q : ℚ) : ZFSet.{0} :=
  natToZF (enumRat.symm q)

/-- Canonical ZFC encoding of a subset $A \subseteq \mathbb{Q}$ as a subset of $\omega$. -/
noncomputable def setRatToZF (A : Set ℚ) : ZFSet.{0} :=
  ZFSet.sep (fun z ↦ ∃ q ∈ A, ratToZF q = z) Ordinal.omega0.toZFSet

/-- Canonical ZFC encoding of a sequence $f \in \omega^\omega$ as its graph inside
$\omega \times \omega$. -/
noncomputable def seqToZF (f : ℕ → ℕ) : ZFSet.{0} :=
  ZFSet.sep (fun z ↦ ∃ n : ℕ, ZFSet.pair (natToZF n) (natToZF (f n)) = z)
    (Ordinal.omega0.toZFSet.prod Ordinal.omega0.toZFSet)

/-- The set of sequences $f \in \omega^\omega$ whose graph belongs to a ZFC model $M$. -/
def seqInModel (M : ZFSet.{0}) : Set (ℕ → ℕ) :=
  {f : ℕ → ℕ | seqToZF f ∈ M}

theorem natToZF_injective : Function.Injective natToZF := fun _ _ h ↦
  Nat.cast_injective (Ordinal.toZFSet_injective h)

theorem ratToZF_injective : Function.Injective ratToZF := fun _ _ h ↦
  enumRat.symm.injective (natToZF_injective h)

theorem ratToZF_mem_omega0 (q : ℚ) : ratToZF q ∈ Ordinal.omega0.toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _)

theorem ratToZF_mem_setRatToZF_iff {q : ℚ} {A : Set ℚ} :
    ratToZF q ∈ setRatToZF A ↔ q ∈ A := by
  simp only [setRatToZF, ZFSet.mem_sep, ratToZF_mem_omega0, true_and]
  exact ⟨fun ⟨q', hq', heq⟩ ↦ ratToZF_injective heq ▸ hq', fun hq ↦ ⟨q, hq, rfl⟩⟩

theorem setRatToZF_injective : Function.Injective setRatToZF := by
  intro A B h
  ext q
  rw [← ratToZF_mem_setRatToZF_iff, h, ratToZF_mem_setRatToZF_iff]

theorem pair_natToZF_mem_seqToZF_iff {f : ℕ → ℕ} {n m : ℕ} :
    ZFSet.pair (natToZF n) (natToZF m) ∈ seqToZF f ↔ f n = m := by
  simp only [seqToZF, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨_, k, hpair⟩
    have h1 : natToZF k = natToZF n := (ZFSet.pair_inj.mp hpair).1
    have h2 : natToZF (f k) = natToZF m := (ZFSet.pair_inj.mp hpair).2
    have hnk : k = n := natToZF_injective h1
    subst hnk
    exact natToZF_injective h2
  · rintro rfl
    exact ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _),
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 _)⟩, n, rfl⟩

theorem seqToZF_injective : Function.Injective seqToZF := by
  intro f g h
  ext n
  rw [← pair_natToZF_mem_seqToZF_iff, h, pair_natToZF_mem_seqToZF_iff]

theorem setRatToZF_mem_hereditarilyLt {Θ : Cardinal.{0}} (hΘ : Cardinal.aleph0 < Θ) (A : Set ℚ) :
    setRatToZF A ∈ ZFSet.hereditarilyLt Θ := by
  refine ZFSet.mem_hereditarilyLt_of_subset ZFSet.sep_subset ?_
  rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet,
    Ordinal.card_omega0]
  exact hΘ

theorem seqToZF_mem_hereditarilyLt {Θ : Cardinal.{0}} (hΘ : Cardinal.aleph0 < Θ) (f : ℕ → ℕ) :
    seqToZF f ∈ ZFSet.hereditarilyLt Θ := by
  refine ZFSet.mem_hereditarilyLt_of_subset ZFSet.sep_subset ?_
  refine ZFSet.prod_mem_hereditarilyLt hΘ.le ?_ ?_ <;>
    rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet,
      Ordinal.card_omega0] <;>
    exact hΘ

theorem card_seqInModel_lt_boundingNumber {M : ZFSet.{0}}
    (hM : M.card < Cardinal.boundingNumber) :
    #(seqInModel M) < Cardinal.boundingNumber := by
  have hle : Cardinal.lift.{1, 0} #(seqInModel M) ≤ Cardinal.lift.{1, 1} #M :=
    (@Cardinal.lift_mk_le.{1, 0} (seqInModel M) M).mpr
      ⟨⟨fun f ↦ ⟨seqToZF f.1, f.2⟩,
        fun _ _ h ↦ Subtype.ext (seqToZF_injective (Subtype.mk.inj h))⟩⟩
  rw [Cardinal.lift_id, ZFSet.cardinalMk_coe_sort] at hle
  exact (Cardinal.lift_le.mp hle).trans_lt hM

/-! ### Proposition `\label{getModels}`: Elementary submodels of $H(\mathfrak{c}^+)$ -/

private lemma isElementarySubmodel_sUnion_nat {Θ : Cardinal.{0}} {M : ℕ → ZFSet.{0}}
    (helem : ∀ n : ℕ, ZFSet.IsElementarySubmodel (M n) (ZFSet.hereditarilyLt Θ))
    (hmono : ∀ m n : ℕ, m ≤ n → M m ⊆ M n) :
    ZFSet.IsElementarySubmodel (ZFSet.sUnion (ZFSet.range fun n : ℕ ↦ M n))
      (ZFSet.hereditarilyLt Θ) := by
  let U : ZFSet.{0} := ZFSet.sUnion (ZFSet.range fun n : ℕ ↦ M n)
  have hmemU : ∀ z : ZFSet.{0}, z ∈ U ↔ ∃ n : ℕ, z ∈ M n := by
    intro z
    simp only [U, ZFSet.mem_sUnion, ZFSet.mem_range, exists_exists_eq_and]
  have hU_sub : U ⊆ ZFSet.hereditarilyLt Θ := fun z hz ↦ by
    obtain ⟨n, hn⟩ := (hmemU z).mp hz
    exact (helem n).subset hn
  refine ZFSet.isElementarySubmodel_iff.mpr
    ⟨hU_sub, FirstOrder.Language.Substructure.isElementary_of_exists _ fun k φ x a hφ ↦ ?_⟩
  have hex : ∀ j : Fin k, ∃ n : ℕ, (x j : ZFSet.{0}) ∈ M n := fun j ↦
    (hmemU (x j : ZFSet.{0})).mp (ZFSet.mem_submodelSubstructure_iff.mp (x j).2)
  choose ns hns using hex
  let N : ℕ := (Finset.univ.image ns).sup id
  have hleN : ∀ j : Fin k, ns j ≤ N := fun j ↦
    Finset.le_sup (f := id) (Finset.mem_image_of_mem ns (Finset.mem_univ j))
  let E := (helem N).toElementarySubstructure
  let xE : Fin k → E := fun j ↦ ⟨(x j).1, hmono (ns j) N (hleN j) (hns j)⟩
  have hx_eq : E.subtype ∘ xE =
      ((↑) : ZFSet.submodelSubstructure (ZFSet.hereditarilyLt Θ) U →
        (ZFSet.hereditarilyLt Θ).toSubstructure) ∘ x := rfl
  have hexM : φ.ex.Realize (E.subtype ∘ Empty.elim) (E.subtype ∘ xE) :=
    FirstOrder.Language.BoundedFormula.realize_ex.mpr ⟨a, by
      rw [hx_eq]; rwa [Subsingleton.elim (E.subtype ∘ Empty.elim) default]⟩
  obtain ⟨c, hc⟩ := FirstOrder.Language.BoundedFormula.realize_ex.mp
    ((E.subtype.map_boundedFormula φ.ex Empty.elim xE).mp hexM)
  have hcM := (E.subtype.map_boundedFormula φ Empty.elim (Fin.snoc xE c)).mpr hc
  rw [Fin.comp_snoc, hx_eq] at hcM
  have hcU : (c.1 : ZFSet.{0}) ∈ U := (hmemU (c.1 : ZFSet.{0})).mpr ⟨N, c.2⟩
  exact ⟨⟨c.1, hcU⟩, by rwa [Subsingleton.elim default (E.subtype ∘ Empty.elim)]⟩

/-- **Proposition 2**: for any uncountable regular cardinal
$\kappa \le \mathfrak{c}$ and any $S \subseteq H(\mathfrak{c}^+)$ with $|S| < \kappa$, there
exists an elementary submodel $M$ of $H(\mathfrak{c}^+)$ such that $S \subseteq M$, $|M| < \kappa$,
and $M \cap \kappa$ is an ordinal $\delta < \kappa$. -/
theorem exists_elementarySubmodel_hereditarilyLt_continuum_succ
    {κ : Cardinal.{0}} (hκ_reg : κ.IsRegular) (hκ_uncount : Cardinal.aleph0 < κ)
    (hκ_le : κ ≤ Cardinal.continuum) {S : ZFSet.{0}}
    (hS_sub : S ⊆ ZFSet.hereditarilyLt (Order.succ Cardinal.continuum))
    (hS_card : S.card < κ) :
    ∃ M : ZFSet.{0},
      ZFSet.IsElementarySubmodel M (ZFSet.hereditarilyLt (Order.succ Cardinal.continuum)) ∧
      S ⊆ M ∧ M.card < κ ∧
      ∃ δ < κ.ord, ∀ α < κ.ord, α.toZFSet ∈ M ↔ α < δ := by
  classical
  let Θ : Cardinal.{0} := Order.succ Cardinal.continuum
  have hκ_cof : Ordinal.cof κ.ord = κ := hκ_reg.cof_ord
  have hord_bound : ∀ X : ZFSet.{0}, X.card < κ →
      ∃ γ < κ.ord, ∀ α < κ.ord, α.toZFSet ∈ X → α < γ := by
    intro X hX
    let A : Set Ordinal.{0} := {α : Ordinal.{0} | α < κ.ord ∧ α.toZFSet ∈ X}
    have hA_card : #A < (Ordinal.lift.{1, 0} κ.ord).cof := by
      rw [← Ordinal.lift_cof, hκ_cof]
      have hle : #A ≤ #X := by
        simpa using (Cardinal.mk_le_of_injective
          (f := fun a : A ↦ (⟨a.1.toZFSet, a.2.2⟩ : X))
          fun a b h ↦ Subtype.ext (Ordinal.toZFSet_injective (congr_arg Subtype.val h)))
      rw [ZFSet.cardinalMk_coe_sort] at hle
      exact hle.trans_lt (Cardinal.lift_lt.mpr hX)
    refine ⟨sSup ((· + 1) '' A),
      Ordinal.sSup_add_one_lt_of_lt_cof hA_card fun _ h ↦ h.1, fun α hα hmem ↦ ?_⟩
    have hA_bdd : BddAbove ((· + 1) '' A) := by
      refine ⟨κ.ord, ?_⟩
      rintro _ ⟨β, hβ, rfl⟩
      exact ((Cardinal.isSuccLimit_ord hκ_uncount.le).add_one_lt hβ.1).le
    exact (Order.lt_add_one_iff.mpr (le_refl α)).trans_le
      (le_csSup hA_bdd ⟨α, ⟨hα, hmem⟩, rfl⟩)
  have hord_toZFSet : ∀ {γ : Ordinal.{0}}, γ < κ.ord →
      γ.toZFSet ⊆ ZFSet.hereditarilyLt Θ ∧ γ.toZFSet.card < κ := by
    intro γ hγ
    refine ⟨fun z hz ↦ ?_, ?_⟩
    · obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      rw [ZFSet.mem_hereditarilyLt_iff, ZFSet.transitiveClosure_toZFSet, Ordinal.card_toZFSet]
      exact (Cardinal.lt_ord.mp (hβ.trans hγ)).trans (hκ_le.trans_lt (Order.lt_succ _))
    · rw [Ordinal.card_toZFSet]
      exact Cardinal.lt_ord.mp hγ
  have hstep : ∀ X : ZFSet.{0}, X ⊆ ZFSet.hereditarilyLt Θ → X.card < κ →
      ∃ Y : ZFSet.{0}, ZFSet.IsElementarySubmodel Y (ZFSet.hereditarilyLt Θ) ∧
        X ⊆ Y ∧ Y.card < κ ∧ ∃ γ < κ.ord, ∀ α < κ.ord, α.toZFSet ∈ X → α < γ ∧
          γ.toZFSet ⊆ Y ∧ γ.toZFSet ∈ Y := by
    intro X hX_sub hX_card
    obtain ⟨γ, hγ_lt, hγ_spec⟩ := hord_bound X hX_card
    have hγ1_lt : γ + 1 < κ.ord := (Cardinal.isSuccLimit_ord hκ_uncount.le).add_one_lt hγ_lt
    obtain ⟨hγ_sub, hγ_card⟩ := hord_toZFSet hγ_lt
    obtain ⟨hγ1_sub, hγ1_card⟩ := hord_toZFSet hγ1_lt
    let seed : ZFSet.{0} := X ∪ γ.toZFSet ∪ (γ + 1).toZFSet
    have hseed_sub : seed ⊆ ZFSet.hereditarilyLt Θ := fun z hz ↦ by
      rcases ZFSet.mem_union.mp hz with hz1 | hz2
      · rcases ZFSet.mem_union.mp hz1 with hzX | hzγ
        · exact hX_sub hzX
        · exact hγ_sub hzγ
      · exact hγ1_sub hz2
    have hseed_card : seed.card < κ :=
      ZFSet.card_union_le.trans_lt (Cardinal.add_lt_of_lt hκ_uncount.le
        (ZFSet.card_union_le.trans_lt (Cardinal.add_lt_of_lt hκ_uncount.le hX_card hγ_card))
        hγ1_card)
    let μ' : Cardinal.{0} := max Cardinal.aleph0 seed.card
    have hμ'_ge : Cardinal.aleph0 ≤ μ' := le_max_left _ _
    have hμ'_lt_κ : μ' < κ := max_lt hκ_uncount hseed_card
    have hμ'_lt_Θ : μ' < Θ := hμ'_lt_κ.trans (hκ_le.trans_lt (Order.lt_succ Cardinal.continuum))
    obtain ⟨Y, hY_elem, hseed_Y, hY_card⟩ :=
      ZFSet.exists_isElementarySubmodel_hereditarilyLt_card_eq hμ'_ge hμ'_lt_Θ hseed_sub
        (le_max_right _ _)
    have hγ_sub_Y : γ.toZFSet ⊆ Y := fun z hz ↦
      hseed_Y (ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_union.mpr (Or.inr hz))))
    have hγ_mem_Y : γ.toZFSet ∈ Y :=
      hseed_Y (ZFSet.mem_union.mpr (Or.inr
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_add_one_iff.mpr (le_refl γ)))))
    exact ⟨Y, hY_elem,
      fun z hz ↦ hseed_Y (ZFSet.mem_union.mpr (Or.inl (ZFSet.mem_union.mpr (Or.inl hz)))),
      hY_card ▸ hμ'_lt_κ, γ, hγ_lt, fun α hα hmem ↦ ⟨hγ_spec α hα hmem, hγ_sub_Y, hγ_mem_Y⟩⟩
  choose F hF_elem hF_sub hF_card hF_ord using hstep
  let μ0 : Cardinal.{0} := max Cardinal.aleph0 S.card
  have hμ0_lt_κ : μ0 < κ := max_lt hκ_uncount hS_card
  have hM0_ex := ZFSet.exists_isElementarySubmodel_hereditarilyLt_card_eq (le_max_left _ _)
    (hμ0_lt_κ.trans (hκ_le.trans_lt (Order.lt_succ Cardinal.continuum))) hS_sub (le_max_right _ _)
  let M0 := Classical.choose hM0_ex
  have hM0_spec := Classical.choose_spec hM0_ex
  let stepFn : ZFSet.{0} → ZFSet.{0} := fun prev ↦
    @dite _ (prev ⊆ ZFSet.hereditarilyLt Θ ∧ prev.card < κ) (Classical.dec _)
      (fun h ↦ F prev h.1 h.2) (fun _ ↦ prev)
  let M : ℕ → ZFSet.{0} := Nat.rec M0 fun _ prev ↦ stepFn prev
  have hM_step : ∀ (n : ℕ) (hcond : M n ⊆ ZFSet.hereditarilyLt Θ ∧ (M n).card < κ),
      M (n + 1) = F (M n) hcond.1 hcond.2 := by
    intro n hcond
    change stepFn (M n) = F (M n) hcond.1 hcond.2
    exact dite_eq_left_of_eq_true (eq_true hcond)
  have hM_inv : ∀ n : ℕ, ZFSet.IsElementarySubmodel (M n) (ZFSet.hereditarilyLt Θ) ∧
      M n ⊆ ZFSet.hereditarilyLt Θ ∧ (M n).card < κ ∧
      (∀ m ≤ n, M m ⊆ M n) ∧
      ∀ α < κ.ord, α.toZFSet ∈ M n →
        ∃ γ < κ.ord, α < γ ∧ γ.toZFSet ⊆ M (n + 1) ∧ γ.toZFSet ∈ M (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hM0_spec.1, hM0_spec.1.subset, hM0_spec.2.2 ▸ hμ0_lt_κ,
        fun m hm ↦ ?_, fun α hα hmem ↦ ?_⟩
      · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
        exact le_rfl
      · have hcond : M0 ⊆ ZFSet.hereditarilyLt Θ ∧ M0.card < κ :=
          ⟨hM0_spec.1.subset, hM0_spec.2.2 ▸ hμ0_lt_κ⟩
        change ∃ γ < κ.ord, α < γ ∧ γ.toZFSet ⊆ M (0 + 1) ∧ γ.toZFSet ∈ M (0 + 1)
        rw [hM_step 0 hcond]
        obtain ⟨γ, hγ_lt, hγ⟩ := hF_ord M0 hcond.1 hcond.2
        obtain ⟨hαγ, hγ_sub, hγ_mem⟩ := hγ α hα hmem
        exact ⟨γ, hγ_lt, hαγ, hγ_sub, hγ_mem⟩
    | succ k ih =>
      obtain ⟨helem_k, hsub_k, hcard_k, hmono_k, _⟩ := ih
      have hcond_k : M k ⊆ ZFSet.hereditarilyLt Θ ∧ (M k).card < κ := ⟨hsub_k, hcard_k⟩
      have hMk1 : M (k + 1) = F (M k) hcond_k.1 hcond_k.2 := hM_step k hcond_k
      have helem_k1 : ZFSet.IsElementarySubmodel (M (k + 1)) (ZFSet.hereditarilyLt Θ) :=
        hMk1 ▸ hF_elem (M k) hcond_k.1 hcond_k.2
      have hcard_k1 : (M (k + 1)).card < κ :=
        hMk1 ▸ hF_card (M k) hcond_k.1 hcond_k.2
      have hsub_kk1 : M k ⊆ M (k + 1) := hMk1 ▸ hF_sub (M k) hcond_k.1 hcond_k.2
      refine ⟨helem_k1, helem_k1.subset, hcard_k1, fun m hm ↦ ?_, fun α hα hmem ↦ ?_⟩
      · rcases Nat.of_le_succ hm with hmk | rfl
        · exact (hmono_k m hmk).trans hsub_kk1
        · exact le_rfl
      · have hcond_k1 : M (k + 1) ⊆ ZFSet.hereditarilyLt Θ ∧ (M (k + 1)).card < κ :=
          ⟨helem_k1.subset, hcard_k1⟩
        change ∃ γ < κ.ord, α < γ ∧ γ.toZFSet ⊆ M (k + 2) ∧ γ.toZFSet ∈ M (k + 2)
        rw [hM_step (k + 1) hcond_k1]
        obtain ⟨γ, hγ_lt, hγ⟩ := hF_ord (M (k + 1)) hcond_k1.1 hcond_k1.2
        obtain ⟨hαγ, hγ_sub, hγ_mem⟩ := hγ α hα hmem
        exact ⟨γ, hγ_lt, hαγ, hγ_sub, hγ_mem⟩
  let M_lim : ZFSet.{0} := ZFSet.sUnion (ZFSet.range fun n : ℕ ↦ M n)
  have hmem_lim : ∀ z : ZFSet.{0}, z ∈ M_lim ↔ ∃ n : ℕ, z ∈ M n := by
    intro z
    simp only [M_lim, ZFSet.mem_sUnion, ZFSet.mem_range, exists_exists_eq_and]
  have hM_elem : ZFSet.IsElementarySubmodel M_lim (ZFSet.hereditarilyLt Θ) :=
    isElementarySubmodel_sUnion_nat (fun n ↦ (hM_inv n).1)
      (fun m n hmn ↦ (hM_inv n).2.2.2.1 m hmn)
  have hS_M : S ⊆ M_lim := fun z hz ↦ (hmem_lim z).mpr ⟨0, hM0_spec.2.1 hz⟩
  have hM_card : M_lim.card < κ := by
    let ν : Cardinal.{0} := max Cardinal.aleph0 (⨆ n : ℕ, (M n).card)
    have hsup_lt : (⨆ n : ℕ, (M n).card) < κ := by
      refine Cardinal.iSup_lt_of_lt_cof_ord ?_ (fun n ↦ (hM_inv n).2.2.1)
      rw [hκ_cof, Cardinal.mk_denumerable ℕ]
      exact hκ_uncount
    have hν_lt : ν < κ := max_lt hκ_uncount hsup_lt
    have hle : M_lim.card ≤ Cardinal.aleph0 * ν := by
      rw [← Cardinal.lift_le.{1, 0}, ← ZFSet.cardinalMk_coe_sort]
      have hsub_sigma : #M_lim ≤ #(Σ n : ℕ, ↥(M n)) := by
        have hex_n : ∀ z : M_lim, ∃ n : ℕ, z.1 ∈ M n := fun z ↦ (hmem_lim z.1).mp z.2
        choose idx hidx using hex_n
        refine Cardinal.mk_le_of_injective
          (f := fun z : M_lim ↦ (⟨idx z, ⟨z.1, hidx z⟩⟩ : Σ n : ℕ, ↥(M n))) ?_
        intro a b h
        exact Subtype.ext (congr_arg (fun s : Σ n : ℕ, ↥(M n) ↦ s.2.1) h)
      calc #M_lim ≤ #(Σ n : ℕ, ↥(M n)) := hsub_sigma
        _ = Cardinal.sum fun n : ℕ ↦ #↥(M n) := Cardinal.mk_sigma _
        _ = Cardinal.sum fun n : ℕ ↦ Cardinal.lift.{1, 0} (M n).card := by
            simp only [ZFSet.cardinalMk_coe_sort]
        _ ≤ Cardinal.sum fun _ : ℕ ↦ Cardinal.lift.{1, 0} ν :=
            Cardinal.sum_le_sum _ _ fun n ↦
              Cardinal.lift_le.mpr ((le_ciSup ⟨κ, fun _ ⟨m, hm⟩ ↦ hm ▸ (hM_inv m).2.2.1.le⟩ n).trans
                (le_max_right _ _))
        _ = Cardinal.lift.{1, 0} (Cardinal.aleph0 * ν) := by
            simp [Cardinal.lift_mul]
    rw [Cardinal.mul_eq_max le_rfl (le_max_left _ _), max_eq_right (le_max_left _ _)] at hle
    exact hle.trans_lt hν_lt
  obtain ⟨δ₀, hδ₀_lt, hδ₀_spec⟩ := hord_bound M_lim hM_card
  let A_ord : Set Ordinal.{0} := {α : Ordinal.{0} | α < κ.ord ∧ α.toZFSet ∈ M_lim}
  have hA_bdd : BddAbove A_ord := ⟨δ₀, fun α hα ↦ (hδ₀_spec α hα.1 hα.2).le⟩
  let δ : Ordinal.{0} := sSup A_ord
  have hδ_lt : δ < κ.ord := by
    dsimp only [δ]
    by_cases hne : A_ord.Nonempty
    · exact (csSup_le hne fun α hα ↦ (hδ₀_spec α hα.1 hα.2).le).trans_lt hδ₀_lt
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
      exact Cardinal.lt_ord.mpr (by simpa using Cardinal.aleph0_pos.trans hκ_uncount)
  refine ⟨M_lim, hM_elem, hS_M, hM_card, δ, hδ_lt, fun α hα ↦ ⟨fun hmem ↦ ?_, fun hlt ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := (hmem_lim _).mp hmem
    obtain ⟨γ, hγ_lt, hαγ, _, hγ_mem⟩ := (hM_inv n).2.2.2.2 α hα hn
    have hγ_lim : γ.toZFSet ∈ M_lim := (hmem_lim _).mpr ⟨n + 1, hγ_mem⟩
    exact hαγ.trans_le (le_csSup hA_bdd ⟨hγ_lt, hγ_lim⟩)
  · dsimp only [δ] at hlt
    have hA_ne : A_ord.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty.mp h, csSup_empty] at hlt
      exact not_lt_of_ge bot_le hlt
    obtain ⟨β, ⟨hβ_lt, hβ_mem⟩, hαβ⟩ := (lt_csSup_iff hA_bdd hA_ne).mp hlt
    obtain ⟨n, hn⟩ := (hmem_lim _).mp hβ_mem
    obtain ⟨γ, _, hβγ, hγ_sub, _⟩ := (hM_inv n).2.2.2.2 β hβ_lt hn
    exact (hmem_lim _).mpr ⟨n + 1, hγ_sub (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hαβ.trans hβγ))⟩

/-- Literal **Proposition 2** (`Hseparable.tex:201-206`) omits the
uncountability hypothesis $\kappa > \aleph_0$ and fails at $\kappa = \aleph_0$, $S = \emptyset$,
because every elementary submodel $M \prec H(\mathfrak{c}^+)$ is infinite. See
`exists_elementarySubmodel_hereditarilyLt_continuum_succ` for the repaired statement. -/
theorem prop2_false_at_aleph0 :
    ¬ (∀ (κ : Cardinal.{0}), κ.IsRegular → κ ≤ Cardinal.continuum →
        ∀ S : ZFSet.{0}, S ⊆ ZFSet.hereditarilyLt (Order.succ Cardinal.continuum) →
          S.card < κ →
          ∃ M : ZFSet.{0},
            ZFSet.IsElementarySubmodel M (ZFSet.hereditarilyLt (Order.succ Cardinal.continuum)) ∧
            S ⊆ M ∧ M.card < κ ∧ ∃ δ < κ.ord, ∀ α < κ.ord, α.toZFSet ∈ M ↔ α < δ) := by
  intro h
  obtain ⟨M, hM_elem, _, hM_card, _⟩ :=
    h Cardinal.aleph0 Cardinal.isRegular_aleph0 Cardinal.aleph0_lt_continuum.le ∅
      (fun _ hz ↦ (ZFSet.notMem_empty _ hz).elim)
      (ZFSet.card_empty.symm ▸ Cardinal.aleph0_pos)
  exact not_lt_of_ge
    (hM_elem.aleph0_le_card (Cardinal.aleph0_lt_continuum.trans (Order.lt_succ _)).le) hM_card

/-! ### Crowdedness from $\tau$-density of $\{Q_t : t \in 2^{<\omega}\}$ and Proposition 3 -/

private lemma eq_of_forall_mem_basicNbhd {p q : ℚ} (h : ∀ n : ℕ, p ∈ basicNbhd q n) : p = q := by
  by_contra hpq
  have hpos : (0 : ℝ) < |(p : ℝ) - (q : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Rat.cast_injective.ne hpq))
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt 2 / (2 * |(p : ℝ) - (q : ℝ)|))
  have hmem := mem_basicNbhd_iff.mp (h n)
  have hr : baseRadius n < |(p : ℝ) - (q : ℝ)| := by
    rw [baseRadius_def, div_lt_iff₀ (by positivity)]
    have h2 : 0 < 2 * |(p : ℝ) - (q : ℝ)| := by positivity
    rw [div_lt_iff₀ h2] at hn
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  have habs : |(p : ℝ) - (q : ℝ)| < baseRadius n :=
    abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  linarith

/-- A clopen basis $\tau$ on $\mathbb{Q}$ is *crowded* if every nonempty member of $\tau$ is
infinite (equivalently, $(\mathbb{Q}, \tau)$ has no isolated points). -/
def IsCrowdedBasis (τ : Set (Set ℚ)) : Prop :=
  ∀ W ∈ τ, W.Nonempty → W.Infinite

@[simp]
theorem isCrowdedBasis_iff {τ : Set (Set ℚ)} :
    IsCrowdedBasis τ ↔ ∀ W ∈ τ, W.Nonempty → W.Infinite :=
  Iff.rfl

theorem isCrowdedBasis_of_dense_Q_part {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ)
    (hQ : ∀ t : List Bool, @Dense ℚ (basisTopology τ) (Q_part t)) :
    IsCrowdedBasis τ := by
  intro W hWτ hW_ne hW_fin
  let _ : TopologicalSpace ℚ := basisTopology τ
  have hex : ∀ t : List Bool, ∃ q : ℚ, q ∈ W ∧ q ∈ Q_part t := fun t ↦
    (hQ t).inter_open_nonempty W (hτ.isOpen hWτ) hW_ne
  choose f hfW hfQ using hex
  have hinj : Function.Injective f := fun s t hst ↦
    (mem_Q_part_iff_phiMap_eq.mp (hfQ s)).symm.trans
      (hst ▸ mem_Q_part_iff_phiMap_eq.mp (hfQ t))
  have hsub : Set.range f ⊆ W := by rintro _ ⟨t, rfl⟩; exact hfW t
  exact (Set.infinite_range_of_injective hinj) (hW_fin.subset hsub)

/-- **Proposition 3** (`Hseparable.tex:221-231`): if $\{D_n : n \in \omega\}$ is a descending
sequence of $\tau$-dense subsets of $\mathbb{Q}$ for a crowded clopen basis $\tau \supseteq \tau_0$
with $|\tau| < \mathfrak{b}$, there is $f \in \omega^\omega$ such that for every $q \in W \in \tau$,
$W \cap H^q_n \neq \emptyset$ for all but finitely many $n \in \omega$, where
$H^q_n = I(q, f) \cap D_n \cap (U(q, n) \setminus U(q, f(n)))$. -/
theorem dense_selector_of_card_lt_boundingNumber {τ : Set (Set ℚ)} (hτ : IsClopenBasis τ)
    (htau0 : tau0 ⊆ τ) (hcrowd : IsCrowdedBasis τ) (hτ_card : #τ < Cardinal.boundingNumber)
    {D : ℕ → Set ℚ} (hD_dense : ∀ n : ℕ, @Dense ℚ (basisTopology τ) (D n)) :
    ∃ f : ℕ → ℕ,
      (∀ q : ℚ, ∀ n : ℕ, (I_set q f ∩ D n ∩ (basicNbhd q n \ basicNbhd q (f n))).Finite) ∧
      (∀ q : ℚ, ∀ W ∈ τ, q ∈ W →
        ∀ᶠ n in atTop,
          (W ∩ (I_set q f ∩ D n ∩ (basicNbhd q n \ basicNbhd q (f n)))).Nonempty) := by
  classical
  let 𝒲 := {p : Set ℚ × ℚ // p.1 ∈ τ ∧ p.2 ∈ p.1}
  have h𝒲_card : #𝒲 < Cardinal.lift.{0} Cardinal.boundingNumber := by
    rw [Cardinal.lift_id]
    calc #𝒲 ≤ #(τ × ℚ) := by
          refine Cardinal.mk_le_of_injective
            (f := fun w : 𝒲 ↦ ((⟨w.1.1, w.2.1⟩ : τ), w.1.2)) ?_
          intro a b h
          have hfst : a.1.1 = b.1.1 := congr_arg Subtype.val (congr_arg Prod.fst h)
          have hsnd : a.1.2 = b.1.2 := congr_arg (fun z : τ × ℚ ↦ z.2) h
          exact Subtype.ext (Prod.ext hfst hsnd)
      _ = #τ * Cardinal.aleph0 := by
          rw [Cardinal.mk_prod, Cardinal.mk_denumerable ℚ, Cardinal.lift_id, Cardinal.lift_id]
      _ < Cardinal.boundingNumber :=
          Cardinal.mul_lt_of_lt Cardinal.aleph0_lt_boundingNumber.le hτ_card
            Cardinal.aleph0_lt_boundingNumber
  have hex_mz : ∀ (w : 𝒲) (n : ℕ),
      ∃ p : ℕ × ℚ, n ≤ p.1 ∧ p.2 ∈ w.1.1 ∩ D n ∩ annulus w.1.2 p.1 := by
    intro w n
    rcases w with ⟨⟨W, q⟩, hWτ, hqW⟩
    have hW_open : @IsOpen ℚ (basisTopology τ) W := hτ.isOpen hWτ
    have hnbhd_open : @IsOpen ℚ (basisTopology τ) (basicNbhd q n) :=
      TopologicalSpace.generateFrom_anti htau0 _
        (isClopenBasis_tau0.isOpen (basicNbhd_mem_tau0 q n))
    have h_inter_inf : (W ∩ basicNbhd q n).Infinite := by
      intro hfin
      let _ : TopologicalSpace ℚ := basisTopology τ
      let _ : T2Space ℚ := hτ.t2Space_of_tau0_subset htau0
      have h_open_q : IsOpen ({q} : Set ℚ) := by
        have heq : ({q} : Set ℚ) = (W ∩ basicNbhd q n) \ ((W ∩ basicNbhd q n) \ {q}) := by
          ext x
          simp only [Set.mem_singleton_iff, Set.mem_sdiff]
          by_cases hxq : x = q
          · subst hxq; simp [hqW, mem_basicNbhd_self]
          · by_cases hx : x ∈ W ∩ basicNbhd q n <;> simp [hxq, hx]
        rw [heq]
        exact (hW_open.inter hnbhd_open).sdiff hfin.sdiff.isClosed
      obtain ⟨V, hVτ, hqV, hVq⟩ :=
        @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
          ℚ (basisTopology τ) τ hτ.isTopologicalBasis q {q} (Set.mem_singleton q) h_open_q
      exact (hcrowd V hVτ ⟨q, hqV⟩) ((Set.finite_singleton q).subset hVq)
    obtain ⟨y, ⟨hyW, hyn⟩, hyq⟩ := (h_inter_inf.sdiff (Set.finite_singleton q)).nonempty
    rw [Set.mem_singleton_iff] at hyq
    have hex_m : ∃ m : ℕ, y ∉ basicNbhd q (m + 1) := by
      by_contra! hall
      exact hyq (eq_of_forall_mem_basicNbhd fun k ↦ match k with
        | 0 => basicNbhd_anti q (Nat.zero_le 1) (hall 0)
        | k + 1 => hall k)
    let m : ℕ := Nat.find hex_m
    have hm_not : y ∉ basicNbhd q (m + 1) := Nat.find_spec hex_m
    have hnm : n ≤ m := by
      by_contra! hlt
      exact hm_not (basicNbhd_anti q (Nat.succ_le_of_lt hlt) hyn)
    have hym_ann : y ∈ annulus q m := by
      rw [mem_annulus_iff]
      refine ⟨?_, hm_not⟩
      cases hm : m with
      | zero => exact basicNbhd_anti q (Nat.zero_le n) hyn
      | succ k =>
        by_contra hnot
        have hk_lt : k < Nat.find hex_m := by change k < m; omega
        exact Nat.find_min hex_m hk_lt hnot
    have hann_open : @IsOpen ℚ (basisTopology τ) (annulus q m) := by
      have hann_eq : annulus q m = basicNbhd q m \ basicNbhd q (m + 1) := by
        ext x; simp [mem_annulus_iff]
      rw [hann_eq]
      refine TopologicalSpace.generateFrom_anti htau0 _ ?_
      let _ : TopologicalSpace ℚ := basisTopology tau0
      exact (isClopenBasis_tau0.isOpen (basicNbhd_mem_tau0 q m)).sdiff
        (isClopenBasis_tau0.isClopen (basicNbhd_mem_tau0 q (m + 1))).1
    let _ : TopologicalSpace ℚ := basisTopology τ
    obtain ⟨z, ⟨hzW, hz_ann⟩, hzD⟩ :=
      (hD_dense n).inter_open_nonempty (W ∩ annulus q m) (hW_open.inter hann_open)
        ⟨y, hyW, hym_ann⟩
    exact ⟨(m, z), hnm, ⟨hzW, hzD⟩, hz_ann⟩
  choose mz hmz_ge hmz_mem using hex_mz
  let g_W : 𝒲 → ℕ → ℕ := fun w n ↦ max ((mz w n).1 + 1) (enumRat.symm (mz w n).2 + 1)
  obtain ⟨f₀, hf₀⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber g_W h𝒲_card
  let f : ℕ → ℕ := Nat.rec (f₀ 0) fun n prev ↦ max prev (f₀ (n + 1))
  have hf_mono : Monotone f := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hf₀_le : ∀ n : ℕ, f₀ n ≤ f n := fun n ↦ match n with
    | 0 => le_rfl
    | k + 1 => le_max_right _ _
  refine ⟨f, fun q n ↦ ?_, fun q W hWτ hqW ↦ ?_⟩
  · refine ((Finset.finite_toSet (Finset.range (f n))).biUnion
      fun k _ ↦ finite_I_slice q f k).subset ?_
    rintro x ⟨⟨hxI, _⟩, _, hx_not⟩
    obtain ⟨k, hxk⟩ := mem_I_set_iff.mp hxI
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨?_, hxk⟩⟩
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hfk
    exact hx_not (basicNbhd_anti q hfk (mem_annulus_iff.mp (mem_I_slice_iff.mp hxk).2).1)
  · let w : 𝒲 := ⟨(W, q), hWτ, hqW⟩
    filter_upwards [hf₀ w] with n hn
    have hgn : g_W w n ≤ f n := hn.trans (hf₀_le n)
    let m : ℕ := (mz w n).1
    let z : ℚ := (mz w n).2
    have hnm : n ≤ m := hmz_ge w n
    have hm1_le : m + 1 ≤ f n := (le_max_left _ _).trans hgn
    have hl_lt : enumRat.symm z < f n := Nat.lt_of_succ_le ((le_max_right _ _).trans hgn)
    have hz_mem : z ∈ W ∩ D n ∩ annulus q m := hmz_mem w n
    refine ⟨z, hz_mem.1.1, ⟨?_, hz_mem.1.2⟩, ?_⟩
    · rw [mem_I_set_iff]
      refine ⟨m, ?_⟩
      rw [mem_I_slice_iff]
      exact ⟨⟨enumRat.symm z, hl_lt.trans_le (hf_mono hnm), enumRat.apply_symm_apply z⟩,
        hz_mem.2⟩
    · have hz_ann := mem_annulus_iff.mp hz_mem.2
      refine ⟨basicNbhd_anti q hnm hz_ann.1, fun hbad ↦ hz_ann.2 ?_⟩
      exact basicNbhd_anti q hm1_le hbad

/-! ### Proposition `\label{ringRule}`: Tree of prefixes and closure preservation -/

/-- The downward-closed prefix tree
$T_A = \{s \in 2^{<\omega} : \exists a \in A,\ s \le \varphi(a)\}$ associated to
$\varphi : \mathbb{Q} \to 2^{<\omega}$ and $A \subseteq \mathbb{Q}$. -/
def subtreeOf (φ : ℚ → List Bool) (A : Set ℚ) : Set (List Bool) :=
  {s : List Bool | ∃ a ∈ A, s <+: φ a}

@[simp]
theorem mem_subtreeOf_iff {φ : ℚ → List Bool} {A : Set ℚ} {s : List Bool} :
    s ∈ subtreeOf φ A ↔ ∃ a ∈ A, s <+: φ a :=
  Iff.rfl

/-- Predicate that $\rho \in 2^\omega$ is an infinite branch of $T \subseteq 2^{<\omega}$. -/
def IsInfiniteBranch (T : Set (List Bool)) (ρ : ℕ → Bool) : Prop :=
  ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ ρ i) ∈ T

@[simp]
theorem isInfiniteBranch_iff {T : Set (List Bool)} {ρ : ℕ → Bool} :
    IsInfiniteBranch T ρ ↔ ∀ n : ℕ, List.ofFn (fun i : Fin n ↦ ρ i) ∈ T :=
  Iff.rfl

/-- **Proposition 4**: for any $\varphi : \mathbb{Q} \to 2^{<\omega}$,
$A \subseteq I(q, f)$, and clopen bases $\tau, \sigma$ such that every $W \in \sigma$ with
$q \in W$ satisfies
$W \cap I(q, f) =^* U \cap I(q, f) \setminus
\{x : \exists \rho \in F,\ \exists n,\ \varphi(x) = \rho \upharpoonright n\}$
for some $U \in \tau$ and finite $F \subseteq 2^\omega$, either $q$ is in the
$\sigma$-closure of $A$ or there is $U \in \tau$ such that $T_{A \cap U}$ (with respect to
$\varphi$) has only finitely many infinite branches. -/
theorem closure_of_ringRule {τ σ : Set (Set ℚ)} (_hτ : IsClopenBasis τ) (hσ : IsClopenBasis σ)
    (φ : ℚ → List Bool) {q : ℚ} {f : ℕ → ℕ} {A : Set ℚ} (hAI : A ⊆ I_set q f)
    (h_ring : ∀ W ∈ σ, q ∈ W → ∃ (F : Finset (ℕ → Bool)) (U : Set ℚ),
      U ∈ τ ∧
      AlmostEq (W ∩ I_set q f)
        ((U ∩ I_set q f) \
          {x : ℚ | ∃ ρ ∈ F, ∃ n : ℕ, φ x = List.ofFn (fun i : Fin n ↦ ρ i)})) :
    q ∈ @closure ℚ (basisTopology σ) A ∨
      ∃ U ∈ τ, {ρ : ℕ → Bool | IsInfiniteBranch (subtreeOf φ (A ∩ U)) ρ}.Finite := by
  classical
  by_cases hq_cl : q ∈ @closure ℚ (basisTopology σ) A
  · exact Or.inl hq_cl
  right
  let _ : TopologicalSpace ℚ := basisTopology σ
  rw [mem_closure_iff] at hq_cl
  push Not at hq_cl
  obtain ⟨O, hO_open, hqO, hOA⟩ := hq_cl
  obtain ⟨W, hWσ, hqW, hWO⟩ :=
    @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
      ℚ (basisTopology σ) σ hσ.isTopologicalBasis q O hqO hO_open
  have hWA : W ∩ A = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨hxW, hxA⟩ ↦
    Set.eq_empty_iff_forall_notMem.mp hOA x ⟨hWO hxW, hxA⟩
  obtain ⟨F, U, hUτ, hae⟩ := h_ring W hWσ hqW
  have hsub_ae := (almostEq_iff.mp hae).2
  refine ⟨U, hUτ, ?_⟩
  let E : Set ℚ :=
    ((U ∩ I_set q f) \
      {x : ℚ | ∃ ρ ∈ F, ∃ n : ℕ, φ x = List.ofFn (fun i : Fin n ↦ ρ i)}) \
      (W ∩ I_set q f)
  have hE_fin : E.Finite := hsub_ae
  let M : ℕ := (hE_fin.toFinset.image (fun x ↦ (φ x).length)).sup id + 1
  refine (Finset.finite_toSet F).subset fun ρ hρ ↦ ?_
  have hex_k : ∀ k : ℕ, M ≤ k → ∃ ρ' ∈ F, ∀ i < k, ρ i = ρ' i := by
    intro k hkM
    obtain ⟨a, ⟨haA, haU⟩, hpref⟩ := hρ k
    have haI : a ∈ I_set q f := hAI haA
    have ha_not_W : a ∉ W := fun haW ↦ by
      have : a ∈ W ∩ A := ⟨haW, haA⟩
      rw [hWA] at this
      exact this
    have ha_not_E : a ∉ E := by
      intro haE
      have hlen_le : (φ a).length ≤ M - 1 :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨a, hE_fin.mem_toFinset.mpr haE, rfl⟩)
      have hlen_ge : k ≤ (φ a).length := by
        simpa using hpref.length_le
      omega
    have ha_in_F : ∃ ρ' ∈ F, ∃ n : ℕ, φ a = List.ofFn (fun i : Fin n ↦ ρ' i) := by
      by_contra hnotF
      exact ha_not_E ⟨⟨⟨haU, haI⟩, hnotF⟩, fun hWI ↦ ha_not_W hWI.1⟩
    obtain ⟨ρ', hρ'F, n, hphi⟩ := ha_in_F
    refine ⟨ρ', hρ'F, fun i hik ↦ ?_⟩
    rw [hphi] at hpref
    have hlen : k ≤ n := by simpa using hpref.length_le
    have hget := List.IsPrefix.getElem hpref (i := i) (by simpa using hik)
    simpa using hget
  choose ρ_seq hρ_mem hρ_agree using hex_k
  let g : ℕ → F := fun m ↦
    ⟨ρ_seq (M + m) (Nat.le_add_right M m), hρ_mem (M + m) (Nat.le_add_right M m)⟩
  obtain ⟨ρ₀, hinf_fiber⟩ := Finite.exists_infinite_fiber g
  have heq_ρ : ρ = ρ₀.1 := by
    ext i
    have hinf_set : {m : ℕ | g m = ρ₀}.Infinite := Set.infinite_coe_iff.mp hinf_fiber
    obtain ⟨m, hm_eq, hm_gt⟩ := (hinf_set.sdiff (Set.finite_lt_nat (i + 1))).nonempty
    have hρm : ρ_seq (M + m) (Nat.le_add_right M m) = ρ₀.1 := congr_arg Subtype.val hm_eq
    have hi_lt : i < M + m := by
      have : i + 1 ≤ m := Nat.not_lt.mp hm_gt
      omega
    rw [← hρm]
    exact hρ_agree (M + m) (Nat.le_add_right M m) i hi_lt
  rw [heq_ρ]
  exact ρ₀.2

/-! ### Lemma `\label{mainLemma}`: Main countable partition extension lemma -/

private lemma I_set_diff_tau0_finite (p : ℚ) (f : ℕ → ℕ) {W : Set ℚ} (hW : W ∈ tau0) (hpW : p ∈ W) :
    (I_set p f \ W).Finite := by
  have hW_open : @IsOpen ℚ (inferInstance : TopologicalSpace ℚ) W := by
    rw [← generateFrom_tau0_eq]
    exact isClopenBasis_tau0.isOpen hW
  rw [Metric.isOpen_iff] at hW_open
  obtain ⟨ε, hε, hball⟩ := hW_open p hpW
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt 2 / (2 * ε))
  have hnbhd_sub : basicNbhd p N ⊆ W := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Rat.dist_eq, abs_sub_lt_iff]
    rw [mem_basicNbhd_iff] at hy
    have hr_lt : baseRadius N < ε := by
      rw [baseRadius_def]
      rw [div_lt_iff₀ (by positivity)]
      have hpos1 : 0 < 2 * ε := by positivity
      rw [div_lt_iff₀ hpos1] at hN
      nlinarith [Real.sqrt_pos.mpr zero_lt_two]
    constructor <;> linarith [hy.1, hy.2]
  have hsub_union : I_set p f \ W ⊆ ⋃ n ∈ Finset.range N, I_slice p f n := by
    intro x ⟨hxI, hxW⟩
    rw [mem_I_set_iff] at hxI
    obtain ⟨n, hslice⟩ := hxI
    by_cases hnN : n < N
    · exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hnN), hslice⟩
    · exfalso
      apply hxW
      have hslice' := mem_I_slice_iff.mp hslice
      exact hnbhd_sub (basicNbhd_anti p (Nat.not_lt.mp hnN) (mem_annulus_iff.mp hslice'.2).1)
  exact ((Finset.finite_toSet (Finset.range N)).biUnion fun n _ ↦ finite_I_slice p f n).subset
    hsub_union

private lemma I_set_almostDisjoint_of_ne {p q : ℚ} (hpq : p ≠ q) (f : ℕ → ℕ) :
    AlmostDisjoint (I_set p f) (I_set q f) := by
  rw [almostDisjoint_iff]
  let _ : TopologicalSpace ℚ := basisTopology tau0
  have ht2 : T2Space ℚ := isClopenBasis_tau0.t2Space_of_tau0_subset Set.Subset.rfl
  obtain ⟨U, V, hU, hV, hpU, hqV, hdisj⟩ := t2_separation hpq
  obtain ⟨W₁, hW₁, hpW₁, hW₁U⟩ :=
    @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
      ℚ (basisTopology tau0) tau0 isClopenBasis_tau0.isTopologicalBasis p U hpU hU
  obtain ⟨W₂, hW₂, hqW₂, hW₂V⟩ :=
    @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
      ℚ (basisTopology tau0) tau0 isClopenBasis_tau0.isTopologicalBasis q V hqV hV
  have hsub : I_set p f ∩ I_set q f ⊆ (I_set p f \ W₁) ∪ (I_set q f \ W₂) := by
    intro x ⟨hxp, hxq⟩
    by_cases hxW₁ : x ∈ W₁
    · right
      refine ⟨hxq, fun hxW₂ ↦ ?_⟩
      exact Set.disjoint_left.mp hdisj (hW₁U hxW₁) (hW₂V hxW₂)
    · exact Or.inl ⟨hxp, hxW₁⟩
  exact ((I_set_diff_tau0_finite p f hW₁ hpW₁).union (I_set_diff_tau0_finite q f hW₂ hqW₂)).subset
    hsub

private noncomputable def colorRec (r : ℚ) (B : Set ℚ) (I0 Ipos : ℕ → Set ℚ) :
    ℕ → ℚ → Option ℕ
  | 0, y => by
    classical
    exact if y = r then some 0 else if y ∈ B then some (enumRat.symm y + 1) else none
  | k + 1, y => by
    classical
    exact match colorRec r B I0 Ipos k y with
    | some n => some n
    | none =>
      let c := (colorRec r B I0 Ipos k (enumRat k)).getD 1
      let Ik := if c = 0 then I0 k else Ipos k
      if y = enumRat k ∨ y ∈ Ik then some c else none

/-- **Lemma 5** (`\label{mainLemma}` and its Claim): given a clopen basis
$\tilde\tau \supseteq \tau_0$, a family $\mathcal I$ of $\tilde\tau$-converging sequences with
$|\tilde\tau| + |\mathcal I| < \mathfrak{b}$, $\tilde f \in \omega^\omega$, a set
$B \subseteq \mathbb{Q}$ almost disjoint from each $I \in \mathcal I$, and $A \subseteq \mathbb{Q}$
with $r \in \mathbb{Q} \setminus A^{(1)}$, there exist $f \ge \tilde f$ and a countable partition
$\{U_n : n \in \omega\}$ of $\mathbb{Q}$ extending $\tilde\tau$ to $\sigma$ such that:
1. $I \subseteq^* I(q, f)$ for each $I \in \mathcal I$ converging to $q$;
2. $\{U_n : n \in \omega\}$ is a partition of $\mathbb{Q}$ (so
   $\sigma = \text{extendBasis}(\tilde\tau, U)$ is a clopen basis);
3. every $I \in \mathcal I$ remains $\sigma$-converging;
4. each $U_n \cap B$ has at most one element (so $B$ is $\sigma$-closed and discrete);
5. $r \in U_0$ and $U_0$ is disjoint from $A^{(1)}$ (and hence from $A$);
6. $U_n \cap I(q, f) =^* I(q, f) \setminus B$ for all $n > 0$ and $q \in U_n$;
7. $U_0 \cap I(q, f) =^* I(q, f) \setminus (B \cup A^{(1)})$ for all $q \in U_0$. -/
theorem exists_extension_mainLemma {tildeTau : Set (Set ℚ)} (hTau : IsClopenBasis tildeTau)
    (htau0 : tau0 ⊆ tildeTau) {ℐ : Set (Set ℚ)}
    (hℐ_conv : ∀ I ∈ ℐ, ∃ q : ℚ, SeqConvergesIn tildeTau I q)
    (hcard : #tildeTau + #ℐ < Cardinal.boundingNumber)
    (tildeF : ℕ → ℕ) {B : Set ℚ} (hB_ad : ∀ I ∈ ℐ, AlmostDisjoint B I)
    {A : Set ℚ} {r : ℚ} (hrA1 : r ∉ seqClosureStep tildeTau A) :
    ∃ (f : ℕ → ℕ) (U : ℕ → Set ℚ),
      tildeF ≤ f ∧
      (⋃ n : ℕ, U n) = Set.univ ∧
      Pairwise (Disjoint on U) ∧
      (∀ q : ℚ, ∀ I ∈ ℐ, SeqConvergesIn tildeTau I q → AlmostSubset I (I_set q f)) ∧
      (∀ I ∈ ℐ, ∀ q : ℚ, SeqConvergesIn tildeTau I q →
        SeqConvergesIn (extendBasis tildeTau U) I q) ∧
      (∀ n : ℕ, (U n ∩ B).Subsingleton) ∧
      r ∈ U 0 ∧
      Disjoint (U 0) (seqClosureStep tildeTau A) ∧
      (∀ n : ℕ, 0 < n → ∀ q ∈ U n, AlmostEq (U n ∩ I_set q f) (I_set q f \ B)) ∧
      (∀ q ∈ U 0, AlmostEq (U 0 ∩ I_set q f) (I_set q f \ (B ∪ seqClosureStep tildeTau A))) := by
  classical
  have hℐ_lt : #ℐ < Cardinal.lift.{0} Cardinal.boundingNumber := by
    rw [Cardinal.lift_id]
    exact (le_add_self.trans_lt hcard)
  have hlim_unique : ∀ (I : Set ℚ) (p q : ℚ),
      SeqConvergesIn tildeTau I p → SeqConvergesIn tildeTau I q → p = q := by
    intro I p q hp hq
    have hp' := seqConvergesIn_iff.mp hp
    have hq' := seqConvergesIn_iff.mp hq
    let _ : TopologicalSpace ℚ := basisTopology tildeTau
    have ht2 : T2Space ℚ := hTau.t2Space_of_tau0_subset htau0
    by_contra hpq
    obtain ⟨W₁, W₂, hW₁, hW₂, hpW₁, hqW₂, hdisj⟩ := t2_separation hpq
    obtain ⟨V₁, hV₁τ, hpV₁, hV₁W₁⟩ :=
      @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
        ℚ (basisTopology tildeTau) tildeTau hTau.isTopologicalBasis p W₁ hpW₁ hW₁
    obtain ⟨V₂, hV₂τ, hqV₂, hV₂W₂⟩ :=
      @TopologicalSpace.IsTopologicalBasis.exists_subset_of_mem_open
        ℚ (basisTopology tildeTau) tildeTau hTau.isTopologicalBasis q W₂ hqW₂ hW₂
    obtain ⟨x, hxI, hxn⟩ :=
      (hp'.1.sdiff ((hp'.2 V₁ hV₁τ hpV₁).union (hq'.2 V₂ hV₂τ hqV₂))).nonempty
    have hxV₁ : x ∈ V₁ := by
      by_contra hnot; exact hxn (Or.inl ⟨hxI, hnot⟩)
    have hxV₂ : x ∈ V₂ := by
      by_contra hnot; exact hxn (Or.inr ⟨hxI, hnot⟩)
    exact Set.disjoint_left.mp hdisj (hV₁W₁ hxV₁) (hV₂W₂ hxV₂)
  choose q_lim hq_lim using hℐ_conv
  have h_ann_fin : ∀ (I : ℐ) (n : ℕ), (I.1 ∩ annulus (q_lim I.1 I.2) n).Finite := by
    intro I n
    refine ((seqConvergesIn_iff.mp (hq_lim I.1 I.2)).2 (basicNbhd (q_lim I.1 I.2) (n + 1))
      (htau0 (basicNbhd_mem_tau0 _ _)) (mem_basicNbhd_self _ _)).subset ?_
    rintro x ⟨hxI, hx_ann⟩
    exact ⟨hxI, (mem_annulus_iff.mp hx_ann).2⟩
  let g_seq : ℐ → ℕ → ℕ := fun I n ↦
    (((h_ann_fin I n).toFinset.image enumRat.symm).sup id) + 1
  obtain ⟨f₀, hf₀⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber g_seq hℐ_lt
  let f : ℕ → ℕ := fun n ↦ max (tildeF n) (f₀ n)
  have hf_ge : tildeF ≤ f := fun n ↦ le_max_left _ _
  have hf_claim : ∀ (q : ℚ) (I : Set ℚ) (hI : I ∈ ℐ),
      SeqConvergesIn tildeTau I q → AlmostSubset I (I_set q f) := by
    intro q I hI hconv
    have hq_eq : q_lim I hI = q := hlim_unique I _ q (hq_lim I hI) hconv
    subst hq_eq
    have hfw := hf₀ ⟨I, hI⟩
    rw [Filter.eventually_atTop] at hfw
    obtain ⟨N, hN⟩ := hfw
    have hsub : I \ I_set (q_lim I hI) f ⊆
        {q_lim I hI} ∪ (I \ basicNbhd (q_lim I hI) N) ∪
          ⋃ n ∈ Finset.range N, (I ∩ annulus (q_lim I hI) n) := by
      intro x ⟨hxI, hx_not⟩
      by_cases hxq : x = q_lim I hI
      · exact Or.inl (Or.inl hxq)
      · by_cases hxN : x ∈ basicNbhd (q_lim I hI) N
        · have hex_m : ∃ m : ℕ, x ∉ basicNbhd (q_lim I hI) (m + 1) := by
            by_contra! hall
            exact hxq (eq_of_forall_mem_basicNbhd fun k ↦ match k with
              | 0 => basicNbhd_anti (q_lim I hI) (Nat.zero_le 1) (hall 0)
              | k + 1 => hall k)
          let m : ℕ := Nat.find hex_m
          have hm_not : x ∉ basicNbhd (q_lim I hI) (m + 1) := Nat.find_spec hex_m
          have hNm : N ≤ m := by
            by_contra! hlt
            exact hm_not (basicNbhd_anti (q_lim I hI) (Nat.succ_le_of_lt hlt) hxN)
          have hxm_ann : x ∈ annulus (q_lim I hI) m := by
            rw [mem_annulus_iff]
            refine ⟨?_, hm_not⟩
            cases hm : m with
            | zero => exact basicNbhd_anti (q_lim I hI) (Nat.zero_le N) hxN
            | succ k =>
              by_contra hnot
              have hk_lt : k < Nat.find hex_m := by change k < m; omega
              exact Nat.find_min hex_m hk_lt hnot
          exfalso
          apply hx_not
          rw [mem_I_set_iff]
          refine ⟨m, ?_⟩
          rw [mem_I_slice_iff]
          refine ⟨⟨enumRat.symm x, ?_, enumRat.apply_symm_apply x⟩, hxm_ann⟩
          have hlt_g : enumRat.symm x < g_seq ⟨I, hI⟩ m := Nat.lt_succ_of_le
            (Finset.le_sup (f := id) (Finset.mem_image.mpr
              ⟨x, (h_ann_fin ⟨I, hI⟩ m).mem_toFinset.mpr ⟨hxI, hxm_ann⟩, rfl⟩))
          exact hlt_g.trans_le ((hN m hNm).trans (le_max_right _ _))
        · exact Or.inl (Or.inr ⟨hxI, hxN⟩)
    exact almostSubset_iff.mpr ((((Set.finite_singleton _).union ((seqConvergesIn_iff.mp hconv).2
      (basicNbhd (q_lim I hI) N) (htau0 (basicNbhd_mem_tau0 _ _))
      (mem_basicNbhd_self _ _))).union
      ((Finset.finite_toSet (Finset.range N)).biUnion fun n _ ↦ h_ann_fin ⟨I, hI⟩ n)).subset hsub)
  let A1 : Set ℚ := seqClosureStep tildeTau A
  let I_raw_pos : ℚ → Set ℚ := fun q ↦ I_set q f \ B
  let I_raw_zero : ℚ → Set ℚ := fun q ↦ I_set q f \ (B ∪ A1)
  have hI_zero_sub_pos : ∀ q : ℚ, I_raw_zero q ⊆ I_raw_pos q := fun q _ hx ↦
    ⟨hx.1, fun hxB ↦ hx.2 (Or.inl hxB)⟩
  have hI_raw_ad : ∀ p q : ℚ, p ≠ q → AlmostDisjoint (I_raw_pos p) (I_raw_pos q) := by
    intro p q hpq
    rw [almostDisjoint_iff]
    exact (almostDisjoint_iff.mp (I_set_almostDisjoint_of_ne hpq f)).subset
      (Set.inter_subset_inter Set.sdiff_subset Set.sdiff_subset)
  let I_disj_pos : ℕ → Set ℚ := fun k ↦
    I_raw_pos (enumRat k) \ (({r} ∪ B ∪ enumRat '' (Finset.range (k + 1) : Set ℕ)) ∪
      ⋃ l ∈ Finset.range k, I_raw_pos (enumRat l))
  let I_disj_zero : ℕ → Set ℚ := fun k ↦
    I_raw_zero (enumRat k) \ (({r} ∪ B ∪ enumRat '' (Finset.range (k + 1) : Set ℕ)) ∪
      ⋃ l ∈ Finset.range k, I_raw_pos (enumRat l))
  have hI_disj_zero_sub_pos : ∀ k : ℕ, I_disj_zero k ⊆ I_disj_pos k := fun k _ hx ↦
    ⟨hI_zero_sub_pos _ hx.1, hx.2⟩
  have hI_disj_pos_sub : ∀ k : ℕ, I_disj_pos k ⊆ I_raw_pos (enumRat k) :=
    fun _ ↦ Set.sdiff_subset
  have hI_disj_zero_sub : ∀ k : ℕ, I_disj_zero k ⊆ I_raw_zero (enumRat k) :=
    fun _ ↦ Set.sdiff_subset
  have hI_disj_pos_diff_fin : ∀ k : ℕ, (I_raw_pos (enumRat k) \ I_disj_pos k).Finite := by
    intro k
    have hsub : I_raw_pos (enumRat k) \ I_disj_pos k ⊆
        ({r} ∪ enumRat '' (Finset.range (k + 1) : Set ℕ)) ∪
          ⋃ l ∈ Finset.range k, (I_raw_pos (enumRat k) ∩ I_raw_pos (enumRat l)) := by
      intro x ⟨hx_raw, hx_not⟩
      have hx_in : x ∈ ({r} ∪ B ∪ enumRat '' (Finset.range (k + 1) : Set ℕ)) ∪
          ⋃ l ∈ Finset.range k, I_raw_pos (enumRat l) := by
        by_contra hnot; exact hx_not ⟨hx_raw, hnot⟩
      rcases hx_in with (hrB | henum) | hunion
      · rcases hrB with hxr | hxB
        · exact Or.inl (Or.inl hxr)
        · exact (hx_raw.2 hxB).elim
      · exact Or.inl (Or.inr henum)
      · obtain ⟨l, hl, hxl⟩ := Set.mem_iUnion₂.mp hunion
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, hl, hx_raw, hxl⟩)
    refine (((Set.finite_singleton r).union ((Finset.finite_toSet _).image enumRat)).union
      ((Finset.finite_toSet (Finset.range k)).biUnion fun l hl ↦ ?_)).subset hsub
    have hlk : l ≠ k := (Finset.mem_range.mp hl).ne
    exact almostDisjoint_iff.mp (hI_raw_ad (enumRat k) (enumRat l) (enumRat.injective.ne hlk.symm))
  have hI_disj_zero_diff_fin : ∀ k : ℕ, (I_raw_zero (enumRat k) \ I_disj_zero k).Finite := by
    intro k
    refine (hI_disj_pos_diff_fin k).subset ?_
    rintro x ⟨hx0, hx_not⟩
    exact ⟨hI_zero_sub_pos _ hx0, fun hpos ↦ hx_not ⟨hx0, hpos.2⟩⟩
  let h_rec : ℕ → (ℚ → Option ℕ) := colorRec r B I_disj_zero I_disj_pos
  have h_rec_mono : ∀ {j k : ℕ} (hjk : j ≤ k) {y : ℚ} {n : ℕ},
      h_rec j y = some n → h_rec k y = some n := by
    intro j k hjk
    induction hjk with
    | refl => exact fun h ↦ h
    | @step m _ ih =>
      intro y n hj
      dsimp [h_rec] at ih ⊢
      simp only [colorRec, ih hj]
  have h_rec_dom_sub : ∀ (k : ℕ) (y : ℚ),
      (h_rec k y).isSome →
        y ∈ ({r} ∪ B ∪ enumRat '' (Finset.range k : Set ℕ)) ∪
          ⋃ l ∈ Finset.range k, I_disj_pos l := by
    intro k
    induction k with
    | zero =>
      intro y hy
      dsimp [h_rec] at hy
      simp only [colorRec] at hy
      by_cases h1 : y = r
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : y ∈ B
        · exact Or.inl (Or.inl (Or.inr h2))
        · simp [h1, h2] at hy
    | succ k ih =>
      intro y hy
      dsimp [h_rec] at ih hy
      simp only [colorRec] at hy
      cases hprev : colorRec r B I_disj_zero I_disj_pos k y with
      | some n =>
        rcases ih y (by simp [hprev]) with (hrB | ⟨l, hl, rfl⟩) | hunion
        · exact Or.inl (Or.inl hrB)
        · exact Or.inl (Or.inr ⟨l, Finset.mem_coe.mpr (Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hl)))), rfl⟩)
        · obtain ⟨l, hl, hyl⟩ := Set.mem_iUnion₂.mp hunion
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp hl)), hyl⟩)
      | none =>
        rw [hprev] at hy
        by_cases hcond : y = enumRat k ∨ y ∈
            (if (colorRec r B I_disj_zero I_disj_pos k (enumRat k)).getD 1 = 0
              then I_disj_zero k else I_disj_pos k)
        · rcases hcond with rfl | hyk
          · refine Or.inl (Or.inr ⟨enumRat.symm (enumRat k), ?_, enumRat.apply_symm_apply _⟩)
            rw [Finset.mem_coe, Finset.mem_range, enumRat.symm_apply_apply]
            exact Nat.lt_succ_self k
          · refine Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩)
            split_ifs at hyk
            · exact hI_disj_zero_sub_pos k hyk
            · exact hyk
        · simp [hcond] at hy
  have h_rec_zero_not_A1 : ∀ (k : ℕ) (y : ℚ), h_rec k y = some 0 → y ∉ A1 := by
    intro k
    induction k with
    | zero =>
      intro y hy
      dsimp [h_rec] at hy
      simp only [colorRec] at hy
      by_cases h1 : y = r
      · subst h1; exact hrA1
      · by_cases h2 : y ∈ B
        · simp [h1, h2] at hy
        · simp [h1, h2] at hy
    | succ k ih =>
      intro y hy
      dsimp [h_rec] at ih hy
      simp only [colorRec] at hy
      cases hprev : colorRec r B I_disj_zero I_disj_pos k y with
      | some n =>
        rw [hprev] at hy
        injection hy with h0
        subst h0
        exact ih y hprev
      | none =>
        rw [hprev] at hy
        by_cases hcond : y = enumRat k ∨ y ∈
            (if (colorRec r B I_disj_zero I_disj_pos k (enumRat k)).getD 1 = 0
              then I_disj_zero k else I_disj_pos k)
        · simp only [hcond, ↓reduceIte] at hy
          injection hy with hc0
          have hk0 : colorRec r B I_disj_zero I_disj_pos k (enumRat k) = some 0 := by
            cases hck : colorRec r B I_disj_zero I_disj_pos k (enumRat k) with
            | none => simp [hck] at hc0
            | some m =>
              simp only [hck, Option.getD_some] at hc0
              subst hc0
              rfl
          have hk_not_A1 : enumRat k ∉ A1 := ih (enumRat k) hk0
          rcases hcond with rfl | hyk
          · exact hk_not_A1
          · have hc_zero : (colorRec r B I_disj_zero I_disj_pos k (enumRat k)).getD 1 = 0 := by
              simp [hk0]
            simp only [hc_zero, ↓reduceIte] at hyk
            have hy_raw := hI_disj_zero_sub k hyk
            exact fun hyA1 ↦ hy_raw.2 (Or.inr hyA1)
        · simp [hcond] at hy
  let h : ℚ → ℕ := fun y ↦ (h_rec (enumRat.symm y + 1) y).getD 0
  have h_spec : ∀ y : ℚ, h_rec (enumRat.symm y + 1) y = some (h y) := by
    intro y
    have hsome : (h_rec (enumRat.symm y + 1) y).isSome := by
      let k := enumRat.symm y
      have hky : enumRat k = y := enumRat.apply_symm_apply y
      change (colorRec r B I_disj_zero I_disj_pos (k + 1) y).isSome
      simp only [colorRec]
      cases hp : colorRec r B I_disj_zero I_disj_pos k y with
      | some n => simp
      | none =>
        have hor : y = enumRat k ∨ y ∈
            if (colorRec r B I_disj_zero I_disj_pos k (enumRat k)).getD 1 = 0
            then I_disj_zero k else I_disj_pos k := Or.inl hky.symm
        simp only [hor, ↓reduceIte, Option.isSome_some]
    cases hval : h_rec (enumRat.symm y + 1) y with
    | none => simp [hval] at hsome
    | some n =>
      have hn : h y = n := by dsimp [h]; rw [hval]; rfl
      exact congr_arg some hn.symm
  have h_of_rec : ∀ (k : ℕ) (y : ℚ) (n : ℕ), h_rec k y = some n → h y = n := by
    intro k y n hky
    let m := max k (enumRat.symm y + 1)
    have h1 : h_rec m y = some n := h_rec_mono (le_max_left _ _) hky
    have h2 : h_rec m y = some (h y) := h_rec_mono (le_max_right _ _) (h_spec y)
    rw [h1] at h2
    injection h2 with h_eq
    exact h_eq.symm
  let U : ℕ → Set ℚ := fun n ↦ {y : ℚ | h y = n}
  have hU_cov : (⋃ n : ℕ, U n) = Set.univ := by
    ext y; simp [U]
  have hU_disj : Pairwise (Disjoint on U) := by
    intro m n hmn
    dsimp [Function.onFun, U]
    rw [Set.disjoint_left]
    intro y hym hyn
    exact hmn (hym.symm.trans hyn)
  have h_outside_dom_k : ∀ (k : ℕ) {y : ℚ}, y ∈ I_disj_pos k → h_rec k y = none := by
    intro k y hyk
    cases hp : h_rec k y with
    | none => rfl
    | some n =>
      exfalso
      rcases h_rec_dom_sub k y (by simp [hp]) with (hrB | ⟨l, hl, rfl⟩) | hunion
      · rcases hrB with hxr | hxB
        · exact hyk.2 (Or.inl (Or.inl (Or.inl hxr)))
        · exact hyk.2 (Or.inl (Or.inl (Or.inr hxB)))
      · exact hyk.2 (Or.inl (Or.inr ⟨l, Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hl)))), rfl⟩))
      · obtain ⟨l, hl, hyl⟩ := Set.mem_iUnion₂.mp hunion
        exact hyk.2 (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hl, hI_disj_pos_sub l hyl⟩))
  have h_color_k : ∀ (k : ℕ), (h_rec k (enumRat k)).getD 1 = h (enumRat k) := by
    intro k
    have hstep_k : h_rec (k + 1) (enumRat k) = some ((h_rec k (enumRat k)).getD 1) := by
      dsimp [h_rec]
      simp only [colorRec]
      cases hp : colorRec r B I_disj_zero I_disj_pos k (enumRat k) with
      | some n => rfl
      | none => simp
    exact (h_of_rec (k + 1) (enumRat k) _ hstep_k).symm
  have hI_disj_pos_sub_U : ∀ k : ℕ, h (enumRat k) ≠ 0 → I_disj_pos k ⊆ U (h (enumRat k)) := by
    intro k hne y hyk
    have hprev_none : colorRec r B I_disj_zero I_disj_pos k y = none := h_outside_dom_k k hyk
    have hc : (colorRec r B I_disj_zero I_disj_pos k (enumRat k)).getD 1 ≠ 0 :=
      (h_color_k k).symm ▸ hne
    have hnext : h_rec (k + 1) y = some (h (enumRat k)) := by
      dsimp [h_rec]
      simp only [colorRec, hprev_none, hc, hyk, or_true, ↓reduceIte]
      exact congr_arg some (h_color_k k)
    exact h_of_rec (k + 1) y _ hnext
  have hI_disj_zero_sub_U : ∀ k : ℕ, h (enumRat k) = 0 → I_disj_zero k ⊆ U 0 := by
    intro k heq y hyk
    have hprev_none : colorRec r B I_disj_zero I_disj_pos k y = none :=
      h_outside_dom_k k (hI_disj_zero_sub_pos k hyk)
    have hc : (colorRec r B I_disj_zero I_disj_pos k (enumRat k)).getD 1 = 0 :=
      (h_color_k k).trans heq
    have hnext : h_rec (k + 1) y = some 0 := by
      dsimp [h_rec]
      simp only [colorRec, hprev_none, hc, hyk, or_true, ↓reduceIte]
    exact h_of_rec (k + 1) y 0 hnext
  have hr_U0 : r ∈ U 0 := by
    have hr0 : h_rec 0 r = some 0 := by simp [h_rec, colorRec]
    exact h_of_rec 0 r 0 hr0
  have hU0_disj_A1 : Disjoint (U 0) A1 := by
    rw [Set.disjoint_left]
    intro y hy0 hyA1
    exact h_rec_zero_not_A1 (enumRat.symm y + 1) y (hy0 ▸ h_spec y) hyA1
  have hU_B_sub : ∀ n : ℕ, (U n ∩ B).Subsingleton := by
    intro n x ⟨hxn, hxB⟩ y ⟨hyn, hyB⟩
    have hx0 : h_rec 0 x = if x = r then some 0 else some (enumRat.symm x + 1) := by
      simp [h_rec, colorRec, hxB]
    have hy0 : h_rec 0 y = if y = r then some 0 else some (enumRat.symm y + 1) := by
      simp [h_rec, colorRec, hyB]
    by_cases hxr : x = r
    · have hxr_eq : x = r := hxr
      have hn0 : n = 0 := hxn.symm.trans (hxr_eq ▸ hr_U0)
      subst hn0
      by_cases hyr : y = r
      · exact hxr_eq.trans hyr.symm
      · simp only [hyr, ↓reduceIte] at hy0
        have hcontra := (h_of_rec 0 y (enumRat.symm y + 1) hy0).symm.trans hyn
        omega
    · by_cases hyr : y = r
      · have hyr_eq : y = r := hyr
        have hn0 : n = 0 := hyn.symm.trans (hyr_eq ▸ hr_U0)
        subst hn0
        simp only [hxr, ↓reduceIte] at hx0
        have hcontra := (h_of_rec 0 x (enumRat.symm x + 1) hx0).symm.trans hxn
        omega
      · simp only [hxr, ↓reduceIte] at hx0
        simp only [hyr, ↓reduceIte] at hy0
        have h1 : enumRat.symm x + 1 = enumRat.symm y + 1 :=
          (h_of_rec 0 x _ hx0).symm.trans (hxn.trans (hyn.symm.trans (h_of_rec 0 y _ hy0)))
        exact enumRat.symm.injective (Nat.succ.inj h1)
  have h_pos_ae : ∀ n : ℕ, 0 < n → ∀ q ∈ U n,
      AlmostEq (U n ∩ I_set q f) (I_set q f \ B) := by
    intro n hn q hqU
    rw [almostEq_iff]
    let k := enumRat.symm q
    have hkq : enumRat k = q := enumRat.apply_symm_apply q
    have hq_eq : h q = n := hqU
    refine ⟨?_, ?_⟩
    · refine (hU_B_sub n).finite.subset ?_
      rintro x ⟨⟨hxU, hxI⟩, hx_raw⟩
      have hxB : x ∈ B := by
        by_contra hxB; exact hx_raw ⟨hxI, hxB⟩
      exact ⟨hxU, hxB⟩
    · refine (hI_disj_pos_diff_fin k).subset ?_
      rintro x ⟨hx_raw, hx_not⟩
      refine ⟨hkq ▸ hx_raw, fun hx_disj ↦ hx_not ⟨?_, hx_raw.1⟩⟩
      have hne : h (enumRat k) ≠ 0 := by rw [hkq, hq_eq]; omega
      have hmem := hI_disj_pos_sub_U k hne hx_disj
      rwa [hkq, hq_eq] at hmem
  have h_zero_ae : ∀ q ∈ U 0,
      AlmostEq (U 0 ∩ I_set q f) (I_set q f \ (B ∪ A1)) := by
    intro q hqU
    rw [almostEq_iff]
    let k := enumRat.symm q
    have hkq : enumRat k = q := enumRat.apply_symm_apply q
    refine ⟨?_, ?_⟩
    · refine (hU_B_sub 0).finite.subset ?_
      rintro x ⟨⟨hxU, hxI⟩, hx_raw⟩
      have hxBA1 : x ∈ B ∪ A1 := by
        by_contra hnot; exact hx_raw ⟨hxI, hnot⟩
      rcases hxBA1 with hxB | hxA1
      · exact ⟨hxU, hxB⟩
      · exact (Set.disjoint_left.mp hU0_disj_A1 hxU hxA1).elim
    · refine (hI_disj_zero_diff_fin k).subset ?_
      rintro x ⟨hx_raw, hx_not⟩
      refine ⟨hkq ▸ hx_raw, fun hx_disj ↦ hx_not ⟨?_, hx_raw.1⟩⟩
      have heq : h (enumRat k) = 0 := hkq ▸ hqU
      exact hI_disj_zero_sub_U k heq hx_disj
  have h_conv_preserve : ∀ I ∈ ℐ, ∀ q : ℚ, SeqConvergesIn tildeTau I q →
      SeqConvergesIn (extendBasis tildeTau U) I q := by
    intro I hI q hconv
    have hconv' := seqConvergesIn_iff.mp hconv
    rw [seqConvergesIn_iff]
    refine ⟨hconv'.1, ?_⟩
    intro W hW hqW
    rw [mem_extendBasis_iff] at hW
    rcases hW with hWτ | ⟨V, hVτ, n, rfl⟩
    · exact hconv'.2 W hWτ hqW
    · have hqV : q ∈ V := hqW.1
      have hqn : q ∈ U n := hqW.2
      have hI_sub_f : (I \ I_set q f).Finite := almostSubset_iff.mp (hf_claim q I hI hconv)
      have hI_disj_B : (I ∩ B).Finite := by
        simpa [Set.inter_comm] using hB_ad I hI
      have hI_Un_fin : (I \ U n).Finite := by
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
        · have hq_not_A1 : q ∉ A1 := Set.disjoint_left.mp hU0_disj_A1 hqn
          have hI_A1_fin : (I ∩ A1).Finite := by
            by_contra hinf
            have hinf' : (I ∩ A1).Infinite := hinf
            have hconv_sub : SeqConvergesIn tildeTau (I ∩ A1) q :=
              seqConvergesIn_iff.mpr ⟨hinf', fun W₀ hW₀ hqW₀ ↦ (hconv'.2 W₀ hW₀ hqW₀).subset
                fun x ⟨⟨hxI, _⟩, hxW₀⟩ ↦ ⟨hxI, hxW₀⟩⟩
            have hq_A1_A1 : q ∈ seqClosureStep tildeTau A1 :=
              mem_seqClosureStep_iff.mpr (Or.inr ⟨I ∩ A1, Set.inter_subset_right, hconv_sub⟩)
            have hTau_lt : #tildeTau < Cardinal.boundingNumber :=
              le_self_add.trans_lt hcard
            rw [seqClosureStep_idem_of_card_lt_boundingNumber hTau htau0 hTau_lt A] at hq_A1_A1
            exact hq_not_A1 hq_A1_A1
          have hzero_sub : ((I_set q f \ (B ∪ A1)) \ (U 0 ∩ I_set q f)).Finite :=
            (almostEq_iff.mp (h_zero_ae q hqn)).2
          have hsub : I \ U 0 ⊆ (I \ I_set q f) ∪
              ((I_set q f \ (B ∪ A1)) \ (U 0 ∩ I_set q f)) ∪ (I ∩ B) ∪ (I ∩ A1) := by
            intro x ⟨hxI, hxU0⟩
            by_cases hxIf : x ∈ I_set q f
            · by_cases hxB : x ∈ B
              · exact Or.inl (Or.inr ⟨hxI, hxB⟩)
              · by_cases hxA1 : x ∈ A1
                · exact Or.inr ⟨hxI, hxA1⟩
                · exact Or.inl (Or.inl (Or.inr ⟨⟨hxIf, fun hBA1 ↦ hBA1.elim hxB hxA1⟩,
                    fun hmem ↦ hxU0 hmem.1⟩))
            · exact Or.inl (Or.inl (Or.inl ⟨hxI, hxIf⟩))
          exact (((hI_sub_f.union hzero_sub).union hI_disj_B).union hI_A1_fin).subset hsub
        · have hpos_sub : ((I_set q f \ B) \ (U n ∩ I_set q f)).Finite :=
            (almostEq_iff.mp (h_pos_ae n hn_pos q hqn)).2
          have hsub : I \ U n ⊆ (I \ I_set q f) ∪
              ((I_set q f \ B) \ (U n ∩ I_set q f)) ∪ (I ∩ B) := by
            intro x ⟨hxI, hxUn⟩
            by_cases hxIf : x ∈ I_set q f
            · by_cases hxB : x ∈ B
              · exact Or.inr ⟨hxI, hxB⟩
              · exact Or.inl (Or.inr ⟨⟨hxIf, hxB⟩, fun hmem ↦ hxUn hmem.1⟩)
            · exact Or.inl (Or.inl ⟨hxI, hxIf⟩)
          exact ((hI_sub_f.union hpos_sub).union hI_disj_B).subset hsub
      have hsub_tot : I \ (V ∩ U n) ⊆ (I \ V) ∪ (I \ U n) := by
        intro x ⟨hxI, hxVU⟩
        by_cases hxV : x ∈ V
        · exact Or.inr ⟨hxI, fun hxUn ↦ hxVU ⟨hxV, hxUn⟩⟩
        · exact Or.inl ⟨hxI, hxV⟩
      exact ((hconv'.2 V hVτ hqV).union hI_Un_fin).subset hsub_tot
  refine ⟨f, U, hf_ge, hU_cov, hU_disj, hf_claim, h_conv_preserve, hU_B_sub, hr_U0,
    hU0_disj_A1, h_pos_ae, h_zero_ae⟩

/-! ### Lemma `\label{notH}`: Criterion ensuring $(\mathbb{Q}, \tau_{\mathfrak{b}})$ is not
$H$-separable -/

/-- The branch-restriction set $B(\alpha, \rho) = \bigcup_{n \in \omega} (Q_{\rho \upharpoonright n}
\cap \{q_\ell : \ell < f_\alpha(n)\})$ used in Lemma `\label{notH}` and Section 3. -/
noncomputable def badBranchSet
    (α : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord}) (ρ : ℕ → Bool) : Set ℚ :=
  ⋃ n : ℕ, Q_part (List.ofFn (fun i : Fin n ↦ ρ i)) ∩
    {q : ℚ | enumRat.symm q < unboundedFam α n}

@[simp]
theorem mem_badBranchSet_iff
    {α : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord}} {ρ : ℕ → Bool} {q : ℚ} :
    q ∈ badBranchSet α ρ ↔
      ∃ n : ℕ, q ∈ Q_part (List.ofFn (fun i : Fin n ↦ ρ i)) ∧
        enumRat.symm q < unboundedFam α n := by
  simp [badBranchSet]

/-- **Lemma 6**: if $\tau_{\mathfrak{b}} \supseteq \tau_0$ is a clopen basis
on $\mathbb{Q}$ such that every $Q_t$ ($t \in 2^{<\omega}$) is $\tau_{\mathfrak{b}}$-dense and
for every $\alpha < \mathfrak{b}$ there exists $\rho_\alpha \in 2^\omega$ with
$B(\alpha, \rho_\alpha)$ closed in $(\mathbb{Q}, \tau_{\mathfrak{b}})$, then
$(\mathbb{Q}, \tau_{\mathfrak{b}})$ is not $H$-separable. -/
theorem not_isHSeparableSpace_of_dense_Q_part {τ_b : Set (Set ℚ)} (_hτ : IsClopenBasis τ_b)
    (hQ_dense : ∀ t : List Bool, @Dense ℚ (basisTopology τ_b) (Q_part t))
    (hB_closed : ∀ α : {α : Ordinal.{0} // α < Cardinal.boundingNumber.ord},
      ∃ ρ : ℕ → Bool, @IsClosed ℚ (basisTopology τ_b) (badBranchSet α ρ)) :
    ¬ @Topology.IsHSeparableSpace ℚ (basisTopology τ_b) := by
  classical
  let _ : TopologicalSpace ℚ := basisTopology τ_b
  intro hH
  let _ : Encodable (List Bool) := Encodable.ofCountable (List Bool)
  let enumT : ℕ ≃ List Bool := (Denumerable.ofEncodableOfInfinite (List Bool)).eqv.symm
  let D : ℕ → Set ℚ := fun k ↦ Q_part (enumT k)
  obtain ⟨F, hF⟩ :=
    (@Topology.isHSeparableSpace_iff ℚ (basisTopology τ_b)).mp hH D (fun k ↦ hQ_dense (enumT k))
  have hF_sub : ∀ k, F k ⊆ D k := fun k ↦ (hF.1 k).1
  have hF_fin : ∀ k, (F k).Finite := fun k ↦ (hF.1 k).2
  have hF_H : ∀ A : Set ℕ, A.Infinite → Dense (⋃ n ∈ A, F n) := hF.2
  let h_bound : ℕ → ℕ := fun n ↦
    ((Finset.univ.image (fun v : Fin n → Bool ↦ List.ofFn v)).biUnion
      (fun t ↦ ((hF_fin (enumT.symm t)).toFinset.image enumRat.symm))).sup id + 1
  obtain ⟨α, hα_freq⟩ := not_isEventuallyBounded_unboundedFam h_bound
  obtain ⟨ρ, hB_cl⟩ := hB_closed α
  let L : Set ℕ := {n : ℕ | h_bound n < unboundedFam α n}
  have hL_inf : L.Infinite := Nat.frequently_atTop_iff_infinite.mp hα_freq
  let branchPrefix : ℕ → List Bool := fun n ↦ List.ofFn (fun i : Fin n ↦ ρ i)
  have hbp_inj : Function.Injective branchPrefix := fun m n hmn ↦ by
    have := congr_arg List.length hmn
    simpa [branchPrefix] using this
  let A : Set ℕ := (enumT.symm ∘ branchPrefix) '' L
  have hA_inf : A.Infinite := hL_inf.image ((enumT.symm.injective.comp hbp_inj).injOn)
  have h_union_sub : (⋃ k ∈ A, F k) ⊆ badBranchSet α ρ := by
    rintro q hq
    obtain ⟨k, ⟨n, hnL, rfl⟩, hqF⟩ := Set.mem_iUnion₂.mp hq
    have hq_mem := hF_sub (enumT.symm (branchPrefix n)) hqF
    dsimp [D] at hq_mem
    rw [enumT.apply_symm_apply] at hq_mem
    refine Set.mem_iUnion.mpr ⟨n, hq_mem, ?_⟩
    have hlt_hb : enumRat.symm q < h_bound n := by
      refine Nat.lt_succ_of_le (Finset.le_sup (f := id) ?_)
      refine Finset.mem_biUnion.mpr ⟨branchPrefix n,
        Finset.mem_image.mpr ⟨fun i : Fin n ↦ ρ i, Finset.mem_univ _, rfl⟩, ?_⟩
      exact Finset.mem_image.mpr
        ⟨q, (hF_fin (enumT.symm (branchPrefix n))).mem_toFinset.mpr hqF, rfl⟩
    exact hlt_hb.trans hnL
  have hB_dense : Dense (badBranchSet α ρ) := (hF_H A hA_inf).mono h_union_sub
  have hB_univ : badBranchSet α ρ = Set.univ := by
    rw [← hB_cl.closure_eq]
    exact hB_dense.closure_eq
  let t_other : List Bool := [!ρ 0]
  obtain ⟨q₀, hq₀⟩ := (hQ_dense t_other).nonempty
  have hq₀_B : q₀ ∈ badBranchSet α ρ := hB_univ ▸ Set.mem_univ q₀
  obtain ⟨n, hq₀_Q, _⟩ := Set.mem_iUnion.mp hq₀_B
  have ht_eq : branchPrefix n = t_other :=
    (mem_Q_part_iff_phiMap_eq.mp hq₀_Q).symm.trans (mem_Q_part_iff_phiMap_eq.mp hq₀)
  have hlen : n = 1 := by
    have := congr_arg List.length ht_eq
    simpa [branchPrefix, t_other] using this
  subst hlen
  have h0 : ρ 0 = !ρ 0 := by
    have := congr_arg (fun l : List Bool ↦ l[0]?) ht_eq
    simp [branchPrefix, t_other] at this
  cases hρ0 : ρ 0 <;> simp [hρ0] at h0

end Papers.arxiv_2509_22590
