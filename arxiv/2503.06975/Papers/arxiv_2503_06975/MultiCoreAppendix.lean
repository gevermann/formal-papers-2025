module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salim Rostam, "A window to the Bruhat order
   on the affine symmetric group", arXiv:2503.06975 (v1), https://arxiv.org/abs/2503.06975.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KazhdanLusztigPolynomial.BruhatKernel
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2503_06975.BruhatWindowAbacus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Generalised `(e, c)`-Cores of Jacon--Lecouvey (Appendix A)

This module formalizes Appendix A (`appendix_section:cores_higher_levels`, `main.tex:1446-1590`)
of Salim Rostam, *A window to the Bruhat order on the affine symmetric group*
(`arXiv:2503.06975v1`), under standard Lean axioms.

## Main definitions

- `Papers.«arxiv-2503.06975».IsMultiCore`: the Jacon--Lecouvey `(e, c)`-core condition
  $A_0 \subseteq A_1 \subseteq \dots \subseteq A_{\ell-1} \subseteq A_0 + e$ on an $\ell$-tuple
  of charged partitions (`main.tex:1451-1457`).
- `Papers.«arxiv-2503.06975».multiAffAct`, `Papers.«arxiv-2503.06975».multiCoreMulAction`: the
  diagonal action of `affineSymmSubgroup e` on `(e, c)`-cores (`main.tex:1471-1475`).
- `Papers.«arxiv-2503.06975».MultiHasAddableRes`,
  `Papers.«arxiv-2503.06975».MultiHasRemovableRes`: existence of an addable or removable
  $i$-node in at least one component (`main.tex:1478`).
- `Papers.«arxiv-2503.06975».stdMultiCharge`: the standard multicharge $(0, 1, \dots, e - 1)$
  (`main.tex:1518`).
- `Papers.«arxiv-2503.06975».affEquivMultiCore`: the bijection
  $w \mapsto w \cdot \underline{\emptyset}$ from `affineSymmSubgroup e` to
  `(e, stdMultiCharge e)`-cores (`main.tex:1571-1580`).
- `Papers.«arxiv-2503.06975».affOrderIsoMultiCore`: the poset isomorphism between
  `(affCoxeterSystem e he).BruhatPoset` (`CoxeterSystem.BruhatPoset`) and
  `(e, stdMultiCharge e)`-cores under componentwise Young diagram inclusion (repaired poset form
  of `proposition:lattices`, `main.tex:1585-1589`).

## Main results

- `Papers.«arxiv-2503.06975».isMultiCore_iff_chain`: equivalence of `IsMultiCore` with the
  explicit chain $A_0 \subseteq \dots \subseteq A_{\ell-1} \subseteq A_0 + e$.
- `Papers.«arxiv-2503.06975».isCore_of_isMultiCore`: every component of an `(e, c)`-core is an
  `e`-core (`main.tex:1459`).
- `Papers.«arxiv-2503.06975».isMultiCore_bot`: the empty multipartition is an `(e, c)`-core when
  $c_0 \le \dots \le c_{\ell-1} \le c_0 + e$ (`lemma:mempty_escore`).
- `Papers.«arxiv-2503.06975».isMultiCore_multiAffAct`: stability of `(e, c)`-cores under the
  diagonal action of `affineSymmSubgroup e` (`main.tex:1473-1475`).
- `Papers.«arxiv-2503.06975».not_hasRemovableRes_of_multiHasAddableRes`,
  `Papers.«arxiv-2503.06975».not_hasAddableRes_of_multiHasRemovableRes`,
  `Papers.«arxiv-2503.06975».not_multiHasAddableRes_and_multiHasRemovableRes`: mutual exclusion of
  addable and removable $i$-nodes across all components (`lemma:addable_noremovable_escores`).
- `Papers.«arxiv-2503.06975».length_simple_mul_lt_iff_multiHasRemovableRes`,
  `Papers.«arxiv-2503.06975».length_lt_simple_mul_iff_multiHasAddableRes`,
  `Papers.«arxiv-2503.06975».multiHasAddableRes_or_multiHasRemovableRes`: left-descent
  characterization via removable and addable $i$-nodes (`proposition:length_addable`).
- `Papers.«arxiv-2503.06975».multiAffAct_bot_bijective`: bijectivity of
  $w \mapsto w \cdot \underline{\emptyset}$ (`main.tex:1571-1573`).
- `Papers.«arxiv-2503.06975».affEquivMultiCore_le_iff`,
  `Papers.«arxiv-2503.06975».not_exists_isLUB_bruhat_simples`,
  `Papers.«arxiv-2503.06975».not_exists_isGLB_bruhat_simples`,
  `Papers.«arxiv-2503.06975».not_exists_isLUB_multiCore_simples`,
  `Papers.«arxiv-2503.06975».not_exists_isGLB_multiCore_simples`,
  `Papers.«arxiv-2503.06975».not_exists_lattice_bruhatPoset`,
  `Papers.«arxiv-2503.06975».not_exists_lattice_bruhatPartialOrder`,
  `Papers.«arxiv-2503.06975».not_exists_lattice_multiCore`: poset isomorphism repair and
  non-lattice disproofs for `proposition:lattices` (`main.tex:1585-1589`) for every $e \ge 2$.
-/

public section

namespace Papers.arxiv_2503_06975

open YoungDiagram AlgebraicGeometry.Parahoric

/-! ### Generalised `(e, c)`-cores and diagonal action -/

/-- An `l`-tuple of Young diagrams `lam` with multicharge `c : Fin l → ℤ` is an `(e, c)`-core
(Jacon--Lecouvey) if its abaci satisfy `A_{k₁} ⊆ A_{k₂}` for `k₁ ≤ k₂` and `A_{k₂} - e ⊆ A_{k₁}`
for all `k₁, k₂` (equivalently `A_0 ⊆ A_1 ⊆ ... ⊆ A_{l-1} ⊆ A_0 + e` when `1 ≤ l`). -/
def IsMultiCore (e : ℕ) {l : ℕ} (c : Fin l → ℤ) (lam : Fin l → YoungDiagram) : Prop :=
  (∀ k₁ k₂ : Fin l, k₁ ≤ k₂ →
    (lam k₁).shiftedBetaSet (c k₁) ⊆ (lam k₂).shiftedBetaSet (c k₂)) ∧
  (∀ k₁ k₂ : Fin l, ∀ q ∈ (lam k₂).shiftedBetaSet (c k₂),
    q - (e : ℤ) ∈ (lam k₁).shiftedBetaSet (c k₁))

/-- Definitional characterization of `IsMultiCore`. -/
theorem isMultiCore_def (e : ℕ) {l : ℕ} (c : Fin l → ℤ) (lam : Fin l → YoungDiagram) :
    IsMultiCore e c lam ↔
      (∀ k₁ k₂ : Fin l, k₁ ≤ k₂ →
        (lam k₁).shiftedBetaSet (c k₁) ⊆ (lam k₂).shiftedBetaSet (c k₂)) ∧
      (∀ k₁ k₂ : Fin l, ∀ q ∈ (lam k₂).shiftedBetaSet (c k₂),
        q - (e : ℤ) ∈ (lam k₁).shiftedBetaSet (c k₁)) :=
  Iff.rfl

/-- For `1 ≤ l`, `IsMultiCore e c lam` is equivalent to the adjacent chain of inclusions
`A_0 ⊆ A_1 ⊆ ... ⊆ A_{l-1} ⊆ A_0 + e`. -/
theorem isMultiCore_iff_chain (e : ℕ) {l : ℕ} (hl : 1 ≤ l) (c : Fin l → ℤ)
    (lam : Fin l → YoungDiagram) :
    IsMultiCore e c lam ↔
      (∀ k : ℕ, (hk : k + 1 < l) →
        (lam ⟨k, by omega⟩).shiftedBetaSet (c ⟨k, by omega⟩) ⊆
          (lam ⟨k + 1, hk⟩).shiftedBetaSet (c ⟨k + 1, hk⟩)) ∧
      (lam ⟨l - 1, by omega⟩).shiftedBetaSet (c ⟨l - 1, by omega⟩) ⊆
        (fun x : ℤ ↦ x + (e : ℤ)) ''
          ((lam ⟨0, by omega⟩).shiftedBetaSet (c ⟨0, by omega⟩)) := by
  rw [isMultiCore_def]
  constructor
  · rintro ⟨hmono, hwrap⟩
    refine ⟨fun k hk ↦ hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp [Fin.le_def]), fun q hq ↦ ?_⟩
    exact ⟨q - (e : ℤ), hwrap ⟨0, by omega⟩ ⟨l - 1, by omega⟩ q hq, by ring⟩
  · rintro ⟨hadj, hlast⟩
    have hstep : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < l) →
        (lam ⟨k, by omega⟩).shiftedBetaSet (c ⟨k, by omega⟩) ⊆
          (lam ⟨k + d, hk⟩).shiftedBetaSet (c ⟨k + d, hk⟩) := by
      intro d
      induction d with
      | zero =>
        intro k hk
        exact Set.Subset.rfl
      | succ d ih =>
        intro k hk
        have h1 := ih k (by omega)
        have h2 := hadj (k + d) (by omega)
        exact h1.trans h2
    have hmono : ∀ k₁ k₂ : Fin l, k₁ ≤ k₂ →
        (lam k₁).shiftedBetaSet (c k₁) ⊆ (lam k₂).shiftedBetaSet (c k₂) := by
      intro k₁ k₂ hle
      have hd : k₁.1 + (k₂.1 - k₁.1) = k₂.1 := Nat.add_sub_of_le hle
      have hsub := hstep (k₂.1 - k₁.1) k₁.1 (by omega)
      have h1 : (⟨k₁.1, by omega⟩ : Fin l) = k₁ := Fin.ext rfl
      have h2 : (⟨k₁.1 + (k₂.1 - k₁.1), by omega⟩ : Fin l) = k₂ := Fin.ext hd
      rwa [h1, h2] at hsub
    refine ⟨hmono, fun k₁ k₂ q hq ↦ ?_⟩
    have hq_last : q ∈ (lam ⟨l - 1, by omega⟩).shiftedBetaSet (c ⟨l - 1, by omega⟩) :=
      hmono k₂ ⟨l - 1, by omega⟩ (by change k₂.1 ≤ l - 1; omega) hq
    rcases hlast hq_last with ⟨x, hx, hxq⟩
    have hxe : x = q - (e : ℤ) := by linarith
    rw [← hxe]
    exact hmono ⟨0, by omega⟩ k₁ (by change 0 ≤ k₁.1; omega) hx

/-- Every component of an `(e, c)`-core (`e ≥ 1`) is an `e`-core (`main.tex:1459`). -/
theorem isCore_of_isMultiCore {e : ℕ} (he : 1 ≤ e) {l : ℕ} {c : Fin l → ℤ}
    {lam : Fin l → YoungDiagram} (h : IsMultiCore e c lam) (k : Fin l) :
    (lam k).IsCore e := by
  rw [isCore_iff_shiftedBetaSet_sub_mem he (c k)]
  exact h.2 k k

/-- `lemma:mempty_escore`: if `c` is monotone and `c k₂ ≤ c k₁ + e` for all `k₁, k₂`
(equivalently `c_0 ≤ ... ≤ c_{l-1} ≤ c_0 + e`), then the empty multipartition `fun _ ↦ ⊥` is an
`(e, c)`-core. -/
theorem isMultiCore_bot (e : ℕ) {l : ℕ} {c : Fin l → ℤ}
    (hmono : Monotone c) (hbound : ∀ k₁ k₂ : Fin l, c k₂ ≤ c k₁ + (e : ℤ)) :
    IsMultiCore e c (fun _ ↦ (⊥ : YoungDiagram)) := by
  rw [isMultiCore_def]
  refine ⟨fun k₁ k₂ hle q hq ↦ ?_, fun k₁ k₂ q hq ↦ ?_⟩
  · simp only [YoungDiagram.shiftedBetaSet_bot] at hq ⊢
    exact hq.trans (hmono hle)
  · simp only [YoungDiagram.shiftedBetaSet_bot] at hq ⊢
    change q ≤ c k₂ at hq
    change q - (e : ℤ) ≤ c k₁
    have hb := hbound k₁ k₂
    linarith

/-- Endpoint form of `lemma:mempty_escore`: for `1 ≤ l`, if `c` is monotone and
`c ⟨l - 1, _⟩ ≤ c ⟨0, _⟩ + e`, then `fun _ ↦ ⊥` is an `(e, c)`-core. -/
theorem isMultiCore_bot_of_endpoints (e : ℕ) {l : ℕ} (hl : 1 ≤ l) {c : Fin l → ℤ}
    (hmono : Monotone c)
    (hbound : c ⟨l - 1, by omega⟩ ≤ c ⟨0, by omega⟩ + (e : ℤ)) :
    IsMultiCore e c (fun _ ↦ (⊥ : YoungDiagram)) := by
  refine isMultiCore_bot e hmono fun k₁ k₂ ↦ ?_
  have h1 : c ⟨0, by omega⟩ ≤ c k₁ := hmono (by change 0 ≤ k₁.1; omega)
  have h2 : c k₂ ≤ c ⟨l - 1, by omega⟩ := hmono (by change k₂.1 ≤ l - 1; omega)
  linarith

/-- The diagonal action of `affineSymmSubgroup e` on `l`-tuples of charged Young diagrams. -/
noncomputable def multiAffAct (e : ℕ) [NeZero e] {l : ℕ} (c : Fin l → ℤ)
    (w : ↥(affineSymmSubgroup e)) (lam : Fin l → YoungDiagram) : Fin l → YoungDiagram :=
  fun k ↦ affAct e (c k) w (lam k)

/-- Definitional formula for `multiAffAct`. -/
theorem multiAffAct_def (e : ℕ) [NeZero e] {l : ℕ} (c : Fin l → ℤ)
    (w : ↥(affineSymmSubgroup e)) (lam : Fin l → YoungDiagram) :
    multiAffAct e c w lam = fun k ↦ affAct e (c k) w (lam k) := by
  rfl

/-- Evaluation of `multiAffAct` at a component `k`. -/
@[simp]
theorem multiAffAct_apply (e : ℕ) [NeZero e] {l : ℕ} (c : Fin l → ℤ)
    (w : ↥(affineSymmSubgroup e)) (lam : Fin l → YoungDiagram) (k : Fin l) :
    multiAffAct e c w lam k = affAct e (c k) w (lam k) := by
  rfl

/-- The identity permutation acts trivially under `multiAffAct`. -/
@[simp]
theorem multiAffAct_one (e : ℕ) [NeZero e] {l : ℕ} (c : Fin l → ℤ)
    (lam : Fin l → YoungDiagram) :
    multiAffAct e c 1 lam = lam := by
  ext k x
  simp [affAct_one]

/-- Compatibility of `multiAffAct` with group multiplication. -/
theorem multiAffAct_mul (e : ℕ) [NeZero e] {l : ℕ} (c : Fin l → ℤ)
    (u v : ↥(affineSymmSubgroup e)) (lam : Fin l → YoungDiagram) :
    multiAffAct e c (u * v) lam = multiAffAct e c u (multiAffAct e c v lam) := by
  ext k x
  simp [affAct_mul]

/-- Left inverse property for `multiAffAct`. -/
@[simp]
theorem multiAffAct_inv_multiAffAct (e : ℕ) [NeZero e] {l : ℕ} (c : Fin l → ℤ)
    (w : ↥(affineSymmSubgroup e)) (lam : Fin l → YoungDiagram) :
    multiAffAct e c w⁻¹ (multiAffAct e c w lam) = lam := by
  rw [← multiAffAct_mul, inv_mul_cancel, multiAffAct_one]

/-- Right inverse property for `multiAffAct`. -/
@[simp]
theorem multiAffAct_multiAffAct_inv (e : ℕ) [NeZero e] {l : ℕ} (c : Fin l → ℤ)
    (w : ↥(affineSymmSubgroup e)) (lam : Fin l → YoungDiagram) :
    multiAffAct e c w (multiAffAct e c w⁻¹ lam) = lam := by
  rw [← multiAffAct_mul, mul_inv_cancel, multiAffAct_one]

/-- Jacon--Lecouvey Proposition 5.14 (`main.tex:1473-1475`): the diagonal action of
`affineSymmSubgroup e` preserves the set of `(e, c)`-cores. -/
theorem isMultiCore_multiAffAct {e : ℕ} [NeZero e] {l : ℕ} {c : Fin l → ℤ}
    (w : ↥(affineSymmSubgroup e)) {lam : Fin l → YoungDiagram} (h : IsMultiCore e c lam) :
    IsMultiCore e c (multiAffAct e c w lam) := by
  rw [isMultiCore_def] at h ⊢
  refine ⟨fun k₁ k₂ hle ↦ ?_, fun k₁ k₂ q hq ↦ ?_⟩
  · simp only [multiAffAct_apply, shiftedBetaSet_affAct]
    exact Set.image_mono (h.1 k₁ k₂ hle)
  · simp only [multiAffAct_apply, shiftedBetaSet_affAct, Set.mem_image] at hq ⊢
    rcases hq with ⟨x, hx, rfl⟩
    refine ⟨x - (e : ℤ), h.2 k₁ k₂ x hx, ?_⟩
    have hshift := AffinePerm.apply_add_zsmul (w : AffinePerm e) x (-1)
    simpa [sub_eq_add_neg] using hshift

/-- The diagonal action of `affineSymmSubgroup e` on the subtype of `(e, c)`-cores
(Jacon--Lecouvey Proposition 5.14, `main.tex:1473-1475`). -/
@[instance_reducible]
noncomputable def multiCoreMulAction (e : ℕ) [NeZero e] {l : ℕ} (c : Fin l → ℤ) :
    MulAction ↥(affineSymmSubgroup e) {lam : Fin l → YoungDiagram // IsMultiCore e c lam} where
  smul w lam := ⟨multiAffAct e c w lam.1, isMultiCore_multiAffAct w lam.2⟩
  one_smul lam := Subtype.ext (multiAffAct_one e c lam.1)
  mul_smul u v lam := Subtype.ext (multiAffAct_mul e c u v lam.1)

/-! ### Addable and removable nodes of `(e, c)`-cores -/

/-- A multipartition `lam` has an addable `i`-node (with respect to multicharge `c`) if some
component `lam k` has an addable `i`-node (`main.tex:1478`). -/
def MultiHasAddableRes (e : ℕ) {l : ℕ} (c : Fin l → ℤ) (lam : Fin l → YoungDiagram)
    (i : ZMod e) : Prop :=
  ∃ k : Fin l, HasAddableRes e (c k) (lam k) i

/-- Definitional characterization of `MultiHasAddableRes`. -/
theorem multiHasAddableRes_def (e : ℕ) {l : ℕ} (c : Fin l → ℤ) (lam : Fin l → YoungDiagram)
    (i : ZMod e) :
    MultiHasAddableRes e c lam i ↔ ∃ k : Fin l, HasAddableRes e (c k) (lam k) i :=
  Iff.rfl

/-- A multipartition `lam` has a removable `i`-node (with respect to multicharge `c`) if some
component `lam k` has a removable `i`-node (`main.tex:1478`). -/
def MultiHasRemovableRes (e : ℕ) {l : ℕ} (c : Fin l → ℤ) (lam : Fin l → YoungDiagram)
    (i : ZMod e) : Prop :=
  ∃ k : Fin l, HasRemovableRes e (c k) (lam k) i

/-- Definitional characterization of `MultiHasRemovableRes`. -/
theorem multiHasRemovableRes_def (e : ℕ) {l : ℕ} (c : Fin l → ℤ) (lam : Fin l → YoungDiagram)
    (i : ZMod e) :
    MultiHasRemovableRes e c lam i ↔ ∃ k : Fin l, HasRemovableRes e (c k) (lam k) i :=
  Iff.rfl

private theorem sub_natMul_mem_shiftedBetaSet_of_isCore {e : ℕ} (he : 1 ≤ e) (c : ℤ)
    {lam : YoungDiagram} (hcore : lam.IsCore e) :
    ∀ n : ℕ, ∀ x ∈ lam.shiftedBetaSet c, x - (n : ℤ) * (e : ℤ) ∈ lam.shiftedBetaSet c := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simpa using hx
  | succ n ih =>
    intro x hx
    have hstep := (isCore_iff_shiftedBetaSet_sub_mem he c lam).mp hcore _ (ih x hx)
    have hEq : x - (n : ℤ) * (e : ℤ) - (e : ℤ) = x - ((n + 1 : ℕ) : ℤ) * (e : ℤ) := by
      push_cast
      ring
    rwa [hEq] at hstep

/-- `lemma:addable_noremovable_escores` (first assertion): if an `(e, c)`-core `lam` has an
addable `i`-node, then no component `lam b` has a removable `i`-node. -/
theorem not_hasRemovableRes_of_multiHasAddableRes {e : ℕ} (he : 1 ≤ e) {l : ℕ} {c : Fin l → ℤ}
    {lam : Fin l → YoungDiagram} (hcore : IsMultiCore e c lam) {i : ZMod e}
    (hadd : MultiHasAddableRes e c lam i) (b : Fin l) :
    ¬ HasRemovableRes e (c b) (lam b) i := by
  rcases hadd with ⟨a, ha⟩
  intro hb
  rcases (hasAddableRes_iff_abacus e (c a) (lam a) i).mp ha with ⟨x, hxA, hxmod, hx1not⟩
  rcases (hasRemovableRes_iff_abacus e (c b) (lam b) i).mp hb with ⟨y, hyB, hymod, hy1not⟩
  have hzmod : ((y - 1 : ℤ) : ZMod e) = (x : ZMod e) := by
    rw [Int.cast_sub, Int.cast_one, hymod, hxmod, add_sub_cancel_right]
  have hdvd : (e : ℤ) ∣ (y - 1) - x := by
    have hzero : (((y - 1) - x : ℤ) : ZMod e) = 0 := by
      rw [Int.cast_sub, hzmod, sub_self]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).mp hzero
  rcases hdvd with ⟨m, hm⟩
  have hya : lam a |>.IsCore e := isCore_of_isMultiCore he hcore a
  have hyb : lam b |>.IsCore e := isCore_of_isMultiCore he hcore b
  rcases le_total a b with hab | hba
  · rcases le_or_gt m 0 with hm0 | hmpos
    · have hmem : x - ((-m).toNat : ℤ) * (e : ℤ) ∈ (lam a).shiftedBetaSet (c a) :=
        sub_natMul_mem_shiftedBetaSet_of_isCore he (c a) hya (-m).toNat x hxA
      have hEq : x - ((-m).toNat : ℤ) * (e : ℤ) = y - 1 := by
        have hnat : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        rw [hnat]
        linarith
      rw [hEq] at hmem
      exact hy1not (hcore.1 a b hab hmem)
    · have hyA : y - (e : ℤ) ∈ (lam a).shiftedBetaSet (c a) := hcore.2 a b y hyB
      have hmem : (y - (e : ℤ)) - ((m - 1).toNat : ℤ) * (e : ℤ) ∈ (lam a).shiftedBetaSet (c a) :=
        sub_natMul_mem_shiftedBetaSet_of_isCore he (c a) hya (m - 1).toNat (y - (e : ℤ)) hyA
      have hEq : (y - (e : ℤ)) - ((m - 1).toNat : ℤ) * (e : ℤ) = x + 1 := by
        have hnat : ((m - 1).toNat : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
        rw [hnat]
        linarith
      rw [hEq] at hmem
      exact hx1not hmem
  · rcases le_or_gt 0 m with hm0 | hmneg
    · have hyA : y ∈ (lam a).shiftedBetaSet (c a) := hcore.1 b a hba hyB
      have hmem : y - (m.toNat : ℤ) * (e : ℤ) ∈ (lam a).shiftedBetaSet (c a) :=
        sub_natMul_mem_shiftedBetaSet_of_isCore he (c a) hya m.toNat y hyA
      have hEq : y - (m.toNat : ℤ) * (e : ℤ) = x + 1 := by
        have hnat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
        rw [hnat]
        linarith
      rw [hEq] at hmem
      exact hx1not hmem
    · have hxB : x - (e : ℤ) ∈ (lam b).shiftedBetaSet (c b) := hcore.2 b a x hxA
      have hmem : (x - (e : ℤ)) - ((-m - 1).toNat : ℤ) * (e : ℤ) ∈ (lam b).shiftedBetaSet (c b) :=
        sub_natMul_mem_shiftedBetaSet_of_isCore he (c b) hyb (-m - 1).toNat (x - (e : ℤ)) hxB
      have hEq : (x - (e : ℤ)) - ((-m - 1).toNat : ℤ) * (e : ℤ) = y - 1 := by
        have hnat : ((-m - 1).toNat : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
        rw [hnat]
        linarith
      rw [hEq] at hmem
      exact hy1not hmem

/-- `lemma:addable_noremovable_escores` (second assertion): if an `(e, c)`-core `lam` has a
removable `i`-node, then no component `lam b` has an addable `i`-node. -/
theorem not_hasAddableRes_of_multiHasRemovableRes {e : ℕ} (he : 1 ≤ e) {l : ℕ} {c : Fin l → ℤ}
    {lam : Fin l → YoungDiagram} (hcore : IsMultiCore e c lam) {i : ZMod e}
    (hrem : MultiHasRemovableRes e c lam i) (b : Fin l) :
    ¬ HasAddableRes e (c b) (lam b) i := by
  intro hadd
  rcases hrem with ⟨a, ha⟩
  exact not_hasRemovableRes_of_multiHasAddableRes he hcore ⟨b, hadd⟩ a ha

/-- An `(e, c)`-core cannot simultaneously have an addable `i`-node and a removable `i`-node. -/
theorem not_multiHasAddableRes_and_multiHasRemovableRes {e : ℕ} (he : 1 ≤ e) {l : ℕ}
    {c : Fin l → ℤ} {lam : Fin l → YoungDiagram} (hcore : IsMultiCore e c lam) (i : ZMod e) :
    ¬ (MultiHasAddableRes e c lam i ∧ MultiHasRemovableRes e c lam i) := by
  rintro ⟨hadd, ⟨b, hb⟩⟩
  exact not_hasRemovableRes_of_multiHasAddableRes he hcore hadd b hb

/-- Applying a simple reflection `s_i` to an `(e, c)`-core with a removable `i`-node removes
nodes componentwise and strictly decreases the total number of boxes (`main.tex:1506`). -/
theorem multiAffAct_simple_le_and_card_lt_of_multiHasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {l : ℕ} {c : Fin l → ℤ} {lam : Fin l → YoungDiagram} (hcore : IsMultiCore e c lam)
    (i : Fin e) (hrem : MultiHasRemovableRes e c lam (i : ZMod e)) :
    (∀ k : Fin l, multiAffAct e c (affSimple e he i) lam k ≤ lam k) ∧
      (∑ k : Fin l, (multiAffAct e c (affSimple e he i) lam k).card) <
        ∑ k : Fin l, (lam k).card := by
  have hnoAdd : ∀ k : Fin l, ¬ HasAddableRes e (c k) (lam k) (i : ZMod e) :=
    not_hasAddableRes_of_multiHasRemovableRes (by omega) hcore hrem
  have hle : ∀ k : Fin l, multiAffAct e c (affSimple e he i) lam k ≤ lam k := fun k ↦
    affAct_simple_le_of_not_hasAddableRes he (c k) i (hnoAdd k)
  refine ⟨hle, ?_⟩
  rcases hrem with ⟨k₀, hk₀⟩
  refine Finset.sum_lt_sum (fun k _ ↦ Finset.card_le_card (hle k)) ?_
  exact ⟨k₀, Finset.mem_univ k₀,
    card_affAct_simple_lt_of_hasRemovableRes he (c k₀) i (hnoAdd k₀) hk₀⟩

/-- Applying a simple reflection `s_i` to an `(e, c)`-core with an addable `i`-node adds nodes
componentwise and strictly increases the total number of boxes (`main.tex:1506`). -/
theorem le_multiAffAct_simple_and_card_lt_of_multiHasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {l : ℕ} {c : Fin l → ℤ} {lam : Fin l → YoungDiagram} (hcore : IsMultiCore e c lam)
    (i : Fin e) (hadd : MultiHasAddableRes e c lam (i : ZMod e)) :
    (∀ k : Fin l, lam k ≤ multiAffAct e c (affSimple e he i) lam k) ∧
      (∑ k : Fin l, (lam k).card) <
        ∑ k : Fin l, (multiAffAct e c (affSimple e he i) lam k).card := by
  have hnoRem : ∀ k : Fin l, ¬ HasRemovableRes e (c k) (lam k) (i : ZMod e) :=
    not_hasRemovableRes_of_multiHasAddableRes (by omega) hcore hadd
  have hle : ∀ k : Fin l, lam k ≤ multiAffAct e c (affSimple e he i) lam k := fun k ↦
    le_affAct_simple_of_not_hasRemovableRes he (c k) i (hnoRem k)
  refine ⟨hle, ?_⟩
  rcases hadd with ⟨k₀, hk₀⟩
  refine Finset.sum_lt_sum (fun k _ ↦ Finset.card_le_card (hle k)) ?_
  exact ⟨k₀, Finset.mem_univ k₀,
    card_lt_card_affAct_simple_of_hasAddableRes he (c k₀) i (hnoRem k₀) hk₀⟩

/-! ### Standard multicharge `(0, 1, ..., e - 1)` and `proposition:length_addable` -/

/-- The standard multicharge `c = (0, 1, ..., e - 1)` of level `e` (`main.tex:1518`). -/
def stdMultiCharge (e : ℕ) : Fin e → ℤ :=
  fun c ↦ (c : ℤ)

/-- Definitional formula for `stdMultiCharge`. -/
theorem stdMultiCharge_def (e : ℕ) : stdMultiCharge e = fun c : Fin e ↦ (c : ℤ) := by
  rfl

/-- Component evaluation of `stdMultiCharge`. -/
@[simp]
theorem stdMultiCharge_apply (e : ℕ) (c : Fin e) : stdMultiCharge e c = (c : ℤ) := by
  rfl

/-- The empty `e`-multipartition is an `(e, stdMultiCharge e)`-core (`main.tex:1518`). -/
theorem isMultiCore_bot_stdMultiCharge (e : ℕ) :
    IsMultiCore e (stdMultiCharge e) (fun _ ↦ (⊥ : YoungDiagram)) := by
  refine isMultiCore_bot e (fun _ _ h ↦ Nat.cast_le.mpr h) fun k₁ k₂ ↦ ?_
  have hk₁ : (0 : ℤ) ≤ (k₁ : ℤ) := Nat.cast_nonneg _
  have hk₂ : (k₂ : ℤ) < (e : ℤ) := Nat.cast_lt.mpr k₂.2
  simp only [stdMultiCharge_apply]
  linarith

/-- The orbit element `w • ⊥` for `stdMultiCharge e` is an `(e, stdMultiCharge e)`-core. -/
theorem isMultiCore_multiAffAct_bot {e : ℕ} [NeZero e] (w : ↥(affineSymmSubgroup e)) :
    IsMultiCore e (stdMultiCharge e) (multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥)) :=
  isMultiCore_multiAffAct w (isMultiCore_bot_stdMultiCharge e)

private theorem length_simple_mul_lt_imp_multiHasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e)
    (hlt : (affCoxeterSystem e he).length (affSimple e he i * w) <
      (affCoxeterSystem e he).length w) :
    MultiHasRemovableRes e (stdMultiCharge e)
      (multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥)) (i : ZMod e) := by
  have hdesc : (affCoxeterSystem e he).IsLeftDescent w i := by
    rw [CoxeterSystem.isLeftDescent_iff, affCoxeterSystem_simple]
    have hstep := (affCoxeterSystem e he).length_simple_mul w i
    rw [affCoxeterSystem_simple] at hstep
    omega
  have hinv_lt : ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1) <
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) (i : ℤ) :=
    (isLeftDescent_affCoxeterSystem_iff he w i).mp hdesc
  set a : ℤ := ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1)
  have hepos : (0 : ℤ) < (e : ℤ) := by omega
  let c : Fin e := ⟨(a % (e : ℤ)).toNat, by
    have h1 := Int.emod_nonneg a (ne_of_gt hepos)
    have h2 := Int.emod_lt_of_pos a hepos
    omega⟩
  have hc_val : (c : ℤ) = a % (e : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hepos))
  set k : ℤ := -(a / (e : ℤ))
  have hc_eq : (c : ℤ) = a + k * (e : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv a (e : ℤ)
    rw [hc_val]
    dsimp only [k]
    linarith
  have hw_inv_shift : ∀ z : ℤ,
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) (z + k * (e : ℤ)) =
        ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) z + k * (e : ℤ) := fun z ↦ by
    simpa [zsmul_eq_mul] using
      AffinePerm.apply_add_zsmul ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) z k
  have hwinv_i1 :
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1 + k * (e : ℤ)) = (c : ℤ) := by
    rw [hw_inv_shift, ← hc_eq]
  have hwinv_i :
      (c : ℤ) < ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + k * (e : ℤ)) := by
    rw [hw_inv_shift, hc_eq]
    linarith
  refine ⟨c, ?_⟩
  rw [multiAffAct_apply, stdMultiCharge_apply, hasRemovableRes_iff_abacus]
  refine ⟨(i : ℤ) + 1 + k * (e : ℤ), ?_, ?_, ?_⟩
  · rw [shiftedBetaSet_affAct, YoungDiagram.shiftedBetaSet_bot, Set.mem_image]
    refine ⟨(c : ℤ), Set.mem_ofPred.mpr le_rfl, ?_⟩
    rw [← hwinv_i1]
    have hmul : (w : AffinePerm e) (((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e)
        ((i : ℤ) + 1 + k * (e : ℤ))) = (i : ℤ) + 1 + k * (e : ℤ) := by
      change ((w * w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1 + k * (e : ℤ)) = _
      simp
    exact hmul
  · simp [Int.cast_add, Int.cast_mul]
  · rw [shiftedBetaSet_affAct, YoungDiagram.shiftedBetaSet_bot, Set.mem_image]
    rintro ⟨x, hx, hwx⟩
    have hsub : (i : ℤ) + 1 + k * (e : ℤ) - 1 = (i : ℤ) + k * (e : ℤ) := by ring
    rw [hsub] at hwx
    have hx_eq : x = ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + k * (e : ℤ)) := by
      have hmul := congrArg (((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e)) hwx
      have hcancel :
          ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((w : AffinePerm e) x) = x := by
        change ((w⁻¹ * w : ↥(affineSymmSubgroup e)) : AffinePerm e) x = x
        simp
      exact hcancel.symm.trans hmul
    have hxle : x ≤ (c : ℤ) := hx
    rw [hx_eq] at hxle
    linarith

private theorem length_lt_simple_mul_imp_multiHasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e)
    (hlt : (affCoxeterSystem e he).length w <
      (affCoxeterSystem e he).length (affSimple e he i * w)) :
    MultiHasAddableRes e (stdMultiCharge e)
      (multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥)) (i : ZMod e) := by
  have hndesc : ¬ (affCoxeterSystem e he).IsLeftDescent w i := by
    rw [CoxeterSystem.isLeftDescent_iff, affCoxeterSystem_simple]
    omega
  have hinv_le : ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) (i : ℤ) ≤
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1) := by
    rw [isLeftDescent_affCoxeterSystem_iff] at hndesc
    linarith
  have hinv_ne : ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) (i : ℤ) ≠
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1) :=
    (((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) : Equiv.Perm ℤ).injective.ne (by omega)
  have hinv_lt : ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) (i : ℤ) <
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1) :=
    lt_of_le_of_ne hinv_le hinv_ne
  set a : ℤ := ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) (i : ℤ)
  have hepos : (0 : ℤ) < (e : ℤ) := by omega
  let c : Fin e := ⟨(a % (e : ℤ)).toNat, by
    have h1 := Int.emod_nonneg a (ne_of_gt hepos)
    have h2 := Int.emod_lt_of_pos a hepos
    omega⟩
  have hc_val : (c : ℤ) = a % (e : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hepos))
  set k : ℤ := -(a / (e : ℤ))
  have hc_eq : (c : ℤ) = a + k * (e : ℤ) := by
    have hdiv := Int.emod_add_mul_ediv a (e : ℤ)
    rw [hc_val]
    dsimp only [k]
    linarith
  have hw_inv_shift : ∀ z : ℤ,
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) (z + k * (e : ℤ)) =
        ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) z + k * (e : ℤ) := fun z ↦ by
    simpa [zsmul_eq_mul] using
      AffinePerm.apply_add_zsmul ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) z k
  have hwinv_i :
      ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + k * (e : ℤ)) = (c : ℤ) := by
    rw [hw_inv_shift, ← hc_eq]
  have hwinv_i1 :
      (c : ℤ) < ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1 + k * (e : ℤ)) := by
    rw [hw_inv_shift, hc_eq]
    linarith
  refine ⟨c, ?_⟩
  rw [multiAffAct_apply, stdMultiCharge_apply, hasAddableRes_iff_abacus]
  refine ⟨(i : ℤ) + k * (e : ℤ), ?_, ?_, ?_⟩
  · rw [shiftedBetaSet_affAct, YoungDiagram.shiftedBetaSet_bot, Set.mem_image]
    refine ⟨(c : ℤ), Set.mem_ofPred.mpr le_rfl, ?_⟩
    rw [← hwinv_i]
    change ((w * w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + k * (e : ℤ)) = _
    simp
  · simp [Int.cast_add, Int.cast_mul]
  · rw [shiftedBetaSet_affAct, YoungDiagram.shiftedBetaSet_bot, Set.mem_image]
    rintro ⟨x, hx, hwx⟩
    have hadd1 : (i : ℤ) + k * (e : ℤ) + 1 = (i : ℤ) + 1 + k * (e : ℤ) := by ring
    rw [hadd1] at hwx
    have hx_eq :
        x = ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((i : ℤ) + 1 + k * (e : ℤ)) := by
      have hmul := congrArg (((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e)) hwx
      have hcancel :
          ((w⁻¹ : ↥(affineSymmSubgroup e)) : AffinePerm e) ((w : AffinePerm e) x) = x := by
        change ((w⁻¹ * w : ↥(affineSymmSubgroup e)) : AffinePerm e) x = x
        simp
      exact hcancel.symm.trans hmul
    have hxle : x ≤ (c : ℤ) := hx
    rw [hx_eq] at hxle
    linarith

private theorem length_simple_mul_ne {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e) :
    (affCoxeterSystem e he).length (affSimple e he i * w) ≠ (affCoxeterSystem e he).length w := by
  have h1 := (affCoxeterSystem e he).length_simple_mul w i
  rw [affCoxeterSystem_simple] at h1
  rcases h1 with h | h <;> omega

/-- `proposition:length_addable` (first equivalence): `ℓ(s_i w) < ℓ(w)` if and only if
`w • ⊥` (at multicharge `(0, ..., e - 1)`) has a removable `i`-node. -/
theorem length_simple_mul_lt_iff_multiHasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e) :
    (affCoxeterSystem e he).length (affSimple e he i * w) < (affCoxeterSystem e he).length w ↔
      MultiHasRemovableRes e (stdMultiCharge e)
        (multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥)) (i : ZMod e) := by
  constructor
  · exact length_simple_mul_lt_imp_multiHasRemovableRes he w i
  · intro hrem
    rcases lt_or_gt_of_ne (length_simple_mul_ne he w i) with hlt | hgt
    · exact hlt
    · exfalso
      have hadd := length_lt_simple_mul_imp_multiHasAddableRes he w i hgt
      exact not_multiHasAddableRes_and_multiHasRemovableRes (by omega)
        (isMultiCore_multiAffAct_bot w) (i : ZMod e) ⟨hadd, hrem⟩

/-- `proposition:length_addable` (second equivalence): `ℓ(s_i w) > ℓ(w)` if and only if
`w • ⊥` (at multicharge `(0, ..., e - 1)`) has an addable `i`-node. -/
theorem length_lt_simple_mul_iff_multiHasAddableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e) :
    (affCoxeterSystem e he).length w < (affCoxeterSystem e he).length (affSimple e he i * w) ↔
      MultiHasAddableRes e (stdMultiCharge e)
        (multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥)) (i : ZMod e) := by
  constructor
  · exact length_lt_simple_mul_imp_multiHasAddableRes he w i
  · intro hadd
    rcases lt_or_gt_of_ne (length_simple_mul_ne he w i) with hlt | hgt
    · exfalso
      have hrem := length_simple_mul_lt_imp_multiHasRemovableRes he w i hlt
      exact not_multiHasAddableRes_and_multiHasRemovableRes (by omega)
        (isMultiCore_multiAffAct_bot w) (i : ZMod e) ⟨hadd, hrem⟩
    · exact hgt

/-- `proposition:length_addable` (concluding dichotomy): for every `w` and `i`, `w • ⊥` has either
an addable `i`-node or a removable `i`-node (and never both). -/
theorem multiHasAddableRes_or_multiHasRemovableRes {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) (i : Fin e) :
    MultiHasAddableRes e (stdMultiCharge e)
        (multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥)) (i : ZMod e) ∨
      MultiHasRemovableRes e (stdMultiCharge e)
        (multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥)) (i : ZMod e) := by
  rcases lt_or_gt_of_ne (length_simple_mul_ne he w i) with hlt | hgt
  · exact Or.inr ((length_simple_mul_lt_iff_multiHasRemovableRes he w i).mp hlt)
  · exact Or.inl ((length_lt_simple_mul_iff_multiHasAddableRes he w i).mp hgt)

/-! ### Bijection with `(e, (0, ..., e - 1))`-cores (Appendix A Corollary) -/

/-- Appendix A Corollary (`main.tex:1571-1573`): the orbit map `w ↦ w • ⊥` from
`affineSymmSubgroup e` to `(e, stdMultiCharge e)`-cores is bijective. -/
theorem multiAffAct_bot_bijective {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    Function.Bijective
      (fun w : ↥(affineSymmSubgroup e) ↦
        (⟨multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥),
          isMultiCore_multiAffAct_bot w⟩ :
          {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam})) := by
  constructor
  · intro w₁ w₂ heq
    have hact : multiAffAct e (stdMultiCharge e) (w₂⁻¹ * w₁) (fun _ ↦ ⊥) = fun _ ↦ ⊥ := by
      have h1 : multiAffAct e (stdMultiCharge e) w₁ (fun _ ↦ ⊥) =
          multiAffAct e (stdMultiCharge e) w₂ (fun _ ↦ ⊥) := congrArg Subtype.val heq
      rw [multiAffAct_mul, h1, multiAffAct_inv_multiAffAct]
    set u := w₂⁻¹ * w₁
    by_contra hne
    have hu_ne : u ≠ 1 := by
      intro hu1
      apply hne
      have : w₂ * u = w₂ * 1 := congrArg (w₂ * ·) hu1
      simpa [u] using this
    obtain ⟨ω, hred, hprod⟩ := (affCoxeterSystem e he).exists_isReduced u
    have hω_ne : ω ≠ [] := by
      intro hnil
      rw [hnil, CoxeterSystem.wordProd_nil] at hprod
      exact hu_ne hprod
    cases ω with
    | nil => exact hω_ne rfl
    | cons i tail =>
      have hdesc : (affCoxeterSystem e he).length (affSimple e he i * u) <
          (affCoxeterSystem e he).length u := by
        rw [← affCoxeterSystem_simple e he i]
        have hlen_u : (affCoxeterSystem e he).length u = tail.length + 1 := by
          rw [hprod, hred.eq]
          simp
        have hsu : (affCoxeterSystem e he).simple i * u =
            (affCoxeterSystem e he).wordProd tail := by
          rw [hprod, CoxeterSystem.wordProd_cons, ← mul_assoc,
            CoxeterSystem.simple_mul_simple_self, one_mul]
        rw [hsu, hlen_u]
        have hle := (affCoxeterSystem e he).length_wordProd_le tail
        omega
      have hrem := (length_simple_mul_lt_iff_multiHasRemovableRes he u i).mp hdesc
      rw [hact] at hrem
      rcases hrem with ⟨k, hk⟩
      rw [hasRemovableRes_def] at hk
      rcases hk with ⟨x, hx, _⟩
      rw [YoungDiagram.isCorner_def] at hx
      exact YoungDiagram.notMem_bot x hx.1
  · rintro ⟨lam, hcore⟩
    suffices h : ∀ n : ℕ, ∀ μ : Fin e → YoungDiagram,
        IsMultiCore e (stdMultiCharge e) μ →
        (∑ c : Fin e, (μ c).card) = n →
        ∃ w : ↥(affineSymmSubgroup e), multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥) = μ by
      obtain ⟨w, hw⟩ := h (∑ c : Fin e, (lam c).card) lam hcore rfl
      exact ⟨w, Subtype.ext hw⟩
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro μ hμ hsum
      by_cases hn0 : n = 0
      · refine ⟨1, ?_⟩
        rw [multiAffAct_one]
        ext c x
        have hc0 : (μ c).card = 0 := by
          have hle : (μ c).card ≤ ∑ k : Fin e, (μ k).card :=
            Finset.single_le_sum (f := fun k : Fin e ↦ (μ k).card)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c)
          omega
        have hbot : μ c = ⊥ := by
          ext p
          have hempty : (μ c).cells = ∅ := Finset.card_eq_zero.mp hc0
          simp [hempty]
        simp [hbot]
      · have hex : ∃ c₀ : Fin e, 0 < (μ c₀).card := by
          by_contra hall
          push Not at hall
          have hzero : ∑ k : Fin e, (μ k).card = 0 :=
            Finset.sum_eq_zero fun k _ ↦ Nat.eq_zero_of_le_zero (hall k)
          omega
        rcases hex with ⟨c₀, hc₀⟩
        obtain ⟨x, hx⟩ := YoungDiagram.exists_isCorner hc₀
        let i : Fin e := ⟨(chargedResidue e (c₀ : ℤ) x).val, ZMod.val_lt _⟩
        have hi_cast : (i : ZMod e) = chargedResidue e (c₀ : ℤ) x :=
          ZMod.natCast_zmod_val _
        have hrem : MultiHasRemovableRes e (stdMultiCharge e) μ (i : ZMod e) :=
          ⟨c₀, (hasRemovableRes_def _ _ _ _).mpr ⟨x, hx, hi_cast.symm⟩⟩
        set μ' := multiAffAct e (stdMultiCharge e) (affSimple e he i) μ
        have hμ'_core : IsMultiCore e (stdMultiCharge e) μ' :=
          isMultiCore_multiAffAct (affSimple e he i) hμ
        have hlt : (∑ k : Fin e, (μ' k).card) < n := by
          rw [← hsum]
          exact (multiAffAct_simple_le_and_card_lt_of_multiHasRemovableRes he hμ i hrem).2
        obtain ⟨w', hw'⟩ := ih (∑ k : Fin e, (μ' k).card) hlt μ' hμ'_core rfl
        refine ⟨affSimple e he i * w', ?_⟩
        rw [multiAffAct_mul, hw']
        dsimp only [μ']
        rw [← multiAffAct_mul, affSimple_mul_self, multiAffAct_one]

/-- Packaged equivalence between `affineSymmSubgroup e` and `(e, stdMultiCharge e)`-cores
(Appendix A Corollary, `main.tex:1571-1573`). -/
noncomputable def affEquivMultiCore (e : ℕ) [NeZero e] (he : 2 ≤ e) :
    ↥(affineSymmSubgroup e) ≃
      {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam} :=
  Equiv.ofBijective _ (multiAffAct_bot_bijective he)

/-- Evaluation of `affEquivMultiCore` on `w`. -/
@[simp]
theorem affEquivMultiCore_apply {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) :
    (affEquivMultiCore e he w).1 = multiAffAct e (stdMultiCharge e) w (fun _ ↦ ⊥) := by
  rfl

/-- `affEquivMultiCore` transports the strong Bruhat order to componentwise inclusion of
`(e, stdMultiCharge e)`-cores (`proposition:lattices`, poset isomorphism). -/
theorem affEquivMultiCore_le_iff {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w w' : ↥(affineSymmSubgroup e)) :
    (affCoxeterSystem e he).BruhatLE w w' ↔
      affEquivMultiCore e he w ≤ affEquivMultiCore e he w' := by
  rw [bruhatLE_iff_forall_affAct_le he w w']
  rfl

/-! ### Poset isomorphism repair and non-lattice disproofs (`proposition:lattices`) -/

/-- Repaired poset isomorphism for `proposition:lattices` (`main.tex:1585-1589`): the strong Bruhat
poset `(affCoxeterSystem e he).BruhatPoset` is order-isomorphic to the poset of
`(e, (0, ..., e - 1))`-cores under componentwise Young diagram inclusion. -/
noncomputable def affOrderIsoMultiCore (e : ℕ) [NeZero e] (he : 2 ≤ e) :
    (affCoxeterSystem e he).BruhatPoset ≃o
      {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam} where
  toEquiv := (affCoxeterSystem e he).toBruhatPoset.symm.trans (affEquivMultiCore e he)
  map_rel_iff' := fun {u v} ↦ by
    simp only [Equiv.trans_apply, CoxeterSystem.toBruhatPoset_symm_apply]
    rw [CoxeterSystem.bruhatPoset_le_iff, affEquivMultiCore_le_iff]

/-- Evaluation of `affOrderIsoMultiCore` on `u`. -/
@[simp]
theorem affOrderIsoMultiCore_apply {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (u : (affCoxeterSystem e he).BruhatPoset) :
    affOrderIsoMultiCore e he u = affEquivMultiCore e he u.ofBruhatPoset := by
  change ((affCoxeterSystem e he).toBruhatPoset.symm.trans (affEquivMultiCore e he)) u = _
  simp only [Equiv.trans_apply, CoxeterSystem.toBruhatPoset_symm_apply]

/-- Evaluation of `affOrderIsoMultiCore` on `(affCoxeterSystem e he).toBruhatPoset w`. -/
theorem affOrderIsoMultiCore_toBruhatPoset {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (w : ↥(affineSymmSubgroup e)) :
    affOrderIsoMultiCore e he ((affCoxeterSystem e he).toBruhatPoset w) =
      affEquivMultiCore e he w := by
  rw [affOrderIsoMultiCore_apply, CoxeterSystem.ofBruhatPoset_toBruhatPoset]

/-- For every `e ≥ 2`, the simple reflections `s₀` and `s₁` do not commute. -/
theorem affSimple_zero_mul_one_ne_one_mul_zero {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩ ≠
      affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩ := by
  intro h
  have hval := congrArg (fun w : ↥(affineSymmSubgroup e) ↦ (w : AffinePerm e) 0) h
  have heval :
      AffinePerm.simpleRefl e 0 he (AffinePerm.simpleRefl e 1 he 0) =
        AffinePerm.simpleRefl e 1 he (AffinePerm.simpleRefl e 0 he 0) := by
    simpa only [Subgroup.coe_mul, coe_affSimple, Equiv.Perm.mul_apply, Fin.val_mk,
      Nat.cast_zero, Nat.cast_one] using hval
  have hR1 : AffinePerm.simpleRefl e 0 he 0 = 1 :=
    AffinePerm.simpleRefl_apply_self e 0 he
  have hR2 : AffinePerm.simpleRefl e 1 he 1 = 2 :=
    AffinePerm.simpleRefl_apply_self e 1 he
  rw [hR1, hR2] at heval
  by_cases he2 : e = 2
  · subst he2
    have hL1 : AffinePerm.simpleRefl 2 1 (le_refl 2) 0 = -1 := by
      have := AffinePerm.simpleRefl_apply_add_one_add_mul 2 1 (le_refl 2) (-1)
      simpa using this
    have hL2 : AffinePerm.simpleRefl 2 0 (le_refl 2) (-1) = -2 := by
      have := AffinePerm.simpleRefl_apply_add_one_add_mul 2 0 (le_refl 2) (-1)
      simpa using this
    rw [hL1, hL2] at heval
    omega
  · have he3 : 3 ≤ e := by omega
    have hL1 : AffinePerm.simpleRefl e 1 he 0 = 0 := by
      have hm0 : (0 : ℤ) % (e : ℤ) = 0 := Int.zero_emod _
      have hm1 : (1 : ℤ) % (e : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      have hm2 : (2 : ℤ) % (e : ℤ) = 2 := Int.emod_eq_of_lt (by omega) (by omega)
      have hne1 : (0 : ℤ) % (e : ℤ) ≠ (1 : ℤ) % (e : ℤ) := by rw [hm0, hm1]; omega
      have hne2 : (0 : ℤ) % (e : ℤ) ≠ (1 + 1 : ℤ) % (e : ℤ) := by
        rw [hm0, show (1 + 1 : ℤ) = 2 by rfl, hm2]; omega
      rw [AffinePerm.simpleRefl_def]
      simp only [hne1, hne2, ↓reduceIte]
    rw [hL1, hR1] at heval
    omega

private theorem length_affSimple_mul_affSimple {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {i j : Fin e} (hij : i ≠ j) :
    (affCoxeterSystem e he).length (affSimple e he i * affSimple e he j) = 2 := by
  set cs := affCoxeterSystem e he
  have h1 : cs.length (affSimple e he i) = 1 := by
    rw [← affCoxeterSystem_simple e he i]
    exact cs.length_simple i
  have hstep := cs.length_mul_simple (affSimple e he i) j
  rw [affCoxeterSystem_simple, h1] at hstep
  rcases hstep with h2 | h0
  · exact h2
  · exfalso
    have hprod1 : affSimple e he i * affSimple e he j = 1 :=
      cs.length_eq_zero_iff.mp (by omega)
    have heq : affSimple e he i = affSimple e he j := by
      have hmul := congrArg (· * affSimple e he j) hprod1
      simpa [mul_assoc, affSimple_mul_self] using hmul
    exact hij (affSimple_injective e he heq)

private theorem fin_zero_ne_one {e : ℕ} (he : 2 ≤ e) :
    (⟨0, by omega⟩ : Fin e) ≠ ⟨1, by omega⟩ := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only at hv
  omega

private theorem bruhatLE_simple_pair_no_sandwich {e : ℕ} [NeZero e] (he : 2 ≤ e)
    (u : ↥(affineSymmSubgroup e))
    (hs0 : (affCoxeterSystem e he).BruhatLE (affSimple e he ⟨0, by omega⟩) u)
    (hs1 : (affCoxeterSystem e he).BruhatLE (affSimple e he ⟨1, by omega⟩) u)
    (h01 : (affCoxeterSystem e he).BruhatLE u
      (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩))
    (h10 : (affCoxeterSystem e he).BruhatLE u
      (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩)) :
    False := by
  set cs := affCoxeterSystem e he
  set s0 := affSimple e he ⟨0, by omega⟩
  set s1 := affSimple e he ⟨1, by omega⟩
  have hne01 : (⟨0, by omega⟩ : Fin e) ≠ ⟨1, by omega⟩ := fin_zero_ne_one he
  have hl0 : cs.length s0 = 1 := by
    rw [show s0 = cs.simple ⟨0, by omega⟩ from (affCoxeterSystem_simple e he _).symm]
    exact cs.length_simple _
  have hl1 : cs.length s1 = 1 := by
    rw [show s1 = cs.simple ⟨1, by omega⟩ from (affCoxeterSystem_simple e he _).symm]
    exact cs.length_simple _
  have hl01 : cs.length (s0 * s1) = 2 := length_affSimple_mul_affSimple he hne01
  have hl10 : cs.length (s1 * s0) = 2 := length_affSimple_mul_affSimple he hne01.symm
  have hge1 : 1 ≤ cs.length u := hl0 ▸ hs0.length_le
  have hle2 : cs.length u ≤ 2 := hl01 ▸ h01.length_le
  have hlu2 : cs.length u = 2 := by
    by_contra hne2
    have hlu1 : cs.length u = 1 := by omega
    have hu0 : u = s0 := by
      by_contra hne
      have hlt := hs0.length_lt_of_ne (Ne.symm hne)
      omega
    have hu1 : u = s1 := by
      by_contra hne
      have hlt := hs1.length_lt_of_ne (Ne.symm hne)
      omega
    exact hne01 (affSimple_injective e he (hu0.symm.trans hu1))
  have hu01 : u = s0 * s1 := by
    by_contra hne
    have hlt := h01.length_lt_of_ne hne
    omega
  have hu10 : u = s1 * s0 := by
    by_contra hne
    have hlt := h10.length_lt_of_ne hne
    omega
  exact affSimple_zero_mul_one_ne_one_mul_zero he (hu01.symm.trans hu10)

private theorem bruhatLE_simple_left_mul {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {i j : Fin e} (hij : i ≠ j) :
    (affCoxeterSystem e he).BruhatLE (affSimple e he i) (affSimple e he i * affSimple e he j) := by
  set cs := affCoxeterSystem e he
  have h1 : cs.length (affSimple e he i) = 1 := by
    rw [← affCoxeterSystem_simple e he i]
    exact cs.length_simple i
  have h2 : cs.length (affSimple e he i * affSimple e he j) = 2 :=
    length_affSimple_mul_affSimple he hij
  have hlt : cs.length (affSimple e he i) <
      cs.length (affSimple e he i * cs.simple j) := by
    rw [affCoxeterSystem_simple]
    omega
  have hst := (cs.bruhatStep_mul_simple j hlt).bruhatLE
  rwa [affCoxeterSystem_simple] at hst

private theorem bruhatLE_simple_right_mul {e : ℕ} [NeZero e] (he : 2 ≤ e)
    {i j : Fin e} (hij : i ≠ j) :
    (affCoxeterSystem e he).BruhatLE (affSimple e he j) (affSimple e he i * affSimple e he j) := by
  set cs := affCoxeterSystem e he
  have h1 : cs.length (affSimple e he j) = 1 := by
    rw [← affCoxeterSystem_simple e he j]
    exact cs.length_simple j
  have h2 : cs.length (affSimple e he i * affSimple e he j) = 2 :=
    length_affSimple_mul_affSimple he hij
  have hlt : cs.length (affSimple e he j) <
      cs.length (cs.simple i * affSimple e he j) := by
    rw [affCoxeterSystem_simple]
    omega
  have hst := (cs.bruhatStep_simple_mul i hlt).bruhatLE
  rwa [affCoxeterSystem_simple] at hst

/-- Disproof of the lattice claim in `proposition:lattices` (`main.tex:1585-1589`) on the Bruhat
side (failure of joins): for every `e ≥ 2`, the pair `{s₀, s₁}` has no least upper bound in
`(affCoxeterSystem e he).BruhatPoset`. -/
theorem not_exists_isLUB_bruhat_simples {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    ¬ ∃ u : (affCoxeterSystem e he).BruhatPoset,
      IsLUB ({(affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨0, by omega⟩),
        (affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨1, by omega⟩)} :
        Set (affCoxeterSystem e he).BruhatPoset) u := by
  rintro ⟨u, hu⟩
  have hne01 : (⟨0, by omega⟩ : Fin e) ≠ ⟨1, by omega⟩ := fin_zero_ne_one he
  have hs0 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp (hu.1 (Set.mem_insert _ _))
  rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at hs0
  have hs1 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp
    (hu.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at hs1
  have hub01 : (affCoxeterSystem e he).toBruhatPoset
      (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩) ∈
      upperBounds ({(affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨0, by omega⟩),
        (affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨1, by omega⟩)} :
        Set (affCoxeterSystem e he).BruhatPoset) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact (affCoxeterSystem e he).toBruhatPoset_le_iff.mpr (bruhatLE_simple_left_mul he hne01)
    · exact (affCoxeterSystem e he).toBruhatPoset_le_iff.mpr (bruhatLE_simple_right_mul he hne01)
  have hub10 : (affCoxeterSystem e he).toBruhatPoset
      (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩) ∈
      upperBounds ({(affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨0, by omega⟩),
        (affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨1, by omega⟩)} :
        Set (affCoxeterSystem e he).BruhatPoset) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact (affCoxeterSystem e he).toBruhatPoset_le_iff.mpr
        (bruhatLE_simple_right_mul he hne01.symm)
    · exact (affCoxeterSystem e he).toBruhatPoset_le_iff.mpr
        (bruhatLE_simple_left_mul he hne01.symm)
  have hu01 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp (hu.2 hub01)
  rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at hu01
  have hu10 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp (hu.2 hub10)
  rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at hu10
  exact bruhatLE_simple_pair_no_sandwich he u.ofBruhatPoset hs0 hs1 hu01 hu10

/-- Disproof of the lattice claim in `proposition:lattices` (`main.tex:1585-1589`) on the Bruhat
side (failure of meets): for every `e ≥ 2`, the pair `{s₀ s₁, s₁ s₀}` has no greatest lower bound
in `(affCoxeterSystem e he).BruhatPoset`. -/
theorem not_exists_isGLB_bruhat_simples {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    ¬ ∃ u : (affCoxeterSystem e he).BruhatPoset,
      IsGLB
        ({ (affCoxeterSystem e he).toBruhatPoset
              (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩),
           (affCoxeterSystem e he).toBruhatPoset
              (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩) } :
          Set (affCoxeterSystem e he).BruhatPoset) u := by
  rintro ⟨u, hu⟩
  have hne01 : (⟨0, by omega⟩ : Fin e) ≠ ⟨1, by omega⟩ := fin_zero_ne_one he
  have h01 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp (hu.1 (Set.mem_insert _ _))
  rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at h01
  have h10 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp
    (hu.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at h10
  have hlb0 : (affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨0, by omega⟩) ∈
      lowerBounds
        ({ (affCoxeterSystem e he).toBruhatPoset
              (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩),
           (affCoxeterSystem e he).toBruhatPoset
              (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩) } :
          Set (affCoxeterSystem e he).BruhatPoset) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact (affCoxeterSystem e he).toBruhatPoset_le_iff.mpr (bruhatLE_simple_left_mul he hne01)
    · exact (affCoxeterSystem e he).toBruhatPoset_le_iff.mpr
        (bruhatLE_simple_right_mul he hne01.symm)
  have hlb1 : (affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨1, by omega⟩) ∈
      lowerBounds
        ({ (affCoxeterSystem e he).toBruhatPoset
              (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩),
           (affCoxeterSystem e he).toBruhatPoset
              (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩) } :
          Set (affCoxeterSystem e he).BruhatPoset) := by
    intro x hx
    rcases hx with rfl | rfl
    · exact (affCoxeterSystem e he).toBruhatPoset_le_iff.mpr (bruhatLE_simple_right_mul he hne01)
    · exact (affCoxeterSystem e he).toBruhatPoset_le_iff.mpr
        (bruhatLE_simple_left_mul he hne01.symm)
  have hu0 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp (hu.2 hlb0)
  rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at hu0
  have hu1 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp (hu.2 hlb1)
  rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at hu1
  exact bruhatLE_simple_pair_no_sandwich he u.ofBruhatPoset hu0 hu1 h01 h10

/-- Disproof of the lattice claim in `proposition:lattices` (`main.tex:1585-1589`) on the
`(e, (0, ..., e - 1))`-core side (failure of joins): for every `e ≥ 2`, the pair
`{s₀ • ⊥, s₁ • ⊥}` has no least upper bound in the poset of `(e, stdMultiCharge e)`-cores. -/
theorem not_exists_isLUB_multiCore_simples {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    ¬ ∃ μ : {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam},
      IsLUB ({(affEquivMultiCore e he (affSimple e he ⟨0, by omega⟩)),
        (affEquivMultiCore e he (affSimple e he ⟨1, by omega⟩))} :
        Set {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam}) μ := by
  rintro ⟨μ, hμ⟩
  apply not_exists_isLUB_bruhat_simples he
  refine ⟨(affOrderIsoMultiCore e he).symm μ, ?_⟩
  have himg :
      (affOrderIsoMultiCore e he) ''
        ({(affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨0, by omega⟩),
          (affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨1, by omega⟩)} :
          Set (affCoxeterSystem e he).BruhatPoset) =
        ({(affEquivMultiCore e he (affSimple e he ⟨0, by omega⟩)),
          (affEquivMultiCore e he (affSimple e he ⟨1, by omega⟩))} :
          Set {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam}) := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl (affOrderIsoMultiCore_toBruhatPoset he _)
      · exact Or.inr (affOrderIsoMultiCore_toBruhatPoset he _)
    · rintro (rfl | rfl)
      · exact ⟨(affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨0, by omega⟩),
          Or.inl rfl, affOrderIsoMultiCore_toBruhatPoset he _⟩
      · exact ⟨(affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨1, by omega⟩),
          Or.inr rfl, affOrderIsoMultiCore_toBruhatPoset he _⟩
  rw [← himg] at hμ
  exact (affOrderIsoMultiCore e he).isLUB_image.mp hμ

/-- Disproof of the lattice claim in `proposition:lattices` (`main.tex:1585-1589`) on the
`(e, (0, ..., e - 1))`-core side (failure of meets): for every `e ≥ 2`, the pair
`{(s₀ s₁) • ⊥, (s₁ s₀) • ⊥}` has no greatest lower bound in the poset of
`(e, stdMultiCharge e)`-cores. -/
theorem not_exists_isGLB_multiCore_simples {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    ¬ ∃ μ : {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam},
      IsGLB ({(affEquivMultiCore e he
          (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩)),
        (affEquivMultiCore e he
          (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩))} :
        Set {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam}) μ := by
  rintro ⟨μ, hμ⟩
  apply not_exists_isGLB_bruhat_simples he
  refine ⟨(affOrderIsoMultiCore e he).symm μ, ?_⟩
  have himg :
      (affOrderIsoMultiCore e he) ''
        ({ (affCoxeterSystem e he).toBruhatPoset
              (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩),
           (affCoxeterSystem e he).toBruhatPoset
              (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩) } :
          Set (affCoxeterSystem e he).BruhatPoset) =
        ({(affEquivMultiCore e he
            (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩)),
          (affEquivMultiCore e he
            (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩))} :
          Set {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam}) := by
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact Or.inl (affOrderIsoMultiCore_toBruhatPoset he _)
      · exact Or.inr (affOrderIsoMultiCore_toBruhatPoset he _)
    · rintro (rfl | rfl)
      · exact ⟨(affCoxeterSystem e he).toBruhatPoset
            (affSimple e he ⟨0, by omega⟩ * affSimple e he ⟨1, by omega⟩),
          Or.inl rfl, affOrderIsoMultiCore_toBruhatPoset he _⟩
      · exact ⟨(affCoxeterSystem e he).toBruhatPoset
            (affSimple e he ⟨1, by omega⟩ * affSimple e he ⟨0, by omega⟩),
          Or.inr rfl, affOrderIsoMultiCore_toBruhatPoset he _⟩
  rw [← himg] at hμ
  exact (affOrderIsoMultiCore e he).isGLB_image.mp hμ

/-- For every `e ≥ 2`, no `Lattice` structure on `(affCoxeterSystem e he).BruhatPoset` extends
its strong Bruhat partial order. -/
theorem not_exists_lattice_bruhatPoset {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    ¬ ∃ L : Lattice (affCoxeterSystem e he).BruhatPoset,
      L.toPartialOrder = (affCoxeterSystem e he).instPartialOrderBruhatPoset := by
  rintro ⟨L, hL⟩
  apply not_exists_isLUB_bruhat_simples he
  let s0 : (affCoxeterSystem e he).BruhatPoset :=
    (affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨0, by omega⟩)
  let s1 : (affCoxeterSystem e he).BruhatPoset :=
    (affCoxeterSystem e he).toBruhatPoset (affSimple e he ⟨1, by omega⟩)
  refine ⟨L.sup s0 s1, ?_⟩
  have hle_eq : ∀ a b : (affCoxeterSystem e he).BruhatPoset, a ≤ b ↔ L.le a b := by
    intro a b
    have hEq := congrArg (fun P : PartialOrder (affCoxeterSystem e he).BruhatPoset ↦ P.le) hL
    exact Iff.of_eq (congrFun (congrFun hEq.symm a) b)
  constructor
  · intro x hx
    rcases hx with rfl | rfl
    · exact (hle_eq s0 (L.sup s0 s1)).mpr (L.le_sup_left s0 s1)
    · exact (hle_eq s1 (L.sup s0 s1)).mpr (L.le_sup_right s0 s1)
  · intro y hy
    exact (hle_eq (L.sup s0 s1) y).mpr
      (L.sup_le s0 s1 y
        ((hle_eq s0 y).mp (hy (Set.mem_insert _ _)))
        ((hle_eq s1 y).mp (hy (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

/-- Direct form of `not_exists_lattice_bruhatPoset`: for every `e ≥ 2`, no `Lattice` structure
on `↥(affineSymmSubgroup e)` extends `(affCoxeterSystem e he).bruhatPartialOrder`. -/
theorem not_exists_lattice_bruhatPartialOrder {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    ¬ ∃ L : Lattice ↥(affineSymmSubgroup e),
      L.toPartialOrder = (affCoxeterSystem e he).bruhatPartialOrder := by
  rintro ⟨L, hL⟩
  apply not_exists_isLUB_bruhat_simples he
  let s0 : ↥(affineSymmSubgroup e) := affSimple e he ⟨0, by omega⟩
  let s1 : ↥(affineSymmSubgroup e) := affSimple e he ⟨1, by omega⟩
  have hle_eq : ∀ a b : ↥(affineSymmSubgroup e),
      (affCoxeterSystem e he).BruhatLE a b ↔ L.le a b := by
    intro a b
    have hEq := congrArg (fun P : PartialOrder ↥(affineSymmSubgroup e) ↦ P.le) hL
    rw [← CoxeterSystem.bruhatPartialOrder_le (cs := affCoxeterSystem e he)]
    exact Iff.of_eq (congrFun (congrFun hEq.symm a) b)
  refine ⟨(affCoxeterSystem e he).toBruhatPoset (L.sup s0 s1), ?_, ?_⟩
  · intro x hx
    rcases hx with rfl | rfl
    · rw [CoxeterSystem.bruhatPoset_le_iff, CoxeterSystem.ofBruhatPoset_toBruhatPoset,
        CoxeterSystem.ofBruhatPoset_toBruhatPoset, hle_eq]
      exact L.le_sup_left s0 s1
    · rw [CoxeterSystem.bruhatPoset_le_iff, CoxeterSystem.ofBruhatPoset_toBruhatPoset,
        CoxeterSystem.ofBruhatPoset_toBruhatPoset, hle_eq]
      exact L.le_sup_right s0 s1
  · intro y hy
    rw [CoxeterSystem.bruhatPoset_le_iff, CoxeterSystem.ofBruhatPoset_toBruhatPoset, hle_eq]
    have hy0 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp (hy (Set.mem_insert _ _))
    rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at hy0
    have hy1 := (affCoxeterSystem e he).bruhatPoset_le_iff.mp
      (hy (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    rw [CoxeterSystem.ofBruhatPoset_toBruhatPoset] at hy1
    exact L.sup_le s0 s1 y.ofBruhatPoset ((hle_eq s0 y.ofBruhatPoset).mp hy0)
      ((hle_eq s1 y.ofBruhatPoset).mp hy1)

/-- For every `e ≥ 2`, no `Lattice` structure on `(e, stdMultiCharge e)`-cores extends the
componentwise Young diagram inclusion partial order. -/
theorem not_exists_lattice_multiCore {e : ℕ} [NeZero e] (he : 2 ≤ e) :
    ¬ ∃ L : Lattice {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam},
      L.toPartialOrder = Subtype.partialOrder _ := by
  rintro ⟨L, hL⟩
  apply not_exists_isLUB_multiCore_simples he
  let m0 : {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam} :=
    affEquivMultiCore e he (affSimple e he ⟨0, by omega⟩)
  let m1 : {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam} :=
    affEquivMultiCore e he (affSimple e he ⟨1, by omega⟩)
  refine ⟨L.sup m0 m1, ?_⟩
  have hle_eq : ∀ a b : {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam},
      a ≤ b ↔ L.le a b := by
    intro a b
    have hEq := congrArg
      (fun P : PartialOrder {lam : Fin e → YoungDiagram // IsMultiCore e (stdMultiCharge e) lam} ↦
        P.le) hL
    exact Iff.of_eq (congrFun (congrFun hEq.symm a) b)
  constructor
  · intro x hx
    rcases hx with rfl | rfl
    · exact (hle_eq m0 (L.sup m0 m1)).mpr (L.le_sup_left m0 m1)
    · exact (hle_eq m1 (L.sup m0 m1)).mpr (L.le_sup_right m0 m1)
  · intro y hy
    exact (hle_eq (L.sup m0 m1) y).mpr
      (L.sup_le m0 m1 y
        ((hle_eq m0 y).mp (hy (Set.mem_insert _ _)))
        ((hle_eq m1 y).mp (hy (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))

end Papers.arxiv_2503_06975
