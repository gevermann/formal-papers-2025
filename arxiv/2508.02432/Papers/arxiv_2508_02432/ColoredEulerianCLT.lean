module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.GroupTheory.Perm.WreathProduct.Basic
public import «Papers».arxiv_2508_02432.BackgroundStats
public import «Papers».arxiv_2508_02432.CyclicMoments

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colored Permutations, Colored Eulerian Polynomials, Carlitz Bijection, and Uniform CLTs

This module formalizes $S_{n, r} = \mathbb{Z}_r \wr S_n$ on `TauCeti.WreathProduct` and proves the
$r \ge 1$ Chow–Mansour generating-function, Carlitz bijection, moment, and standardized Gaussian
CLT theorems for Appendix B (`\label{appendix:B}`, `\label{thm:coloredCLT}`) of Kevin Liu,
*Descent sets of cyclic permutations in types B and D* (`arXiv:2508.02432`), under standard Lean
axioms.

1. **Carrier (`ColoredPerm`)**: `TauCeti.WreathProduct (Multiplicative (ZMod r)) (Fin n)` with
   `coloredPermEquiv`, `coloredTotalColor`, `coloredDesSet`, `coloredDesStat`, `coloredMajStat`,
   `coloredColStat`, and `coloredFmajStat`.
2. **Colored Insertion & Descent CLT (`r ≥ 1`)**: `insertColoredPair`, `insertColoredPairEquiv`,
   `sum_X_pow_coloredDesStat`, exact moments, and standardized CLT for `coloredDesStat`.
3. **Colored Carlitz Bijection & Fmaj CLT (`r ≥ 1`)**: `coloredCarlitzEquiv`,
   `coloredFmajStat_eq_sum_coloredCarlitzEquiv`, generating function, exact moments, and
   standardized CLT for `coloredFmajStat`.

## Source correspondence

- `main.tex` (`arXiv:2508.02432`): Appendix B
  (`\label{appendix:B}`), lines 1212–1232, 1262–1274 (`\label{thm:coloredCLT}`).
-/

public section

namespace Papers.arxiv_2508_02432

open Equiv Filter MeasureTheory Polynomial ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Canonical Colored Permutation Carrier and Statistics on $S_{n, r}$ -/

section ColoredPermCarrier

/-- The colored permutation group $S_{n, r} = \mathbb{Z}_r \wr S_n$ (`main.tex:1212`). -/
abbrev ColoredPerm (r n : ℕ) := TauCeti.WreathProduct (Multiplicative (ZMod r)) (Fin n)

/-- Color vector $\tau(i) = \mathrm{toAdd}(w.\mathrm{left}(w.\mathrm{right}(i)))$
(`main.tex:1218`). -/
def coloredPermColorVec {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) : ZMod r :=
  Multiplicative.toAdd (w.left (w.right i))
lemma coloredPermColorVec_def {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) :
    coloredPermColorVec w i = Multiplicative.toAdd (w.left (w.right i)) := by rfl
@[simp, grind =] lemma coloredPermColorVec_apply {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) :
    coloredPermColorVec w i = Multiplicative.toAdd (w.left (w.right i)) := by rfl

/-- Canonical equivalence `ColoredPerm r n ≃ Equiv.Perm (Fin n) × (Fin n → ZMod r)`. -/
def coloredPermEquiv (r n : ℕ) : ColoredPerm r n ≃ Equiv.Perm (Fin n) × (Fin n → ZMod r) where
  toFun w := (w.right, coloredPermColorVec w)
  invFun p := SemidirectProduct.mk (fun j ↦ Multiplicative.ofAdd (p.2 (p.1⁻¹ j))) p.1
  left_inv w := SemidirectProduct.ext (funext fun j ↦ by simp [coloredPermColorVec]) rfl
  right_inv p := Prod.ext rfl (funext fun i ↦ by simp [coloredPermColorVec])
@[simp, grind =] lemma coloredPermEquiv_apply {r n : ℕ} (w : ColoredPerm r n) :
    coloredPermEquiv r n w = (w.right, coloredPermColorVec w) := by rfl
@[simp] lemma coloredPermEquiv_symm_left {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (j : Fin n) :
    ((coloredPermEquiv r n).symm p).left j = Multiplicative.ofAdd (p.2 (p.1⁻¹ j)) := by rfl
@[simp] lemma coloredPermEquiv_symm_right {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) :
    ((coloredPermEquiv r n).symm p).right = p.1 := by rfl
@[grind =] lemma coloredPermColorVec_equiv_symm {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (i : Fin n) :
    coloredPermColorVec ((coloredPermEquiv r n).symm p) i = p.2 i := by simp [coloredPermColorVec]

/-- Scoped finite-type instance on `ColoredPerm r n` (`[NeZero r]`). -/
scoped instance instFintypeColoredPerm (r n : ℕ) [NeZero r] : Fintype (ColoredPerm r n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n) × (Fin n → ZMod r)) (coloredPermEquiv r n).symm
/-- Scoped discrete measurable space structure on `ColoredPerm r n`. -/
@[instance_reducible]
scoped instance instMeasurableSpaceColoredPerm (r n : ℕ) : MeasurableSpace (ColoredPerm r n) := ⊤
/-- Every subset of `ColoredPerm r n` is measurable under `instMeasurableSpaceColoredPerm`. -/
scoped instance instDiscreteMeasurableSpaceColoredPerm (r n : ℕ) :
    DiscreteMeasurableSpace (ColoredPerm r n) := ⟨fun _ ↦ trivial⟩

/-- Cardinality $|S_{n, r}| = r^n \cdot n!$ (`r ≥ 1`). -/
@[simp] theorem card_coloredPerm (r n : ℕ) [NeZero r] :
    Fintype.card (ColoredPerm r n) = r ^ n * n.factorial := by
  rw [Fintype.card_congr (coloredPermEquiv r n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, mul_comm]

@[grind =] lemma coloredPermColorVec_one {r n : ℕ} (i : Fin n) :
    coloredPermColorVec (1 : ColoredPerm r n) i = 0 := by simp
theorem coloredPerm_mul_right {r n : ℕ} (w₁ w₂ : ColoredPerm r n) :
    (w₁ * w₂).right = w₁.right * w₂.right := SemidirectProduct.mul_right w₁ w₂
/-- Composition law for color vectors under wreath-product multiplication. -/
theorem coloredPermColorVec_mul {r n : ℕ} (w₁ w₂ : ColoredPerm r n) (i : Fin n) :
    coloredPermColorVec (w₁ * w₂) i =
      coloredPermColorVec w₁ (w₂.right i) + coloredPermColorVec w₂ i := by
  simp_rw [coloredPermColorVec_def, TauCeti.PermutationWreathProduct.mul_left]
  simp [Equiv.Perm.smul_def]
/-- Inverse formula for color vectors under wreath-product inversion. -/
theorem coloredPermColorVec_inv {r n : ℕ} (w : ColoredPerm r n) (i : Fin n) :
    coloredPermColorVec w⁻¹ i = -coloredPermColorVec w (w.right⁻¹ i) := by
  simp_rw [coloredPermColorVec_def, TauCeti.PermutationWreathProduct.inv_left]
  simp [Equiv.Perm.smul_def]
/-- Imprimitive action $(\omega, \tau)(i \cdot \zeta^c) = \omega(i) \cdot \zeta^{c + \tau(i)}$
(`main.tex:1218`). -/
theorem coloredPerm_imprimitive_smul {r n : ℕ} (w : ColoredPerm r n) (i : Fin n)
    (c : Multiplicative (ZMod r)) :
    w • (i, c) =
      (w.right i, Multiplicative.ofAdd (Multiplicative.toAdd c + coloredPermColorVec w i)) := by
  rw [TauCeti.WreathProduct.imprimitive_smul, smul_eq_mul, mul_comm, coloredPermColorVec_def]; rfl
lemma coloredPerm_zero_eq_one {r : ℕ} (w : ColoredPerm r 0) : w = 1 :=
  SemidirectProduct.ext (funext fun i ↦ i.elim0) (Equiv.ext fun i ↦ i.elim0)

/-- Total color $\sum_{i \in [n]} \tau(i) \in \mathbb{Z}_r$ (`main.tex:1225`). -/
def coloredTotalColor {r n : ℕ} (w : ColoredPerm r n) : ZMod r :=
  ∑ i : Fin n, coloredPermColorVec w i
lemma coloredTotalColor_def {r n : ℕ} (w : ColoredPerm r n) :
    coloredTotalColor w = ∑ i : Fin n, coloredPermColorVec w i := by rfl
theorem coloredTotalColor_eq_sum_left {r n : ℕ} (w : ColoredPerm r n) :
    coloredTotalColor w = ∑ j : Fin n, Multiplicative.toAdd (w.left j) :=
  Equiv.sum_comp w.right (fun j ↦ Multiplicative.toAdd (w.left j))
theorem coloredTotalColor_mul {r n : ℕ} (w₁ w₂ : ColoredPerm r n) :
    coloredTotalColor (w₁ * w₂) = coloredTotalColor w₁ + coloredTotalColor w₂ := by
  simp_rw [coloredTotalColor_def, coloredPermColorVec_mul]
  rw [Finset.sum_add_distrib, Equiv.sum_comp w₂.right (coloredPermColorVec w₁)]

/-- One-based descent set $\mathrm{Des}(w) \subseteq \{1, \dots, n\}$ (`main.tex:1229-1231`). -/
def coloredDesSet {r n : ℕ} (w : ColoredPerm r n) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun i ↦ if _ : 1 ≤ i ∧ i ≤ n then
    IsColoredPairDescentAt (coloredPermEquiv r n w) ⟨i - 1, by omega⟩ else False
lemma coloredDesSet_def {r n : ℕ} (w : ColoredPerm r n) :
    coloredDesSet w = (Finset.Icc 1 n).filter fun i ↦ if _ : 1 ≤ i ∧ i ≤ n then
      IsColoredPairDescentAt (coloredPermEquiv r n w) ⟨i - 1, by omega⟩ else False := by rfl
@[simp, grind =] lemma mem_coloredDesSet_iff {r n : ℕ} (w : ColoredPerm r n) (i : ℕ) :
    i ∈ coloredDesSet w ↔ ∃ hi : 1 ≤ i ∧ i ≤ n,
      IsColoredPairDescentAt (coloredPermEquiv r n w) ⟨i - 1, by omega⟩ := by
  rw [coloredDesSet_def, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨fun ⟨hi, hd⟩ ↦ ⟨hi, by rwa [dite_eq_left hi] at hd⟩,
    fun ⟨hi, hd⟩ ↦ ⟨hi, by rw [dite_eq_left hi]; exact hd⟩⟩
@[grind =] lemma succ_mem_coloredDesSet_iff {r n : ℕ} (w : ColoredPerm r n) (k : Fin n) :
    k.val + 1 ∈ coloredDesSet w ↔ IsColoredPairDescentAt (coloredPermEquiv r n w) k := by
  rw [mem_coloredDesSet_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun h ↦ ⟨⟨by omega, k.isLt⟩, by simpa using h⟩⟩

/-- Explicit 1-based characterization of `i ∈ coloredDesSet w` matching `main.tex:1230-1231`. -/
theorem mem_coloredDesSet_iff_eval {r n : ℕ} (w : ColoredPerm r n) (i : ℕ) :
    i ∈ coloredDesSet w ↔
      (∃ hi : 1 ≤ i ∧ i < n,
        (coloredPermColorVec w ⟨i, hi.2⟩).val < (coloredPermColorVec w ⟨i - 1, by omega⟩).val ∨
          (coloredPermColorVec w ⟨i - 1, by omega⟩ = coloredPermColorVec w ⟨i, hi.2⟩ ∧
            w.right ⟨i, hi.2⟩ < w.right ⟨i - 1, by omega⟩)) ∨
        (i = n ∧ ∃ _ : 1 ≤ n, 0 < (coloredPermColorVec w ⟨n - 1, by omega⟩).val) := by
  rw [mem_coloredDesSet_iff]; by_cases hi : 1 ≤ i ∧ i ≤ n
  · rw [show (∃ _ : 1 ≤ i ∧ i ≤ n, IsColoredPairDescentAt (coloredPermEquiv r n w)
        ⟨i - 1, by omega⟩) ↔ IsColoredPairDescentAt (coloredPermEquiv r n w) ⟨i - 1, by omega⟩
      from ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hi, h⟩⟩]
    rcases lt_or_eq_of_le hi.2 with hin | rfl
    · rw [isColoredPairDescentAt_def, dite_eq_left (by dsimp; omega :
          (⟨i - 1, by omega⟩ : Fin n).val + 1 < n),
        show (⟨(⟨i - 1, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) = ⟨i, hin⟩
          from Fin.ext (by dsimp; omega)]
      simp only [coloredPermEquiv_apply]
      exact ⟨fun h ↦ Or.inl ⟨⟨hi.1, hin⟩, h⟩,
        fun h ↦ h.elim (fun ⟨_, h⟩ ↦ h) fun ⟨heq, _⟩ ↦ absurd heq hin.ne⟩
    · rw [isColoredPairDescentAt_def, dite_eq_right (by dsimp; omega :
          ¬ (⟨i - 1, by omega⟩ : Fin i).val + 1 < i)]
      dsimp only [coloredPermEquiv]
      exact ⟨fun h ↦ Or.inr ⟨rfl, hi.1, h⟩,
        fun h ↦ h.elim (fun ⟨h, _⟩ ↦ absurd h.2 (lt_irrefl _)) fun ⟨_, _, h⟩ ↦ h⟩
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hi, fun h ↦ h.elim (fun ⟨h, _⟩ ↦ absurd ⟨h.1, h.2.le⟩ hi)
      fun ⟨rfl, hn, _⟩ ↦ absurd ⟨hn, le_rfl⟩ hi⟩

theorem coloredDesSet_subset_Icc {r n : ℕ} (w : ColoredPerm r n) :
    coloredDesSet w ⊆ Finset.Icc 1 n := Finset.filter_subset _ _

/-- Colored descent statistic $\mathrm{des}(w) = |\mathrm{Des}(w)|$ (`main.tex:1231`). -/
def coloredDesStat {r n : ℕ} (w : ColoredPerm r n) : ℕ := coloredPairDes (coloredPermEquiv r n w)
lemma coloredDesStat_def {r n : ℕ} (w : ColoredPerm r n) :
    coloredDesStat w = coloredPairDes (coloredPermEquiv r n w) := by rfl
theorem coloredDesStat_eq_card_coloredDesSet {r n : ℕ} (w : ColoredPerm r n) :
    coloredDesStat w = (coloredDesSet w).card := by
  rw [coloredDesStat_def, coloredPairDes_def]
  exact Finset.card_bij (fun k _ ↦ k.val + 1)
    (fun k hk ↦ (succ_mem_coloredDesSet_iff w k).mpr (Finset.mem_filter.mp hk).2)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h)) fun i hi ↦
      let ⟨_, hd⟩ := (mem_coloredDesSet_iff w i).mp hi
      ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, by dsimp; omega⟩
theorem coloredDesStat_le {r n : ℕ} (w : ColoredPerm r n) : coloredDesStat w ≤ n :=
  coloredDesStat_eq_card_coloredDesSet w ▸
    (Finset.card_le_card (coloredDesSet_subset_Icc w)).trans (by simp)
@[simp] theorem coloredDesStat_one (r n : ℕ) : coloredDesStat (1 : ColoredPerm r n) = 0 := by
  rw [coloredDesStat_def, coloredPairDes_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ h; rw [isColoredPairDescentAt_def] at h; split_ifs at h <;> simp [Fin.lt_def] at h

/-- Colored major index $\mathrm{maj}(w) = \sum_{i \in \mathrm{Des}(w) \cap [n - 1]} i$
(`main.tex:1264`). -/
def coloredMajStat {r n : ℕ} (w : ColoredPerm r n) : ℕ :=
  ∑ k : Fin (n - 1),
    if IsColoredPairDescentAt (coloredPermEquiv r n w) ⟨k.val, by omega⟩ then k.val + 1 else 0
lemma coloredMajStat_def {r n : ℕ} (w : ColoredPerm r n) :
    coloredMajStat w = ∑ k : Fin (n - 1), if IsColoredPairDescentAt
      (coloredPermEquiv r n w) ⟨k.val, by omega⟩ then k.val + 1 else 0 := by rfl
theorem coloredMajStat_eq_sum_coloredDesSet {r n : ℕ} (w : ColoredPerm r n) :
    coloredMajStat w = ∑ i ∈ coloredDesSet w ∩ Finset.Icc 1 (n - 1), i := by
  rw [coloredMajStat_def, ← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ k.val + 1) (fun k hk ↦ Finset.mem_inter.mpr
    ⟨(succ_mem_coloredDesSet_iff w ⟨k.val, by omega⟩).mpr (Finset.mem_filter.mp hk).2,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun i hi ↦ let ⟨hd, hicc⟩ := Finset.mem_inter.mp hi; let ⟨h1, _⟩ := Finset.mem_Icc.mp hicc
      ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (succ_mem_coloredDesSet_iff w ⟨i - 1, by omega⟩).mp
          (by simpa [Nat.sub_add_cancel h1] using hd)⟩, by dsimp; omega⟩) (fun _ _ ↦ rfl)

/-- Colored color statistic $\mathrm{col}(w) = \sum_{i \in [n]} \tau(i)$ (`main.tex:1265`). -/
def coloredColStat {r n : ℕ} (w : ColoredPerm r n) : ℕ :=
  ∑ i : Fin n, (coloredPermColorVec w i).val
lemma coloredColStat_def {r n : ℕ} (w : ColoredPerm r n) :
    coloredColStat w = ∑ i : Fin n, (coloredPermColorVec w i).val := by rfl
@[simp] theorem coloredColStat_one (r n : ℕ) : coloredColStat (1 : ColoredPerm r n) = 0 := by
  simp [coloredColStat_def]
theorem coloredColStat_cast_zmod {r n : ℕ} [NeZero r] (w : ColoredPerm r n) :
    (coloredColStat w : ZMod r) = coloredTotalColor w := by
  rw [coloredColStat_def, coloredTotalColor_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ ZMod.natCast_zmod_val _

/-- Colored flag major index $\mathrm{fmaj}(w) = r \cdot \mathrm{maj}(w) + \mathrm{col}(w)$
(`main.tex:1266`). -/
def coloredFmajStat {r n : ℕ} (w : ColoredPerm r n) : ℕ :=
  coloredPairFmaj (coloredPermEquiv r n w)
lemma coloredFmajStat_def {r n : ℕ} (w : ColoredPerm r n) :
    coloredFmajStat w = coloredPairFmaj (coloredPermEquiv r n w) := by rfl
/-- Decomposition $\mathrm{fmaj}(w) = r \cdot \mathrm{maj}(w) + \mathrm{col}(w)$
(`main.tex:1266`). -/
theorem coloredFmajStat_eq {r n : ℕ} (w : ColoredPerm r n) :
    coloredFmajStat w = r * coloredMajStat w + coloredColStat w := by
  rw [coloredFmajStat_def, coloredPairFmaj_def, coloredMajStat_def, coloredColStat_def]; rfl
@[simp] theorem coloredFmajStat_one (r n : ℕ) : coloredFmajStat (1 : ColoredPerm r n) = 0 := by
  have hc : (coloredDesSet (1 : ColoredPerm r n)).card = 0 := by
    rw [← coloredDesStat_eq_card_coloredDesSet, coloredDesStat_one]
  simp [coloredFmajStat_eq, coloredMajStat_eq_sum_coloredDesSet, Finset.card_eq_zero.mp hc]

end ColoredPermCarrier

/-! ### Colored Insertion Bijection, Colored Eulerian Polynomials, and Descent CLT (`r ≥ 1`) -/

section ColoredInsertionAndEulerian

private abbrev CP (r n : ℕ) := Equiv.Perm (Fin n) × (Fin n → ZMod r)

private def insertColoredPermFun {n : ℕ} (ω : Equiv.Perm (Fin n)) (slot : Fin (n + 1)) :
    Fin (n + 1) → Fin (n + 1) :=
  @Fin.insertNth n (fun _ ↦ Fin (n + 1)) slot (Fin.last n) (fun j ↦ (ω j).castSucc)
private lemma insertColoredPermFun_injective {n : ℕ} (ω : Equiv.Perm (Fin n))
    (slot : Fin (n + 1)) : Function.Injective (insertColoredPermFun ω slot) := by
  intro x y hxy; by_cases hx : x = slot <;> by_cases hy : y = slot
  · exact hx.trans hy.symm
  · subst x; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
    exact absurd hxy.symm (by simp [insertColoredPermFun, Fin.castSucc_ne_last])
  · subst y; obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    exact absurd hxy (by simp [insertColoredPermFun, Fin.castSucc_ne_last])
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx; obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy
    simp only [insertColoredPermFun, Fin.insertNth_apply_succAbove, Fin.castSucc_inj] at hxy
    rw [ω.injective hxy]

/-- Insert $(n + 1) \cdot \zeta^c$ at coordinate `slot : Fin (n + 1)` into a pair `p`. -/
noncomputable def insertColoredPair {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r))
    (c : ZMod r) (slot : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ZMod r) :=
  (Equiv.ofBijective (insertColoredPermFun p.1 slot)
      (Finite.injective_iff_bijective.mp (insertColoredPermFun_injective p.1 slot)),
    @Fin.insertNth n (fun _ ↦ ZMod r) slot c p.2)
@[simp] lemma insertColoredPair_fst_same {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (c : ZMod r) (slot : Fin (n + 1)) :
    (insertColoredPair p c slot).1 slot = Fin.last n := by
  simp [insertColoredPair, insertColoredPermFun]
@[simp] lemma insertColoredPair_fst_succAbove {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (c : ZMod r) (slot : Fin (n + 1)) (j : Fin n) :
    (insertColoredPair p c slot).1 (slot.succAbove j) = (p.1 j).castSucc := by
  simp [insertColoredPair, insertColoredPermFun]
@[simp] lemma insertColoredPair_snd_same {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (c : ZMod r) (slot : Fin (n + 1)) :
    (insertColoredPair p c slot).2 slot = c :=
  @Fin.insertNth_apply_same n (fun _ ↦ ZMod r) slot c p.2
@[simp] lemma insertColoredPair_snd_succAbove {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (c : ZMod r) (slot : Fin (n + 1)) (j : Fin n) :
    (insertColoredPair p c slot).2 (slot.succAbove j) = p.2 j :=
  @Fin.insertNth_apply_succAbove n (fun _ ↦ ZMod r) slot c p.2 j

/-- Insertion bijection `(Equiv.Perm (Fin n) × (Fin n → ZMod r)) × ZMod r × Fin (n + 1) ≃
Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ZMod r)`. -/
noncomputable def insertColoredPairEquiv (r n : ℕ) :
    (Equiv.Perm (Fin n) × (Fin n → ZMod r)) × ZMod r × Fin (n + 1) ≃
      Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ZMod r) where
  toFun q := insertColoredPair q.1 q.2.1 q.2.2
  invFun q :=
    let slot : Fin (n + 1) := q.1⁻¹ (Fin.last n)
    let toFn : Fin n → Fin n := fun j ↦ (q.1 (slot.succAbove j)).castPred fun h ↦
      Fin.succAbove_ne slot j (q.1.injective (h.trans (q.1.apply_symm_apply (Fin.last n)).symm))
    ((Equiv.ofBijective toFn (Finite.injective_iff_bijective.mp fun _ _ hij ↦
      Fin.succAbove_right_injective <| q.1.injective <|
        Fin.ext (by simpa [toFn] using congrArg Fin.val hij)),
      fun j ↦ q.2 (slot.succAbove j)), q.2 slot, slot)
  left_inv := fun ⟨⟨ω, τ⟩, c, slot⟩ ↦ by
    have hs : (insertColoredPair (ω, τ) c slot).1⁻¹ (Fin.last n) = slot :=
      (insertColoredPair (ω, τ) c slot).1.symm_apply_eq.mpr
        (insertColoredPair_fst_same (ω, τ) c slot).symm
    exact Prod.ext (Prod.ext (Equiv.ext fun j ↦ Fin.ext (by simp [hs]))
      (funext fun j ↦ by simp [hs])) (Prod.ext (by simp [hs]) hs)
  right_inv q := by
    let slot : Fin (n + 1) := q.1⁻¹ (Fin.last n)
    refine Prod.ext (Equiv.ext fun x ↦ Fin.ext ?_) (funext fun x ↦ ?_) <;> by_cases hx : x = slot
    any_goals (subst x; simp [slot])
    all_goals (obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx; simp [slot])
@[simp] lemma insertColoredPairEquiv_apply {r n : ℕ}
    (q : (Equiv.Perm (Fin n) × (Fin n → ZMod r)) × ZMod r × Fin (n + 1)) :
    insertColoredPairEquiv r n q = insertColoredPair q.1 q.2.1 q.2.2 := by rfl

private def zmodFinEquiv (r : ℕ) [NeZero r] : ZMod r ≃ Fin r where
  toFun x := ⟨x.val, ZMod.val_lt x⟩
  invFun c := (c.val : ZMod r)
  left_inv := ZMod.natCast_zmod_val
  right_inv c := Fin.ext (ZMod.val_natCast_of_lt c.isLt)
private lemma insertColoredPair_eval_of_lt {r n : ℕ} (p : CP r n) (c : ZMod r)
    (slot : Fin (n + 1)) {k : ℕ} (hk : k < slot.val) (hkn : k < n) (hk1 : k < n + 1) :
    (insertColoredPair p c slot).1 ⟨k, hk1⟩ = (p.1 ⟨k, hkn⟩).castSucc ∧
      (insertColoredPair p c slot).2 ⟨k, hk1⟩ = p.2 ⟨k, hkn⟩ := by
  rw [← show slot.succAbove ⟨k, hkn⟩ = ⟨k, hk1⟩ from
    Fin.ext (by rw [Fin.succAbove_of_castSucc_lt slot ⟨k, hkn⟩ (Fin.lt_def.mpr hk)]; rfl)]
  exact ⟨insertColoredPair_fst_succAbove _ _ _ _, insertColoredPair_snd_succAbove _ _ _ _⟩
private lemma insertColoredPair_eval_of_gt {r n : ℕ} (p : CP r n) (c : ZMod r)
    (slot : Fin (n + 1)) {k : ℕ} (hk : slot.val ≤ k) (hkn : k < n) :
    (insertColoredPair p c slot).1 ⟨k + 1, Nat.succ_lt_succ hkn⟩ = (p.1 ⟨k, hkn⟩).castSucc ∧
      (insertColoredPair p c slot).2 ⟨k + 1, Nat.succ_lt_succ hkn⟩ = p.2 ⟨k, hkn⟩ := by
  rw [← show slot.succAbove ⟨k, hkn⟩ = ⟨k + 1, Nat.succ_lt_succ hkn⟩ from
    Fin.ext (by rw [Fin.succAbove_of_le_castSucc slot ⟨k, hkn⟩ (Fin.le_def.mpr hk)]; rfl)]
  exact ⟨insertColoredPair_fst_succAbove _ _ _ _, insertColoredPair_snd_succAbove _ _ _ _⟩
private lemma val_le_of_isColoredPairDescentAt {r n : ℕ} {p : CP r n} {a b : Fin n}
    (hab : a.val + 1 = b.val) (hd : IsColoredPairDescentAt p a) : (p.2 b).val ≤ (p.2 a).val := by
  rw [isColoredPairDescentAt_def, dite_eq_left (by omega : a.val + 1 < n),
    show (⟨a.val + 1, by omega⟩ : Fin n) = b from Fin.ext hab] at hd
  exact hd.elim le_of_lt fun ⟨heq, _⟩ ↦ heq ▸ le_rfl
private lemma val_le_of_not_isColoredPairDescentAt {r n : ℕ} {p : CP r n} {a b : Fin n}
    (hab : a.val + 1 = b.val) (hnd : ¬ IsColoredPairDescentAt p a) :
    (p.2 a).val ≤ (p.2 b).val := by
  rw [isColoredPairDescentAt_def, dite_eq_left (by omega : a.val + 1 < n),
    show (⟨a.val + 1, by omega⟩ : Fin n) = b from Fin.ext hab] at hnd
  by_contra! hlt'; exact hnd (Or.inl hlt')
private lemma coloredPairDes_le {r n : ℕ} (p : CP r n) : coloredPairDes p ≤ n :=
  coloredPairDes_def p ▸ (Finset.card_filter_le _ _).trans (by simp)
private def desInd {r n : ℕ} (p : CP r n) (k : ℕ) : ℕ :=
  if hk : k < n then if IsColoredPairDescentAt p ⟨k, hk⟩ then 1 else 0 else 0
private lemma desInd_of_lt {r n : ℕ} (p : CP r n) {k : ℕ} (hk : k < n) :
    desInd p k = if IsColoredPairDescentAt p ⟨k, hk⟩ then 1 else 0 := dite_eq_left hk
private lemma desInd_le_one {r n : ℕ} (p : CP r n) (k : ℕ) : desInd p k ≤ 1 := by
  dsimp [desInd]; split_ifs <;> omega
private lemma desInd_eq_one_iff {r n : ℕ} (p : CP r n) {k : ℕ} (hk : k < n) :
    desInd p k = 1 ↔ IsColoredPairDescentAt p ⟨k, hk⟩ := by rw [desInd_of_lt p hk]; simp
private lemma desInd_eq_zero_iff {r n : ℕ} (p : CP r n) {k : ℕ} (hk : k < n) :
    desInd p k = 0 ↔ ¬ IsColoredPairDescentAt p ⟨k, hk⟩ := by rw [desInd_of_lt p hk]; simp
private lemma coloredPairDes_eq_sum_desInd {r n : ℕ} (p : CP r n) :
    coloredPairDes p = ∑ k ∈ Finset.range n, desInd p k := by
  rw [coloredPairDes_def, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ (desInd_of_lt p i.isLt).symm
private lemma sum_range_desInd_insert_lt {r n : ℕ} (p : CP r n) (c : ZMod r) (slot : Fin (n + 1))
    (w : ℕ → ℕ) {m : ℕ} (hm : m < slot.val) :
    ∑ i ∈ Finset.range m, desInd (insertColoredPair p c slot) i * w i =
      ∑ i ∈ Finset.range m, desInd p i * w i := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := Finset.mem_range.mp hi; have := slot.isLt
  have h1 := insertColoredPair_eval_of_lt p c slot (k := i) (by omega) (by omega) (by omega)
  have h2 := insertColoredPair_eval_of_lt p c slot (k := i + 1) (by omega) (by omega) (by omega)
  simp only [desInd_of_lt _ (by omega : i < n + 1), desInd_of_lt _ (by omega : i < n),
    isColoredPairDescentAt_def, dite_eq_left (by omega : i + 1 < n + 1),
    dite_eq_left (by omega : i + 1 < n), h1.1, h1.2, h2.1, h2.2, Fin.castSucc_lt_castSucc_iff]
private lemma sum_Ico_desInd_insert_ge {r n : ℕ} (p : CP r n) (c : ZMod r) (slot : Fin (n + 1))
    (w : ℕ → ℕ) {a b : ℕ} (ha : slot.val ≤ a) (hb : b ≤ n) :
    ∑ j ∈ Finset.Ico a b, desInd (insertColoredPair p c slot) (j + 1) * w j =
      ∑ j ∈ Finset.Ico a b, desInd p j * w j := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
  have hjn : j < n := by omega
  have h1 := insertColoredPair_eval_of_gt p c slot (k := j) (by omega) hjn
  rw [desInd_of_lt _ (by omega), desInd_of_lt _ hjn]; congr 1; refine if_congr ?_ rfl rfl
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hjn) with hlt_n | _
  · have h2 := insertColoredPair_eval_of_gt p c slot (k := j + 1) (by omega) hlt_n
    simp only [isColoredPairDescentAt_def, dite_eq_left (Nat.succ_lt_succ hlt_n),
      dite_eq_left hlt_n, h1.1, h1.2, h2.1, h2.2, Fin.castSucc_lt_castSucc_iff]
  · simp only [isColoredPairDescentAt_def, dite_eq_right (by omega : ¬ (j + 1) + 1 < n + 1),
      dite_eq_right (by omega : ¬ j + 1 < n), h1.2]
private def slotLower {r n : ℕ} (p : CP r n) (slot : Fin (n + 1)) : ℕ :=
  if _ : slot.val = 0 then 0 else (p.2 ⟨slot.val - 1, by have := slot.isLt; omega⟩).val
private def slotUpper {r n : ℕ} (p : CP r n) (slot : Fin (n + 1)) : ℕ :=
  if _ : slot.val = n then 1 else (p.2 ⟨slot.val, by have := slot.isLt; omega⟩).val
private def slotDes {r n : ℕ} (p : CP r n) (slot : Fin (n + 1)) : Prop :=
  if _ : slot.val = 0 then False
  else IsColoredPairDescentAt p ⟨slot.val - 1, by have := slot.isLt; omega⟩
private instance instDecidableSlotDes {r n : ℕ} (p : CP r n) (slot : Fin (n + 1)) :
    Decidable (slotDes p slot) := by dsimp [slotDes]; infer_instance
private lemma slot_bounds {r n : ℕ} (p : CP r n) (s : Fin (n + 1)) :
    (slotDes p s → slotUpper p s ≤ slotLower p s) ∧
      (¬ slotDes p s → slotLower p s ≤ slotUpper p s) := by
  by_cases hs0 : s.val = 0
  · simp [slotDes, slotLower, hs0]
  · simp only [slotDes, slotLower, slotUpper, hs0, ↓reduceDIte]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ s.isLt) with hsn | hslt
    · simp only [dite_eq_left hsn, isColoredPairDescentAt_def, dite_eq_right
        (by dsimp; omega : ¬ (⟨s.val - 1, by have := s.isLt; omega⟩ : Fin n).val + 1 < n)]
      exact ⟨id, fun _ ↦ by omega⟩
    · rw [dite_eq_right hslt.ne]
      exact ⟨val_le_of_isColoredPairDescentAt (by dsimp; omega),
        val_le_of_not_isColoredPairDescentAt (by dsimp; omega)⟩
private lemma desInd_insert_slot {r n : ℕ} [NeZero r] (p : CP r n) (c : Fin r)
    (slot : Fin (n + 1)) :
    desInd (insertColoredPair p (c.val : ZMod r) slot) slot.val =
      if slotUpper p slot ≤ c.val then 1 else 0 := by
  rw [desInd_of_lt _ slot.isLt]; refine if_congr ?_ rfl rfl
  rcases eq_or_lt_of_le (Nat.le_of_lt_succ slot.isLt) with hsn | hslt
  · obtain rfl : slot = Fin.last n := Fin.ext hsn
    rw [isColoredPairDescentAt_def, dite_eq_right (by simp), insertColoredPair_snd_same,
      ZMod.val_natCast_of_lt c.isLt]
    simp only [slotUpper, Fin.val_last, ↓reduceDIte]
    exact ⟨Nat.succ_le_of_lt, fun _ ↦ by omega⟩
  · have hev := insertColoredPair_eval_of_gt p (c.val : ZMod r) slot le_rfl hslt
    simp only [slotUpper, hslt.ne, ↓reduceDIte, isColoredPairDescentAt_def,
      dite_eq_left (Nat.succ_lt_succ hslt), insertColoredPair_fst_same,
      insertColoredPair_snd_same, hev.1, hev.2, ZMod.val_natCast_of_lt c.isLt]
    exact ⟨fun h ↦ h.elim le_of_lt fun ⟨hc, _⟩ ↦ (hc ▸ ZMod.val_natCast_of_lt c.isLt).le,
      fun hle ↦ (lt_or_eq_of_le hle).elim Or.inl fun hc ↦ Or.inr
        ⟨by rw [← ZMod.natCast_zmod_val (p.2 ⟨slot.val, hslt⟩), hc], Fin.castSucc_lt_last _⟩⟩
private lemma desInd_insert_slot_pred {r n : ℕ} (p : CP r n) (c : Fin r)
    {slot : Fin (n + 1)} (hs0 : slot.val ≠ 0) :
    desInd (insertColoredPair p (c.val : ZMod r) slot) (slot.val - 1) =
      if c.val < slotLower p slot then 1 else 0 := by
  rw [desInd_of_lt _ (by omega)]; refine if_congr ?_ rfl rfl
  have hev := insertColoredPair_eval_of_lt p (c.val : ZMod r) slot
    (k := slot.val - 1) (by omega) (by omega) (by omega)
  have hfin : (⟨(slot.val - 1) + 1, by omega⟩ : Fin (n + 1)) = slot := Fin.ext (by dsimp; omega)
  simp only [slotLower, hs0, ↓reduceDIte, isColoredPairDescentAt_def,
    dite_eq_left (by omega : (slot.val - 1) + 1 < n + 1), hfin, insertColoredPair_fst_same,
    insertColoredPair_snd_same, hev.1, hev.2, ZMod.val_natCast_of_lt c.isLt]
  exact ⟨fun h ↦ h.elim id fun ⟨_, hp⟩ ↦ absurd hp (not_lt_of_ge (Fin.castSucc_lt_last _).le),
    Or.inl⟩
private lemma coloredPairDes_insert_cases {r n : ℕ} [NeZero r] (p : CP r n) (c : Fin r)
    (slot : Fin (n + 1)) :
    (coloredPairDes (insertColoredPair p (c.val : ZMod r) slot) = coloredPairDes p ∨
        coloredPairDes (insertColoredPair p (c.val : ZMod r) slot) = coloredPairDes p + 1) ∧
      (coloredPairDes (insertColoredPair p (c.val : ZMod r) slot) = coloredPairDes p ↔
        if slotDes p slot then c.val < slotUpper p slot ∨ slotLower p slot ≤ c.val
        else slotLower p slot ≤ c.val ∧ c.val < slotUpper p slot) := by
  let q := insertColoredPair p (c.val : ZMod r) slot
  have h : coloredPairDes q + (if slotDes p slot then 1 else 0) = coloredPairDes p +
      (if c.val < slotLower p slot then 1 else 0) +
      (if slotUpper p slot ≤ c.val then 1 else 0) := by
    by_cases hs0 : slot.val = 0
    · obtain rfl : slot = 0 := Fin.ext hs0
      have hsh := sum_Ico_desInd_insert_ge p (c.val : ZMod r) 0 (fun _ ↦ 1) le_rfl le_rfl
      have h0 := desInd_insert_slot p c 0
      simp only [Fin.val_zero, Nat.Ico_zero_eq_range, mul_one] at hsh h0
      rw [coloredPairDes_eq_sum_desInd q, coloredPairDes_eq_sum_desInd p, Finset.sum_range_succ',
        hsh, h0]; simp [slotDes, slotLower]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs0; rw [Nat.succ_eq_add_one] at hm
      have hm_lt : m < n := by have := slot.isLt; omega
      have hlt := sum_range_desInd_insert_lt p (c.val : ZMod r) slot (fun _ ↦ 1)
        (m := m) (by omega)
      have hsh := sum_Ico_desInd_insert_ge p (c.val : ZMod r) slot (fun _ ↦ 1)
        (a := m + 1) (b := n) (by omega) le_rfl
      have hqm := desInd_insert_slot_pred p c hs0; have hqm1 := desInd_insert_slot p c slot
      have hm_eq : m = slot.val - 1 := by omega
      simp only [mul_one] at hlt hsh; simp only [← hm_eq] at hqm; simp only [hm] at hqm1
      rw [coloredPairDes_eq_sum_desInd q, coloredPairDes_eq_sum_desInd p,
        ← Finset.sum_range_add_sum_Ico (desInd q) (by omega : m + 2 ≤ n + 1),
        Finset.sum_range_succ, Finset.sum_range_succ,
        ← Finset.sum_range_add_sum_Ico (desInd p) (by omega : m + 1 ≤ n), Finset.sum_range_succ,
        hlt, hqm, hqm1, show m + 2 = (m + 1) + 1 from rfl, ← Finset.sum_Ico_add', hsh,
        desInd_of_lt p hm_lt]
      simp only [slotDes, hs0, ↓reduceDIte, show (⟨slot.val - 1, by have := slot.isLt; omega⟩ :
        Fin n) = ⟨m, hm_lt⟩ from Fin.ext (by dsimp; omega)]; omega
  have ⟨h1, h2⟩ := slot_bounds p slot
  by_cases hd : slotDes p slot <;> by_cases hl : c.val < slotLower p slot <;>
    by_cases hu : slotUpper p slot ≤ c.val <;> simp [q, hd, hl, hu] at h ⊢ <;> try omega
  · have := h1 hd; omega
  · have := h2 hd; omega
private lemma card_filter_colored_interval {r : ℕ} (a b : ℕ) (ha : a ≤ r) (hb : b ≤ r)
    (P : Prop) [Decidable P] (hP : P → b ≤ a) (hnP : ¬ P → a ≤ b) :
    ((Finset.univ.filter fun c : Fin r ↦
        if P then c.val < b ∨ a ≤ c.val else a ≤ c.val ∧ c.val < b).card : ℤ) =
      (r : ℤ) * (if P then 1 else 0) + (b : ℤ) - (a : ℤ) := by
  have card_ico : ∀ x y, y ≤ r →
      (Finset.univ.filter fun c : Fin r ↦ x ≤ c.val ∧ c.val < y).card = y - x := fun x y hy ↦
    (Finset.card_bij (fun c _ ↦ c.val) (fun _ h ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp h).2)
      (fun _ _ _ _ ↦ Fin.ext) fun k h ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_Ico.mp h).2 hy⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp h⟩, rfl⟩).trans
      (Nat.card_Ico x y)
  by_cases hp : P
  · have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
      (fun c : Fin r ↦ c.val < b ∨ a ≤ c.val)
    rw [show Finset.univ.filter (fun c : Fin r ↦ ¬ (c.val < b ∨ a ≤ c.val)) = Finset.univ.filter
        fun c : Fin r ↦ b ≤ c.val ∧ c.val < a from by ext c; simp,
      card_ico b a ha, Finset.card_univ, Fintype.card_fin] at htot
    simp only [ite_eq_left hp]; have := hP hp; omega
  · simp only [ite_eq_right hp, card_ico a b hb, Nat.cast_sub (hnP hp)]; ring
private lemma sum_fin_succ_sub (g : ℕ → ℤ) :
    ∀ m : ℕ, ∑ k : Fin m, (g (k.val + 1) - g k.val) = g m - g 0
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [sum_fin_succ_sub g m]; ring
private lemma card_insert_pair_zero_eq {r n : ℕ} [NeZero r] (p : CP r n) :
    (Finset.univ.filter fun q : Fin r × Fin (n + 1) ↦
        coloredPairDes (insertColoredPair p (q.1.val : ZMod r) q.2) = coloredPairDes p).card =
      1 + r * coloredPairDes p := by
  suffices hz : ((∑ slot : Fin (n + 1), (Finset.univ.filter fun c : Fin r ↦ coloredPairDes
      (insertColoredPair p (c.val : ZMod r) slot) = coloredPairDes p).card : ℕ) : ℤ) =
      1 + (r : ℤ) * (coloredPairDes p : ℤ) by
    simp only [Finset.card_filter] at hz
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]; exact_mod_cast hz
  have hslot : ∀ slot : Fin (n + 1), ((Finset.univ.filter fun c : Fin r ↦ coloredPairDes
      (insertColoredPair p (c.val : ZMod r) slot) = coloredPairDes p).card : ℤ) =
      (r : ℤ) * (if slotDes p slot then 1 else 0) + (slotUpper p slot : ℤ) -
        (slotLower p slot : ℤ) := fun slot ↦ by
    rw [Finset.filter_congr fun c _ ↦ (coloredPairDes_insert_cases p c slot).2]
    exact card_filter_colored_interval (slotLower p slot) (slotUpper p slot)
      (by dsimp [slotLower]; split_ifs <;> [exact Nat.zero_le _; exact (ZMod.val_lt _).le])
      (by dsimp [slotUpper]; split_ifs <;> [exact Nat.pos_of_ne_zero (NeZero.ne r);
        exact (ZMod.val_lt _).le]) (slotDes p slot) (slot_bounds p slot).1 (slot_bounds p slot).2
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Nat.cast_sum, Fin.sum_univ_one, hslot 0]
    simp [slotDes, slotUpper, slotLower, Nat.le_zero.mp (coloredPairDes_le p)]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    let g : ℕ → ℤ := fun i ↦ if hi : i < m + 1 then ((p.2 ⟨i, hi⟩).val : ℤ) else 0
    have hmid : (∑ k : Fin m, ((r : ℤ) * (if slotDes p k.castSucc.succ then 1 else 0) +
          (slotUpper p k.castSucc.succ : ℤ) - (slotLower p k.castSucc.succ : ℤ))) =
        (r : ℤ) * (∑ k : Fin m, if IsColoredPairDescentAt p k.castSucc then 1 else 0) +
          (g m - g 0) := by
      rw [← sum_fin_succ_sub g m, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 : k.val + 1 < m + 1 := Nat.succ_lt_succ k.isLt
      simp only [slotDes, slotUpper, slotLower, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero,
        ↓reduceDIte, Nat.add_sub_cancel, hk1.ne, g, dite_eq_left hk1,
        dite_eq_left (by omega : k.val < m + 1)]
      rw [show (⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ : Fin (m + 1)) = k.castSucc from rfl]; ring
    rw [Nat.cast_sum]; simp_rw [hslot]
    have hsu0 : slotUpper p 0 = (p.2 ⟨0, Nat.zero_lt_succ m⟩).val := by simp [slotUpper]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, hmid, coloredPairDes_def,
      Finset.card_filter, Nat.cast_sum, Fin.sum_univ_castSucc, hsu0]
    dsimp only [slotDes, slotUpper, slotLower, g]
    simp only [Fin.val_zero, Fin.val_last, ↓reduceDIte, ite_eq_right id, mul_zero, sub_zero,
      Nat.succ_ne_zero, Nat.add_sub_cancel, dite_eq_left (Nat.zero_lt_succ m),
      dite_eq_left (Nat.lt_succ_self m), Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite,
      mul_one, Fin.succ_last, Nat.succ_eq_add_one, Finset.sum_boole]
    rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl]; split_ifs <;> ring
private lemma sum_insertColoredPair_X_pow_coloredPairDes {r n : ℕ} [NeZero r] (p : CP r n) :
    (∑ q : ZMod r × Fin (n + 1),
        (X : ℝ[X]) ^ coloredPairDes (insertColoredPair p q.1 q.2)) =
      C ((1 + r * coloredPairDes p : ℕ) : ℝ) * X ^ coloredPairDes p +
        C ((r * n + r - 1 - r * coloredPairDes p : ℕ) : ℝ) * X ^ (coloredPairDes p + 1) := by
  rw [← Equiv.sum_comp (Equiv.prodCongr (zmodFinEquiv r).symm (Equiv.refl _))]
  let P : Fin r × Fin (n + 1) → Prop :=
    fun q ↦ coloredPairDes (insertColoredPair p (q.1.val : ZMod r) q.2) = coloredPairDes p
  have hS0 : (Finset.univ.filter P).card = 1 + r * coloredPairDes p := card_insert_pair_zero_eq p
  have hS1 : (Finset.univ.filter fun q ↦ ¬ P q).card = r * n + r - 1 - r * coloredPairDes p := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset _)) P
    have hle : 1 + r * coloredPairDes p ≤ r * (n + 1) := by
      have := coloredPairDes_le p; have := Nat.pos_of_ne_zero (NeZero.ne r); nlinarith
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hS0] at htot
    rw [mul_add, mul_one] at htot hle; omega
  change (∑ q : Fin r × Fin (n + 1),
      (X : ℝ[X]) ^ coloredPairDes (insertColoredPair p (q.1.val : ZMod r) q.2)) = _
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset _) P,
    Finset.sum_congr rfl (fun _ hq ↦ congrArg ((X : ℝ[X]) ^ ·) (Finset.mem_filter.mp hq).2),
    Finset.sum_congr rfl (s₂ := Finset.univ.filter fun q ↦ ¬ P q) (fun q hq ↦
      congrArg ((X : ℝ[X]) ^ ·) ((coloredPairDes_insert_cases p q.1 q.2).1.resolve_left
        (Finset.mem_filter.mp hq).2)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hS0, hS1,
    ← C_eq_natCast, ← C_eq_natCast]

/-- Generating polynomial of `coloredPairDes` equals `coloredEulerianPoly r n` (`r ≥ 1`). -/
theorem sum_X_pow_coloredPairDes (r n : ℕ) [NeZero r] :
    (∑ p : Equiv.Perm (Fin n) × (Fin n → ZMod r), (X : ℝ[X]) ^ coloredPairDes p) =
      coloredEulerianPoly r n := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  induction n with
  | zero =>
    have : Unique (CP r 0) := ⟨⟨(1, fun i ↦ i.elim0)⟩, fun ⟨ω, _⟩ ↦
      Prod.ext (Subsingleton.elim ω 1) (funext fun i ↦ i.elim0)⟩
    rw [coloredEulerianPoly_zero, Fintype.sum_unique, Nat.le_zero.mp (coloredPairDes_le _),
      pow_zero]
  | succ n ih =>
    rw [← Equiv.sum_comp (insertColoredPairEquiv r n), Fintype.sum_prod_type]
    simp only [insertColoredPairEquiv_apply, sum_insertColoredPair_X_pow_coloredPairDes]
    rw [coloredEulerianPoly_succ, ← ih, Finset.mul_sum, map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦
      (coloredEulerianPoly_step_monomial hr (coloredPairDes_le p)).symm

/-- Colored Eulerian identity $\sum_{w \in S_{n, r}} X^{\mathrm{des}(w)} = A_{n, r}(X)$
(`r ≥ 1`). -/
theorem sum_X_pow_coloredDesStat (r n : ℕ) [NeZero r] :
    (∑ w : ColoredPerm r n, (X : ℝ[X]) ^ coloredDesStat w) = coloredEulerianPoly r n := by
  simp_rw [coloredDesStat_def]
  rw [Equiv.sum_comp (coloredPermEquiv r n) (fun p ↦ (X : ℝ[X]) ^ coloredPairDes p)]
  exact sum_X_pow_coloredPairDes r n

/-- Expectation of `coloredDesStat` on $S_{n, r}$ (`r ≥ 1`, `n ≥ 1`):
$\frac{n - 1}{2} + \frac{r - 1}{r}$. -/
theorem mean_coloredDesStat {r n : ℕ} [NeZero r] (hn : 1 ≤ n) :
    ∫ w : ColoredPerm r n, (coloredDesStat w : ℝ) ∂(uniformTypeMeasure (ColoredPerm r n)) =
      ((n - 1 : ℕ) : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) / (r : ℝ) := by
  rw [uniformTypeMeasure_def, integral_uniformFinsetMeasure_eq_polyMean Finset.univ
      (sum_X_pow_coloredDesStat r n),
    polyMean_coloredEulerianPoly (Nat.pos_of_ne_zero (NeZero.ne r)) hn]

/-- Variance of `coloredDesStat` on $S_{n, r}$ (`r ≥ 1`, `n ≥ 2`): $\frac{n + 1}{12}$. -/
theorem variance_coloredDesStat {r n : ℕ} [NeZero r] (hn : 2 ≤ n) :
    variance (fun w : ColoredPerm r n ↦ (coloredDesStat w : ℝ))
        (uniformTypeMeasure (ColoredPerm r n)) = ((n : ℝ) + 1) / 12 := by
  rw [uniformTypeMeasure_def, variance_uniformFinsetMeasure_eq_polyVariance Finset.univ_nonempty
      (sum_X_pow_coloredDesStat r n),
    polyVariance_coloredEulerianPoly (Nat.pos_of_ne_zero (NeZero.ne r)) hn]

/-- Variance of `coloredDesStat` on $S_{1, r}$ (`r ≥ 1`): $\frac{r - 1}{r^2}$. -/
theorem variance_coloredDesStat_one {r : ℕ} [NeZero r] :
    variance (fun w : ColoredPerm r 1 ↦ (coloredDesStat w : ℝ))
        (uniformTypeMeasure (ColoredPerm r 1)) = ((r - 1 : ℕ) : ℝ) / (r : ℝ) ^ 2 := by
  rw [uniformTypeMeasure_def, variance_uniformFinsetMeasure_eq_polyVariance Finset.univ_nonempty
      (sum_X_pow_coloredDesStat r 1),
    polyVariance_coloredEulerianPoly_one (Nat.pos_of_ne_zero (NeZero.ne r))]

/-- Asymptotic normality of `coloredDesStat` on $S_{n, r}$ (`r ≥ 1`, `[CM2012]`). -/
theorem tendstoInDistribution_coloredDesStat (r : ℕ) [NeZero r] :
    TendstoInDistribution
      (fun (n : ℕ) (w : ColoredPerm r n) ↦
        ((coloredDesStat w : ℝ) - (((n - 1 : ℕ) : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) / (r : ℝ))) /
          √(((n : ℝ) + 1) / 12))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTypeMeasure (ColoredPerm r n)) (gaussianReal 0 1) := by
  simpa only [← uniformTypeMeasure_def] using
    tendstoInDistribution_of_sum_pow_eq_coloredEulerianPoly (Nat.pos_of_ne_zero (NeZero.ne r))
      (Ω := ColoredPerm r) (S := fun _ ↦ Finset.univ) (fun _ ↦ Finset.univ_nonempty)
      (g := fun _ ↦ coloredDesStat) (Eventually.of_forall fun n ↦ sum_X_pow_coloredDesStat r n)
      (μ := fun n ↦ ((n - 1 : ℕ) : ℝ) / 2 + ((r - 1 : ℕ) : ℝ) / (r : ℝ))
      (Eventually.of_forall fun _ ↦ rfl) (σ := fun n ↦ √(((n : ℝ) + 1) / 12))
      (Eventually.of_forall fun _ ↦ rfl)

/-- Standardized CLT for `coloredDesStat` on $S_{n, r}$ (`r ≥ 1`) under `uniformTypeMeasure`. -/
theorem tendstoInDistribution_coloredDesStat_standardized (r : ℕ) [NeZero r] :
    TendstoInDistribution
      (fun (n : ℕ) (w : ColoredPerm r n) ↦
        ((coloredDesStat w : ℝ) -
          ∫ v : ColoredPerm r n, (coloredDesStat v : ℝ) ∂(uniformTypeMeasure (ColoredPerm r n))) /
          √(variance (fun v : ColoredPerm r n ↦ (coloredDesStat v : ℝ))
            (uniformTypeMeasure (ColoredPerm r n))))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTypeMeasure (ColoredPerm r n)) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_eventually_eq (tendstoInDistribution_coloredDesStat r)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn w
  rw [mean_coloredDesStat (by omega : 1 ≤ n), variance_coloredDesStat hn]

end ColoredInsertionAndEulerian

/-! ### Colored Carlitz Bijection and Flag Major Index CLT (`r ≥ 1`) -/

section ColoredCarlitzAndFmajCLT

/-- Colored major index $\mathrm{maj}(\omega, \tau)$ on `Equiv.Perm (Fin n) × (Fin n → ZMod r)`
(`main.tex:1264`). -/
def coloredPairMaj {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) : ℕ :=
  ∑ k : Fin (n - 1), if IsColoredPairDescentAt p ⟨k.val, by omega⟩ then k.val + 1 else 0
lemma coloredPairMaj_def {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) :
    coloredPairMaj p = ∑ k : Fin (n - 1),
      if IsColoredPairDescentAt p ⟨k.val, by omega⟩ then k.val + 1 else 0 := by rfl

/-- Decomposition `coloredPairFmaj p = r * coloredPairMaj p + ∑ i : Fin n, (p.2 i).val`. -/
theorem coloredPairFmaj_eq {r n : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) :
    coloredPairFmaj p = r * coloredPairMaj p + ∑ i : Fin n, (p.2 i).val := by
  rw [coloredPairFmaj_def, coloredPairMaj_def]

private def desN {r n : ℕ} (p : CP r n) : Finset ℕ := (Finset.range (n - 1)).filter
  fun k ↦ if hk : k < n then IsColoredPairDescentAt p ⟨k, hk⟩ else False
private lemma mem_desN_iff {r n : ℕ} (p : CP r n) (k : ℕ) :
    k ∈ desN p ↔ k < n - 1 ∧ desInd p k = 1 := by
  simp only [desN, Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hk ↦
    by rw [dite_eq_left (by omega : k < n), desInd_eq_one_iff p (by omega)]
private lemma ite_mem_desN_eq {r n : ℕ} (p : CP r n) {m : ℕ} (hm : m < n - 1) :
    (if m ∈ desN p then m + 1 else 0) = desInd p m * (m + 1) := by
  have := desInd_le_one p m; by_cases h : m ∈ desN p
  · simp [h, ((mem_desN_iff p m).mp h).2]
  · have := (mem_desN_iff p m).not.mp h; simp [h, show desInd p m = 0 by omega]
private lemma card_filter_desN_Ico {r n : ℕ} (p : CP r n) {a b : ℕ} (hb : b ≤ n - 1) :
    ((Finset.Ico a b).filter (· ∈ desN p)).card = ∑ k ∈ Finset.Ico a b, desInd p k := by
  rw [Finset.card_filter]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkb : k < n - 1 := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hb
  have := desInd_le_one p k; by_cases hmem : k ∈ desN p
  · simp [hmem, ((mem_desN_iff p k).mp hmem).2]
  · have := (mem_desN_iff p k).not.mp hmem; rw [ite_eq_right hmem]; omega
private lemma card_desN_eq {r n : ℕ} (p : CP r n) :
    (desN p).card = ∑ k ∈ Finset.range (n - 1), desInd p k := by
  rw [← Nat.Ico_zero_eq_range, ← card_filter_desN_Ico p le_rfl]
  congr 1; ext k; exact (Finset.mem_filter.trans (and_iff_right_of_imp fun hk ↦
    Finset.mem_Ico.mpr ⟨Nat.zero_le _, ((mem_desN_iff p k).mp hk).1⟩)).symm
private lemma coloredPairMaj_eq_sum_desInd {r n : ℕ} (p : CP r n) :
    coloredPairMaj p = ∑ k ∈ Finset.range (n - 1), desInd p k * (k + 1) := by
  rw [coloredPairMaj_def, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [desInd_of_lt p (by omega)]; split_ifs <;> ring
private lemma sum_Ico_desInd_shift {r n : ℕ} (p : CP r n) (c : ZMod r) (slot : Fin (n + 1))
    {a b : ℕ} (ha : slot.val ≤ a) (hb : b ≤ n - 1) :
    ∑ j ∈ Finset.Ico a b, desInd (insertColoredPair p c slot) (j + 1) * (j + 2) =
      (∑ j ∈ Finset.Ico a b, desInd p j * (j + 1)) +
        ((Finset.Ico a b).filter (· ∈ desN p)).card := by
  rw [Finset.sum_congr rfl (fun j _ ↦ show desInd _ (j + 1) * (j + 2) =
        desInd _ (j + 1) * (j + 1) + desInd _ (j + 1) * 1 by ring), Finset.sum_add_distrib,
    sum_Ico_desInd_insert_ge p c slot (· + 1) ha (hb.trans (Nat.sub_le n 1)),
    sum_Ico_desInd_insert_ge p c slot (fun _ ↦ 1) ha (hb.trans (Nat.sub_le n 1))]
  simp_rw [mul_one, card_filter_desN_Ico p hb]

/-- Nonnegative major-index increment $\Delta\mathrm{maj}(p, c, \mathrm{slot})$ produced by
`insertColoredPair p (c.val : ZMod r) slot`. -/
def deltaColoredMaj (r : ℕ) {n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (c : Fin r) (slot : Fin (n + 1)) : ℕ :=
  let desSet : Finset ℕ := (Finset.range (n - 1)).filter fun k ↦
    if hk : k < n then IsColoredPairDescentAt p ⟨k, hk⟩ else False
  if hn : n = 0 then 0
  else if hs0 : slot.val = 0 then
    (if (p.2 ⟨0, Nat.pos_of_ne_zero hn⟩).val ≤ c.val then 1 else 0) + desSet.card
  else if hsn : slot.val = n then
    if c.val < (p.2 ⟨n - 1, by omega⟩).val then n else 0
  else
    let m := slot.val - 1
    (if c.val < (p.2 ⟨m, by omega⟩).val then m + 1 else 0) +
      (if (p.2 ⟨m + 1, by have := slot.isLt; omega⟩).val ≤ c.val then m + 2 else 0) +
      ((Finset.Ico (m + 1) (n - 1)).filter (· ∈ desSet)).card -
      (if m ∈ desSet then m + 1 else 0)

private lemma coloredPairMaj_insertColoredPair (r : ℕ) {n : ℕ} [NeZero r]
    (p : CP r n) (c : Fin r) (slot : Fin (n + 1)) :
    coloredPairMaj (insertColoredPair p (c.val : ZMod r) slot) =
      coloredPairMaj p + deltaColoredMaj r p c slot := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [coloredPairMaj_def, deltaColoredMaj]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0; let q := insertColoredPair p (c.val : ZMod r) slot
    by_cases hs0 : slot.val = 0
    · obtain rfl : slot = 0 := Fin.ext hs0
      have h0 := desInd_insert_slot p c 0
      simp only [slotUpper, Fin.val_zero, hn0.symm, ↓reduceDIte] at h0
      have hsh := sum_Ico_desInd_shift p (c.val : ZMod r) 0 le_rfl le_rfl
      rw [Fin.val_zero, card_filter_desN_Ico p le_rfl, Nat.Ico_zero_eq_range,
        ← card_desN_eq p] at hsh
      rw [coloredPairMaj_eq_sum_desInd q, coloredPairMaj_eq_sum_desInd p, Nat.add_sub_cancel,
        show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega,
        Finset.sum_range_succ', h0, zero_add, mul_one, hsh]
      dsimp only [deltaColoredMaj]; rw [dite_eq_right hn0, dite_eq_left hs0, ← desN]; omega
    · by_cases hsn : slot.val = n
      · obtain rfl : slot = Fin.last n := Fin.ext hsn
        have hd := desInd_insert_slot_pred p c (slot := Fin.last n)
          (by rw [Fin.val_last]; exact hn0)
        simp only [Fin.val_last, slotLower, hn0, ↓reduceDIte] at hd
        rw [coloredPairMaj_eq_sum_desInd q, coloredPairMaj_eq_sum_desInd p, Nat.add_sub_cancel,
          show Finset.range n = Finset.range ((n - 1) + 1) by congr 1; omega,
          Finset.sum_range_succ, sum_range_desInd_insert_lt p (c.val : ZMod r) (Fin.last n)
            (· + 1) (m := n - 1) (by rw [Fin.val_last]; omega), hd, ite_mul, one_mul, zero_mul,
          show n - 1 + 1 = n by omega]
        dsimp only [deltaColoredMaj]; rw [dite_eq_right hn0, dite_eq_right hs0, dite_eq_left hsn]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs0; rw [Nat.succ_eq_add_one] at hm
        have hm_lt : m < n := by have := slot.isLt; omega
        have hm1 : m + 1 < n := by have := slot.isLt; omega
        have hqm := desInd_insert_slot_pred p c hs0
        simp only [hm, Nat.add_sub_cancel, slotLower, Nat.succ_ne_zero, ↓reduceDIte] at hqm
        have hqm1 := desInd_insert_slot p c slot
        simp only [hm, slotUpper, hm1.ne, ↓reduceDIte] at hqm1
        rw [coloredPairMaj_eq_sum_desInd q, coloredPairMaj_eq_sum_desInd p, Nat.add_sub_cancel,
          ← Finset.sum_range_add_sum_Ico (fun i ↦ desInd q i * (i + 1)) (by omega : m + 2 ≤ n),
          Finset.sum_range_succ, Finset.sum_range_succ,
          ← Finset.sum_range_add_sum_Ico (fun j ↦ desInd p j * (j + 1))
            (by omega : m + 1 ≤ n - 1), Finset.sum_range_succ,
          sum_range_desInd_insert_lt p (c.val : ZMod r) slot (· + 1) (m := m) (by omega),
          show Finset.Ico (m + 2) n = Finset.Ico ((m + 1) + 1) ((n - 1) + 1) by congr 1; omega,
          ← Finset.sum_Ico_add', sum_Ico_desInd_shift p (c.val : ZMod r) slot (a := m + 1)
            (by omega) le_rfl, hqm, hqm1, ite_mul, ite_mul, one_mul, zero_mul, one_mul, zero_mul]
        dsimp only [deltaColoredMaj]
        rw [dite_eq_right hn0, dite_eq_right hs0, dite_eq_right hsn, ← desN]
        simp only [hm, Nat.add_sub_cancel, ite_mem_desN_eq p (by omega : m < n - 1)]
        have := desInd_le_one p m; by_cases h1 : desInd p m = 1
        · have := val_le_of_isColoredPairDescentAt (a := ⟨m, hm_lt⟩) (b := ⟨m + 1, hm1⟩) rfl
            ((desInd_eq_one_iff p hm_lt).mp h1); rw [h1, one_mul]; split_ifs <;> omega
        · rw [show desInd p m = 0 by omega, zero_mul]; split_ifs <;> omega

/-- Exact flag-major-index increment identity under `insertColoredPair`:
$\mathrm{fmaj}(\mathrm{insertColoredPair}(p, c, \mathrm{slot})) = \mathrm{fmaj}(p) +
r \cdot \Delta\mathrm{maj}(p, c, \mathrm{slot}) + c$. -/
theorem coloredPairFmaj_insertColoredPair (r : ℕ) {n : ℕ} [NeZero r]
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (c : Fin r) (slot : Fin (n + 1)) :
    coloredPairFmaj (insertColoredPair p (c.val : ZMod r) slot) =
      coloredPairFmaj p + r * deltaColoredMaj r p c slot + c.val := by
  have hcol : (∑ i : Fin (n + 1), ((insertColoredPair p (c.val : ZMod r) slot).2 i).val) =
      (∑ i : Fin n, (p.2 i).val) + c.val := by
    rw [Fin.sum_univ_succAbove _ slot, insertColoredPair_snd_same, ZMod.val_natCast_of_lt c.isLt]
    simp_rw [insertColoredPair_snd_succAbove]; omega
  rw [coloredPairFmaj_eq, coloredPairFmaj_eq, coloredPairMaj_insertColoredPair, hcol]; ring

private lemma val_le_of_forall_desInd {r n : ℕ} {p : CP r n} {a b : ℕ} (hab : a ≤ b)
    (hb : b < n) :
    ((∀ k ∈ Finset.Ico a b, desInd p k = 1) → (p.2 ⟨b, hb⟩).val ≤ (p.2 ⟨a, by omega⟩).val) ∧
      ((∀ k ∈ Finset.Ico a b, desInd p k = 0) →
        (p.2 ⟨a, by omega⟩).val ≤ (p.2 ⟨b, hb⟩).val) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; induction d with
  | zero => exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  | succ d ih =>
    have had : a + d < n := by omega
    have hm : a + d ∈ Finset.Ico a (a + (d + 1)) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact ⟨fun h ↦ (val_le_of_isColoredPairDescentAt (b := ⟨a + (d + 1), hb⟩) (by dsimp; omega)
        ((desInd_eq_one_iff p had).mp (h _ hm))).trans ((ih (by omega) had).1 fun _ hk ↦
        h _ (Finset.Ico_subset_Ico_right (Nat.le_succ _) hk)),
      fun h ↦ ((ih (by omega) had).2 fun _ hk ↦
        h _ (Finset.Ico_subset_Ico_right (Nat.le_succ _) hk)).trans
        (val_le_of_not_isColoredPairDescentAt (b := ⟨a + (d + 1), hb⟩) (by dsimp; omega)
          ((desInd_eq_zero_iff p had).mp (h _ hm)))⟩
private lemma sum_Ico_desInd_le {r n : ℕ} (p : CP r n) (a b : ℕ) :
    ∑ k ∈ Finset.Ico a b, desInd p k ≤ b - a :=
  (Finset.sum_le_card_nsmul _ _ 1 fun k _ ↦ desInd_le_one p k).trans (by simp)
private lemma sum_Ico_desInd_split {r n : ℕ} (p : CP r n) {a m b : ℕ} (ham : a ≤ m)
    (hmb : m < b) : ∑ k ∈ Finset.Ico a b, desInd p k = (∑ k ∈ Finset.Ico a m, desInd p k) +
      desInd p m + ∑ k ∈ Finset.Ico (m + 1) b, desInd p k := by
  rw [← Finset.sum_Ico_consecutive _ ham hmb.le, Finset.sum_eq_sum_Ico_succ_bot hmb]; ring
private def colorInd {r n : ℕ} (p : CP r n) (c : Fin r) (s : ℕ) : ℕ :=
  if h : s < n then (if (p.2 ⟨s, h⟩).val ≤ c.val then 1 else 0) else 0
private lemma colorInd_le_one {r n : ℕ} (p : CP r n) (c : Fin r) (s : ℕ) :
    colorInd p c s ≤ 1 := by dsimp [colorInd]; split_ifs <;> omega
private lemma pos_colorInd_add_sum_Ico {r n : ℕ} {p : CP r n} {c : Fin r} {a b : ℕ}
    (hab : a ≤ b) (hb : b < n) (hb_le : (p.2 ⟨b, hb⟩).val ≤ c.val) :
    0 < colorInd p c a + ∑ k ∈ Finset.Ico a b, desInd p k := by
  rw [colorInd, dite_eq_left (by omega : a < n)]; split_ifs <;> [omega; by_contra! h0]
  have := (val_le_of_forall_desInd (p := p) hab hb).2 fun k hk ↦ by
    have := Finset.single_le_sum (f := desInd p) (fun _ _ ↦ Nat.zero_le _) hk; omega
  omega
private lemma colorInd_add_sum_Ico_lt {r n : ℕ} {p : CP r n} {c : Fin r} {a b : ℕ}
    (hab : a ≤ b) (hb : b < n) (hb_gt : c.val < (p.2 ⟨b, hb⟩).val) :
    colorInd p c a + ∑ k ∈ Finset.Ico a b, desInd p k < (b - a) + 1 := by
  rw [colorInd, dite_eq_left (by omega : a < n)]; split_ifs
  · suffices ∑ k ∈ Finset.Ico a b, desInd p k < b - a by omega
    by_contra! hge; have := (val_le_of_forall_desInd (p := p) hab hb).1 fun k hk ↦ by
      obtain ⟨hak, hkb⟩ := Finset.mem_Ico.mp hk; have := sum_Ico_desInd_split p hak hkb
      have := sum_Ico_desInd_le p a k; have := sum_Ico_desInd_le p (k + 1) b
      have := desInd_le_one p k; omega
    omega
  · rw [zero_add]; exact Nat.lt_succ_of_le (sum_Ico_desInd_le p a b)
private def hiDes {r n : ℕ} (p : CP r n) (s : ℕ) : ℕ := ∑ k ∈ Finset.Ico s (n - 1), desInd p k
private def isSmallSlot {r n : ℕ} (_hn : 1 ≤ n) (p : CP r n) (c : Fin r) (s : Fin (n + 1)) :
    Prop :=
  if _ : s.val = 0 then True
  else if hsn : s.val < n then
    let a := (p.2 ⟨s.val - 1, by omega⟩).val; let b := (p.2 ⟨s.val, hsn⟩).val
    if desInd p (s.val - 1) = 1 then (a ≤ c.val ↔ b ≤ c.val) else a ≤ c.val ∧ c.val < b
  else (p.2 ⟨n - 1, by omega⟩).val ≤ c.val
private instance instDecidableIsSmallSlot {r n : ℕ} (hn : 1 ≤ n) (p : CP r n) (c : Fin r)
    (s : Fin (n + 1)) : Decidable (isSmallSlot hn p c s) := by dsimp [isSmallSlot]; infer_instance

private lemma delta_eq_branch {r n : ℕ} (hn : 1 ≤ n) (p : CP r n) (c : Fin r)
    (s : Fin (n + 1)) : deltaColoredMaj r p c s =
      (if isSmallSlot hn p c s then 0 else s.val) + colorInd p c s.val + hiDes p s.val := by
  have hn0 : n ≠ 0 := by omega
  by_cases hs0 : s.val = 0
  · rw [ite_eq_left (by simp [isSmallSlot, hs0] : isSmallSlot hn p c s), zero_add]
    dsimp only [deltaColoredMaj]; rw [dite_eq_right hn0, dite_eq_left hs0, hs0, colorInd,
      dite_eq_left (by omega : 0 < n), ← desN, card_desN_eq, ← Nat.Ico_zero_eq_range]; rfl
  · by_cases hsn : s.val = n
    · simp only [isSmallSlot, hsn, hn0, lt_self_iff_false, ↓reduceDIte]
      rw [show colorInd p c n = 0 by simp [colorInd], show hiDes p n = 0 by simp [hiDes]]
      dsimp only [deltaColoredMaj]; rw [dite_eq_right hn0, dite_eq_right hs0, dite_eq_left hsn]
      split_ifs <;> omega
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hs0; rw [Nat.succ_eq_add_one] at hm
      have hm1 : m + 1 < n := by have := s.isLt; omega
      have hm_lt : m < n := by omega
      simp only [isSmallSlot, hm, Nat.add_sub_cancel, Nat.succ_ne_zero, hm1, ↓reduceDIte]
      dsimp only [deltaColoredMaj]; rw [dite_eq_right hn0, dite_eq_right hs0, dite_eq_right hsn,
        ← desN]
      simp only [hm, Nat.add_sub_cancel, colorInd, dite_eq_left hm1, hiDes,
        card_filter_desN_Ico p le_rfl, ite_mem_desN_eq p (by omega : m < n - 1)]
      have := desInd_le_one p m; by_cases h1 : desInd p m = 1
      · have := val_le_of_isColoredPairDescentAt (a := ⟨m, hm_lt⟩) (b := ⟨m + 1, hm1⟩) rfl
          ((desInd_eq_one_iff p hm_lt).mp h1)
        simp only [h1, ↓reduceIte, one_mul]; split_ifs <;> omega
      · have h0 : desInd p m = 0 := by omega
        have := val_le_of_not_isColoredPairDescentAt (a := ⟨m, hm_lt⟩) (b := ⟨m + 1, hm1⟩) rfl
          ((desInd_eq_zero_iff p hm_lt).mp h0)
        simp only [h0, zero_ne_one, ↓reduceIte, zero_mul]; split_ifs <;> omega

private lemma delta_small_lt_of_lt {r n : ℕ} (hn : 1 ≤ n) (p : CP r n) (c : Fin r)
    {s₁ s₂ : Fin (n + 1)} (hs1 : isSmallSlot hn p c s₁) (hs2 : isSmallSlot hn p c s₂)
    (hlt : s₁ < s₂) : deltaColoredMaj r p c s₂ < deltaColoredMaj r p c s₁ := by
  have hs20 : s₂.val ≠ 0 := by omega
  rw [delta_eq_branch hn p c s₁, delta_eq_branch hn p c s₂, ite_eq_left hs1,
    ite_eq_left hs2, zero_add, zero_add]
  by_cases hs2n : s₂.val = n
  · rw [show hiDes p s₂.val = 0 by simp [hiDes, hs2n],
      show colorInd p c s₂.val = 0 by rw [colorInd, dite_eq_right (by omega)], add_zero]
    exact pos_colorInd_add_sum_Ico (by omega : s₁.val ≤ n - 1) (by omega)
      (by simpa [isSmallSlot, hs2n, show n ≠ 0 by omega] using hs2)
  · have hs2_lt : s₂.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ s₂.isLt) hs2n
    simp only [hiDes]
    rw [sum_Ico_desInd_split p (a := s₁.val) (m := s₂.val - 1) (b := n - 1)
        (by omega) (by omega), Nat.sub_add_cancel (by omega),
      show colorInd p c s₂.val = if (p.2 ⟨s₂.val, hs2_lt⟩).val ≤ c.val then 1 else 0 from by
        rw [colorInd, dite_eq_left hs2_lt]]
    simp only [isSmallSlot, hs20, hs2_lt, ↓reduceDIte] at hs2
    have := desInd_le_one p (s₂.val - 1); by_cases h1 : desInd p (s₂.val - 1) = 1
    · simp only [h1, ↓reduceIte] at hs2 ⊢; split_ifs with hb
      · have := pos_colorInd_add_sum_Ico (by omega : s₁.val ≤ s₂.val - 1) (by omega)
          (hs2.mpr hb); omega
      · omega
    · have h0 : desInd p (s₂.val - 1) = 0 := by omega
      simp only [h0, zero_ne_one, ↓reduceIte] at hs2 ⊢
      have := pos_colorInd_add_sum_Ico (by omega : s₁.val ≤ s₂.val - 1) (by omega) hs2.1
      rw [ite_eq_right (not_le.mpr hs2.2)]; omega

private lemma delta_lt_large_of_lt {r n : ℕ} (hn : 1 ≤ n) (p : CP r n) (c : Fin r)
    {u l : Fin (n + 1)} (hu : u.val = 0 ∨ ¬ isSmallSlot hn p c u)
    (hl : ¬ isSmallSlot hn p c l) (hlt : u < l) :
    deltaColoredMaj r p c u < deltaColoredMaj r p c l := by
  have hl0 : l.val ≠ 0 := fun h ↦ hl (by simp [isSmallSlot, h])
  rw [delta_eq_branch hn p c u, delta_eq_branch hn p c l,
    show (if isSmallSlot hn p c u then 0 else u.val) = u.val from
      hu.elim (fun h ↦ by simp [isSmallSlot, h]) (fun h ↦ ite_eq_right h), ite_eq_right hl]
  by_cases hln : l.val = n
  · have hc : c.val < (p.2 ⟨n - 1, by omega⟩).val := by
      simpa [isSmallSlot, hln, show n ≠ 0 by omega] using hl
    have := colorInd_add_sum_Ico_lt (by omega : u.val ≤ n - 1) (by omega) hc
    simp only [hiDes] at this ⊢
    rw [show colorInd p c l.val = 0 by rw [colorInd, dite_eq_right (by omega)], hln]; omega
  · have hll : l.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ l.isLt) hln
    simp only [hiDes]
    rw [sum_Ico_desInd_split p (a := u.val) (m := l.val - 1) (b := n - 1)
        (by omega) (by omega), Nat.sub_add_cancel (by omega),
      show colorInd p c l.val = if (p.2 ⟨l.val, hll⟩).val ≤ c.val then 1 else 0 from by
        rw [colorInd, dite_eq_left hll]]
    simp only [isSmallSlot, hl0, hll, ↓reduceDIte] at hl
    have := desInd_le_one p (l.val - 1); by_cases hm1 : desInd p (l.val - 1) = 1
    · have hba := val_le_of_isColoredPairDescentAt (a := ⟨l.val - 1, by omega⟩)
        (b := ⟨l.val, hll⟩) (by dsimp; omega) ((desInd_eq_one_iff p (by omega)).mp hm1)
      simp only [hm1, ↓reduceIte] at hl ⊢; split_ifs with hcl
      · have hca : c.val < (p.2 ⟨l.val - 1, by omega⟩).val := by
          by_contra! ha; exact hl (iff_of_true ha hcl)
        have := colorInd_add_sum_Ico_lt (by omega : u.val ≤ l.val - 1) (by omega) hca; omega
      · exfalso; exact hl (iff_of_false (fun ha ↦ hcl (hba.trans ha)) hcl)
    · have hm0 : desInd p (l.val - 1) = 0 := by omega
      simp only [hm0, zero_ne_one, ↓reduceIte] at hl ⊢; split_ifs with hcl
      · have := colorInd_le_one p c u.val; have := sum_Ico_desInd_le p u.val (l.val - 1); omega
      · have hc : c.val < (p.2 ⟨l.val - 1, by omega⟩).val := by
          have : c.val < (p.2 ⟨l.val, hll⟩).val := Nat.lt_of_not_le hcl; omega
        have := colorInd_add_sum_Ico_lt (by omega : u.val ≤ l.val - 1) (by omega) hc; omega

/-- Upper bound `deltaColoredMaj r p c slot ≤ n`. -/
theorem deltaColoredMaj_le (r : ℕ) {n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (c : Fin r) (slot : Fin (n + 1)) :
    deltaColoredMaj r p c slot ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [deltaColoredMaj]
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have h0 : deltaColoredMaj r p c 0 ≤ n := by
      rw [delta_eq_branch hn p c 0, ite_eq_left (by simp [isSmallSlot] : isSmallSlot hn p c 0)]
      have := colorInd_le_one p c 0; have := sum_Ico_desInd_le p 0 (n - 1)
      simp only [Fin.val_zero, zero_add, hiDes]; omega
    by_cases hs : isSmallSlot hn p c slot
    · exact if hsz : slot = 0 then hsz ▸ h0 else (delta_small_lt_of_lt hn p c
        (by simp [isSmallSlot]) hs (Fin.pos_of_ne_zero hsz)).le.trans h0
    · rw [delta_eq_branch hn p c slot, ite_eq_right hs]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ slot.isLt) with hsn | _
      · rw [colorInd, dite_eq_right (by omega), hiDes, hsn]; simp
      · have := colorInd_le_one p c slot.val; have := sum_Ico_desInd_le p slot.val (n - 1)
        dsimp only [hiDes]; omega

/-- For fixed `p` and `c : Fin r`, `slot ↦ deltaColoredMaj r p c slot` is injective on
`Fin (n + 1)`. -/
theorem deltaColoredMaj_injective (r : ℕ) {n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (c : Fin r) :
    Function.Injective (deltaColoredMaj r p c) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact fun _ _ _ ↦ Fin.ext (by omega)
  · have hn : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hsm0 : isSmallSlot hn p c 0 := by simp [isSmallSlot]
    have hle0 : ∀ s, isSmallSlot hn p c s → deltaColoredMaj r p c s ≤ deltaColoredMaj r p c 0 :=
      fun s hs ↦ if h0 : s = 0 then h0 ▸ le_rfl else
        (delta_small_lt_of_lt hn p c hsm0 hs (Fin.pos_of_ne_zero h0)).le
    have hlt0 : ∀ s, ¬ isSmallSlot hn p c s → deltaColoredMaj r p c 0 < deltaColoredMaj r p c s :=
      fun s hs ↦ delta_lt_large_of_lt hn p c (Or.inl rfl) hs
        (Fin.pos_of_ne_zero fun h ↦ hs (h ▸ hsm0))
    have hlt_ne : ∀ {s₁ s₂ : Fin (n + 1)}, s₁ < s₂ →
        deltaColoredMaj r p c s₁ ≠ deltaColoredMaj r p c s₂ := fun {s₁ s₂} hlt ↦ by
      by_cases h1 : isSmallSlot hn p c s₁ <;> by_cases h2 : isSmallSlot hn p c s₂
      exacts [(delta_small_lt_of_lt hn p c h1 h2 hlt).ne',
        ((hle0 s₁ h1).trans_lt (hlt0 s₂ h2)).ne, ((hle0 s₂ h2).trans_lt (hlt0 s₁ h1)).ne',
        (delta_lt_large_of_lt hn p c (Or.inr h1) h2 hlt).ne]
    intro s₁ s₂ heq; rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    exacts [absurd heq (hlt_ne hlt), rfl, absurd heq.symm (hlt_ne hgt)]

/-- Fiberwise colored Carlitz code `Fin r × Fin (n + 1) ≃ Fin (r * (n + 1))` for fixed `p`. -/
noncomputable def coloredCarlitzStepEquiv {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) : Fin r × Fin (n + 1) ≃ Fin (r * (n + 1)) := by
  refine Equiv.ofBijective (fun q ↦ ⟨r * deltaColoredMaj r p q.1 q.2 + q.1.val, by
      have hle := deltaColoredMaj_le r p q.1 q.2; nlinarith [q.1.isLt]⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩)
  rintro ⟨c₁, s₁⟩ ⟨c₂, s₂⟩ heq; have hv := congrArg Fin.val heq; dsimp only at hv
  have hd : deltaColoredMaj r p c₁ s₁ = deltaColoredMaj r p c₂ s₂ := by
    rcases lt_trichotomy (deltaColoredMaj r p c₁ s₁) (deltaColoredMaj r p c₂ s₂) with
      _ | h | _ <;> first | exact h | (exfalso; nlinarith [c₁.isLt, c₂.isLt])
  obtain rfl : c₁ = c₂ := Fin.ext (by nlinarith)
  exact Prod.ext rfl (deltaColoredMaj_injective r p c₁ hd)
@[simp] lemma val_coloredCarlitzStepEquiv {r n : ℕ}
    (p : Equiv.Perm (Fin n) × (Fin n → ZMod r)) (q : Fin r × Fin (n + 1)) :
    (coloredCarlitzStepEquiv p q).val = r * deltaColoredMaj r p q.1 q.2 + q.1.val := by rfl

private noncomputable def coloredCarlitzRecStep (r n : ℕ) [NeZero r] :
    CP r (n + 1) ≃ CP r n × Fin (r * (n + 1)) :=
  (insertColoredPairEquiv r n).symm.trans
    ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (zmodFinEquiv r) (Equiv.refl _))).trans
      ⟨fun q ↦ (q.1, coloredCarlitzStepEquiv q.1 q.2),
       fun q ↦ (q.1, (coloredCarlitzStepEquiv q.1).symm q.2),
       fun q ↦ Prod.ext rfl ((coloredCarlitzStepEquiv q.1).symm_apply_apply q.2),
       fun q ↦ Prod.ext rfl ((coloredCarlitzStepEquiv q.1).apply_symm_apply q.2)⟩)
private lemma coloredPairFmaj_coloredCarlitzRecStep_symm {r n : ℕ} [NeZero r]
    (q : CP r n × Fin (r * (n + 1))) :
    coloredPairFmaj ((coloredCarlitzRecStep r n).symm q) = coloredPairFmaj q.1 + q.2.val := by
  let cs := (coloredCarlitzStepEquiv q.1).symm q.2; have hv := val_coloredCarlitzStepEquiv q.1 cs
  rw [(coloredCarlitzStepEquiv q.1).apply_symm_apply q.2] at hv
  change coloredPairFmaj (insertColoredPair q.1 (cs.1.val : ZMod r) cs.2) = _
  rw [coloredPairFmaj_insertColoredPair, add_assoc, ← hv]

/-- Elementary colored Carlitz bijection on coordinate pairs:
`(Equiv.Perm (Fin n) × (Fin n → ZMod r)) ≃ ∀ k : Fin n, Fin (r * (k.val + 1))`. -/
noncomputable def coloredCarlitzPairEquiv (r : ℕ) [NeZero r] :
    (n : ℕ) → (Equiv.Perm (Fin n) × (Fin n → ZMod r)) ≃ (∀ k : Fin n, Fin (r * (k.val + 1)))
  | 0 => ⟨fun _ k ↦ k.elim0, fun _ ↦ (1, fun k ↦ k.elim0),
      fun _ ↦ Prod.ext (Subsingleton.elim _ _) (funext fun k ↦ k.elim0),
      fun _ ↦ funext fun k ↦ k.elim0⟩
  | n + 1 => (coloredCarlitzRecStep r n).trans ((Equiv.prodCongr (coloredCarlitzPairEquiv r n)
      (Equiv.refl _)).trans ((Equiv.prodComm _ _).trans
      (Fin.snocEquiv (fun k : Fin (n + 1) ↦ Fin (r * (k.val + 1))))))
private lemma coloredPairFmaj_eq_sum_coloredCarlitzPairEquiv {r n : ℕ} [NeZero r] (p : CP r n) :
    coloredPairFmaj p = ∑ k : Fin n, ((coloredCarlitzPairEquiv r n p) k).val := by
  induction n with
  | zero => simp [coloredPairFmaj_def]
  | succ n ih =>
    obtain ⟨⟨p₀, u_last⟩, rfl⟩ := (coloredCarlitzRecStep r n).symm.surjective p
    rw [coloredPairFmaj_coloredCarlitzRecStep_symm, ih p₀, Fin.sum_univ_castSucc]
    simp [coloredCarlitzPairEquiv]

/-- Elementary colored Carlitz bijection `ColoredPerm r n ≃ ∀ k : Fin n, Fin (r * (k.val + 1))`
for `r ≥ 1`, transporting `coloredFmajStat` to $\sum_{k < n} u_k$. -/
noncomputable def coloredCarlitzEquiv (r n : ℕ) [NeZero r] :
    ColoredPerm r n ≃ (∀ k : Fin n, Fin (r * (k.val + 1))) :=
  (coloredPermEquiv r n).trans (coloredCarlitzPairEquiv r n)
/-- Exact transport $\mathrm{fmaj}(w) = \sum_{k < n} u_k(w)$ under `coloredCarlitzEquiv`. -/
theorem coloredFmajStat_eq_sum_coloredCarlitzEquiv {r n : ℕ} [NeZero r] (w : ColoredPerm r n) :
    coloredFmajStat w = ∑ k : Fin n, ((coloredCarlitzEquiv r n w) k).val :=
  coloredPairFmaj_eq_sum_coloredCarlitzPairEquiv (coloredPermEquiv r n w)

/-- Factorization $\sum_{w \in S_{n, r}} X^{\mathrm{fmaj}(w)} = \prod_{k = 1}^n \sum_{j = 0}^{rk -
1} X^j$ (`r ≥ 1`). -/
theorem sum_X_pow_coloredFmajStat (r n : ℕ) [NeZero r] :
    (∑ w : ColoredPerm r n, (X : ℝ[X]) ^ coloredFmajStat w) =
      ∏ k : Fin n, ∑ j : Fin (r * (k.val + 1)), (X : ℝ[X]) ^ j.val := by
  simp_rw [coloredFmajStat_eq_sum_coloredCarlitzEquiv]
  rw [Equiv.sum_comp (coloredCarlitzEquiv r n) (fun u ↦ (X : ℝ[X]) ^ ∑ k : Fin n, (u k).val),
    Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.prod_pow_eq_pow_sum]

/-- Expectation of `coloredFmajStat` on $S_{n, r}$ (`r ≥ 1`): $\frac{r n (n + 1) - 2 n}{4}$. -/
theorem mean_coloredFmajStat {r : ℕ} [NeZero r] (n : ℕ) :
    ∫ w : ColoredPerm r n, (coloredFmajStat w : ℝ) ∂(uniformTypeMeasure (ColoredPerm r n)) =
      ((r : ℝ) * (n : ℝ) * ((n : ℝ) + 1) - 2 * (n : ℝ)) / 4 := by
  let g : (∀ k : Fin n, Fin (r * (k.val + 1))) → ℝ := fun u ↦ ∑ k : Fin n, ((u k).val : ℝ)
  simp_rw [coloredFmajStat_eq_sum_coloredCarlitzEquiv, Nat.cast_sum]
  change ∫ w, g (coloredCarlitzEquiv r n w) ∂(uniformTypeMeasure (ColoredPerm r n)) = _
  rw [← integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable,
    map_uniformTypeMeasure_equiv, mean_sum_uniformBlock (Nat.pos_of_ne_zero (NeZero.ne r)) n]

/-- Variance of `coloredFmajStat` on $S_{n, r}$ (`r ≥ 1`):
$\frac{r^2 n (n + 1) (2n + 1) - 6n}{72}$. -/
theorem variance_coloredFmajStat {r : ℕ} [NeZero r] (n : ℕ) :
    variance (fun w : ColoredPerm r n ↦ (coloredFmajStat w : ℝ))
        (uniformTypeMeasure (ColoredPerm r n)) =
      ((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72 := by
  let g : (∀ k : Fin n, Fin (r * (k.val + 1))) → ℝ := fun u ↦ ∑ k : Fin n, ((u k).val : ℝ)
  let ν := (uniformTypeMeasure (∀ k : Fin n, Fin (r * (k.val + 1)))).map g
  have hl₁ : HasLaw (fun w : ColoredPerm r n ↦ (coloredFmajStat w : ℝ)) ν
      (uniformTypeMeasure (ColoredPerm r n)) := ⟨Measurable.of_discrete.aemeasurable, by
    rw [show (fun w : ColoredPerm r n ↦ (coloredFmajStat w : ℝ)) = g ∘ coloredCarlitzEquiv r n
        from funext fun w ↦ by simp [g, coloredFmajStat_eq_sum_coloredCarlitzEquiv],
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      map_uniformTypeMeasure_equiv]⟩
  rw [hl₁.variance_eq, ← (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
      HasLaw g ν (uniformTypeMeasure _)).variance_eq,
    variance_sum_uniformBlock (Nat.pos_of_ne_zero (NeZero.ne r)) n]

/-- Asymptotic normality of `coloredFmajStat` on $S_{n, r}$ (`r ≥ 1`, `[CM2012]`). -/
theorem tendstoInDistribution_coloredFmajStat (r : ℕ) [NeZero r] :
    TendstoInDistribution
      (fun (n : ℕ) (w : ColoredPerm r n) ↦
        ((coloredFmajStat w : ℝ) -
          ((r : ℝ) * (n : ℝ) * ((n : ℝ) + 1) - 2 * (n : ℝ)) / 4) /
          √(((r : ℝ) ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 * (n : ℝ)) / 72))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTypeMeasure (ColoredPerm r n)) (gaussianReal 0 1) := by
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have : ∀ n (k : Fin n), Nonempty (Fin (r * (k.val + 1))) :=
    fun _ k ↦ ⟨⟨0, Nat.mul_pos hr (Nat.succ_pos k.val)⟩⟩
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, aemeasurable_id,
    (tendstoInDistribution_sum_uniformBlock hr).tendsto.congr fun n ↦ ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.coe_mk, ProbabilityMeasure.coe_mk,
    ← map_uniformTypeMeasure_equiv (coloredCarlitzEquiv r n),
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; ext w
  simp only [Function.comp_apply, coloredFmajStat_eq_sum_coloredCarlitzEquiv, Nat.cast_sum]

/-- Standardized CLT for `coloredFmajStat` on $S_{n, r}$ (`r ≥ 1`) under `uniformTypeMeasure`. -/
theorem tendstoInDistribution_coloredFmajStat_standardized (r : ℕ) [NeZero r] :
    TendstoInDistribution
      (fun (n : ℕ) (w : ColoredPerm r n) ↦
        ((coloredFmajStat w : ℝ) -
          ∫ v : ColoredPerm r n, (coloredFmajStat v : ℝ)
            ∂(uniformTypeMeasure (ColoredPerm r n))) /
          √(variance (fun v : ColoredPerm r n ↦ (coloredFmajStat v : ℝ))
            (uniformTypeMeasure (ColoredPerm r n))))
      atTop (id : ℝ → ℝ) (fun n ↦ uniformTypeMeasure (ColoredPerm r n)) (gaussianReal 0 1) := by
  refine tendstoInDistribution_of_eventually_eq (tendstoInDistribution_coloredFmajStat r)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) (Eventually.of_forall fun n w ↦ ?_)
  rw [mean_coloredFmajStat n, variance_coloredFmajStat n]

end ColoredCarlitzAndFmajCLT

end Papers.arxiv_2508_02432
