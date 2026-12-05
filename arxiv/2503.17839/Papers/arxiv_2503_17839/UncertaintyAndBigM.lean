module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando García-Muñoz, Cristian
   Duran-Mateluna, "Adaptive Robust Optimization Models for DER Planning in Distribution
   Networks under Long- and Short-Term Uncertainties", arXiv:2503.17839 (v1),
   https://arxiv.org/abs/2503.17839. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import PaperLib.Optimization.Robust.BudgetedUncertainty.Basic
public import PaperLib.Optimization.Robust.BudgetedUncertainty.ExtremePoints
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact

/-!
# Budgeted Uncertainty Sets, Binary Extreme Points, and Big-M Linearization

Formalization of the budgeted uncertainty sets, binary extreme-point reformulations, and Big-$M$
bilinear dual linearizations from Section 4.4 and Section 5.2 of García-Muñoz and
Duran-Mateluna (arXiv:2503.17839v1):

1. **Joint and decomposed budgeted uncertainty sets**: `ForecastDeviation`, `UncertaintyPoint`,
   `jointBudgetedSet`, `busLoadSlice`, `decomposedLoadSet`, `decomposedPvSet`, and
   `decomposedBudgetedSet`, together with structural properties (`decomposedBudgetedSet_mono`,
   `decomposedBudgetedSet_zero_eq_singleton`, `decomposedBudgetedSet_nonempty_iff`,
   `decomposedBudgetedSet_full_box`, `decomposedBudgetedSet_subset_jointBudgetedSet`) and
   bridges (`decomposedPvSet_eq_budgetedUncertaintySet`, `busLoadSlice_eq_budgetedUncertaintySet`,
   `convex_decomposedBudgetedSet`, `isCompact_decomposedBudgetedSet`).
2. **Binary extreme-point representation and worst-case maximization**: `BinaryUncChoice`,
   `IsBudgetedBinaryChoice`, `realizeBinaryUnc`, `realizeBinaryUnc_mem_decomposedBudgetedSet`,
   `mem_extremePoints_decomposedPvSet_imp_exists_disjoint_binary`,
   `mem_extremePoints_decomposedPvSet_iff_binary`,
   `sSup_decomposedPvSet_affine_eq_max_binary`, and
   `sSup_decomposedBudgetedSet_bilinear_eq_max_binary`.
3. **Big-$M$ linearization of dual bilinear terms**: `IsBigMLinearized`,
   `isBigMLinearized_iff_eq_mul`, `bigM_bilinear_load_identity`,
   `bigM_bilinear_pv_identity`, and `primalBigMBound`.

## Main declarations

- `Papers.arxiv_2503_17839.ForecastDeviation`, `Papers.arxiv_2503_17839.UncertaintyPoint`,
  `Papers.arxiv_2503_17839.jointBudgetedSet`, `Papers.arxiv_2503_17839.busLoadSlice`,
  `Papers.arxiv_2503_17839.decomposedLoadSet`, `Papers.arxiv_2503_17839.decomposedPvSet`,
  `Papers.arxiv_2503_17839.decomposedBudgetedSet`.
- `Papers.arxiv_2503_17839.decomposedPvSet_eq_budgetedUncertaintySet`,
  `Papers.arxiv_2503_17839.busLoadSlice_eq_budgetedUncertaintySet`,
  `Papers.arxiv_2503_17839.decomposedBudgetedSet_zero_eq_singleton`,
  `Papers.arxiv_2503_17839.decomposedBudgetedSet_mono`,
  `Papers.arxiv_2503_17839.decomposedBudgetedSet_nonempty_iff`,
  `Papers.arxiv_2503_17839.decomposedBudgetedSet_full_box`,
  `Papers.arxiv_2503_17839.decomposedBudgetedSet_subset_jointBudgetedSet`,
  `Papers.arxiv_2503_17839.convex_decomposedBudgetedSet`,
  `Papers.arxiv_2503_17839.isCompact_decomposedBudgetedSet`.
- `Papers.arxiv_2503_17839.BinaryUncChoice`,
  `Papers.arxiv_2503_17839.IsBudgetedBinaryChoice`,
  `Papers.arxiv_2503_17839.realizeBinaryUnc`,
  `Papers.arxiv_2503_17839.realizeBinaryUnc_mem_decomposedBudgetedSet`,
  `Papers.arxiv_2503_17839.mem_extremePoints_decomposedPvSet_iff_binary`,
  `Papers.arxiv_2503_17839.sSup_decomposedPvSet_affine_eq_max_binary`,
  `Papers.arxiv_2503_17839.sSup_decomposedBudgetedSet_bilinear_eq_max_binary`.
- `Papers.arxiv_2503_17839.IsBigMLinearized`,
  `Papers.arxiv_2503_17839.primalBigMBound`,
  `Papers.arxiv_2503_17839.isBigMLinearized_iff_eq_mul`,
  `Papers.arxiv_2503_17839.bigM_bilinear_load_identity`,
  `Papers.arxiv_2503_17839.bigM_bilinear_pv_identity`.

## Source correspondence

Corresponds to Section 4.4 and Section 5.2 (`\label{BOU_Constraints}`,
`\label{BOU_Constraints_1}`--`\label{BOU_Constraints_6}`, and the Big-$M$ bound equation)
of `Article.tex` (`arXiv:2503.17839v1`).

## Formalization Notes

In Section 5.2, the Big-$M$ expression `primalBigMBound` upper-bounds the primal uncertain
realizations $\widetilde{PL}_{i,t}$ and $\widetilde{PV}_t$ over `decomposedBudgetedSet`,
whereas the McCormick/Big-$M$ linearization inequalities (16c)--(16j) (`IsBigMLinearized`)
bound the dual variables $\mathbf{a}_{i,t}$ and $\mathbf{i}_{i,t}$ and require
$|\mathrm{dualVar}| \le M$ for feasibility and exactness (`isBigMLinearized_iff_eq_mul`).
-/

@[expose] public section

namespace Papers.arxiv_2503_17839

/-! ### Uncertainty specifications, realizations, and budgeted sets -/

section UncertaintySets

/-- Nominal and deviation parameters for active load `PL` across buses `B` and periods `Fin T`
and for photovoltaic generation `PV` across periods `Fin T`. -/
@[ext]
structure ForecastDeviation (B : Type*) (T : ℕ) where
  /-- Nominal (forecast) active load at bus `i` and time `t`. -/
  nomPL : B → Fin T → ℝ
  /-- Maximum active load deviation at bus `i` and time `t`. -/
  devPL : B → Fin T → ℝ
  /-- Nominal (forecast) available PV active power at time `t`. -/
  nomPV : Fin T → ℝ
  /-- Maximum available PV active power deviation at time `t`. -/
  devPV : Fin T → ℝ

/-- A realization `(pl, pv)` of active loads across buses `B` and periods `Fin T` together with
available PV power across periods `Fin T`. -/
@[ext]
structure UncertaintyPoint (B : Type*) (T : ℕ) where
  /-- Realized active load at bus `i` and time `t`. -/
  pl : B → Fin T → ℝ
  /-- Realized available PV active power at time `t`. -/
  pv : Fin T → ℝ

section PointInstances

variable {B : Type*} {T : ℕ}

instance : Zero (UncertaintyPoint B T) := ⟨⟨0, 0⟩⟩
instance : Add (UncertaintyPoint B T) := ⟨fun u v ↦ ⟨u.pl + v.pl, u.pv + v.pv⟩⟩
instance : Neg (UncertaintyPoint B T) := ⟨fun u ↦ ⟨-u.pl, -u.pv⟩⟩
instance : Sub (UncertaintyPoint B T) := ⟨fun u v ↦ ⟨u.pl - v.pl, u.pv - v.pv⟩⟩
instance : SMul ℕ (UncertaintyPoint B T) := ⟨fun n u ↦ ⟨n • u.pl, n • u.pv⟩⟩
instance : SMul ℤ (UncertaintyPoint B T) := ⟨fun z u ↦ ⟨z • u.pl, z • u.pv⟩⟩
instance : SMul ℝ (UncertaintyPoint B T) := ⟨fun r u ↦ ⟨r • u.pl, r • u.pv⟩⟩

@[simp] lemma zero_pl : (0 : UncertaintyPoint B T).pl = 0 := rfl
@[simp] lemma zero_pv : (0 : UncertaintyPoint B T).pv = 0 := rfl
@[simp] lemma add_pl (u v : UncertaintyPoint B T) : (u + v).pl = u.pl + v.pl := rfl
@[simp] lemma add_pv (u v : UncertaintyPoint B T) : (u + v).pv = u.pv + v.pv := rfl
@[simp] lemma neg_pl (u : UncertaintyPoint B T) : (-u).pl = -u.pl := rfl
@[simp] lemma neg_pv (u : UncertaintyPoint B T) : (-u).pv = -u.pv := rfl
@[simp] lemma sub_pl (u v : UncertaintyPoint B T) : (u - v).pl = u.pl - v.pl := rfl
@[simp] lemma sub_pv (u v : UncertaintyPoint B T) : (u - v).pv = u.pv - v.pv := rfl
@[simp] lemma nsmul_pl (n : ℕ) (u : UncertaintyPoint B T) : (n • u).pl = n • u.pl := rfl
@[simp] lemma nsmul_pv (n : ℕ) (u : UncertaintyPoint B T) : (n • u).pv = n • u.pv := rfl
@[simp] lemma zsmul_pl (z : ℤ) (u : UncertaintyPoint B T) : (z • u).pl = z • u.pl := rfl
@[simp] lemma zsmul_pv (z : ℤ) (u : UncertaintyPoint B T) : (z • u).pv = z • u.pv := rfl
@[simp] lemma smul_pl (r : ℝ) (u : UncertaintyPoint B T) : (r • u).pl = r • u.pl := rfl
@[simp] lemma smul_pv (r : ℝ) (u : UncertaintyPoint B T) : (r • u).pv = r • u.pv := rfl

instance : AddCommGroup (UncertaintyPoint B T) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  nsmul := (· • ·); nsmul_zero _ := by ext <;> simp
  nsmul_succ _ _ := by ext <;> simp [add_smul]
  zsmul := (· • ·); zsmul_zero' _ := by ext <;> simp
  zsmul_succ' _ _ := by ext <;> simp [add_smul, add_comm]
  zsmul_neg' _ _ := by ext <;> simp <;> ring

instance : Module ℝ (UncertaintyPoint B T) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp <;> ring
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp <;> ring
  add_smul _ _ _ := by ext <;> simp <;> ring
  zero_smul _ := by ext <;> simp

instance : TopologicalSpace (UncertaintyPoint B T) :=
  TopologicalSpace.induced (fun u : UncertaintyPoint B T ↦ (u.pl, u.pv)) inferInstance

instance : T2Space (UncertaintyPoint B T) where
  t2 u v huv := by
    have hne : (u.pl, u.pv) ≠ (v.pl, v.pv) := fun h ↦ huv <| by
      ext i t; · exact congrFun (congrFun (Prod.mk.inj h).1 i) t
      · exact congrFun (Prod.mk.inj h).2 i
    obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ := t2_separation hne
    exact ⟨_, _, hU.preimage continuous_induced_dom, hV.preimage continuous_induced_dom,
      huU, hvV, hUV.preimage _⟩

end PointInstances

/-- Joint budgeted uncertainty set with coupled budget `β` across all buses and periods. -/
def jointBudgetedSet {B : Type*} {T : ℕ} [Fintype B] (U : ForecastDeviation B T) (β : ℝ) :
    Set (UncertaintyPoint B T) :=
  {u | (∀ t, 0 ≤ u.pv t) ∧ (∀ i t, 0 ≤ u.pl i t) ∧
    (∀ t, |u.pv t - U.nomPV t| ≤ U.devPV t) ∧ (∀ i t, |u.pl i t - U.nomPL i t| ≤ U.devPL i t) ∧
    ∑ i : B, ∑ t : Fin T, (|(u.pv t - U.nomPV t) / U.devPV t| +
      |(u.pl i t - U.nomPL i t) / U.devPL i t|) ≤ β}

lemma jointBudgetedSet_def {B : Type*} {T : ℕ} [Fintype B] (U : ForecastDeviation B T) (β : ℝ) :
    jointBudgetedSet U β = {u | (∀ t, 0 ≤ u.pv t) ∧ (∀ i t, 0 ≤ u.pl i t) ∧
      (∀ t, |u.pv t - U.nomPV t| ≤ U.devPV t) ∧ (∀ i t, |u.pl i t - U.nomPL i t| ≤ U.devPL i t) ∧
      ∑ i : B, ∑ t : Fin T, (|(u.pv t - U.nomPV t) / U.devPV t| +
        |(u.pl i t - U.nomPL i t) / U.devPL i t|) ≤ β} := rfl

@[simp, grind =] lemma mem_jointBudgetedSet_iff {B : Type*} {T : ℕ} [Fintype B]
    {U : ForecastDeviation B T} {β : ℝ} {u : UncertaintyPoint B T} :
    u ∈ jointBudgetedSet U β ↔ (∀ t, 0 ≤ u.pv t) ∧ (∀ i t, 0 ≤ u.pl i t) ∧
      (∀ t, |u.pv t - U.nomPV t| ≤ U.devPV t) ∧ (∀ i t, |u.pl i t - U.nomPL i t| ≤ U.devPL i t) ∧
      ∑ i : B, ∑ t : Fin T, (|(u.pv t - U.nomPV t) / U.devPV t| +
        |(u.pl i t - U.nomPL i t) / U.devPL i t|) ≤ β := Iff.rfl

/-- Per-bus budgeted active load slice with temporal budget `βpl`. -/
def busLoadSlice {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (i : B) (βpl : ℝ) :
    Set (Fin T → ℝ) := {f | (∀ t, 0 ≤ f t) ∧ (∀ t, |f t - U.nomPL i t| ≤ U.devPL i t) ∧
  ∑ t : Fin T, |(f t - U.nomPL i t) / U.devPL i t| ≤ βpl}

lemma busLoadSlice_def {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (i : B) (βpl : ℝ) :
    busLoadSlice U i βpl = {f | (∀ t, 0 ≤ f t) ∧ (∀ t, |f t - U.nomPL i t| ≤ U.devPL i t) ∧
      ∑ t : Fin T, |(f t - U.nomPL i t) / U.devPL i t| ≤ βpl} := rfl

@[simp, grind =] lemma mem_busLoadSlice_iff {B : Type*} {T : ℕ} {U : ForecastDeviation B T}
    {i : B} {βpl : ℝ} {f : Fin T → ℝ} :
    f ∈ busLoadSlice U i βpl ↔ (∀ t, 0 ≤ f t) ∧ (∀ t, |f t - U.nomPL i t| ≤ U.devPL i t) ∧
      ∑ t : Fin T, |(f t - U.nomPL i t) / U.devPL i t| ≤ βpl := Iff.rfl

/-- Decomposed budgeted active load uncertainty set with per-bus budget `βpl`. -/
def decomposedLoadSet {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (βpl : ℝ) :
    Set (B → Fin T → ℝ) := {pl | ∀ i, pl i ∈ busLoadSlice U i βpl}

lemma decomposedLoadSet_def {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (βpl : ℝ) :
    decomposedLoadSet U βpl = {pl | ∀ i, pl i ∈ busLoadSlice U i βpl} := rfl

@[simp, grind =] lemma mem_decomposedLoadSet_iff {B : Type*} {T : ℕ} {U : ForecastDeviation B T}
    {βpl : ℝ} {pl : B → Fin T → ℝ} :
    pl ∈ decomposedLoadSet U βpl ↔ (∀ i t, 0 ≤ pl i t) ∧
      (∀ i t, |pl i t - U.nomPL i t| ≤ U.devPL i t) ∧
      ∀ i, ∑ t : Fin T, |(pl i t - U.nomPL i t) / U.devPL i t| ≤ βpl := by
  simp only [decomposedLoadSet_def, Set.mem_ofPred_eq, mem_busLoadSlice_iff]; aesop

/-- Decomposed budgeted PV generation uncertainty set with temporal budget `βpv`. -/
def decomposedPvSet {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (βpv : ℝ) :
    Set (Fin T → ℝ) := {pv | (∀ t, 0 ≤ pv t) ∧ (∀ t, |pv t - U.nomPV t| ≤ U.devPV t) ∧
  ∑ t : Fin T, |(pv t - U.nomPV t) / U.devPV t| ≤ βpv}

lemma decomposedPvSet_def {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (βpv : ℝ) :
    decomposedPvSet U βpv = {pv | (∀ t, 0 ≤ pv t) ∧ (∀ t, |pv t - U.nomPV t| ≤ U.devPV t) ∧
      ∑ t : Fin T, |(pv t - U.nomPV t) / U.devPV t| ≤ βpv} := rfl

@[simp, grind =] lemma mem_decomposedPvSet_iff {B : Type*} {T : ℕ} {U : ForecastDeviation B T}
    {βpv : ℝ} {pv : Fin T → ℝ} :
    pv ∈ decomposedPvSet U βpv ↔ (∀ t, 0 ≤ pv t) ∧ (∀ t, |pv t - U.nomPV t| ≤ U.devPV t) ∧
      ∑ t : Fin T, |(pv t - U.nomPV t) / U.devPV t| ≤ βpv := Iff.rfl

/-- Decomposed budgeted uncertainty set with separate load budget `βpl` and PV budget `βpv`. -/
def decomposedBudgetedSet {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (βpl βpv : ℝ) :
    Set (UncertaintyPoint B T) :=
  {u | u.pl ∈ decomposedLoadSet U βpl ∧ u.pv ∈ decomposedPvSet U βpv}

lemma decomposedBudgetedSet_def {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (βpl βpv : ℝ) :
    decomposedBudgetedSet U βpl βpv =
      {u | u.pl ∈ decomposedLoadSet U βpl ∧ u.pv ∈ decomposedPvSet U βpv} := rfl

@[simp, grind =] lemma mem_decomposedBudgetedSet_iff {B : Type*} {T : ℕ}
    {U : ForecastDeviation B T} {βpl βpv : ℝ} {u : UncertaintyPoint B T} :
    u ∈ decomposedBudgetedSet U βpl βpv ↔
      u.pl ∈ decomposedLoadSet U βpl ∧ u.pv ∈ decomposedPvSet U βpv := Iff.rfl

end UncertaintySets

/-! ### Binary extreme-point parameterization and Big-M definitions -/

section BinaryAndBigMDefs

/-- Binary upward and downward deviation indicators `(uPlus, uMinus, vPlus, vMinus)` for
PV generation and active bus loads. -/
@[ext] structure BinaryUncChoice (B : Type*) (T : ℕ) where
  /-- Upward PV deviation indicator at time `t`. -/
  uPlus : Fin T → ℝ
  /-- Downward PV deviation indicator at time `t`. -/
  uMinus : Fin T → ℝ
  /-- Upward active load deviation indicator at bus `i` and time `t`. -/
  vPlus : B → Fin T → ℝ
  /-- Downward active load deviation indicator at bus `i` and time `t`. -/
  vMinus : B → Fin T → ℝ

/-- Feasibility predicate for binary deviation choices under decomposed budgets `(βpl, βpv)`. -/
def IsBudgetedBinaryChoice {B : Type*} {T : ℕ} (βpl βpv : ℝ)
    (c : BinaryUncChoice B T) : Prop :=
  (∀ t, Optimization.IsBinary (c.uPlus t)) ∧ (∀ t, Optimization.IsBinary (c.uMinus t)) ∧
  (∀ i t, Optimization.IsBinary (c.vPlus i t)) ∧ (∀ i t, Optimization.IsBinary (c.vMinus i t)) ∧
  (∀ t, c.uPlus t + c.uMinus t ≤ 1) ∧ (∀ i t, c.vPlus i t + c.vMinus i t ≤ 1) ∧
  (∑ t : Fin T, (c.uPlus t + c.uMinus t) ≤ βpv) ∧
  (∀ i, ∑ t : Fin T, (c.vPlus i t + c.vMinus i t) ≤ βpl)

lemma isBudgetedBinaryChoice_def {B : Type*} {T : ℕ} (βpl βpv : ℝ)
    (c : BinaryUncChoice B T) : IsBudgetedBinaryChoice βpl βpv c =
      ((∀ t, Optimization.IsBinary (c.uPlus t)) ∧ (∀ t, Optimization.IsBinary (c.uMinus t)) ∧
       (∀ i t, Optimization.IsBinary (c.vPlus i t)) ∧
       (∀ i t, Optimization.IsBinary (c.vMinus i t)) ∧
       (∀ t, c.uPlus t + c.uMinus t ≤ 1) ∧ (∀ i t, c.vPlus i t + c.vMinus i t ≤ 1) ∧
       (∑ t : Fin T, (c.uPlus t + c.uMinus t) ≤ βpv) ∧
       (∀ i, ∑ t : Fin T, (c.vPlus i t + c.vMinus i t) ≤ βpl)) := rfl

@[simp, grind =] lemma isBudgetedBinaryChoice_iff {B : Type*} {T : ℕ}
    {βpl βpv : ℝ} {c : BinaryUncChoice B T} : IsBudgetedBinaryChoice βpl βpv c ↔
      (∀ t, Optimization.IsBinary (c.uPlus t)) ∧ (∀ t, Optimization.IsBinary (c.uMinus t)) ∧
      (∀ i t, Optimization.IsBinary (c.vPlus i t)) ∧ (∀ i t, Optimization.IsBinary (c.vMinus i t)) ∧
      (∀ t, c.uPlus t + c.uMinus t ≤ 1) ∧ (∀ i t, c.vPlus i t + c.vMinus i t ≤ 1) ∧
      (∑ t : Fin T, (c.uPlus t + c.uMinus t) ≤ βpv) ∧
      (∀ i, ∑ t : Fin T, (c.vPlus i t + c.vMinus i t) ≤ βpl) := Iff.rfl

/-- Uncertain realization induced by binary upward/downward deviation indicators `c`. -/
def realizeBinaryUnc {B : Type*} {T : ℕ} (U : ForecastDeviation B T) (c : BinaryUncChoice B T) :
    UncertaintyPoint B T where
  pl := fun i t ↦ U.nomPL i t + U.devPL i t * c.vPlus i t - U.devPL i t * c.vMinus i t
  pv := fun t ↦ U.nomPV t + U.devPV t * c.uPlus t - U.devPV t * c.uMinus t

lemma realizeBinaryUnc_def {B : Type*} {T : ℕ} (U : ForecastDeviation B T)
    (c : BinaryUncChoice B T) : realizeBinaryUnc U c =
      ⟨fun i t ↦ U.nomPL i t + U.devPL i t * c.vPlus i t - U.devPL i t * c.vMinus i t,
       fun t ↦ U.nomPV t + U.devPV t * c.uPlus t - U.devPV t * c.uMinus t⟩ := rfl

@[simp, grind =] lemma realizeBinaryUnc_pl {B : Type*} {T : ℕ} (U : ForecastDeviation B T)
    (c : BinaryUncChoice B T) (i : B) (t : Fin T) : (realizeBinaryUnc U c).pl i t =
      U.nomPL i t + U.devPL i t * c.vPlus i t - U.devPL i t * c.vMinus i t := rfl

@[simp, grind =] lemma realizeBinaryUnc_pv {B : Type*} {T : ℕ} (U : ForecastDeviation B T)
    (c : BinaryUncChoice B T) (t : Fin T) : (realizeBinaryUnc U c).pv t =
      U.nomPV t + U.devPV t * c.uPlus t - U.devPV t * c.uMinus t := rfl

/-- McCormick / Big-$M$ linearization constraints for the bilinear products `vPlus * dualVar`
and `vMinus * dualVar`. -/
def IsBigMLinearized (M vPlus vMinus dualVar auxPlus auxMinus : ℝ) : Prop :=
  (-vPlus * M ≤ auxPlus ∧ auxPlus ≤ vPlus * M) ∧
  (-vMinus * M ≤ auxMinus ∧ auxMinus ≤ vMinus * M) ∧
  (dualVar - M * (1 - vPlus) ≤ auxPlus ∧ auxPlus ≤ dualVar + M * (1 - vPlus)) ∧
  (dualVar - M * (1 - vMinus) ≤ auxMinus ∧ auxMinus ≤ dualVar + M * (1 - vMinus))

lemma isBigMLinearized_def (M vPlus vMinus dualVar auxPlus auxMinus : ℝ) :
    IsBigMLinearized M vPlus vMinus dualVar auxPlus auxMinus =
      ((-vPlus * M ≤ auxPlus ∧ auxPlus ≤ vPlus * M) ∧
       (-vMinus * M ≤ auxMinus ∧ auxMinus ≤ vMinus * M) ∧
       (dualVar - M * (1 - vPlus) ≤ auxPlus ∧ auxPlus ≤ dualVar + M * (1 - vPlus)) ∧
       (dualVar - M * (1 - vMinus) ≤ auxMinus ∧ auxMinus ≤ dualVar + M * (1 - vMinus))) := rfl

@[simp, grind =] lemma isBigMLinearized_iff (M vPlus vMinus dualVar auxPlus auxMinus : ℝ) :
    IsBigMLinearized M vPlus vMinus dualVar auxPlus auxMinus ↔
      (-vPlus * M ≤ auxPlus ∧ auxPlus ≤ vPlus * M) ∧
      (-vMinus * M ≤ auxMinus ∧ auxMinus ≤ vMinus * M) ∧
      (dualVar - M * (1 - vPlus) ≤ auxPlus ∧ auxPlus ≤ dualVar + M * (1 - vPlus)) ∧
      (dualVar - M * (1 - vMinus) ≤ auxMinus ∧ auxMinus ≤ dualVar + M * (1 - vMinus)) := Iff.rfl

/-- Primal upper-envelope Big-$M$ constant computed from nominal and deviation parameters. -/
def primalBigMBound {B : Type*} {T : ℕ} [Fintype B] [Nonempty B] (U : ForecastDeviation B T)
    (hT : 0 < T) : ℝ := let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  max ((Finset.univ : Finset (B × Fin T)).sup' Finset.univ_nonempty
      fun p ↦ U.nomPL p.1 p.2 + U.devPL p.1 p.2)
    ((Finset.univ : Finset (Fin T)).sup' Finset.univ_nonempty fun t ↦ U.nomPV t + U.devPV t)

lemma primalBigMBound_def {B : Type*} {T : ℕ} [Fintype B] [Nonempty B]
    (U : ForecastDeviation B T) (hT : 0 < T) : primalBigMBound U hT =
      let _ : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
      max ((Finset.univ : Finset (B × Fin T)).sup' Finset.univ_nonempty
          fun p ↦ U.nomPL p.1 p.2 + U.devPL p.1 p.2)
        ((Finset.univ : Finset (Fin T)).sup' Finset.univ_nonempty
          fun t ↦ U.nomPV t + U.devPV t) := rfl

end BinaryAndBigMDefs

/-! ### Canonical budgeted-set bridges, structural properties, convexity, and compactness -/

section BridgesAndStructure

private def symmetricBudgetedSet {T : ℕ} (nom dev : Fin T → ℝ) (β : ℝ) : Set (Fin T → ℝ) :=
  {f | (∀ t, 0 ≤ f t) ∧ (∀ t, |f t - nom t| ≤ dev t) ∧
    ∑ t : Fin T, |(f t - nom t) / dev t| ≤ β}

private def splitDiffLinearMap (T : ℕ) : (Fin T ⊕ Fin T → ℝ) →ₗ[ℝ] (Fin T → ℝ) where
  toFun := fun w t ↦ w (.inl t) + w (.inr t)
  map_add' := fun x y ↦ funext fun t ↦ by simp; ring
  map_smul' := fun r x ↦ funext fun t ↦ by simp; ring

private lemma continuous_splitDiffLinearMap (T : ℕ) : Continuous (splitDiffLinearMap T) :=
  continuous_pi fun t ↦ (continuous_apply (Sum.inl t)).add (continuous_apply (Sum.inr t))

private lemma max_zero_add_max_neg_zero (z : ℝ) : max z 0 + max (-z) 0 = |z| := by
  rcases le_total z 0 with hz | hz
  · simp [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz), abs_of_nonpos hz]
  · simp [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz), abs_of_nonneg hz]

private lemma max_zero_sub_max_neg_zero (z : ℝ) : max z 0 - max (-z) 0 = z := by
  rcases le_total z 0 with hz | hz
  · simp [max_eq_right hz, max_eq_left (neg_nonneg.mpr hz)]
  · simp [max_eq_left hz, max_eq_right (neg_nonpos.mpr hz)]

private lemma abs_div_le_one_of_pos {a b : ℝ} (hb : 0 < b) (hab : |a| ≤ b) : |a / b| ≤ 1 := by
  rw [abs_div, abs_of_pos hb, div_le_one hb]; exact hab

private lemma symmetricBudgetedSet_eq_inter_nonneg {T : ℕ} {nom dev : Fin T → ℝ}
    (hdev : ∀ t, 0 ≤ dev t) (β : ℝ) :
    symmetricBudgetedSet nom dev β =
      (splitDiffLinearMap T ''
        PaperLib.Optimization.budgetedUncertaintySet
          (Sum.elim nom 0) (Sum.elim dev (-dev)) β) ∩
      {f : Fin T → ℝ | ∀ t, 0 ≤ f t} := by
  ext f; simp only [symmetricBudgetedSet, Set.mem_inter_iff, Set.mem_image,
    PaperLib.Optimization.mem_budgetedUncertaintySet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hf0, hfbox, hfsum⟩
    let z : Fin T → ℝ := fun t ↦ (f t - nom t) / dev t
    let δ : Fin T ⊕ Fin T → ℝ := Sum.elim (fun t ↦ max (z t) 0) (fun t ↦ max (-z t) 0)
    have hmul : ∀ t, dev t * z t = f t - nom t := fun t ↦ by
      rcases (hdev t).eq_or_lt with h0 | hpos
      · simp [← h0, abs_nonpos_iff.mp (h0 ▸ hfbox t)]
      · exact mul_div_cancel₀ _ hpos.ne'
    have hz_abs : ∀ t, |z t| ≤ 1 := fun t ↦ by
      rcases (hdev t).eq_or_lt with h0 | hpos
      · simp [z, abs_nonpos_iff.mp (h0 ▸ hfbox t)]
      · exact abs_div_le_one_of_pos hpos (hfbox t)
    refine ⟨⟨fun x ↦ Sum.elim nom 0 x + Sum.elim dev (-dev) x * δ x, ⟨δ, ?_, fun _ ↦ rfl⟩, ?_⟩, hf0⟩
    · rw [PaperLib.Optimization.mem_budgetPolytope_iff]; refine ⟨fun x ↦ ?_, ?_⟩
      · cases x with
        | inl t => exact ⟨le_max_right _ _, max_le (abs_le.mp (hz_abs t)).2 zero_le_one⟩
        | inr t => exact ⟨le_max_right _ _, max_le (by linarith [(abs_le.mp (hz_abs t)).1])
            zero_le_one⟩
      · rw [Fintype.sum_sum_type]
        simp only [δ, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib,
          max_zero_add_max_neg_zero]; exact hfsum
    · ext t; simp only [splitDiffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, δ, Sum.elim_inl,
        Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, zero_add]
      calc nom t + dev t * max (z t) 0 + -(dev t) * max (-z t) 0
          = nom t + dev t * (max (z t) 0 - max (-z t) 0) := by ring
        _ = f t := by rw [max_zero_sub_max_neg_zero, hmul t]; ring
  · rintro ⟨⟨w, ⟨δ, hδ, hw⟩, rfl⟩, hf0⟩
    rw [PaperLib.Optimization.mem_budgetPolytope_iff] at hδ
    have hwt : ∀ t, splitDiffLinearMap T w t - nom t = dev t * (δ (.inl t) - δ (.inr t)) :=
      fun t ↦ by simp only [splitDiffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hw (.inl t),
        hw (.inr t), Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, zero_add]; ring
    refine ⟨hf0, fun t ↦ ?_, ?_⟩
    · have hu : |δ (.inl t) - δ (.inr t)| ≤ 1 := abs_le.mpr
        ⟨by linarith [(hδ.1 (.inl t)).1, (hδ.1 (.inr t)).2],
         by linarith [(hδ.1 (.inl t)).2, (hδ.1 (.inr t)).1]⟩
      rw [hwt t, abs_mul, abs_of_nonneg (hdev t)]; exact mul_le_of_le_one_right (hdev t) hu
    · calc ∑ t : Fin T, |(splitDiffLinearMap T w t - nom t) / dev t|
          ≤ ∑ t : Fin T, (δ (.inl t) + δ (.inr t)) := Finset.sum_le_sum fun t _ ↦ by
            rw [hwt t]; rcases (hdev t).eq_or_lt with h0 | hpos
            · simp only [← h0, zero_mul, zero_div, abs_zero]
              exact add_nonneg (hδ.1 (.inl t)).1 (hδ.1 (.inr t)).1
            · rw [mul_div_cancel_left₀ _ hpos.ne', abs_le]
              exact ⟨by linarith [(hδ.1 (.inl t)).1, (hδ.1 (.inr t)).1],
                by linarith [(hδ.1 (.inl t)).1, (hδ.1 (.inr t)).1]⟩
        _ = ∑ x : Fin T ⊕ Fin T, δ x := by rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
        _ ≤ β := hδ.2

private lemma symmetricBudgetedSet_eq_budgetedUncertaintySet {T : ℕ} {nom dev : Fin T → ℝ}
    (hdev : ∀ t, 0 < dev t ∧ dev t ≤ nom t) (β : ℝ) :
    symmetricBudgetedSet nom dev β =
      splitDiffLinearMap T ''
        PaperLib.Optimization.budgetedUncertaintySet
          (Sum.elim nom 0) (Sum.elim dev (-dev)) β := by
  rw [symmetricBudgetedSet_eq_inter_nonneg (fun t ↦ (hdev t).1.le) β, Set.inter_eq_left]
  rintro f ⟨w, hw, rfl⟩ t
  obtain ⟨δ, hδ, hweq⟩ := PaperLib.Optimization.mem_budgetedUncertaintySet_iff.mp hw
  rw [PaperLib.Optimization.mem_budgetPolytope_iff] at hδ
  have hwt : splitDiffLinearMap T w t = nom t + dev t * (δ (.inl t) - δ (.inr t)) := by
    simp only [splitDiffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, hweq (.inl t), hweq (.inr t),
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, zero_add]; ring
  have hge : -1 ≤ δ (.inl t) - δ (.inr t) := by linarith [(hδ.1 (.inl t)).1, (hδ.1 (.inr t)).2]
  nlinarith [(hdev t).1, (hdev t).2]

/-- Representation of `decomposedPvSet U βpv` as a linear projection of a canonical
`Optimization.budgetedUncertaintySet` over `Fin T ⊕ Fin T`. -/
theorem decomposedPvSet_eq_budgetedUncertaintySet {B : Type*} {T : ℕ}
    (U : ForecastDeviation B T) (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) (βpv : ℝ) :
    decomposedPvSet U βpv =
      (fun w : Fin T ⊕ Fin T → ℝ ↦ fun t ↦ w (.inl t) + w (.inr t)) ''
        PaperLib.Optimization.budgetedUncertaintySet
          (Sum.elim U.nomPV 0) (Sum.elim U.devPV (-U.devPV)) βpv :=
  symmetricBudgetedSet_eq_budgetedUncertaintySet hPV βpv

/-- Representation of each bus slice `busLoadSlice U i βpl` as a linear projection of a canonical
`Optimization.budgetedUncertaintySet` over `Fin T ⊕ Fin T`. -/
theorem busLoadSlice_eq_budgetedUncertaintySet {B : Type*} {T : ℕ}
    (U : ForecastDeviation B T) (i : B)
    (hPL : ∀ t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t) (βpl : ℝ) :
    busLoadSlice U i βpl =
      (fun w : Fin T ⊕ Fin T → ℝ ↦ fun t ↦ w (.inl t) + w (.inr t)) ''
        PaperLib.Optimization.budgetedUncertaintySet
          (Sum.elim (U.nomPL i) 0) (Sum.elim (U.devPL i) (-U.devPL i)) βpl :=
  symmetricBudgetedSet_eq_budgetedUncertaintySet hPL βpl

/-- On the nonnegative-deviation orthant `{pv | ∀ t, U.nomPV t ≤ pv t}`, `decomposedPvSet U βpv`
coincides directly with `Optimization.budgetedUncertaintySet U.nomPV U.devPV βpv`. -/
theorem decomposedPvSet_inter_ge_nom_eq_budgetedUncertaintySet {B : Type*} {T : ℕ}
    (U : ForecastDeviation B T) (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) (βpv : ℝ) :
    {pv ∈ decomposedPvSet U βpv | ∀ t, U.nomPV t ≤ pv t} =
      PaperLib.Optimization.budgetedUncertaintySet U.nomPV U.devPV βpv := by
  ext pv; simp only [Set.mem_ofPred_eq, mem_decomposedPvSet_iff,
    PaperLib.Optimization.mem_budgetedUncertaintySet_iff]
  constructor
  · rintro ⟨⟨_, hpvbox, hpvsum⟩, hge⟩
    refine ⟨fun t ↦ (pv t - U.nomPV t) / U.devPV t, ?_, fun t ↦ ?_⟩
    · rw [PaperLib.Optimization.mem_budgetPolytope_iff]
      refine ⟨fun t ↦ ⟨div_nonneg (sub_nonneg.mpr (hge t)) (hPV t).1.le,
        (div_le_one (hPV t).1).mpr (abs_le.mp (hpvbox t)).2⟩,
        le_trans (Finset.sum_le_sum fun t _ ↦ ?_) hpvsum⟩
      rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (hge t)) (hPV t).1.le)]
    · rw [mul_div_cancel₀ _ (hPV t).1.ne']; ring
  · rintro ⟨δ, hδ, hpv⟩; rw [PaperLib.Optimization.mem_budgetPolytope_iff] at hδ
    refine ⟨⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩, fun t ↦ ?_⟩
    · rw [hpv t]; nlinarith [(hδ.1 t).1, (hPV t).1, (hPV t).2]
    · rw [hpv t, add_sub_cancel_left, abs_mul, abs_of_pos (hPV t).1, abs_of_nonneg (hδ.1 t).1]
      exact mul_le_of_le_one_right (hPV t).1.le (hδ.1 t).2
    · exact le_trans (Finset.sum_le_sum fun t _ ↦ le_of_eq <| by
        rw [hpv t, add_sub_cancel_left, mul_div_cancel_left₀ _ (hPV t).1.ne',
          abs_of_nonneg (hδ.1 t).1]) hδ.2
    · rw [hpv t]; nlinarith [(hδ.1 t).1, (hPV t).1]

private lemma symmetricBudgetedSet_eq_empty_of_neg_dev {T : ℕ} {nom dev : Fin T → ℝ} {β : ℝ}
    {t₀ : Fin T} (ht₀ : dev t₀ < 0) : symmetricBudgetedSet nom dev β = ∅ := by
  ext f; simp only [symmetricBudgetedSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_and]; intro _ hbox _; linarith [abs_nonneg (f t₀ - nom t₀), hbox t₀]

private lemma nonneg_orthant_eq_iInter (T : ℕ) :
    {f : Fin T → ℝ | ∀ t, 0 ≤ f t} = ⋂ t : Fin T, {f : Fin T → ℝ | 0 ≤ f t} := by ext f; simp

private lemma convex_symmetricBudgetedSet {T : ℕ} (nom dev : Fin T → ℝ) (β : ℝ) :
    Convex ℝ (symmetricBudgetedSet nom dev β) := by
  by_cases hnonneg : ∀ t, 0 ≤ dev t
  · rw [symmetricBudgetedSet_eq_inter_nonneg hnonneg β, nonneg_orthant_eq_iInter]
    exact ((PaperLib.Optimization.convex_budgetedUncertaintySet _ _ _).linear_image
      (splitDiffLinearMap T)).inter (convex_iInter fun t ↦
      (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.proj t : (Fin T → ℝ) →ₗ[ℝ] ℝ))
  · push Not at hnonneg; obtain ⟨t₀, ht₀⟩ := hnonneg
    rw [symmetricBudgetedSet_eq_empty_of_neg_dev ht₀]; exact convex_empty

private lemma isCompact_symmetricBudgetedSet {T : ℕ} (nom dev : Fin T → ℝ) (β : ℝ) :
    IsCompact (symmetricBudgetedSet nom dev β) := by
  by_cases hnonneg : ∀ t, 0 ≤ dev t
  · rw [symmetricBudgetedSet_eq_inter_nonneg hnonneg β, nonneg_orthant_eq_iInter]
    exact ((PaperLib.Optimization.isCompact_budgetedUncertaintySet _ _ _).image
      (continuous_splitDiffLinearMap T)).inter_right
      (isClosed_iInter fun t ↦ isClosed_le continuous_const (continuous_apply t))
  · push Not at hnonneg; obtain ⟨t₀, ht₀⟩ := hnonneg
    rw [symmetricBudgetedSet_eq_empty_of_neg_dev ht₀]; exact isCompact_empty

private def pointOfProdLinear (B : Type*) (T : ℕ) :
    ((B → Fin T → ℝ) × (Fin T → ℝ)) →ₗ[ℝ] UncertaintyPoint B T where
  toFun := fun p ↦ ⟨p.1, p.2⟩
  map_add' := fun _ _ ↦ by ext <;> rfl
  map_smul' := fun _ _ ↦ by ext <;> rfl

private lemma decomposedBudgetedSet_eq_image_prod {B : Type*} {T : ℕ}
    (U : ForecastDeviation B T) (βpl βpv : ℝ) :
    decomposedBudgetedSet U βpl βpv =
      pointOfProdLinear B T '' (decomposedLoadSet U βpl ×ˢ decomposedPvSet U βpv) := by
  ext u; simp only [mem_decomposedBudgetedSet_iff, Set.mem_image, Set.mem_prod]
  exact ⟨fun h ↦ ⟨(u.pl, u.pv), h, rfl⟩, fun ⟨⟨_, _⟩, h, hEq⟩ ↦ hEq ▸ h⟩

private lemma decomposedLoadSet_eq_univ_pi {B : Type*} {T : ℕ}
    (U : ForecastDeviation B T) (βpl : ℝ) :
    decomposedLoadSet U βpl = Set.pi Set.univ fun i ↦ busLoadSlice U i βpl := by
  ext pl; simp [decomposedLoadSet_def]

/-- The decomposed budgeted uncertainty set `decomposedBudgetedSet U βpl βpv` is convex. -/
theorem convex_decomposedBudgetedSet {B : Type*} {T : ℕ} (U : ForecastDeviation B T)
    (βpl βpv : ℝ) : Convex ℝ (decomposedBudgetedSet U βpl βpv) := by
  rw [decomposedBudgetedSet_eq_image_prod, decomposedLoadSet_eq_univ_pi]
  exact ((convex_pi fun i _ ↦ convex_symmetricBudgetedSet (U.nomPL i) (U.devPL i) βpl).prod
    (convex_symmetricBudgetedSet U.nomPV U.devPV βpv)).linear_image (pointOfProdLinear B T)

/-- The decomposed budgeted uncertainty set `decomposedBudgetedSet U βpl βpv` is compact. -/
theorem isCompact_decomposedBudgetedSet {B : Type*} {T : ℕ} (U : ForecastDeviation B T)
    (βpl βpv : ℝ) : IsCompact (decomposedBudgetedSet U βpl βpv) := by
  rw [decomposedBudgetedSet_eq_image_prod, decomposedLoadSet_eq_univ_pi]
  exact ((isCompact_univ_pi fun i ↦
    isCompact_symmetricBudgetedSet (U.nomPL i) (U.devPL i) βpl).prod
    (isCompact_symmetricBudgetedSet U.nomPV U.devPV βpv)).image
      (continuous_induced_rng.mpr continuous_id)

/-- Monotonicity of `decomposedBudgetedSet` in the load and PV uncertainty budgets. -/
theorem decomposedBudgetedSet_mono {B : Type*} {T : ℕ} {U : ForecastDeviation B T}
    {βpl₁ βpl₂ βpv₁ βpv₂ : ℝ} (hpl : βpl₁ ≤ βpl₂) (hpv : βpv₁ ≤ βpv₂) :
    decomposedBudgetedSet U βpl₁ βpv₁ ⊆ decomposedBudgetedSet U βpl₂ βpv₂ := by
  intro u hu; rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff,
    mem_decomposedPvSet_iff] at hu ⊢
  rcases hu with ⟨⟨hpl0, hplbox, hplsum⟩, ⟨hpv0, hpvbox, hpvsum⟩⟩
  exact ⟨⟨hpl0, hplbox, fun i ↦ (hplsum i).trans hpl⟩, ⟨hpv0, hpvbox, hpvsum.trans hpv⟩⟩

private lemma symmetricBudgetedSet_zero_eq_singleton {T : ℕ} {nom dev : Fin T → ℝ}
    (hdev : ∀ t, 0 < dev t ∧ dev t ≤ nom t) : symmetricBudgetedSet nom dev 0 = {nom} := by
  ext f; simp only [symmetricBudgetedSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, hsum⟩
    have hnonneg : ∀ t ∈ (Finset.univ : Finset (Fin T)), 0 ≤ |(f t - nom t) / dev t| :=
      fun _ _ ↦ abs_nonneg _
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
      (le_antisymm hsum (Finset.sum_nonneg hnonneg))
    ext t
    rcases div_eq_zero_iff.mp (abs_eq_zero.mp (hall t (Finset.mem_univ t))) with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 (hdev t).1.ne'
  · rintro rfl
    exact ⟨fun t ↦ by linarith [(hdev t).1, (hdev t).2], fun t ↦ by simp [(hdev t).1.le], by simp⟩

/-- At zero uncertainty budgets `βpl = 0` and `βpv = 0`, `decomposedBudgetedSet U 0 0` collapses
to the singleton consisting of the nominal forecast point `⟨U.nomPL, U.nomPV⟩`. -/
theorem decomposedBudgetedSet_zero_eq_singleton {B : Type*} {T : ℕ}
    {U : ForecastDeviation B T} (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) :
    decomposedBudgetedSet U 0 0 = {⟨U.nomPL, U.nomPV⟩} := by
  ext u; simp only [mem_decomposedBudgetedSet_iff, decomposedLoadSet_def, Set.mem_ofPred_eq,
    UncertaintyPoint.ext_iff, Set.mem_singleton_iff]
  have hs : ∀ i, busLoadSlice U i 0 = {U.nomPL i} := fun i ↦
    symmetricBudgetedSet_zero_eq_singleton (hPL i)
  have hpv : decomposedPvSet U 0 = {U.nomPV} := symmetricBudgetedSet_zero_eq_singleton hPV
  simp only [hs, hpv, Set.mem_singleton_iff, funext_iff]

/-- Nonemptiness characterization for `decomposedBudgetedSet U βpl βpv`: when `B` is nonempty
and `0 < dev ≤ nom`, `decomposedBudgetedSet U βpl βpv` is nonempty if and only if `0 ≤ βpl`
and `0 ≤ βpv`. -/
theorem decomposedBudgetedSet_nonempty_iff {B : Type*} {T : ℕ} [Nonempty B]
    {U : ForecastDeviation B T} (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) {βpl βpv : ℝ} :
    (decomposedBudgetedSet U βpl βpv).Nonempty ↔ 0 ≤ βpl ∧ 0 ≤ βpv := by
  constructor
  · rintro ⟨u, hu⟩; rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff,
      mem_decomposedPvSet_iff] at hu; obtain ⟨i₀⟩ := ‹Nonempty B›
    exact ⟨le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hu.1.2.2 i₀),
      le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hu.2.2.2⟩
  · rintro ⟨hβpl, hβpv⟩; exact ⟨⟨U.nomPL, U.nomPV⟩, decomposedBudgetedSet_mono hβpl hβpv
      (decomposedBudgetedSet_zero_eq_singleton hPL hPV ▸ Set.mem_singleton _)⟩

private lemma symmetricBudgetedSet_full_box {T : ℕ} {nom dev : Fin T → ℝ}
    (hdev : ∀ t, 0 < dev t ∧ dev t ≤ nom t) {β : ℝ} (hβ : (T : ℝ) ≤ β) :
    symmetricBudgetedSet nom dev β =
      {f : Fin T → ℝ | ∀ t, f t ∈ Set.Icc (nom t - dev t) (nom t + dev t)} := by
  ext f; simp only [symmetricBudgetedSet, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨_, hbox, _⟩ t ↦ ⟨by linarith [(abs_le.mp (hbox t)).1],
    by linarith [(abs_le.mp (hbox t)).2]⟩, fun hIcc ↦ ?_⟩
  have hbox : ∀ t, |f t - nom t| ≤ dev t := fun t ↦
    abs_le.mpr ⟨by linarith [(hIcc t).1], by linarith [(hIcc t).2]⟩
  refine ⟨fun t ↦ by linarith [(hIcc t).1, (hdev t).2], hbox, ?_⟩
  calc ∑ t : Fin T, |(f t - nom t) / dev t|
      ≤ ∑ _t : Fin T, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦
          abs_div_le_one_of_pos (hdev t).1 (hbox t)
    _ ≤ β := by simpa using hβ

/-- When both budgets `βpl` and `βpv` are at least the horizon length `T`, the budget constraints
are redundant and `decomposedBudgetedSet U βpl βpv` coincides with the full hyperrectangle
`[nom - dev, nom + dev]`. -/
theorem decomposedBudgetedSet_full_box {B : Type*} {T : ℕ}
    {U : ForecastDeviation B T} (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t) {βpl βpv : ℝ}
    (hβpl : (T : ℝ) ≤ βpl) (hβpv : (T : ℝ) ≤ βpv) :
    decomposedBudgetedSet U βpl βpv =
      {u : UncertaintyPoint B T |
        (∀ i t, u.pl i t ∈ Set.Icc (U.nomPL i t - U.devPL i t) (U.nomPL i t + U.devPL i t)) ∧
        (∀ t, u.pv t ∈ Set.Icc (U.nomPV t - U.devPV t) (U.nomPV t + U.devPV t))} := by
  ext u; simp only [mem_decomposedBudgetedSet_iff, decomposedLoadSet_def, Set.mem_ofPred_eq]
  have hs : ∀ i, busLoadSlice U i βpl =
      {f : Fin T → ℝ | ∀ t, f t ∈ Set.Icc (U.nomPL i t - U.devPL i t)
        (U.nomPL i t + U.devPL i t)} := fun i ↦ symmetricBudgetedSet_full_box (hPL i) hβpl
  have hpv : decomposedPvSet U βpv =
      {f : Fin T → ℝ | ∀ t, f t ∈ Set.Icc (U.nomPV t - U.devPV t) (U.nomPV t + U.devPV t)} :=
    symmetricBudgetedSet_full_box hPV hβpv
  simp only [hs, hpv, Set.mem_ofPred_eq]

/-- Embedding of the decomposed budgeted set `decomposedBudgetedSet U βpl βpv` into the coupled
joint budgeted set `jointBudgetedSet U (Fintype.card B * (βpl + βpv))`. -/
theorem decomposedBudgetedSet_subset_jointBudgetedSet {B : Type*} {T : ℕ} [Fintype B]
    (U : ForecastDeviation B T) (βpl βpv : ℝ) :
    decomposedBudgetedSet U βpl βpv ⊆ jointBudgetedSet U (Fintype.card B * (βpl + βpv)) := by
  intro u hu; rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff,
    mem_decomposedPvSet_iff] at hu
  rcases hu with ⟨⟨hpl0, hplbox, hplsum⟩, ⟨hpv0, hpvbox, hpvsum⟩⟩
  refine ⟨hpv0, hpl0, hpvbox, hplbox, ?_⟩
  calc ∑ i : B, ∑ t : Fin T,
        (|(u.pv t - U.nomPV t) / U.devPV t| + |(u.pl i t - U.nomPL i t) / U.devPL i t|)
      = ∑ i : B, ((∑ t : Fin T, |(u.pv t - U.nomPV t) / U.devPV t|) +
          (∑ t : Fin T, |(u.pl i t - U.nomPL i t) / U.devPL i t|)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib
    _ ≤ ∑ _i : B, (βpv + βpl) := Finset.sum_le_sum fun i _ ↦ add_le_add hpvsum (hplsum i)
    _ = (Fintype.card B : ℝ) * (βpl + βpv) := by simp; ring

end BridgesAndStructure

/-! ### Binary extreme points and worst-case maximization -/

section ExtremePointsAndMaximization

private lemma eq_of_convex_comb_pm_one {a b x₁ x₂ z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hx₁ : |x₁| ≤ 1) (hx₂ : |x₂| ≤ 1) (hcomb : a * x₁ + b * x₂ = z)
    (hz : z = 1 ∨ z = -1) : x₁ = z := by
  rcases hz with rfl | rfl <;>
    [have := (abs_le.mp hx₁).2; have := (abs_le.mp hx₁).1] <;>
    [have := (abs_le.mp hx₂).2; have := (abs_le.mp hx₂).1] <;> nlinarith

private lemma symmetricRealize_mem_symmetricBudgetedSet {T : ℕ} {nom dev : Fin T → ℝ}
    (hdev : ∀ t, 0 < dev t ∧ dev t ≤ nom t) {β : ℝ} {uPlus uMinus : Fin T → ℝ}
    (huP : ∀ t, Optimization.IsBinary (uPlus t)) (huM : ∀ t, Optimization.IsBinary (uMinus t))
    (hsum : ∑ t : Fin T, (uPlus t + uMinus t) ≤ β) :
    (fun t ↦ nom t + dev t * uPlus t - dev t * uMinus t) ∈ symmetricBudgetedSet nom dev β := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · have h1 := (huP t).nonneg; have h2 := (huM t).le_one; nlinarith [(hdev t).1, (hdev t).2]
  · have hdiff : (nom t + dev t * uPlus t - dev t * uMinus t) - nom t =
        dev t * (uPlus t - uMinus t) := by ring
    have habs : |uPlus t - uMinus t| ≤ 1 := abs_le.mpr
      ⟨by linarith [(huP t).nonneg, (huM t).le_one], by linarith [(huP t).le_one, (huM t).nonneg]⟩
    rw [hdiff, abs_mul, abs_of_pos (hdev t).1]; exact mul_le_of_le_one_right (hdev t).1.le habs
  · refine le_trans (Finset.sum_le_sum fun t _ ↦ ?_) hsum
    have hdiv : ((nom t + dev t * uPlus t - dev t * uMinus t) - nom t) / dev t =
        uPlus t - uMinus t := by
      have hne := (hdev t).1.ne'; field_simp; ring
    rw [hdiv, abs_le]
    exact ⟨by linarith [(huP t).nonneg, (huM t).nonneg],
      by linarith [(huP t).nonneg, (huM t).nonneg]⟩

/-- Every valid binary uncertainty choice `c` realizes an element of `decomposedBudgetedSet`. -/
theorem realizeBinaryUnc_mem_decomposedBudgetedSet {B : Type*} {T : ℕ}
    {U : ForecastDeviation B T} (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    {βpl βpv : ℝ} {c : BinaryUncChoice B T} (hc : IsBudgetedBinaryChoice βpl βpv c) :
    realizeBinaryUnc U c ∈ decomposedBudgetedSet U βpl βpv := by
  rw [isBudgetedBinaryChoice_iff] at hc
  rcases hc with ⟨huP, huM, hvP, hvM, _, _, hsumPV, hsumPL⟩
  rw [mem_decomposedBudgetedSet_iff, decomposedLoadSet_def, Set.mem_ofPred_eq]
  exact ⟨fun i ↦ symmetricRealize_mem_symmetricBudgetedSet (hPL i) (hvP i) (hvM i) (hsumPL i),
    symmetricRealize_mem_symmetricBudgetedSet hPV huP huM hsumPV⟩

private lemma abs_normalized_mem_extremePoints_budgetPolytope {T : ℕ} {nom dev : Fin T → ℝ}
    (hdev : ∀ t, 0 < dev t ∧ dev t ≤ nom t) {Γ : ℝ} {f : Fin T → ℝ}
    (hf : f ∈ (symmetricBudgetedSet nom dev Γ).extremePoints ℝ) :
    (fun t ↦ |(f t - nom t) / dev t|) ∈
      (PaperLib.Optimization.budgetPolytope (Fin T) Γ).extremePoints ℝ := by
  rcases extremePoints_subset hf with ⟨_, hfbox, hfsum⟩
  let δ : Fin T → ℝ := fun t ↦ |(f t - nom t) / dev t|
  let s : Fin T → ℝ := fun t ↦ if nom t ≤ f t then 1 else -1
  have hsabs : ∀ t, |s t| = 1 := fun t ↦ by by_cases h : nom t ≤ f t <;> simp [s, h]
  have hs_mul : ∀ t, s t * δ t = (f t - nom t) / dev t := fun t ↦ by
    by_cases h : nom t ≤ f t
    · simp [s, δ, h, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (hdev t).1.le)]
    · simp [s, δ, h, abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr (not_le.mp h)) (hdev t).1)]
  have hf_eq : ∀ t, f t = nom t + s t * dev t * δ t := fun t ↦ by
    calc f t = nom t + dev t * ((f t - nom t) / dev t) := by
          rw [mul_div_cancel₀ _ (hdev t).1.ne']; ring
      _ = nom t + s t * dev t * δ t := by rw [← hs_mul t]; ring
  have hδ_mem : δ ∈ PaperLib.Optimization.budgetPolytope (Fin T) Γ :=
    PaperLib.Optimization.mem_budgetPolytope_iff.mpr
      ⟨fun t ↦ ⟨abs_nonneg _, abs_div_le_one_of_pos (hdev t).1 (hfbox t)⟩, hfsum⟩
  refine mem_extremePoints_iff_left.mpr ⟨hδ_mem, fun δ₁ hδ₁ δ₂ hδ₂ hseg ↦ ?_⟩
  rw [PaperLib.Optimization.mem_budgetPolytope_iff] at hδ₁ hδ₂
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hmem_of : ∀ δ' : Fin T → ℝ, (∀ t, 0 ≤ δ' t ∧ δ' t ≤ 1) → ∑ t, δ' t ≤ Γ →
      (fun t ↦ nom t + s t * dev t * δ' t) ∈ symmetricBudgetedSet nom dev Γ :=
    fun δ' hbox' hsum' ↦ by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · have h1 : -dev t ≤ s t * dev t * δ' t := by
        by_cases h : nom t ≤ f t
        · simp only [s, h, ↓reduceIte, one_mul]; nlinarith [(hdev t).1, (hbox' t).1]
        · simp only [s, h, ↓reduceIte]; nlinarith [(hdev t).1, (hbox' t).2]
      linarith [(hdev t).2]
    · have hdiff : (nom t + s t * dev t * δ' t) - nom t = s t * dev t * δ' t := by ring
      rw [hdiff, abs_mul, abs_mul, hsabs t, one_mul, abs_of_pos (hdev t).1,
        abs_of_nonneg (hbox' t).1]; exact mul_le_of_le_one_right (hdev t).1.le (hbox' t).2
    · refine le_trans (Finset.sum_le_sum fun t _ ↦ ?_) hsum'
      have hdiv : ((nom t + s t * dev t * δ' t) - nom t) / dev t = s t * δ' t := by
        have hne := (hdev t).1.ne'; field_simp; ring
      rw [hdiv, abs_mul, hsabs t, one_mul, abs_of_nonneg (hbox' t).1]
  have hf1 : (fun t ↦ nom t + s t * dev t * δ₁ t) = f := by
    refine hf.2 (hmem_of δ₁ hδ₁.1 hδ₁.2) (hmem_of δ₂ hδ₂.1 hδ₂.2)
      ⟨a, b, ha, hb, hab, funext fun t ↦ ?_⟩
    have hct : a * δ₁ t + b * δ₂ t = δ t := by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (nom t + s t * dev t * δ₁ t) + b * (nom t + s t * dev t * δ₂ t)
        = (a + b) * nom t + s t * dev t * (a * δ₁ t + b * δ₂ t) := by ring
      _ = f t := by rw [hab, hct, one_mul, ← hf_eq t]
  ext t; have hne : s t * dev t ≠ 0 := mul_ne_zero
    (by by_cases h : nom t ≤ f t <;> simp [s, h]) (hdev t).1.ne'
  exact mul_left_cancel₀ hne (add_left_cancel ((congrFun hf1 t).trans (hf_eq t) :
    nom t + s t * dev t * δ₁ t = nom t + s t * dev t * δ t))

private lemma isBinary_ite_left {a : ℝ} (P : Prop) [Decidable P] (ha : Optimization.IsBinary a) :
    Optimization.IsBinary (if P then a else 0) := by
  split_ifs <;> [exact ha; exact Optimization.isBinary_zero]

private lemma isBinary_ite_right {a : ℝ} (P : Prop) [Decidable P] (ha : Optimization.IsBinary a) :
    Optimization.IsBinary (if P then 0 else a) := by
  split_ifs <;> [exact Optimization.isBinary_zero; exact ha]

private lemma ite_add_ite_zero (P : Prop) [Decidable P] (x : ℝ) :
    (if P then x else 0) + (if P then 0 else x) = x := by
  split_ifs <;> simp

/-- Disjoint binary decomposition of any extreme point of `decomposedPvSet U Γ` for arbitrary
real budget `Γ : ℝ` via `Optimization.mem_extremePoints_budgetPolytope_imp_exists_disjoint_binary`.
-/
theorem mem_extremePoints_decomposedPvSet_imp_exists_disjoint_binary {B : Type*} {T : ℕ}
    {U : ForecastDeviation B T} (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    {Γ : ℝ} {pv : Fin T → ℝ} (hpv : pv ∈ (decomposedPvSet U Γ).extremePoints ℝ) :
    ∃ uPlus uMinus vPlus vMinus : Fin T → ℝ,
      (∀ t, Optimization.IsBinary (uPlus t)) ∧ (∀ t, Optimization.IsBinary (uMinus t)) ∧
      (∀ t, Optimization.IsBinary (vPlus t)) ∧ (∀ t, Optimization.IsBinary (vMinus t)) ∧
      (∀ t, uPlus t + uMinus t + vPlus t + vMinus t ≤ 1) ∧
      ∑ t, (uPlus t + uMinus t) ≤ (⌊Γ⌋ : ℝ) ∧ ∑ t, (vPlus t + vMinus t) ≤ 1 ∧
      ∀ t, pv t = U.nomPV t +
        U.devPV t * (uPlus t - uMinus t + (Γ - (⌊Γ⌋ : ℝ)) * (vPlus t - vMinus t)) := by
  classical
  obtain ⟨u, v, hu, hv, huv, hsumu, hsumv, hdecomp⟩ :=
    PaperLib.Optimization.mem_extremePoints_budgetPolytope_imp_exists_disjoint_binary
      (abs_normalized_mem_extremePoints_budgetPolytope hPV hpv)
  let uPlus : Fin T → ℝ := fun t ↦ if U.nomPV t ≤ pv t then u t else 0
  let uMinus : Fin T → ℝ := fun t ↦ if U.nomPV t ≤ pv t then 0 else u t
  let vPlus : Fin T → ℝ := fun t ↦ if U.nomPV t ≤ pv t then v t else 0
  let vMinus : Fin T → ℝ := fun t ↦ if U.nomPV t ≤ pv t then 0 else v t
  have hu_sum : ∀ t, uPlus t + uMinus t = u t := fun t ↦ ite_add_ite_zero _ _
  have hv_sum : ∀ t, vPlus t + vMinus t = v t := fun t ↦ ite_add_ite_zero _ _
  refine ⟨uPlus, uMinus, vPlus, vMinus,
    fun t ↦ isBinary_ite_left _ (hu t), fun t ↦ isBinary_ite_right _ (hu t),
    fun t ↦ isBinary_ite_left _ (hv t), fun t ↦ isBinary_ite_right _ (hv t),
    fun t ↦ by linarith [hu_sum t, hv_sum t, huv t],
    by simp_rw [hu_sum]; exact hsumu, by simp_rw [hv_sum]; exact hsumv, fun t ↦ ?_⟩
  have hdt := hdecomp t
  by_cases h : U.nomPV t ≤ pv t
  · rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (hPV t).1.le)] at hdt
    simp only [uPlus, uMinus, vPlus, vMinus, h, ↓reduceIte, sub_zero]
    rw [← hdt, mul_div_cancel₀ _ (hPV t).1.ne']; ring
  · rw [abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr (not_le.mp h)) (hPV t).1)] at hdt
    simp only [uPlus, uMinus, vPlus, vMinus, h, ↓reduceIte, zero_sub]
    have hcomb : -u t + (Γ - (⌊Γ⌋ : ℝ)) * -v t = (pv t - U.nomPV t) / U.devPV t := by linarith
    rw [hcomb, mul_div_cancel₀ _ (hPV t).1.ne']; ring

/-- Exact extreme-point characterization of `decomposedPvSet U (k : ℝ)` for an integer budget
`k : ℕ`: `pv` is an extreme point if and only if it is realized by disjoint binary indicators
`(uPlus, uMinus)` with active deviation count `min T k`. -/
theorem mem_extremePoints_decomposedPvSet_iff_binary {B : Type*} {T : ℕ}
    {U : ForecastDeviation B T} (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (k : ℕ) {pv : Fin T → ℝ} :
    pv ∈ (decomposedPvSet U (k : ℝ)).extremePoints ℝ ↔
      ∃ uPlus uMinus : Fin T → ℝ,
        (∀ t, Optimization.IsBinary (uPlus t)) ∧ (∀ t, Optimization.IsBinary (uMinus t)) ∧
        (∀ t, uPlus t + uMinus t ≤ 1) ∧ ∑ t, (uPlus t + uMinus t) = (min T k : ℝ) ∧
        ∀ t, pv t = U.nomPV t + U.devPV t * uPlus t - U.devPV t * uMinus t := by
  classical
  constructor
  · intro hpv
    obtain ⟨hbin, hsum⟩ :=
      PaperLib.Optimization.mem_extremePoints_budgetPolytope_iff_isBinary_of_int.mp
        (show (fun t ↦ |(pv t - U.nomPV t) / U.devPV t|) ∈
          (PaperLib.Optimization.budgetPolytope (Fin T) ((k : ℤ) : ℝ)).extremePoints ℝ by
          simpa using abs_normalized_mem_extremePoints_budgetPolytope hPV hpv)
    let δ : Fin T → ℝ := fun t ↦ |(pv t - U.nomPV t) / U.devPV t|
    let uPlus : Fin T → ℝ := fun t ↦ if U.nomPV t ≤ pv t then δ t else 0
    let uMinus : Fin T → ℝ := fun t ↦ if U.nomPV t ≤ pv t then 0 else δ t
    have hu_sum : ∀ t, uPlus t + uMinus t = δ t := fun t ↦ ite_add_ite_zero _ _
    let S : Finset (Fin T) := Finset.univ.filter fun t ↦ δ t = 1
    have hScard : (S.card : ℝ) = ∑ t : Fin T, δ t := by
      calc (S.card : ℝ) = ∑ t : Fin T, if δ t = 1 then (1 : ℝ) else 0 := by simp [S]
        _ = ∑ t : Fin T, δ t := Finset.sum_congr rfl fun t _ ↦ by
            rcases hbin t with hb | hb <;> [change δ t = 0 at hb; change δ t = 1 at hb] <;>
              (rw [hb]; norm_num)
    have hS_eq : S.card = min T k := by
      refine le_antisymm (le_min (by simpa using Finset.card_le_univ S)
        (by exact_mod_cast (by rw [hScard]; exact_mod_cast hsum : (S.card : ℝ) ≤ k)))
        (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin T, t₀ ∉ S := by
        by_contra hall; push Not at hall
        have hcard : S.card = T := by
          simpa using congrArg Finset.card (Finset.eq_univ_iff_forall.mpr hall)
        exact absurd (lt_of_lt_of_le hlt (min_le_left _ _)) (by omega)
      have hδ0 : δ t₀ = 0 := (hbin t₀).eq_zero_of_ne_one fun h1 ↦
        ht₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, h1⟩)
      have hpv0 : pv t₀ = U.nomPV t₀ := by
        rcases div_eq_zero_iff.mp (abs_eq_zero.mp hδ0) with hsub | hdev0
        · exact sub_eq_zero.mp hsub
        · exact absurd hdev0 (hPV t₀).1.ne'
      have hmem_pm : ∀ σ : ℝ, |σ| = 1 →
          Function.update pv t₀ (U.nomPV t₀ + σ * U.devPV t₀) ∈ decomposedPvSet U (k : ℝ) := by
        intro σ hσ; rcases extremePoints_subset hpv with ⟨hpv_nonneg, hpv_box, _⟩
        refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
        · by_cases ht : t = t₀
          · subst ht; simp only [Function.update_self]
            nlinarith [(abs_le.mp hσ.le).1, (hPV t).1, (hPV t).2]
          · simp [ht, hpv_nonneg t]
        · by_cases ht : t = t₀
          · subst ht; simp [add_sub_cancel_left, abs_mul, hσ, abs_of_pos (hPV t).1]
          · simp [ht, hpv_box t]
        · have hterm : ∀ t : Fin T,
              |(Function.update pv t₀ (U.nomPV t₀ + σ * U.devPV t₀) t - U.nomPV t) /
                U.devPV t| = if t = t₀ then 1 else δ t := fun t ↦ by
            by_cases ht : t = t₀
            · subst ht; simp [add_sub_cancel_left, mul_div_cancel_right₀ _ (hPV t).1.ne', hσ]
            · simp [ht, δ]
          simp_rw [hterm]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
          simp only [↓reduceIte]
          have hrest : ∑ t ∈ Finset.univ.erase t₀, (if t = t₀ then (1 : ℝ) else δ t) =
              ∑ t ∈ Finset.univ.erase t₀, δ t :=
            Finset.sum_congr rfl fun t ht ↦ by simp [Finset.ne_of_mem_erase ht]
          have hsum_erase : ∑ t ∈ Finset.univ.erase t₀, δ t = (S.card : ℝ) := by
            have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin T)) δ (Finset.mem_univ t₀)
            rw [hδ0, zero_add] at h1; rw [h1, hScard]
          have hltk : S.card < k := lt_of_lt_of_le hlt (min_le_right _ _)
          rw [hrest, hsum_erase]; exact_mod_cast (by omega : 1 + S.card ≤ k)
      have heq := hpv.2 (hmem_pm 1 (by norm_num)) (hmem_pm (-1) (by norm_num))
        ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, funext fun t ↦ ?_⟩
      · have ht0_eq := congrFun heq t₀
        simp only [Function.update_self, one_mul] at ht0_eq; linarith [(hPV t₀).1, hpv0]
      · by_cases ht : t = t₀
        · subst ht; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self]
          linarith
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne ht]; ring
    refine ⟨uPlus, uMinus, fun t ↦ isBinary_ite_left _ (hbin t),
      fun t ↦ isBinary_ite_right _ (hbin t), fun t ↦ by rw [hu_sum t]; exact (hbin t).le_one,
      by simp_rw [hu_sum]; rw [← hScard, hS_eq, Nat.cast_min], fun t ↦ ?_⟩
    by_cases h : U.nomPV t ≤ pv t
    · simp only [uPlus, uMinus, δ, h, ↓reduceIte,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr h) (hPV t).1.le), mul_zero, sub_zero]
      rw [mul_div_cancel₀ _ (hPV t).1.ne']; ring
    · simp only [uPlus, uMinus, δ, h, ↓reduceIte,
        abs_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr (not_le.mp h)) (hPV t).1),
        mul_zero, add_zero]
      rw [mul_neg, mul_div_cancel₀ _ (hPV t).1.ne']; ring
  · rintro ⟨uPlus, uMinus, huP, huM, hdisj, hsum, hpv⟩
    have hsum_le : ∑ t : Fin T, (uPlus t + uMinus t) ≤ (k : ℝ) := by
      rw [hsum]; exact_mod_cast Nat.min_le_right T k
    refine mem_extremePoints_iff_left.mpr ⟨(funext hpv) ▸
      symmetricRealize_mem_symmetricBudgetedSet hPV huP huM hsum_le,
      fun pv₁ hpv₁ pv₂ hpv₂ hseg ↦ ?_⟩
    rcases hpv₁ with ⟨_, hpv1_box, hpv1_sum⟩; rcases hpv₂ with ⟨_, hpv2_box, _⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    let z : Fin T → ℝ := fun t ↦ uPlus t - uMinus t
    let z₁ : Fin T → ℝ := fun t ↦ (pv₁ t - U.nomPV t) / U.devPV t
    let z₂ : Fin T → ℝ := fun t ↦ (pv₂ t - U.nomPV t) / U.devPV t
    have hz_abs : ∀ t, |z t| = uPlus t + uMinus t := fun t ↦ by
      rcases huP t with hP | hP <;> rcases huM t with hM | hM <;>
        first | (exfalso; linarith [hdisj t]) | simp [z, hP, hM]
    have hz_comb : ∀ t, a * z₁ t + b * z₂ t = z t := fun t ↦ by
      have hct : a * pv₁ t + b * pv₂ t = pv t := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hcomb t
      have h1 : pv₁ t = U.nomPV t + U.devPV t * z₁ t := by
        rw [mul_div_cancel₀ _ (hPV t).1.ne']; ring
      have h2 : pv₂ t = U.nomPV t + U.devPV t * z₂ t := by
        rw [mul_div_cancel₀ _ (hPV t).1.ne']; ring
      have h0 : pv t = U.nomPV t + U.devPV t * z t := by rw [hpv t]; simp only [z]; ring
      exact mul_left_cancel₀ (hPV t).1.ne' (by
        calc U.devPV t * (a * z₁ t + b * z₂ t)
            = a * (U.nomPV t + U.devPV t * z₁ t) + b * (U.nomPV t + U.devPV t * z₂ t) -
                (a + b) * U.nomPV t := by ring
          _ = U.devPV t * z t := by rw [← h1, ← h2, hct, hab, one_mul, h0]; ring)
    have hnz_eq : ∀ t, z t ≠ 0 → z₁ t = z t := fun t hzt ↦ by
      have hzpm : z t = 1 ∨ z t = -1 := by
        rcases huP t with hP | hP <;> rcases huM t with hM | hM
        · exact absurd (by simp [z, hP, hM]) hzt
        · exact Or.inr (by simp [z, hP, hM])
        · exact Or.inl (by simp [z, hP, hM])
        · exfalso; linarith [hdisj t]
      exact eq_of_convex_comb_pm_one ha hb hab (abs_div_le_one_of_pos (hPV t).1 (hpv1_box t))
        (abs_div_le_one_of_pos (hPV t).1 (hpv2_box t)) (hz_comb t) hzpm
    have hz1_eq : ∀ t, z₁ t = z t := fun t ↦ by
      by_cases hzt : z t = 0
      · have hle_abs : ∀ s : Fin T, |z s| ≤ |z₁ s| := fun s ↦ by
          by_cases hzs : z s = 0 <;> [simp [hzs]; rw [hnz_eq s hzs]]
        have hsum_le1 : ∑ s : Fin T, |z₁ s| ≤ min (T : ℝ) (k : ℝ) :=
          le_min ((Finset.sum_le_sum fun s _ ↦
            abs_div_le_one_of_pos (hPV s).1 (hpv1_box s)).trans_eq (by simp)) hpv1_sum
        have hsum_eq : ∑ s : Fin T, (|z₁ s| - |z s|) = 0 := by
          rw [Finset.sum_sub_distrib, sub_eq_zero]
          exact le_antisymm (hsum_le1.trans_eq (by simp_rw [hz_abs]; exact hsum.symm))
            (Finset.sum_le_sum fun s _ ↦ hle_abs s)
        have hterm0 : |z₁ t| - |z t| = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sub_nonneg.mpr (hle_abs s)).mp
            hsum_eq t (Finset.mem_univ t)
        exact (abs_eq_zero.mp (by linarith [show |z t| = 0 by simp [hzt]])).trans hzt.symm
      · exact hnz_eq t hzt
    ext t; have h1 : pv₁ t = U.nomPV t + U.devPV t * z₁ t := by
      rw [mul_div_cancel₀ _ (hPV t).1.ne']; ring
    rw [h1, hz1_eq t, hpv t]; simp only [z]; ring

private lemma exists_binary_ge_sum_symmetricBudgetedSet {T : ℕ} {nom dev : Fin T → ℝ}
    (hdev : ∀ t, 0 < dev t ∧ dev t ≤ nom t) (k : ℕ) (w : Fin T → ℝ)
    {f : Fin T → ℝ} (hf : f ∈ symmetricBudgetedSet nom dev (k : ℝ)) :
    ∃ uPlus uMinus : Fin T → ℝ,
      (∀ t, Optimization.IsBinary (uPlus t)) ∧ (∀ t, Optimization.IsBinary (uMinus t)) ∧
      (∀ t, uPlus t + uMinus t ≤ 1) ∧ ∑ t, (uPlus t + uMinus t) ≤ (k : ℝ) ∧
      ∑ t, w t * f t ≤ ∑ t, w t * (nom t + dev t * uPlus t - dev t * uMinus t) := by
  classical
  rcases hf with ⟨_, hfbox, hfsum⟩; let a : Fin T → ℝ := fun t ↦ w t * dev t
  obtain ⟨δStar, hδStar_ext, hδStar_max⟩ :=
    PaperLib.Optimization.exists_mem_extremePoints_budgetPolytope_isGreatest
      (Nat.cast_nonneg k) (fun t ↦ |a t|)
  obtain ⟨hbin, hsum_δ⟩ :=
    PaperLib.Optimization.mem_extremePoints_budgetPolytope_iff_isBinary_of_int.mp
      (show δStar ∈ (PaperLib.Optimization.budgetPolytope (Fin T) ((k : ℤ) : ℝ)).extremePoints ℝ by
        simpa using hδStar_ext)
  let δ : Fin T → ℝ := fun t ↦ |(f t - nom t) / dev t|
  have hδ_mem : δ ∈ PaperLib.Optimization.budgetPolytope (Fin T) (k : ℝ) :=
    PaperLib.Optimization.mem_budgetPolytope_iff.mpr
      ⟨fun t ↦ ⟨abs_nonneg _, abs_div_le_one_of_pos (hdev t).1 (hfbox t)⟩, hfsum⟩
  let uPlus : Fin T → ℝ := fun t ↦ if 0 ≤ a t then δStar t else 0
  let uMinus : Fin T → ℝ := fun t ↦ if 0 ≤ a t then 0 else δStar t
  have hu_sum : ∀ t, uPlus t + uMinus t = δStar t := fun t ↦ ite_add_ite_zero _ _
  have ha_mul : ∀ t, a t * (uPlus t - uMinus t) = |a t| * δStar t := fun t ↦ by
    by_cases h : 0 ≤ a t
    · simp [uPlus, uMinus, h, abs_of_nonneg h]
    · simp [uPlus, uMinus, h, abs_of_neg (not_le.mp h)]
  refine ⟨uPlus, uMinus, fun t ↦ isBinary_ite_left _ (hbin t),
    fun t ↦ isBinary_ite_right _ (hbin t), fun t ↦ by rw [hu_sum t]; exact (hbin t).le_one,
    by simp_rw [hu_sum]; exact_mod_cast hsum_δ, ?_⟩
  have hstep1 : ∑ t : Fin T, w t * f t ≤
      (∑ t : Fin T, w t * nom t) + ∑ t : Fin T, |a t| * δ t := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun t _ ↦ ?_
    have hmul : dev t * ((f t - nom t) / dev t) = f t - nom t :=
      mul_div_cancel₀ _ (hdev t).1.ne'
    have h1 : w t * f t = w t * nom t + a t * ((f t - nom t) / dev t) := by
      simp only [a]; rw [mul_assoc (w t), hmul]; ring
    linarith [show a t * ((f t - nom t) / dev t) ≤ |a t| * δ t from
      (le_abs_self _).trans_eq (abs_mul _ _)]
  have hstep2 : ∑ t : Fin T, |a t| * δ t ≤ ∑ t : Fin T, |a t| * δStar t :=
    hδStar_max.2 ⟨δ, hδ_mem, rfl⟩
  have hstep3 : (∑ t : Fin T, w t * nom t) + ∑ t : Fin T, |a t| * δStar t =
      ∑ t : Fin T, w t * (nom t + dev t * uPlus t - dev t * uMinus t) := by
    simp_rw [← ha_mul]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [a]; ring
  linarith

private lemma finite_binary_fun (ι : Type*) [Finite ι] :
    ({u : ι → ℝ | ∀ i, Optimization.IsBinary (u i)}).Finite := by
  have hbin : ({x : ℝ | Optimization.IsBinary x}).Finite := by
    rw [show {x : ℝ | Optimization.IsBinary x} = {0, 1} by ext x; simp [Optimization.isBinary_iff]]
    exact (Set.finite_singleton 1).insert 0
  exact Set.Finite.pi' fun _ ↦ hbin

private lemma sSup_image_eq_of_finite_upper {α β : Type*} (S : Set α) (Tset : Set β)
    (hSne : S.Nonempty) (hSfin : S.Finite) (f : α → ℝ) (g : β → ℝ)
    (hsub : f '' S ⊆ g '' Tset) (hup : ∀ y ∈ g '' Tset, ∃ z ∈ f '' S, y ≤ z) :
    sSup (g '' Tset) = sSup (f '' S) := by
  have himg_fin : (f '' S).Finite := hSfin.image f
  obtain ⟨m, hm_mem, hm_max⟩ := himg_fin.toFinset.exists_max_image id
    ((Set.Finite.toFinset_nonempty himg_fin).mpr (hSne.image f))
  rw [Set.Finite.mem_toFinset] at hm_mem
  have hm_S : IsGreatest (f '' S) m :=
    ⟨hm_mem, fun y hy ↦ hm_max y ((Set.Finite.mem_toFinset himg_fin).mpr hy)⟩
  have hm_T : IsGreatest (g '' Tset) m := ⟨hsub hm_mem, fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := hup y hy; exact hyz.trans (hm_S.2 hz)⟩
  rw [hm_T.csSup_eq, hm_S.csSup_eq]

/-- Worst-case affine maximization over `decomposedPvSet U (k : ℝ)` for an integer budget `k : ℕ`
equals the maximum over valid binary upward/downward PV deviation choices `(uPlus, uMinus)`. -/
theorem sSup_decomposedPvSet_affine_eq_max_binary {B : Type*} {T : ℕ}
    {U : ForecastDeviation B T} (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (k : ℕ) (c₀ : ℝ) (w : Fin T → ℝ) :
    sSup ((fun pv ↦ c₀ + ∑ t, w t * pv t) '' decomposedPvSet U (k : ℝ)) =
      sSup ((fun p : (Fin T → ℝ) × (Fin T → ℝ) ↦
        c₀ + ∑ t, w t * (U.nomPV t + U.devPV t * p.1 t - U.devPV t * p.2 t)) ''
        {p | (∀ t, Optimization.IsBinary (p.1 t)) ∧ (∀ t, Optimization.IsBinary (p.2 t)) ∧
             (∀ t, p.1 t + p.2 t ≤ 1) ∧ ∑ t, (p.1 t + p.2 t) ≤ (k : ℝ)}) := by
  let P : Set ((Fin T → ℝ) × (Fin T → ℝ)) :=
    {p | (∀ t, Optimization.IsBinary (p.1 t)) ∧ (∀ t, Optimization.IsBinary (p.2 t)) ∧
         (∀ t, p.1 t + p.2 t ≤ 1) ∧ ∑ t, (p.1 t + p.2 t) ≤ (k : ℝ)}
  let realize : (Fin T → ℝ) × (Fin T → ℝ) → (Fin T → ℝ) :=
    fun p t ↦ U.nomPV t + U.devPV t * p.1 t - U.devPV t * p.2 t
  refine sSup_image_eq_of_finite_upper P (decomposedPvSet U (k : ℝ))
    ⟨(0, 0), fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
      fun _ ↦ by norm_num, by simp⟩
    ((finite_binary_fun (Fin T)).prod (finite_binary_fun (Fin T)) |>.subset
      fun p hp ↦ ⟨hp.1, hp.2.1⟩)
    (fun p ↦ c₀ + ∑ t, w t * realize p t) (fun pv ↦ c₀ + ∑ t, w t * pv t) ?_ ?_
  · rintro y ⟨p, hp, rfl⟩
    exact ⟨realize p, symmetricRealize_mem_symmetricBudgetedSet hPV hp.1 hp.2.1 hp.2.2.2, rfl⟩
  · rintro y ⟨pv, hpv, rfl⟩
    obtain ⟨uPlus, uMinus, huP, huM, hdisj, hsum, hle⟩ :=
      exists_binary_ge_sum_symmetricBudgetedSet hPV k w hpv
    exact ⟨_, ⟨(uPlus, uMinus), ⟨huP, huM, hdisj, hsum⟩, rfl⟩, add_le_add_right hle c₀⟩

/-- Worst-case bilinear maximization over `decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ)` for
integer budgets `kpl, kpv : ℕ` equals the maximum over `IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ)`.
-/
theorem sSup_decomposedBudgetedSet_bilinear_eq_max_binary {B : Type*} {T : ℕ} [Fintype B]
    {U : ForecastDeviation B T} (hPL : ∀ i t, 0 < U.devPL i t ∧ U.devPL i t ≤ U.nomPL i t)
    (hPV : ∀ t, 0 < U.devPV t ∧ U.devPV t ≤ U.nomPV t)
    (kpl kpv : ℕ) (wPL : B → Fin T → ℝ) (wPV : B → Fin T → ℝ) :
    sSup ((fun u : UncertaintyPoint B T ↦
      ∑ i, ∑ t, (wPL i t * u.pl i t + wPV i t * u.pv t)) ''
      decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ)) =
    sSup ((fun c : BinaryUncChoice B T ↦
      ∑ i, ∑ t, (wPL i t * (realizeBinaryUnc U c).pl i t +
        wPV i t * (realizeBinaryUnc U c).pv t)) ''
      {c | IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) c}) := by
  classical
  let obj : UncertaintyPoint B T → ℝ :=
    fun u ↦ ∑ i, ∑ t, (wPL i t * u.pl i t + wPV i t * u.pv t)
  let C : Set (BinaryUncChoice B T) := {c | IsBudgetedBinaryChoice (kpl : ℝ) (kpv : ℝ) c}
  have hC_ne : C.Nonempty := ⟨⟨0, 0, 0, 0⟩, by
    rw [Set.mem_ofPred_eq, isBudgetedBinaryChoice_iff]
    exact ⟨fun _ ↦ Optimization.isBinary_zero, fun _ ↦ Optimization.isBinary_zero,
      fun _ _ ↦ Optimization.isBinary_zero, fun _ _ ↦ Optimization.isBinary_zero,
      fun _ ↦ by norm_num, fun _ _ ↦ by norm_num, by simp, fun _ ↦ by simp⟩⟩
  have hC_fin : C.Finite := by
    let toTuple : BinaryUncChoice B T →
        ((Fin T → ℝ) × (Fin T → ℝ)) × ((B × Fin T → ℝ) × (B × Fin T → ℝ)) :=
      fun c ↦ ((c.uPlus, c.uMinus), (Function.uncurry c.vPlus, Function.uncurry c.vMinus))
    have hinj : Function.Injective toTuple := fun c₁ c₂ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h1 with ⟨hu1, hu2⟩
      rcases Prod.mk.inj h2 with ⟨hv1, hv2⟩; cases c₁; cases c₂
      simp only [BinaryUncChoice.mk.injEq] at hu1 hu2 hv1 hv2 ⊢
      exact ⟨hu1, hu2, funext₂ fun i t ↦ congrFun hv1 (i, t),
        funext₂ fun i t ↦ congrFun hv2 (i, t)⟩
    have hprod_fin := ((finite_binary_fun (Fin T)).prod (finite_binary_fun (Fin T))).prod
      ((finite_binary_fun (B × Fin T)).prod (finite_binary_fun (B × Fin T)))
    refine Set.Finite.of_finite_image (hprod_fin.subset ?_) hinj.injOn
    rintro _ ⟨c, hc, rfl⟩; rw [Set.mem_ofPred_eq, isBudgetedBinaryChoice_iff] at hc
    exact ⟨⟨hc.1, hc.2.1⟩, ⟨fun p ↦ hc.2.2.1 p.1 p.2, fun p ↦ hc.2.2.2.1 p.1 p.2⟩⟩
  refine sSup_image_eq_of_finite_upper C (decomposedBudgetedSet U (kpl : ℝ) (kpv : ℝ))
    hC_ne hC_fin (fun c ↦ obj (realizeBinaryUnc U c)) obj ?_ ?_
  · rintro y ⟨c, hc, rfl⟩
    exact ⟨realizeBinaryUnc U c, realizeBinaryUnc_mem_decomposedBudgetedSet hPL hPV hc, rfl⟩
  · rintro y ⟨u, hu, rfl⟩
    rw [mem_decomposedBudgetedSet_iff, decomposedLoadSet_def, Set.mem_ofPred_eq] at hu
    rcases hu with ⟨hpl, hpv⟩
    obtain ⟨uPlus, uMinus, huP, huM, huDisj, huSum, hlePV⟩ :=
      exists_binary_ge_sum_symmetricBudgetedSet hPV kpv (fun t ↦ ∑ i : B, wPV i t) hpv
    have hbus : ∀ i : B, ∃ vp vm : Fin T → ℝ,
        (∀ t, Optimization.IsBinary (vp t)) ∧ (∀ t, Optimization.IsBinary (vm t)) ∧
        (∀ t, vp t + vm t ≤ 1) ∧ ∑ t, (vp t + vm t) ≤ (kpl : ℝ) ∧
        ∑ t, wPL i t * u.pl i t ≤ ∑ t, wPL i t * (U.nomPL i t + U.devPL i t * vp t -
          U.devPL i t * vm t) :=
      fun i ↦ exists_binary_ge_sum_symmetricBudgetedSet (hPL i) kpl (wPL i) (hpl i)
    choose vPlus vMinus hvP hvM hvDisj hvSum hlePL using hbus
    let c : BinaryUncChoice B T := ⟨uPlus, uMinus, vPlus, vMinus⟩
    have hc_valid : c ∈ C := by
      rw [Set.mem_ofPred_eq, isBudgetedBinaryChoice_iff]
      exact ⟨huP, huM, hvP, hvM, huDisj, hvDisj, huSum, hvSum⟩
    have hsplit : ∀ u' : UncertaintyPoint B T,
        obj u' = (∑ i : B, ∑ t : Fin T, wPL i t * u'.pl i t) +
          ∑ t : Fin T, (∑ i : B, wPV i t) * u'.pv t := fun u' ↦ by
      simp only [obj, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ ↦ (Finset.sum_mul _ _ _).symm
    refine ⟨_, ⟨c, hc_valid, rfl⟩, ?_⟩
    dsimp only; rw [hsplit u, hsplit (realizeBinaryUnc U c)]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ by simpa using hlePL i) (by simpa using hlePV)

end ExtremePointsAndMaximization

/-! ### Big-M linearization of dual bilinear terms -/

section BigMLinearization

/-- Exactness of the McCormick / Big-$M$ linearization `IsBigMLinearized`: when `vPlus` and
`vMinus` are binary and `|dualVar| ≤ M`, the auxiliary variables equal `vPlus * dualVar` and
`vMinus * dualVar`. -/
theorem isBigMLinearized_iff_eq_mul {M vPlus vMinus dualVar auxPlus auxMinus : ℝ}
    (hvPlus : Optimization.IsBinary vPlus) (hvMinus : Optimization.IsBinary vMinus)
    (hM : |dualVar| ≤ M) :
    IsBigMLinearized M vPlus vMinus dualVar auxPlus auxMinus ↔
      auxPlus = vPlus * dualVar ∧ auxMinus = vMinus * dualVar := by
  rw [abs_le] at hM
  rcases hvPlus with rfl | rfl <;> rcases hvMinus with rfl | rfl <;>
    simp only [isBigMLinearized_iff] <;> constructor <;> intro h
  all_goals first
    | exact ⟨by linarith, by linarith⟩
    | rcases h with ⟨rfl, rfl⟩; exact ⟨⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Algebraic bilinear identity for active load terms in the dual subproblem objective. -/
theorem bigM_bilinear_load_identity {B : Type*} {T : ℕ} (U : ForecastDeviation B T)
    (c : BinaryUncChoice B T) (i : B) (t : Fin T) (a : ℝ) :
    (realizeBinaryUnc U c).pl i t * a =
      U.nomPL i t * a + U.devPL i t * (c.vPlus i t * a - c.vMinus i t * a) := by
  simp only [realizeBinaryUnc_pl]; ring

/-- Algebraic bilinear identity for PV generation terms in the dual subproblem objective. -/
theorem bigM_bilinear_pv_identity {B : Type*} {T : ℕ} (U : ForecastDeviation B T)
    (c : BinaryUncChoice B T) (t : Fin T) (gammaPV dualI : ℝ) :
    (realizeBinaryUnc U c).pv t * gammaPV * dualI =
      U.nomPV t * gammaPV * dualI +
        U.devPV t * (c.uPlus t * dualI - c.uMinus t * dualI) * gammaPV := by
  simp only [realizeBinaryUnc_pv]; ring

/-- Linearized load product identity under `IsBigMLinearized`. -/
theorem bigM_bilinear_load_eq_of_isBigMLinearized {B : Type*} {T : ℕ}
    (U : ForecastDeviation B T) (c : BinaryUncChoice B T) (i : B) (t : Fin T)
    {M a aPlus aMinus : ℝ} (hvP : Optimization.IsBinary (c.vPlus i t))
    (hvM : Optimization.IsBinary (c.vMinus i t)) (hM : |a| ≤ M)
    (hlin : IsBigMLinearized M (c.vPlus i t) (c.vMinus i t) a aPlus aMinus) :
    (realizeBinaryUnc U c).pl i t * a = U.nomPL i t * a + U.devPL i t * (aPlus - aMinus) := by
  obtain ⟨rfl, rfl⟩ := (isBigMLinearized_iff_eq_mul hvP hvM hM).mp hlin
  exact bigM_bilinear_load_identity U c i t a

/-- Linearized PV product identity under `IsBigMLinearized`. -/
theorem bigM_bilinear_pv_eq_of_isBigMLinearized {B : Type*} {T : ℕ}
    (U : ForecastDeviation B T) (c : BinaryUncChoice B T) (t : Fin T)
    {M gammaPV dualI iPlus iMinus : ℝ} (huP : Optimization.IsBinary (c.uPlus t))
    (huM : Optimization.IsBinary (c.uMinus t)) (hM : |dualI| ≤ M)
    (hlin : IsBigMLinearized M (c.uPlus t) (c.uMinus t) dualI iPlus iMinus) :
    (realizeBinaryUnc U c).pv t * gammaPV * dualI =
      U.nomPV t * gammaPV * dualI + U.devPV t * (iPlus - iMinus) * gammaPV := by
  obtain ⟨rfl, rfl⟩ := (isBigMLinearized_iff_eq_mul huP huM hM).mp hlin
  exact bigM_bilinear_pv_identity U c t gammaPV dualI

/-- Every active load realization in `decomposedBudgetedSet U βpl βpv` is bounded above by
`primalBigMBound U hT`. -/
theorem pl_le_primalBigMBound {B : Type*} {T : ℕ} [Fintype B] [Nonempty B]
    (U : ForecastDeviation B T) (hT : 0 < T) {βpl βpv : ℝ}
    {u : UncertaintyPoint B T} (hu : u ∈ decomposedBudgetedSet U βpl βpv) (i : B) (t : Fin T) :
    u.pl i t ≤ primalBigMBound U hT := by
  rw [mem_decomposedBudgetedSet_iff, mem_decomposedLoadSet_iff] at hu
  have hbox := (abs_le.mp (hu.1.2.1 i t)).2
  have hsup := Finset.le_sup' (fun p : B × Fin T ↦ U.nomPL p.1 p.2 + U.devPL p.1 p.2)
    (Finset.mem_univ (i, t))
  exact (by linarith : u.pl i t ≤ U.nomPL i t + U.devPL i t).trans (hsup.trans (le_max_left _ _))

/-- Every PV realization in `decomposedBudgetedSet U βpl βpv` is bounded above by
`primalBigMBound U hT`. -/
theorem pv_le_primalBigMBound {B : Type*} {T : ℕ} [Fintype B] [Nonempty B]
    (U : ForecastDeviation B T) (hT : 0 < T) {βpl βpv : ℝ}
    {u : UncertaintyPoint B T} (hu : u ∈ decomposedBudgetedSet U βpl βpv) (t : Fin T) :
    u.pv t ≤ primalBigMBound U hT := by
  rw [mem_decomposedBudgetedSet_iff, mem_decomposedPvSet_iff] at hu
  have hbox := (abs_le.mp (hu.2.2.1 t)).2
  have hsup := Finset.le_sup' (fun s : Fin T ↦ U.nomPV s + U.devPV s) (Finset.mem_univ t)
  exact (by linarith : u.pv t ≤ U.nomPV t + U.devPV t).trans (hsup.trans (le_max_right _ _))

end BigMLinearization

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete two-bus, three-period uncertainty specification with strictly positive deviations
bounded by nominal values (`0 < dev ≤ nom`). -/
def twoBusThreePeriodForecast : ForecastDeviation (Fin 2) 3 where
  nomPL := fun i t ↦ if i = 0 then (10 : ℝ) + t.val else (8 : ℝ) + t.val
  devPL := fun _ _ ↦ 2
  nomPV := fun t ↦ (6 : ℝ) + t.val
  devPV := fun _ ↦ 1

/-- Positive and negative membership witnesses for `decomposedBudgetedSet`, strict containment in
`jointBudgetedSet`, Big-$M$ exactness, and dual-bound sharpness on `twoBusThreePeriodForecast`. -/
theorem twoBusThreePeriod_witnesses :
    (⟨twoBusThreePeriodForecast.nomPL, twoBusThreePeriodForecast.nomPV⟩ ∈
      decomposedBudgetedSet twoBusThreePeriodForecast 1 1) ∧
    (⟨twoBusThreePeriodForecast.nomPL, ![7, 8, 8]⟩ ∉
      decomposedBudgetedSet twoBusThreePeriodForecast 1 1) ∧
    (⟨twoBusThreePeriodForecast.nomPL, ![7, 8, 8]⟩ ∈
      jointBudgetedSet twoBusThreePeriodForecast (Fintype.card (Fin 2) * (1 + 1))) ∧
    IsBigMLinearized (primalBigMBound twoBusThreePeriodForecast (by decide)) 1 0 5 5 0 ∧
    ∀ auxPlus auxMinus : ℝ,
      ¬ IsBigMLinearized (primalBigMBound twoBusThreePeriodForecast (by decide))
        1 0 20 auxPlus auxMinus := by
  have hPL : ∀ (i : Fin 2) (t : Fin 3),
      0 < twoBusThreePeriodForecast.devPL i t ∧
      twoBusThreePeriodForecast.devPL i t ≤ twoBusThreePeriodForecast.nomPL i t := fun i t ↦ by
    fin_cases i <;> fin_cases t <;> (simp only [twoBusThreePeriodForecast]; norm_num)
  have hPV : ∀ t : Fin 3,
      0 < twoBusThreePeriodForecast.devPV t ∧
      twoBusThreePeriodForecast.devPV t ≤ twoBusThreePeriodForecast.nomPV t := fun t ↦ by
    fin_cases t <;> (simp only [twoBusThreePeriodForecast]; norm_num)
  have hM : primalBigMBound twoBusThreePeriodForecast (by decide) = 14 := by
    dsimp only [primalBigMBound]
    have h1 : ((Finset.univ : Finset (Fin 2 × Fin 3)).sup' Finset.univ_nonempty
        fun p ↦ twoBusThreePeriodForecast.nomPL p.1 p.2 + twoBusThreePeriodForecast.devPL p.1 p.2) =
        14 := by
      refine le_antisymm (Finset.sup'_le _ _ fun ⟨i, t⟩ _ ↦ by
        fin_cases i <;> fin_cases t <;> (simp [twoBusThreePeriodForecast]; norm_num)) ?_
      have hle := Finset.le_sup' (fun p : Fin 2 × Fin 3 ↦
          twoBusThreePeriodForecast.nomPL p.1 p.2 + twoBusThreePeriodForecast.devPL p.1 p.2)
        (Finset.mem_univ ((0 : Fin 2), (2 : Fin 3)))
      have hval :
          twoBusThreePeriodForecast.nomPL 0 2 + twoBusThreePeriodForecast.devPL 0 2 = 14 := by
        simp [twoBusThreePeriodForecast]; norm_num
      linarith
    rw [h1, max_eq_left (Finset.sup'_le _ _ fun t _ ↦ by
      fin_cases t <;> (simp [twoBusThreePeriodForecast]; norm_num))]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (decomposedBudgetedSet_mono zero_le_one zero_le_one)
      (decomposedBudgetedSet_zero_eq_singleton hPL hPV ▸ Set.mem_singleton _)
  · rw [mem_decomposedBudgetedSet_iff, mem_decomposedPvSet_iff]
    rintro ⟨_, _, _, hpvsum⟩; rw [Fin.sum_univ_three] at hpvsum
    simp [twoBusThreePeriodForecast] at hpvsum; norm_num at hpvsum
  · rw [mem_jointBudgetedSet_iff]
    refine ⟨fun t ↦ by fin_cases t <;> norm_num, fun i t ↦ (hPL i t).1.le.trans (hPL i t).2,
      fun t ↦ by fin_cases t <;> simp [twoBusThreePeriodForecast] <;> norm_num,
      fun i t ↦ by simp [twoBusThreePeriodForecast], ?_⟩
    rw [Fintype.card_fin, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [twoBusThreePeriodForecast]; norm_num
  · rw [hM, isBigMLinearized_iff_eq_mul Optimization.isBinary_one Optimization.isBinary_zero
      (by norm_num)]; norm_num
  · intro auxPlus auxMinus hlin; rw [hM, isBigMLinearized_iff] at hlin
    linarith [hlin.1.2, hlin.2.2.1.1]

end Witnesses

end Papers.arxiv_2503_17839
