module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Doucha, Dominik Kwietniak, Maciej
   Malicki, Piotr Niemiec, "Automorphism groups of measures on the Cantor space. Part I: Good
   measures and Rokhlin properties", arXiv:2501.17098v1, https://arxiv.org/abs/2501.17098v1, DOI:
   https://doi.org/10.1090/proc/17680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2501_17098.Preliminaries
public import Papers.arxiv_2501_17098.GoodMeasures
public import Papers.arxiv_2501_17098.BalancedMatrices
public import Papers.arxiv_2501_17098.MatrixTopologyAndLifts

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Tuples and Categorical Equivalence with $\mathcal{C}_V$

Formalizes the cycle tuple formalism of Section 5 (`\label{sec:amalgam-2}`, lines 786–799) of
Doucha, Kwietniak, Malicki, and Niemiec (`arXiv:2501.17098`):

- `CycleTuple V v`, concatenation sum `CycleTuple.add`, scalar multiple `CycleTuple.nsmul`,
  multiplicity scaling `CycleTuple.mulMult`, morphisms `CycleTupleHom`, and the categorical bridge
  between `CycleTuple V 1` and the full subcategory of cycle partition matrices $\mathcal{C}_V$
  (`toCycleTuple`, `toCycleTupleHom`, `exists_cyclePartMatrix_of_cycleTuple`,
  `exists_cyclePartMatrixHom_of_cycleTupleHom`, `isDirectedCat_cyclePartMatrix_iff_cycleTuple_one`,
  `hasCofinalAmalgamation_cyclePartMatrix_iff_cycleTuple_one`).
-/

@[expose] public section

namespace Papers.arxiv_2501_17098

open CategoryTheory Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Cycle Tuples $\mathcal{C}_V^v$, Operations, and Morphisms -/

section CycleTuples

/-- An element of `\mathcal{C}_V^v`: a finite tuple `((v_1, n_1), ..., (v_m, n_m))` with `v_i ∈ V`,
`0 < v_i`, `1 ≤ n_i`, and `∑ i, (n_i : ℝ) * v_i = v`. -/
structure CycleTuple (V : Set ℝ) (v : ℝ) where
  /-- Number of cycle components in the tuple. -/
  len : ℕ
  /-- Cell weights `v_i ∈ V` of the cycle components. -/
  val : Fin len → ℝ
  /-- Lengths `n_i ≥ 1` of the cycle components. -/
  mult : Fin len → ℕ
  val_mem : ∀ i : Fin len, val i ∈ V
  val_pos : ∀ i : Fin len, 0 < val i
  mult_pos : ∀ i : Fin len, 1 ≤ mult i
  sum_eq : (∑ i : Fin len, (mult i : ℝ) * val i) = v

/-- The empty cycle tuple in `\mathcal{C}_V^0`. -/
def CycleTuple.empty (V : Set ℝ) : CycleTuple V 0 where
  len := 0; val := Fin.elim0; mult := Fin.elim0
  val_mem i := i.elim0; val_pos i := i.elim0; mult_pos i := i.elim0; sum_eq := by simp

/-- The singleton cycle tuple `((v, n))` in `\mathcal{C}_V^{n * v}`. -/
def CycleTuple.single {V : Set ℝ} {v : ℝ} (hv : v ∈ V) (hv_pos : 0 < v) (n : ℕ) (hn : 1 ≤ n) :
    CycleTuple V ((n : ℝ) * v) where
  len := 1; val := fun _ ↦ v; mult := fun _ ↦ n
  val_mem _ := hv; val_pos _ := hv_pos; mult_pos _ := hn; sum_eq := by simp

/-- The unit-multiplicity singleton cycle tuple `((v, 1))` in `\mathcal{C}_V^v`. -/
def CycleTuple.singleOne {V : Set ℝ} {v : ℝ} (hv : v ∈ V) (hv_pos : 0 < v) : CycleTuple V v where
  len := 1; val := fun _ ↦ v; mult := fun _ ↦ 1
  val_mem _ := hv; val_pos _ := hv_pos; mult_pos _ := le_rfl; sum_eq := by simp

/-- The two-element unit-multiplicity cycle tuple `((v, 1), (w, 1))` in `\mathcal{C}_V^{v + w}`. -/
def CycleTuple.two {V : Set ℝ} {v w : ℝ} (hv : v ∈ V) (hv_pos : 0 < v)
    (hw : w ∈ V) (hw_pos : 0 < w) : CycleTuple V (v + w) where
  len := 2; val := ![v, w]; mult := fun _ ↦ 1
  val_mem i := by fin_cases i <;> assumption
  val_pos i := by fin_cases i <;> assumption
  mult_pos _ := le_rfl; sum_eq := by simp [Fin.sum_univ_two]

/-- Concatenation sum `c + d` in `\mathcal{C}_V^{v + w}` of two cycle tuples. -/
def CycleTuple.add {V : Set ℝ} {v w : ℝ} (c : CycleTuple V v) (d : CycleTuple V w) :
    CycleTuple V (v + w) where
  len := c.len + d.len; val := Fin.append c.val d.val; mult := Fin.append c.mult d.mult
  val_mem := Fin.addCases (fun i ↦ by simpa using c.val_mem i) (fun j ↦ by simpa using d.val_mem j)
  val_pos := Fin.addCases (fun i ↦ by simpa using c.val_pos i) (fun j ↦ by simpa using d.val_pos j)
  mult_pos := Fin.addCases (fun i ↦ by simpa using c.mult_pos i)
    (fun j ↦ by simpa using d.mult_pos j)
  sum_eq := by
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; rw [c.sum_eq, d.sum_eq]

@[simp]
theorem CycleTuple.add_len {V : Set ℝ} {v w : ℝ} (c : CycleTuple V v) (d : CycleTuple V w) :
    (c.add d).len = c.len + d.len := rfl

@[simp]
theorem CycleTuple.add_val {V : Set ℝ} {v w : ℝ} (c : CycleTuple V v) (d : CycleTuple V w) :
    (c.add d).val = Fin.append c.val d.val := rfl

@[simp]
theorem CycleTuple.add_mult {V : Set ℝ} {v w : ℝ} (c : CycleTuple V v) (d : CycleTuple V w) :
    (c.add d).mult = Fin.append c.mult d.mult := rfl

/-- Scalar multiple `n • c = c + ⋯ + c` (`n` copies) in `\mathcal{C}_V^{n * v}`. -/
def CycleTuple.nsmul (n : ℕ) {V : Set ℝ} {v : ℝ} (c : CycleTuple V v) :
    CycleTuple V ((n : ℝ) * v) where
  len := n * c.len
  val i := c.val ((@finProdFinEquiv n c.len).symm i).2
  mult i := c.mult ((@finProdFinEquiv n c.len).symm i).2
  val_mem i := c.val_mem _; val_pos i := c.val_pos _; mult_pos i := c.mult_pos _
  sum_eq := by
    rw [(@finProdFinEquiv n c.len).symm.sum_comp
      (fun p : Fin n × Fin c.len ↦ (c.mult p.2 : ℝ) * c.val p.2), Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul, c.sum_eq]

/-- Scaling all cycle multiplicities of `c` by `n > 0` to obtain an element of
`\mathcal{C}_V^{n * v}`. -/
def CycleTuple.mulMult (n : ℕ) (hn : 0 < n) {V : Set ℝ} {v : ℝ} (c : CycleTuple V v) :
    CycleTuple V ((n : ℝ) * v) where
  len := c.len; val := c.val; mult i := n * c.mult i
  val_mem := c.val_mem; val_pos := c.val_pos; mult_pos i := Nat.mul_pos hn (c.mult_pos i)
  sum_eq := by simp only [Nat.cast_mul, mul_assoc, ← Finset.mul_sum, c.sum_eq]

@[simp]
theorem CycleTuple.mulMult_len (n : ℕ) (hn : 0 < n) {V : Set ℝ} {v : ℝ} (c : CycleTuple V v) :
    (c.mulMult n hn).len = c.len := rfl

@[simp]
theorem CycleTuple.mulMult_val (n : ℕ) (hn : 0 < n) {V : Set ℝ} {v : ℝ} (c : CycleTuple V v) :
    (c.mulMult n hn).val = c.val := rfl

@[simp]
theorem CycleTuple.mulMult_mult (n : ℕ) (hn : 0 < n) {V : Set ℝ} {v : ℝ} (c : CycleTuple V v) :
    (c.mulMult n hn).mult = fun i ↦ n * c.mult i := rfl

/-- Sub-tuple of `c` restricted to a subset of indices `F : Finset (Fin c.len)`. -/
noncomputable def CycleTuple.ofFinset {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (F : Finset (Fin c.len)) : CycleTuple V (∑ i ∈ F, (c.mult i : ℝ) * c.val i) where
  len := F.card; val k := c.val (F.equivFin.symm k).1; mult k := c.mult (F.equivFin.symm k).1
  val_mem k := c.val_mem _; val_pos k := c.val_pos _; mult_pos k := c.mult_pos _
  sum_eq := by
    rw [← Finset.sum_coe_sort F (fun i ↦ (c.mult i : ℝ) * c.val i)]
    exact F.equivFin.symm.sum_comp (fun x : F ↦ (c.mult x.1 : ℝ) * c.val x.1)

@[simp]
theorem CycleTuple.ofFinset_val {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (F : Finset (Fin c.len)) (k : Fin (c.ofFinset F).len) :
    (c.ofFinset F).val k = c.val (F.equivFin.symm k).1 := rfl

@[simp]
theorem CycleTuple.ofFinset_mult {V : Set ℝ} {v : ℝ} (c : CycleTuple V v)
    (F : Finset (Fin c.len)) (k : Fin (c.ofFinset F).len) :
    (c.ofFinset F).mult k = c.mult (F.equivFin.symm k).1 := rfl

/-- Dividing all cycle multiplicities of `c` by `n > 0` when `n ∣ c.mult i` for all `i`. -/
def CycleTuple.divMult {V : Set ℝ} {w : ℝ} (c : CycleTuple V w) (n : ℕ) (hn : 0 < n)
    (hdvd : ∀ i : Fin c.len, n ∣ c.mult i) : CycleTuple V (w / (n : ℝ)) where
  len := c.len; val := c.val; mult i := c.mult i / n
  val_mem := c.val_mem; val_pos := c.val_pos
  mult_pos i := Nat.div_pos (Nat.le_of_dvd (c.mult_pos i) (hdvd i)) hn
  sum_eq := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp_rw [show ∀ i, ((c.mult i / n : ℕ) : ℝ) * c.val i = ((c.mult i : ℝ) * c.val i) / n from
      fun i ↦ by rw [Nat.cast_div (hdvd i) hn_ne, div_mul_eq_mul_div], ← Finset.sum_div, c.sum_eq]

/-- A morphism `c ⟶ d` in `\mathcal{C}_V^v`: a surjection `toFun : Fin c.len → Fin d.len`
encoding the partition `A_j = toFun ⁻¹' {j}` such that `∑_{i ∈ A_j} c.mult i * c.val i =
d.mult j * d.val j` and `d.mult (toFun i) ∣ c.mult i` for all `i`. -/
structure CycleTupleHom {V : Set ℝ} {v : ℝ} (c d : CycleTuple V v) where
  /-- Partition assignment `Fin c.len → Fin d.len`. -/
  toFun : Fin c.len → Fin d.len
  surjective : Function.Surjective toFun
  sum_fiber_eq : ∀ j : Fin d.len,
    (∑ i ∈ Finset.univ.filter (fun i ↦ toFun i = j), (c.mult i : ℝ) * c.val i) =
      (d.mult j : ℝ) * d.val j
  dvd_mult : ∀ i : Fin c.len, d.mult (toFun i) ∣ c.mult i

@[ext]
theorem CycleTupleHom.ext {V : Set ℝ} {v : ℝ} {c d : CycleTuple V v}
    {f g : CycleTupleHom c d} (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

/-- Identity morphism on a cycle tuple `c`. -/
def CycleTupleHom.id {V : Set ℝ} {v : ℝ} (c : CycleTuple V v) : CycleTupleHom c c where
  toFun := _root_.id; surjective := Function.surjective_id; dvd_mult _ := dvd_rfl
  sum_fiber_eq j := by simp [Finset.sum_filter]

@[simp]
theorem CycleTupleHom.id_toFun {V : Set ℝ} {v : ℝ} (c : CycleTuple V v) (i : Fin c.len) :
    (CycleTupleHom.id c).toFun i = i := rfl

/-- Composition of morphisms in `\mathcal{C}_V^v`. -/
def CycleTupleHom.comp {V : Set ℝ} {v : ℝ} {c d e : CycleTuple V v}
    (g : CycleTupleHom d e) (f : CycleTupleHom c d) : CycleTupleHom c e where
  toFun := g.toFun ∘ f.toFun; surjective := g.surjective.comp f.surjective
  sum_fiber_eq k := by
    dsimp only [Function.comp]
    have hpart : Finset.univ.filter (fun i : Fin c.len ↦ g.toFun (f.toFun i) = k) =
        (Finset.univ.filter (fun j : Fin d.len ↦ g.toFun j = k)).biUnion
          (fun j ↦ Finset.univ.filter (fun i : Fin c.len ↦ f.toFun i = j)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨f.toFun i, h, rfl⟩, fun ⟨_, hj, hij⟩ ↦ hij ▸ hj⟩
    rw [hpart, Finset.sum_biUnion (fun _ _ _ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
    simp_rw [f.sum_fiber_eq]; exact g.sum_fiber_eq k
  dvd_mult i := dvd_trans (g.dvd_mult (f.toFun i)) (f.dvd_mult i)

@[simp]
theorem CycleTupleHom.comp_toFun {V : Set ℝ} {v : ℝ} {c d e : CycleTuple V v}
    (g : CycleTupleHom d e) (f : CycleTupleHom c d) (i : Fin c.len) :
    (g.comp f).toFun i = g.toFun (f.toFun i) := rfl

instance instCategoryCycleTuple (V : Set ℝ) (v : ℝ) : Category (CycleTuple V v) where
  Hom c d := CycleTupleHom c d; id c := CycleTupleHom.id c; comp f g := CycleTupleHom.comp g f
  id_comp _ := CycleTupleHom.ext fun _ ↦ rfl; comp_id _ := CycleTupleHom.ext fun _ ↦ rfl
  assoc _ _ _ := CycleTupleHom.ext fun _ ↦ rfl

theorem cycleTuple_len_pos {V : Set ℝ} {v : ℝ} (hv : 0 < v) (c : CycleTuple V v) :
    0 < c.len := by
  obtain ⟨n, vn, mn, _, _, _, hsum⟩ := c
  cases n with
  | zero => simp at hsum; linarith
  | succ _ => exact Nat.zero_lt_succ _

/-- Canonical morphism from `c : CycleTuple V (n * v)` onto `CycleTuple.single hv hv_pos n hn`
when `n` divides every multiplicity of `c`. -/
def CycleTupleHom.toSingle {V : Set ℝ} {v : ℝ} (hv : v ∈ V) (hv_pos : 0 < v)
    (n : ℕ) (hn : 1 ≤ n) (c : CycleTuple V ((n : ℝ) * v))
    (hdvd : ∀ i : Fin c.len, n ∣ c.mult i) : c ⟶ CycleTuple.single hv hv_pos n hn where
  toFun _ := ⟨0, Nat.zero_lt_one⟩; dvd_mult i := hdvd i
  surjective j := ⟨⟨0, cycleTuple_len_pos (mul_pos (Nat.cast_pos.mpr hn) hv_pos) c⟩,
    Fin.ext (Nat.lt_one_iff.mp j.isLt).symm⟩
  sum_fiber_eq j := by
    have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj0
    simp [CycleTuple.single, c.sum_eq]

/-- Canonical morphism from any `c : CycleTuple V v` onto `CycleTuple.singleOne hv hv_pos`. -/
def CycleTupleHom.toSingleOne {V : Set ℝ} {v : ℝ} (hv : v ∈ V) (hv_pos : 0 < v)
    (c : CycleTuple V v) : c ⟶ CycleTuple.singleOne hv hv_pos where
  toFun _ := ⟨0, Nat.zero_lt_one⟩; dvd_mult _ := one_dvd _
  surjective j := ⟨⟨0, cycleTuple_len_pos hv_pos c⟩,
    Fin.ext (Nat.lt_one_iff.mp j.isLt).symm⟩
  sum_fiber_eq j := by
    have hj0 : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj0
    simp [CycleTuple.singleOne, c.sum_eq]

/-- Sum `φ + ψ : c₀.add d₀ ⟶ c₁.add d₁` of two cycle tuple morphisms. -/
def CycleTupleHom.add {V : Set ℝ} {v w : ℝ} {c₀ c₁ : CycleTuple V v} {d₀ d₁ : CycleTuple V w}
    (φ : c₀ ⟶ c₁) (ψ : d₀ ⟶ d₁) : c₀.add d₀ ⟶ c₁.add d₁ :=
  let toF : Fin (c₀.len + d₀.len) → Fin (c₁.len + d₁.len) :=
    Fin.addCases (fun i ↦ Fin.castAdd d₁.len (φ.toFun i))
      (fun j ↦ Fin.natAdd c₁.len (ψ.toFun j))
  have hne : ∀ (a : Fin c₁.len) (b : Fin d₁.len), Fin.castAdd d₁.len a ≠ Fin.natAdd c₁.len b :=
    fun a b h ↦ by have := congrArg Fin.val h; simp at this; omega
  { toFun := toF
    surjective := show Function.Surjective toF from Fin.addCases
      (fun i ↦ let ⟨i₀, hi₀⟩ := φ.surjective i
        ⟨Fin.castAdd d₀.len i₀, by simp [toF, Fin.addCases_left, hi₀]⟩)
      (fun j ↦ let ⟨j₀, hj₀⟩ := ψ.surjective j
        ⟨Fin.natAdd c₀.len j₀, by simp [toF, Fin.addCases_right, hj₀]⟩)
    sum_fiber_eq := show ∀ k : Fin (c₁.len + d₁.len),
        (∑ i ∈ Finset.univ.filter (fun i : Fin (c₀.len + d₀.len) ↦ toF i = k),
          ((Fin.append c₀.mult d₀.mult i : ℕ) : ℝ) * Fin.append c₀.val d₀.val i) =
          ((Fin.append c₁.mult d₁.mult k : ℕ) : ℝ) * Fin.append c₁.val d₁.val k from
      Fin.addCases
        (fun j ↦ by
          rw [Finset.sum_filter, Fin.sum_univ_add]
          simp [toF, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
            Fin.castAdd_inj, (hne j _).symm, ← Finset.sum_filter, φ.sum_fiber_eq j])
        (fun j ↦ by
          rw [Finset.sum_filter, Fin.sum_univ_add]
          simp [toF, Fin.addCases_left, Fin.addCases_right, Fin.append_right,
            Fin.natAdd_inj, hne _ j, ← Finset.sum_filter, ψ.sum_fiber_eq j])
    dvd_mult := show ∀ k : Fin (c₀.len + d₀.len),
        Fin.append c₁.mult d₁.mult (toF k) ∣ Fin.append c₀.mult d₀.mult k from
      Fin.addCases (fun i ↦ by simp [toF, Fin.addCases_left, φ.dvd_mult i])
        (fun j ↦ by simp [toF, Fin.addCases_right, ψ.dvd_mult j]) }

/-- Scaling a morphism `φ : c ⟶ d` to `c.mulMult n hn ⟶ d.mulMult n hn`. -/
def CycleTupleHom.mulMult (n : ℕ) (hn : 0 < n) {V : Set ℝ} {v : ℝ} {c d : CycleTuple V v}
    (φ : c ⟶ d) : c.mulMult n hn ⟶ d.mulMult n hn where
  toFun := φ.toFun; surjective := φ.surjective
  sum_fiber_eq j := by
    have hterm : ∀ i : Fin (c.mulMult n hn).len,
        (((c.mulMult n hn).mult i : ℕ) : ℝ) * (c.mulMult n hn).val i =
          (n : ℝ) * ((c.mult i : ℝ) * c.val i) := fun i ↦ by
      simp only [CycleTuple.mulMult_mult, CycleTuple.mulMult_val, Nat.cast_mul]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    refine (congrArg ((n : ℝ) * ·) (φ.sum_fiber_eq j)).trans ?_
    simp only [CycleTuple.mulMult_mult, CycleTuple.mulMult_val, Nat.cast_mul]; ring
  dvd_mult i := Nat.mul_dvd_mul_left n (φ.dvd_mult i)

/-- Scaling all entries of a cycle tuple by a positive constant `q > 0` preserves directedness. -/
theorem isDirectedCat_cycleTuple_scale_iff {V V' : Set ℝ} {v q : ℝ} (hq : 0 < q)
    (hV_nonneg : ∀ x ∈ V, 0 ≤ x) (hV'_nonneg : ∀ y ∈ V', 0 ≤ y)
    (hmap : ∀ x ∈ V, x ≤ v → q * x ∈ V') (hinv : ∀ y ∈ V', y ≤ q * v → y / q ∈ V) :
    IsDirectedCat (CycleTuple V v) ↔ IsDirectedCat (CycleTuple V' (q * v)) := by
  have hval_le : ∀ {W : Set ℝ} (_ : ∀ x ∈ W, 0 ≤ x) {w : ℝ} (c : CycleTuple W w) (i : Fin c.len),
      c.val i ≤ w := fun {W} hW {w} c i ↦ by
    have h1 : c.val i ≤ (c.mult i : ℝ) * c.val i := le_mul_of_one_le_left (c.val_pos i).le
      (by exact_mod_cast c.mult_pos i : (1 : ℝ) ≤ c.mult i)
    have h2 : (c.mult i : ℝ) * c.val i ≤ ∑ j : Fin c.len, (c.mult j : ℝ) * c.val j :=
      Finset.single_le_sum (f := fun j : Fin c.len ↦ (c.mult j : ℝ) * c.val j)
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hW _ (c.val_mem j))) (Finset.mem_univ i)
    linarith [c.sum_eq]
  let fwd (c : CycleTuple V v) : CycleTuple V' (q * v) :=
    { len := c.len, val i := q * c.val i, mult := c.mult
      val_mem i := hmap _ (c.val_mem i) (hval_le hV_nonneg c i)
      val_pos i := mul_pos hq (c.val_pos i), mult_pos := c.mult_pos
      sum_eq := by
        simp_rw [show ∀ i, (c.mult i : ℝ) * (q * c.val i) = q * ((c.mult i : ℝ) * c.val i) from
          fun _ ↦ by ring, ← Finset.mul_sum, c.sum_eq] }
  let bwd (c : CycleTuple V' (q * v)) : CycleTuple V v :=
    { len := c.len, val i := c.val i / q, mult := c.mult
      val_mem i := hinv _ (c.val_mem i) (hval_le hV'_nonneg c i)
      val_pos i := div_pos (c.val_pos i) hq, mult_pos := c.mult_pos
      sum_eq := by
        simp_rw [show ∀ i, (c.mult i : ℝ) * (c.val i / q) = ((c.mult i : ℝ) * c.val i) / q from
          fun _ ↦ by ring, ← Finset.sum_div, c.sum_eq, mul_div_cancel_left₀ _ hq.ne'] }
  have bwd_fwd (c : CycleTuple V v) : bwd (fwd c) = c := by
    cases c; simp only [fwd, bwd, mul_div_cancel_left₀ _ hq.ne']
  have fwd_bwd (c : CycleTuple V' (q * v)) : fwd (bwd c) = c := by
    cases c; dsimp only [fwd, bwd]; congr; funext i; exact mul_div_cancel₀ _ hq.ne'
  have lift_bwd {c d : CycleTuple V' (q * v)} (φ : c ⟶ d) : bwd c ⟶ bwd d :=
    { toFun := φ.toFun, surjective := φ.surjective, dvd_mult := φ.dvd_mult
      sum_fiber_eq j := by
        change (∑ i ∈ Finset.univ.filter (fun i : Fin c.len ↦ φ.toFun i = j),
            (c.mult i : ℝ) * (c.val i / q)) = (d.mult j : ℝ) * (d.val j / q)
        simp_rw [show ∀ i, (c.mult i : ℝ) * (c.val i / q) = ((c.mult i : ℝ) * c.val i) / q
          from fun _ ↦ by ring, ← Finset.sum_div, φ.sum_fiber_eq j]; ring }
  have lift_fwd {c d : CycleTuple V v} (φ : c ⟶ d) : fwd c ⟶ fwd d :=
    { toFun := φ.toFun, surjective := φ.surjective, dvd_mult := φ.dvd_mult
      sum_fiber_eq j := by
        change (∑ i ∈ Finset.univ.filter (fun i : Fin c.len ↦ φ.toFun i = j),
            (c.mult i : ℝ) * (q * c.val i)) = (d.mult j : ℝ) * (q * d.val j)
        simp_rw [show ∀ i, (c.mult i : ℝ) * (q * c.val i) = q * ((c.mult i : ℝ) * c.val i)
          from fun _ ↦ by ring, ← Finset.mul_sum, φ.sum_fiber_eq j]; ring }
  refine ⟨fun hdir c d ↦ ?_, fun hdir c d ↦ ?_⟩
  · obtain ⟨u, ⟨φ⟩, ⟨ψ⟩⟩ := hdir (bwd c) (bwd d)
    exact ⟨fwd u, ⟨fwd_bwd c ▸ lift_fwd φ⟩, ⟨fwd_bwd d ▸ lift_fwd ψ⟩⟩
  · obtain ⟨u, ⟨φ⟩, ⟨ψ⟩⟩ := hdir (fwd c) (fwd d)
    exact ⟨bwd u, ⟨bwd_fwd c ▸ lift_bwd φ⟩, ⟨bwd_fwd d ▸ lift_bwd ψ⟩⟩

end CycleTuples

/-! ### 2. Categorical Bridge Between `CycleTuple V 1` and `\mathcal{C}_V` -/

section CycleBridge

private def nextFinMod {k : ℕ} (hk : 0 < k) (t : Fin k) : Fin k := ⟨(t.1 + 1) % k, Nat.mod_lt _ hk⟩

private lemma nextFinMod_bijective {k : ℕ} (hk : 0 < k) : Function.Bijective (nextFinMod hk) :=
  Finite.injective_iff_bijective.mp fun a b h ↦ Fin.ext (by
    have hv : (a.1 + 1) % k = (b.1 + 1) % k := congrArg Fin.val h
    by_cases ha : a.1 + 1 < k <;> by_cases hb : b.1 + 1 < k
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
    · rw [Nat.mod_eq_of_lt ha, show b.1 + 1 = k by omega, Nat.mod_self] at hv; omega
    · rw [show a.1 + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
    · omega)

private lemma perm_zpow_comm {α β : Type*} (σ₁ : Equiv.Perm α) (σ₂ : Equiv.Perm β) (f : α → β)
    (hcomm : ∀ x, f (σ₁ x) = σ₂ (f x)) (k : ℤ) (x : α) : f ((σ₁ ^ k) x) = (σ₂ ^ k) (f x) := by
  have hsymm : ∀ y, f (σ₁⁻¹ y) = σ₂⁻¹ (f y) := fun y ↦ σ₂.injective
    (by
      change σ₂ (f (σ₁.symm y)) = σ₂ (σ₂.symm (f y))
      rw [← hcomm, σ₁.apply_symm_apply, σ₂.apply_symm_apply])
  have hpow_inv : ∀ (n : ℕ) (y : α), f ((σ₁ ^ n)⁻¹ y) = (σ₂ ^ n)⁻¹ (f y) := by
    intro n; induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ, mul_inv_rev, Equiv.Perm.mul_apply, hsymm, ih, ← Equiv.Perm.mul_apply,
        ← mul_inv_rev, ← pow_succ]
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]; induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hcomm, ih, pow_succ', Equiv.Perm.mul_apply]
  | negSucc n =>
    simp only [zpow_negSucc]; exact hpow_inv (n + 1) x

private lemma perm_zpow_invariant {α : Type*} (σ : Equiv.Perm α) (P : α → Prop)
    (hstep : ∀ x, P (σ x) ↔ P x) (k : ℤ) (x : α) : P ((σ ^ k) x) ↔ P x := by
  have h := perm_zpow_comm σ (Equiv.refl Prop) P (fun y ↦ propext (hstep y)) k x
  have hone : (Equiv.refl Prop ^ k) (P x) = P x := by
    have heq : Equiv.refl Prop = (1 : Equiv.Perm Prop) := rfl
    rw [heq, one_zpow]; rfl
  exact iff_of_eq (h.trans hone)

/-- Orbit equivalence relation generated by a permutation `σ`. -/
def cycleOrbitSetoid {α : Type*} (σ : Equiv.Perm α) : Setoid α where
  r p q := ∃ k : ℤ, (σ ^ k) p = q
  iseqv :=
    { refl p := ⟨0, by simp⟩
      symm := by
        rintro p q ⟨k, rfl⟩
        exact ⟨-k, by rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl⟩
      trans := by
        rintro p q r ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
        exact ⟨k₂ + k₁, by rw [zpow_add, Equiv.Perm.coe_mul, Function.comp_apply]⟩ }

/-- Quotient of `α` by the orbits of a permutation `σ`. -/
abbrev CycleOrbit {α : Type*} (σ : Equiv.Perm α) := Quotient (cycleOrbitSetoid σ)

noncomputable instance instFintypeCycleOrbit {α : Type*} [Fintype α]
    (σ : Equiv.Perm α) : Fintype (CycleOrbit σ) := by
  classical
  exact Quotient.fintype (cycleOrbitSetoid σ)

/-- Canonical equivalence from `CycleOrbit σ` to `Fin (Fintype.card (CycleOrbit σ))` using
`instFintypeCycleOrbit`. -/
noncomputable def cycleOrbitFinEquiv {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    CycleOrbit σ ≃ Fin (Fintype.card (CycleOrbit σ)) :=
  Fintype.equivFin (CycleOrbit σ)

/-- Finite set of elements in a given `σ`-orbit `c`. -/
noncomputable def orbitFinset {α : Type*} [Fintype α] (σ : Equiv.Perm α)
    (c : CycleOrbit σ) : Finset α := by
  classical
  exact Finset.univ.filter (fun x : α ↦ Quotient.mk (cycleOrbitSetoid σ) x = c)

private lemma perm_pow_sub_fix {α : Type*} (σ : Equiv.Perm α) (x : α) {a b : ℕ}
    (hab : a ≤ b) (heq : (σ ^ a) x = (σ ^ b) x) : (σ ^ (b - a)) x = x := by
  apply (σ ^ a).injective; rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, heq]

private lemma sum_fiber_biUnion_equiv {α Ω : Type*} [Fintype α] [Fintype Ω] [DecidableEq Ω]
    (e : Fin (Fintype.card Ω) ≃ Ω) (q : α → Ω) (P : Ω → Prop) [DecidablePred P]
    (f : α → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ P (e i)),
      ∑ a ∈ Finset.univ.filter (fun a ↦ q a = e i), f a) =
    ∑ a ∈ Finset.univ.filter (fun a ↦ P (q a)), f a := by
  classical
  rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    hne (e.injective (h1.symm.trans h2)))]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨_, hP, hq⟩ ↦ hq ▸ hP, fun hP ↦ ⟨e.symm (q a), ?_, (e.apply_symm_apply (q a)).symm⟩⟩
  rw [e.apply_symm_apply]; exact hP

private lemma perm_orbit_period_props {α : Type*} [Fintype α] (σ : Equiv.Perm α) (x : α) :
    let O := orbitFinset σ (Quotient.mk (cycleOrbitSetoid σ) x)
    0 < O.card ∧ (σ ^ O.card) x = x ∧ (∀ m : ℕ, (σ ^ m) x = x → O.card ∣ m) ∧
      ∀ y ∈ O, ∃ t : Fin O.card, (σ ^ t.1) x = y := by
  intro O; classical
  have hex_per : ∃ p : ℕ, 0 < p ∧ (σ ^ p) x = x := by
    have hni : ¬ Function.Injective (fun t : Fin (Fintype.card α + 1) ↦ (σ ^ t.1) x) := fun h ↦ by
      have := Fintype.card_le_of_injective _ h; simp at this
    rw [Function.Injective] at hni; push Not at hni; obtain ⟨t₁, t₂, heq, hne⟩ := hni
    rcases lt_or_gt_of_ne (fun h : t₁.1 = t₂.1 ↦ hne (Fin.ext h)) with hlt | hgt
    · exact ⟨t₂.1 - t₁.1, Nat.sub_pos_of_lt hlt, perm_pow_sub_fix σ x hlt.le heq⟩
    · exact ⟨t₁.1 - t₂.1, Nat.sub_pos_of_lt hgt, perm_pow_sub_fix σ x hgt.le heq.symm⟩
  let p : ℕ := Nat.find hex_per; have hp : 0 < p ∧ (σ ^ p) x = x := Nat.find_spec hex_per
  have hp_min : ∀ q < p, 0 < q → (σ ^ q) x ≠ x := fun q h1 h2 h ↦ Nat.find_min hex_per h1 ⟨h2, h⟩
  have hp_pow : ∀ k : ℕ, (σ ^ (p * k)) x = x := fun k ↦ by
    rw [pow_mul]; induction k with
    | zero => simp | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hp.2]
  have hp_dvd : ∀ m : ℕ, (σ ^ m) x = x → p ∣ m := fun m hm ↦ by
    by_contra hndvd
    have hrem : (σ ^ (m % p)) x = x := by
      rw [← Nat.div_add_mod m p, add_comm, pow_add, Equiv.Perm.mul_apply, hp_pow] at hm; exact hm
    exact hp_min (m % p) (Nat.mod_lt m hp.1)
      (Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)) hrem
  have hinj_p : Function.Injective (fun t : Fin p ↦ (σ ^ t.1) x) := fun t₁ t₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h : t₁.1 = t₂.1 ↦ hne (Fin.ext h)) with hlt | hgt
    · exact hp_min _ (by omega) (Nat.sub_pos_of_lt hlt) (perm_pow_sub_fix σ x hlt.le heq)
    · exact hp_min _ (by omega) (Nat.sub_pos_of_lt hgt) (perm_pow_sub_fix σ x hgt.le heq.symm)
  have hO_eq : O = Finset.univ.image (fun t : Fin p ↦ (σ ^ t.1) x) := by
    ext y; simp only [O, orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    refine ⟨fun hy ↦ ?_, fun ⟨t, ht⟩ ↦
      (Quotient.sound (s := cycleOrbitSetoid σ) ⟨(t.1 : ℤ), by rw [zpow_natCast]; exact ht⟩).symm⟩
    obtain ⟨k, hk⟩ := Quotient.exact hy
    have hk' : (σ ^ (-k)) x = y := by
      rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero]; rfl
    have hpZ : (0 : ℤ) < p := Int.natCast_pos.mpr hp.1
    let r : ℕ := ((-k) % (p : ℤ)).toNat
    have hr_lt : r < p := by
      have := Int.emod_nonneg (-k) hpZ.ne'; have := Int.emod_lt_of_pos (-k) hpZ; omega
    have hdiv : (p : ℤ) * ((-k) / (p : ℤ)) + (r : ℤ) = -k := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg (-k) hpZ.ne')]
      exact Int.mul_ediv_add_emod (-k) _
    have hzpow_x : (σ ^ ((p : ℤ) * ((-k) / (p : ℤ)))) x = x := by
      rw [zpow_mul, zpow_natCast]
      exact (perm_zpow_invariant (σ ^ p) (· = x) (fun _ ↦
        ⟨fun hz ↦ (σ ^ p).injective (hz.trans hp.2.symm), fun hz ↦ hz ▸ hp.2⟩)
        ((-k) / (p : ℤ)) x).mpr rfl
    refine ⟨⟨r, hr_lt⟩, ?_⟩
    change (σ ^ r) x = y
    rw [← zpow_natCast, ← hzpow_x, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, hdiv, hk']
  have hcard : O.card = p := by
    rw [hO_eq, Finset.card_image_of_injective _ hinj_p, Finset.card_fin]
  refine ⟨hcard ▸ hp.1, hcard ▸ hp.2, fun m hm ↦ hcard ▸ hp_dvd m hm, fun y hy ↦ ?_⟩
  rw [hO_eq, Finset.mem_image] at hy; obtain ⟨t, _, rfl⟩ := hy
  exact ⟨⟨t.1, lt_of_lt_of_eq t.2 hcard.symm⟩, rfl⟩

/-- The permutation on `A.P.cells` induced by a cycle partition matrix `A ∈ \mathcal{C}_V`. -/
noncomputable def IsCyclePartMatrix.perm {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {A : BalancedPartMatrix V μ} (hA : IsCyclePartMatrix A) : Equiv.Perm A.P.cells :=
  have hsurj : Function.Surjective (fun p : A.P.cells ↦ (hA p).choose) := fun q ↦ by
    by_contra hnot; push Not at hnot
    have hcol0 : ∑ p : A.P.cells, A.mat p q = 0 := Finset.sum_eq_zero fun p _ ↦ le_antisymm
      (by
        by_contra hpos
        have hpos' : 0 < A.mat p q := lt_of_not_ge hpos
        have hch_eq : (hA p).choose = q := ((hA p).unique hpos' (hA p).choose_spec.1).symm
        exact hnot p hch_eq)
      (A.isBalanced.1.1 p q)
    have hrow_pos : 0 < ∑ p : A.P.cells, A.mat q p := lt_of_lt_of_le (hA q).choose_spec.1
      (Finset.single_le_sum (fun p _ ↦ A.isBalanced.1.1 q p) (Finset.mem_univ _))
    have hbal := A.isBalanced.1.2 q
    simp only [Matrix.of_apply] at hbal
    linarith
  Equiv.ofBijective (fun p : A.P.cells ↦ (hA p).choose) (Finite.surjective_iff_bijective.mp hsurj)

private lemma isCyclePartMatrix_mat_eq_ite {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {A : BalancedPartMatrix V μ} [DecidableEq A.P.cells]
    (hA : IsCyclePartMatrix A) (p q : A.P.cells) :
    A.mat p q = if q = hA.perm p then A.mat p (hA.perm p) else 0 := by
  by_cases hq : q = hA.perm p
  · simp [hq]
  · simp only [hq, ↓reduceIte]
    refine le_antisymm ?_ (A.isBalanced.1.1 p q)
    by_contra hpos
    have hpos' : 0 < A.mat p q := lt_of_not_ge hpos
    exact hq ((hA p).unique hpos' (hA p).choose_spec.1)

private lemma isCyclePartMatrix_weight_eq_meas {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {A : BalancedPartMatrix V μ} (hA : IsCyclePartMatrix A) (p : A.P.cells) :
    A.mat p (hA.perm p) = ((μ (p.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  classical
  rw [← A.compatible p, Finset.sum_eq_single (hA.perm p)]
  · intro q _ hne; exact (isCyclePartMatrix_mat_eq_ite hA p q).trans (by simp [hne])
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma isCyclePartMatrix_weight_zpow {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {A : BalancedPartMatrix V μ} (hA : IsCyclePartMatrix A) (p : A.P.cells) (k : ℤ) :
    A.mat ((hA.perm ^ k) p) (hA.perm ((hA.perm ^ k) p)) = A.mat p (hA.perm p) := by
  classical
  refine (perm_zpow_invariant hA.perm (fun x ↦ A.mat x (hA.perm x) = A.mat p (hA.perm p))
    (fun x ↦ ?_) k p).mpr rfl
  have hrow : ∑ q : A.P.cells, A.mat (hA.perm x) q = A.mat (hA.perm x) (hA.perm (hA.perm x)) := by
    rw [Finset.sum_eq_single (hA.perm (hA.perm x))]
    · intro q _ hne; exact (isCyclePartMatrix_mat_eq_ite hA (hA.perm x) q).trans (by simp [hne])
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hcol : ∑ q : A.P.cells, A.mat q (hA.perm x) = A.mat x (hA.perm x) := by
    rw [Finset.sum_eq_single x]
    · intro q _ hne
      exact (isCyclePartMatrix_mat_eq_ite hA q (hA.perm x)).trans
        (by simp [hA.perm.injective.ne hne.symm])
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hbal := A.isBalanced.1.2 (hA.perm x)
  simp only [Matrix.of_apply] at hbal
  rw [← hrow, hbal, hcol]

private lemma orbit_sum_weight {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {A : BalancedPartMatrix V μ} (hA : IsCyclePartMatrix A) (c : CycleOrbit hA.perm) :
    ((orbitFinset hA.perm c).card : ℝ) * A.mat c.out (hA.perm c.out) =
      ∑ a ∈ orbitFinset hA.perm c, ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) := by
  classical
  have hconst : ∀ a ∈ orbitFinset hA.perm c,
      ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ) = A.mat c.out (hA.perm c.out) := fun a ha ↦ by
    rw [← isCyclePartMatrix_weight_eq_meas hA a]
    obtain ⟨k, hk⟩ := Quotient.exact ((Finset.mem_filter.mp ha).2.trans (Quotient.out_eq c).symm)
    rw [← hk]; exact (isCyclePartMatrix_weight_zpow hA a k).symm
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- The cycle tuple in `\mathcal{C}_V^1` extracted from a cycle partition matrix
`A ∈ \mathcal{C}_V`. -/
noncomputable def toCycleTuple {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (A : BalancedPartMatrix V μ) (hA : IsCyclePartMatrix A) : CycleTuple V 1 where
  len := Fintype.card (CycleOrbit hA.perm)
  val i := A.mat ((cycleOrbitFinEquiv hA.perm).symm i).out
    (hA.perm ((cycleOrbitFinEquiv hA.perm).symm i).out)
  mult i := (orbitFinset hA.perm ((cycleOrbitFinEquiv hA.perm).symm i)).card
  val_mem _ := A.mem_V _ _
  val_pos i := (hA ((cycleOrbitFinEquiv hA.perm).symm i).out).choose_spec.1
  mult_pos i := by
    classical
    let eΩ := (cycleOrbitFinEquiv hA.perm).symm
    exact Finset.card_pos.mpr
      ⟨(eΩ i).out, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.out_eq _⟩⟩
  sum_eq := by
    let eΩ := (cycleOrbitFinEquiv hA.perm).symm
    classical
    simp_rw [orbit_sum_weight hA, orbitFinset]
    have h1 := sum_fiber_biUnion_equiv eΩ (Quotient.mk (cycleOrbitSetoid hA.perm))
      (fun _ ↦ True) (fun a : A.P.cells ↦ ((μ (a.1 : Set CantorSpace) : ℝ≥0) : ℝ))
    simp only [Finset.filter_true] at h1; rw [h1]
    simp_rw [← isCyclePartMatrix_weight_eq_meas hA]
    have hrow : ∀ p : A.P.cells, A.mat p (hA.perm p) = ∑ q : A.P.cells, A.mat p q := fun p ↦ by
      rw [Finset.sum_eq_single (hA.perm p)]
      · intro q _ hne; exact (isCyclePartMatrix_mat_eq_ite hA p q).trans (by simp [hne])
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hrow]; exact A.isBalanced.2

@[simp]
theorem toCycleTuple_val {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (A : BalancedPartMatrix V μ) (hA : IsCyclePartMatrix A) (i : Fin (toCycleTuple A hA).len) :
    (toCycleTuple A hA).val i =
      A.mat ((cycleOrbitFinEquiv hA.perm).symm i).out
        (hA.perm ((cycleOrbitFinEquiv hA.perm).symm i).out) := rfl

@[simp]
theorem toCycleTuple_mult {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    (A : BalancedPartMatrix V μ) (hA : IsCyclePartMatrix A) (i : Fin (toCycleTuple A hA).len) :
    (toCycleTuple A hA).mult i =
      (orbitFinset hA.perm ((cycleOrbitFinEquiv hA.perm).symm i)).card := rfl

private lemma balancedPartMatrixHom_perm_comm {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} (hB : IsCyclePartMatrix B) (hA : IsCyclePartMatrix A)
    (φ : B ⟶ A) (b : B.P.cells) : φ.toFun (hB.perm b) = hA.perm (φ.toFun b) := by
  classical
  have hpos : 0 < A.mat (φ.toFun b) (φ.toFun (hB.perm b)) := by
    have h2 := φ.isBalancedMor.2 (φ.toFun b) (φ.toFun (hB.perm b))
    simp only [Matrix.of_apply] at h2; rw [h2]
    have hle1 : B.mat b (hB.perm b) ≤ ∑ q' : B.P.cells,
        (let _ := Classical.propDecidable
         if φ.toFun b = φ.toFun b ∧ φ.toFun q' = φ.toFun (hB.perm b) then B.mat b q' else 0) := by
      refine (Finset.single_le_sum (f := fun q' : B.P.cells ↦
          let _ := Classical.propDecidable
          if φ.toFun b = φ.toFun b ∧ φ.toFun q' = φ.toFun (hB.perm b) then B.mat b q' else 0)
        (fun q' _ ↦ by split_ifs; exacts [B.isBalanced.1.1 b q', le_rfl])
        (Finset.mem_univ (hB.perm b))).trans' ?_
      simp
    have hle2 : (∑ q' : B.P.cells,
          let _ := Classical.propDecidable
          if φ.toFun b = φ.toFun b ∧ φ.toFun q' = φ.toFun (hB.perm b) then B.mat b q' else 0) ≤
        ∑ q : B.P.cells, ∑ q' : B.P.cells,
          let _ := Classical.propDecidable
          if φ.toFun q = φ.toFun b ∧ φ.toFun q' = φ.toFun (hB.perm b)
          then B.mat q q' else 0 :=
      Finset.single_le_sum (f := fun q : B.P.cells ↦ ∑ q' : B.P.cells,
          let _ := Classical.propDecidable
          if φ.toFun q = φ.toFun b ∧ φ.toFun q' = φ.toFun (hB.perm b) then B.mat q q' else 0)
        (fun q _ ↦ Finset.sum_nonneg fun q' _ ↦
          by split_ifs; exacts [B.isBalanced.1.1 q q', le_rfl])
        (Finset.mem_univ b)
    exact lt_of_lt_of_le (hB b).choose_spec.1 (hle1.trans hle2)
  exact (hA (φ.toFun b)).unique hpos (hA (φ.toFun b)).choose_spec.1

/-- Morphism in `\mathcal{C}_V^1` induced by a morphism `φ : B ⟶ A` between cycle partition
matrices. -/
noncomputable def toCycleTupleHom {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} (hB : IsCyclePartMatrix B) (hA : IsCyclePartMatrix A)
    (φ : B ⟶ A) : toCycleTuple B hB ⟶ toCycleTuple A hA := by
  let eB : Fin (toCycleTuple B hB).len ≃ CycleOrbit hB.perm := (cycleOrbitFinEquiv hB.perm).symm
  let eA : Fin (toCycleTuple A hA).len ≃ CycleOrbit hA.perm := (cycleOrbitFinEquiv hA.perm).symm
  let mapOrbit : CycleOrbit hB.perm → CycleOrbit hA.perm :=
    Quotient.lift (fun b ↦ Quotient.mk (cycleOrbitSetoid hA.perm) (φ.toFun b)) fun _ _ ⟨k, hk⟩ ↦
      Quotient.sound ⟨k, by
        rw [← perm_zpow_comm hB.perm hA.perm φ.toFun (balancedPartMatrixHom_perm_comm hB hA φ), hk]⟩
  exact { toFun i := eA.symm (mapOrbit (eB i)),
          surjective j := by
            obtain ⟨a, ha⟩ := Quotient.exists_rep (eA j); obtain ⟨b, hb⟩ := φ.isBalancedMor.1 a
            refine ⟨eB.symm (Quotient.mk _ b), ?_⟩
            simp only [eB.apply_symm_apply, mapOrbit, Quotient.lift_mk, hb, ha]
            exact eA.symm_apply_apply j,
          sum_fiber_eq j := by
            classical
            change (∑ i ∈ Finset.univ.filter (fun i ↦ eA.symm (mapOrbit (eB i)) = j),
                ((orbitFinset hB.perm (eB i)).card : ℝ) * B.mat (eB i).out (hB.perm (eB i).out)) =
              ((orbitFinset hA.perm (eA j)).card : ℝ) * A.mat (eA j).out (hA.perm (eA j).out)
            simp_rw [orbit_sum_weight hB, orbit_sum_weight hA, φ.sum_fiber_eq, orbitFinset]
            have hL := sum_fiber_biUnion_equiv eB (Quotient.mk (cycleOrbitSetoid hB.perm))
              (fun ω ↦ eA.symm (mapOrbit ω) = j)
              (fun b : B.P.cells ↦ ((μ (b.1 : Set CantorSpace) : ℝ≥0) : ℝ))
            refine hL.trans ?_
            simp_rw [show ∀ a : A.P.cells,
              (let _ := Classical.propDecidable
               ∑ b : B.P.cells, if φ.toFun b = a then ((μ (b.1 : Set CantorSpace) : ℝ≥0) : ℝ)
                 else 0) = ∑ b ∈ Finset.univ.filter (fun b : B.P.cells ↦ φ.toFun b = a),
                ((μ (b.1 : Set CantorSpace) : ℝ≥0) : ℝ) by
              intro a; dsimp only; rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              by_cases h : φ.toFun b = a <;> simp [h]]
            rw [← Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
              hne (h1.symm.trans h2))]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              mapOrbit, Quotient.lift_mk, eA.symm_apply_eq]
            exact ⟨fun hb ↦ ⟨φ.toFun b, hb, rfl⟩, fun ⟨_, ha, hba⟩ ↦ hba ▸ ha⟩,
          dvd_mult i := by
            let b₀ := (eB i).out
            have hbi : Quotient.mk (cycleOrbitSetoid hB.perm) b₀ = eB i := Quotient.out_eq (eB i)
            have hai : Quotient.mk (cycleOrbitSetoid hA.perm) (φ.toFun b₀) =
                eA (eA.symm (mapOrbit (eB i))) := by
              rw [eA.apply_symm_apply]; exact (congrArg mapOrbit hbi).symm ▸ rfl
            change (orbitFinset hA.perm (eA (eA.symm (mapOrbit (eB i))))).card ∣
              (orbitFinset hB.perm (eB i)).card
            rw [← hai, ← hbi]
            apply (perm_orbit_period_props hA.perm (φ.toFun b₀)).2.2.1
            have hcomm := perm_zpow_comm hB.perm hA.perm φ.toFun
              (balancedPartMatrixHom_perm_comm hB hA φ)
              ((orbitFinset hB.perm (Quotient.mk (cycleOrbitSetoid hB.perm) b₀)).card : ℤ) b₀
            simp only [zpow_natCast] at hcomm
            rw [← hcomm, (perm_orbit_period_props hB.perm b₀).2.1] }

private lemma toCycleTupleHom_toFun_eq {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {B A : BalancedPartMatrix V μ} (hB : IsCyclePartMatrix B) (hA : IsCyclePartMatrix A)
    (φ : B ⟶ A) (i : Fin (toCycleTuple B hB).len) :
    (cycleOrbitFinEquiv hA.perm).symm ((toCycleTupleHom hB hA φ).toFun i) =
      Quotient.lift (s := cycleOrbitSetoid hB.perm)
        (fun b ↦ Quotient.mk (cycleOrbitSetoid hA.perm) (φ.toFun b))
        (fun b₁ b₂ ⟨k, hk⟩ ↦ Quotient.sound ⟨k, by
          rw [← perm_zpow_comm hB.perm hA.perm φ.toFun
            (balancedPartMatrixHom_perm_comm hB hA φ), hk]⟩)
        ((cycleOrbitFinEquiv hB.perm).symm i) :=
  Equiv.apply_symm_apply (cycleOrbitFinEquiv hA.perm).symm _

private lemma toCycleTupleHom_comp {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {C B A : BalancedPartMatrix V μ} (hC : IsCyclePartMatrix C) (hB : IsCyclePartMatrix B)
    (hA : IsCyclePartMatrix A) (g : C ⟶ B) (f : B ⟶ A) :
    toCycleTupleHom hC hA (g ≫ f) = toCycleTupleHom hC hB g ≫ toCycleTupleHom hB hA f := by
  apply CycleTupleHom.ext; intro i
  apply (cycleOrbitFinEquiv hA.perm).symm.injective
  dsimp only [CategoryStruct.comp, CycleTupleHom.comp_toFun]
  rw [toCycleTupleHom_toFun_eq, toCycleTupleHom_toFun_eq, toCycleTupleHom_toFun_eq]
  refine Quotient.inductionOn ((cycleOrbitFinEquiv hC.perm).symm i) fun c ↦ ?_
  rfl

private def cycleTupleIsoOfEquiv {V : Set ℝ} {v : ℝ} {c d : CycleTuple V v}
    (e : Fin c.len ≃ Fin d.len) (hval : ∀ i, d.val (e i) = c.val i)
    (hmult : ∀ i, d.mult (e i) = c.mult i) : c ≅ d where
  hom := { toFun := e, surjective := e.surjective, dvd_mult i := by rw [hmult i],
           sum_fiber_eq j := by
             rw [show Finset.univ.filter (fun i ↦ e i = j) = {e.symm j} by
               ext i; simp [Equiv.eq_symm_apply], Finset.sum_singleton, ← hmult (e.symm j),
               ← hval (e.symm j), e.apply_symm_apply] }
  inv := { toFun := e.symm, surjective := e.symm.surjective,
           sum_fiber_eq i := by
             rw [show Finset.univ.filter (fun j ↦ e.symm j = i) = {e i} by
               ext j; simp [Equiv.symm_apply_eq], Finset.sum_singleton, hmult i, hval i],
           dvd_mult j := by have h1 := hmult (e.symm j); rw [e.apply_symm_apply] at h1; rw [h1] }
  hom_inv_id := CycleTupleHom.ext fun i ↦ e.symm_apply_apply i
  inv_hom_id := CycleTupleHom.ext fun j ↦ e.apply_symm_apply j

private structure RealizedCycleData {V : Set ℝ} (μ : ProbabilityMeasure CantorSpace)
    (c : CycleTuple V 1) where
  mat : BalancedPartMatrix V μ
  isCycle : IsCyclePartMatrix mat
  edgeEquiv : (Σ i : Fin c.len, Fin (c.mult i)) ≃ mat.P.cells
  perm_apply : ∀ (i : Fin c.len) (s : Fin (c.mult i)), isCycle.perm (edgeEquiv ⟨i, s⟩) =
    edgeEquiv ⟨i, nextFinMod (Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos i)) s⟩
  mat_eq : ∀ q q' : mat.P.cells,
    mat.mat q q' =
      let _ := Classical.propDecidable
      if q' = isCycle.perm q then c.val (edgeEquiv.symm q).1 else 0
  iso : c ≅ toCycleTuple mat isCycle
  iso_hom_apply : ∀ i : Fin c.len,
    iso.hom.toFun i = cycleOrbitFinEquiv isCycle.perm
      (Quotient.mk (cycleOrbitSetoid isCycle.perm)
        (edgeEquiv ⟨i, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos i)⟩⟩))

private noncomputable def realizeCycleTuple {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hmax : IsMaximalMeasure μ)
    (hVμ : clopenValuesSet μ = V) (c : CycleTuple V 1) : RealizedCycleData μ c := by
  classical
  let Edge := Σ i : Fin c.len, Fin (c.mult i)
  have hc_pos : ∀ i : Fin c.len, 0 < c.mult i :=
    fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (c.mult_pos i)
  have hsum_edges : (∑ st : Edge, c.val st.1) = 1 := by
    rw [Fintype.sum_sigma]; simp [Finset.sum_const, nsmul_eq_mul, c.sum_eq]
  have hlen_pos : 0 < c.len := cycleTuple_len_pos zero_lt_one c
  let eEdge : Fin (Fintype.card Edge) ≃ Edge := (Fintype.equivFin Edge).symm
  let hmax_ex := hmax.1 (Fintype.card Edge) (fun k ↦ c.val (eEdge k).1)
    (Fintype.card_pos_iff.mpr ⟨⟨⟨0, hlen_pos⟩, ⟨0, hc_pos ⟨0, hlen_pos⟩⟩⟩⟩)
    (fun k ↦ ⟨hVμ.symm ▸ c.val_mem (eEdge k).1, c.val_pos (eEdge k).1⟩)
    (by rw [eEdge.sum_comp (fun st : Edge ↦ c.val st.1), hsum_edges])
  let Q := Classical.choose hmax_ex; let eQ := Classical.choose (Classical.choose_spec hmax_ex)
  let heQ : ∀ i : Fin (Fintype.card Edge), ((μ ((eQ i).1 : Set CantorSpace) : ℝ≥0) : ℝ) =
      c.val (eEdge i).1 := Classical.choose_spec (Classical.choose_spec hmax_ex)
  let e : Edge ≃ Q.cells := eEdge.symm.trans eQ
  let stepFn : Edge → Edge := fun st ↦ ⟨st.1, nextFinMod (hc_pos st.1) st.2⟩
  let stepEdge : Edge ≃ Edge := Equiv.ofBijective stepFn ⟨fun ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h ↦ by
      have h1 : i₁ = i₂ := congrArg Sigma.fst h
      subst h1; congr 1
      exact (nextFinMod_bijective (hc_pos i₁)).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2),
    fun ⟨i, s⟩ ↦ let ⟨s₀, hs₀⟩ := (nextFinMod_bijective (hc_pos i)).2 s
      ⟨⟨i, s₀⟩, by dsimp only [stepFn]; simp [hs₀]⟩⟩
  let σ : Q.cells ≃ Q.cells := e.symm.trans (stepEdge.trans e)
  have hfst_σ_symm : ∀ q : Q.cells, (e.symm (σ.symm q)).1 = (e.symm q).1 := fun q ↦ by
    have h1 : e.symm (σ (σ.symm q)) = e.symm q := congrArg e.symm (σ.apply_symm_apply q)
    have h2 : stepEdge (e.symm (σ.symm q)) = e.symm (σ (σ.symm q)) := by
      dsimp only [σ, Equiv.trans_apply]; rw [e.symm_apply_apply]
    have h3 : (stepEdge (e.symm (σ.symm q))).1 = (e.symm q).1 :=
      congrArg (fun st : Edge ↦ st.1) (h2.trans h1)
    exact h3
  let B : BalancedPartMatrix V μ :=
    { P := Q, mat q q' := if q' = σ q then c.val (e.symm q).1 else 0,
      mem_V q q' := by split_ifs; exacts [c.val_mem _, hV.zero_mem],
      isBalanced := by
        refine ⟨⟨fun q q' ↦ ?_, fun q ↦ ?_⟩, ?_⟩
        · simp only [Matrix.of_apply]; split_ifs; exacts [(c.val_pos _).le, le_rfl]
        · simp only [Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [Finset.sum_eq_single (σ.symm q)]
          · simp [hfst_σ_symm q]
          · intro q' _ hne; simp [show q ≠ σ q' from fun h ↦ hne (σ.injective (by simp [← h]))]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [Matrix.of_apply, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [e.symm.sum_comp (fun st : Edge ↦ c.val st.1), hsum_edges],
      compatible q := by
        have hcomp : ((μ ((eQ (eEdge.symm (e.symm q))).1 : Set CantorSpace) : ℝ≥0) : ℝ) =
            c.val (eEdge (eEdge.symm (e.symm q))).1 := heQ (eEdge.symm (e.symm q))
        have heq_q : eQ (eEdge.symm (e.symm q)) = q := e.apply_symm_apply q
        rw [heq_q, eEdge.apply_symm_apply] at hcomp
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hcomp] }
  have hB : IsCyclePartMatrix B := fun q ↦
    ⟨σ q, by simp [B, c.val_pos], fun q' hq' ↦ by by_contra hne; simp [B, hne] at hq'⟩
  have hB_perm : hB.perm = σ := by
    refine Equiv.ext fun q ↦ ?_
    have hpos : 0 < B.mat q (σ q) := by
      change 0 < if σ q = σ q then c.val (e.symm q).1 else 0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact c.val_pos _
    exact ((hB q).unique hpos (hB q).choose_spec.1).symm
  have hfst_zpow : ∀ (z : ℤ) (q : Q.cells), (e.symm ((hB.perm ^ z) q)).1 = (e.symm q).1 :=
    fun z q ↦ (perm_zpow_invariant hB.perm (fun q' ↦ (e.symm q').1 = (e.symm q).1)
      (fun q' ↦ by
        rw [hB_perm]
        have hstep_fst : (e.symm (σ q')).1 = (e.symm q').1 := by
          dsimp only [σ, Equiv.trans_apply]; rw [e.symm_apply_apply]; rfl
        rw [hstep_fst]) z q).mpr rfl
  have hstep_pow : ∀ (i : Fin c.len) (m : ℕ) (hm : m < c.mult i),
      (hB.perm ^ m) (e ⟨i, ⟨0, hc_pos i⟩⟩) = e ⟨i, ⟨m, hm⟩⟩ := by
    intro i m; rw [hB_perm]; induction m with
    | zero => intro _; simp | succ m ih =>
      intro hm; rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.lt_of_succ_lt hm)]
      simp [σ, stepEdge, stepFn, nextFinMod, Nat.mod_eq_of_lt hm]
  let eB : Fin (Fintype.card (CycleOrbit hB.perm)) ≃ CycleOrbit hB.perm :=
    (cycleOrbitFinEquiv hB.perm).symm
  let g_fwd : Fin c.len → Fin (toCycleTuple B hB).len := fun i ↦
    eB.symm (Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i, ⟨0, hc_pos i⟩⟩))
  let e_idx := Equiv.ofBijective g_fwd ⟨fun i₁ i₂ h ↦ by
    have heB : Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i₁, ⟨0, hc_pos i₁⟩⟩) =
        Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i₂, ⟨0, hc_pos i₂⟩⟩) := eB.symm.injective h
    obtain ⟨z, hz⟩ := Quotient.exact heB
    have h1 := hfst_zpow z (e ⟨i₁, ⟨0, hc_pos i₁⟩⟩)
    rw [hz, e.symm_apply_apply, e.symm_apply_apply] at h1; exact h1.symm, fun k ↦ by
    obtain ⟨q, hq⟩ := Quotient.exists_rep (eB k); let i := (e.symm q).1
    have hsame : Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i, ⟨0, hc_pos i⟩⟩) =
        Quotient.mk (cycleOrbitSetoid hB.perm) q :=
      Quotient.sound ⟨((e.symm q).2.1 : ℤ), by
        rw [zpow_natCast]; simpa [i] using hstep_pow i (e.symm q).2.1 (e.symm q).2.2⟩
    refine ⟨i, ?_⟩; dsimp only [g_fwd]; rw [hsame, hq]; exact eB.symm_apply_apply k⟩
  have hmult_eq : ∀ i : Fin c.len, (toCycleTuple B hB).mult (e_idx i) = c.mult i := fun i ↦ by
    have he_idx : e_idx i = g_fwd i := Equiv.ofBijective_apply _ _ i
    have hfilt_eq : orbitFinset hB.perm (eB (e_idx i)) =
        Finset.univ.image (fun s : Fin (c.mult i) ↦ e ⟨i, s⟩) := by
      refine Finset.ext fun q ↦ ?_
      simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hq
        have hq' : Quotient.mk (cycleOrbitSetoid hB.perm) q =
            Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i, ⟨0, hc_pos i⟩⟩) := by
          rw [he_idx] at hq; simpa [g_fwd, eB] using hq
        obtain ⟨z, hz⟩ := Quotient.exact hq'
        have hi_eq : (e.symm q).1 = i := by
          have h1 := hfst_zpow z q
          rw [hz, e.symm_apply_apply] at h1; exact h1.symm
        let s : Fin (c.mult i) := ⟨(e.symm q).2.1, hi_eq ▸ (e.symm q).2.2⟩
        have hs_edge : e ⟨i, s⟩ = q := by
          apply e.symm.injective
          rw [e.symm_apply_apply]
          exact Sigma.ext hi_eq.symm ((Fin.heq_ext_iff (congrArg c.mult hi_eq.symm)).mpr rfl)
        exact ⟨s, hs_edge⟩
      · rintro ⟨s, hs_eq⟩
        rw [← hs_eq, he_idx]
        have hsound : Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i, s⟩) =
            Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i, ⟨0, hc_pos i⟩⟩) :=
          (Quotient.sound (s := cycleOrbitSetoid hB.perm) ⟨(s.1 : ℤ),
            by rw [zpow_natCast]; exact hstep_pow i s.1 s.2⟩).symm
        simpa [g_fwd, eB] using hsound
    change (orbitFinset hB.perm ((cycleOrbitFinEquiv hB.perm).symm (e_idx i))).card = c.mult i
    rw [show (cycleOrbitFinEquiv hB.perm).symm (e_idx i) = eB (e_idx i) from rfl, hfilt_eq,
      Finset.card_image_of_injective _ (fun _ _ h ↦
        eq_of_heq (Sigma.mk.inj_iff.mp (e.injective h)).2), Finset.card_fin]
  have hval_eq : ∀ i : Fin c.len, (toCycleTuple B hB).val (e_idx i) = c.val i := fun i ↦ by
    have hq_eq : Quotient.mk (cycleOrbitSetoid hB.perm) (eB (e_idx i)).out =
        Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i, ⟨0, hc_pos i⟩⟩) := by
      have h1 : eB (e_idx i) = Quotient.mk (cycleOrbitSetoid hB.perm) (e ⟨i, ⟨0, hc_pos i⟩⟩) :=
        eB.apply_symm_apply _
      exact (Quotient.out_eq (eB (e_idx i))).trans h1
    obtain ⟨z, hz⟩ := Quotient.exact hq_eq
    change B.mat (eB (e_idx i)).out (hB.perm (eB (e_idx i)).out) = c.val i
    rw [← isCyclePartMatrix_weight_zpow hB (eB (e_idx i)).out z, hz, hB_perm]
    have hdef : B.mat (e ⟨i, ⟨0, hc_pos i⟩⟩) (σ (e ⟨i, ⟨0, hc_pos i⟩⟩)) =
        if σ (e ⟨i, ⟨0, hc_pos i⟩⟩) = σ (e ⟨i, ⟨0, hc_pos i⟩⟩) then
          c.val (e.symm (e ⟨i, ⟨0, hc_pos i⟩⟩)).1 else 0 := rfl
    rw [hdef, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), e.symm_apply_apply]
  exact { mat := B, isCycle := hB, edgeEquiv := e,
          perm_apply := fun i s ↦ by
            rw [hB_perm]; dsimp only [σ, Equiv.trans_apply]; rw [e.symm_apply_apply]; rfl,
          mat_eq := fun q q' ↦ by
            rw [hB_perm]
            change (if q' = σ q then c.val (e.symm q).1 else 0) =
              let _ := Classical.propDecidable; if q' = σ q then c.val (e.symm q).1 else 0
            convert rfl,
          iso := cycleTupleIsoOfEquiv e_idx hval_eq hmult_eq,
          iso_hom_apply := fun i ↦ rfl }

private noncomputable def liftCycleTupleHomToMatrix {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {d : CycleTuple V 1} (R : RealizedCycleData μ d)
    {B : BalancedPartMatrix V μ} (hB : IsCyclePartMatrix B)
    (s : d ⟶ toCycleTuple B hB) (base : Fin d.len → B.P.cells)
    (hbase : ∀ i, Quotient.mk (cycleOrbitSetoid hB.perm) (base i) =
      (cycleOrbitFinEquiv hB.perm).symm (s.toFun i)) : R.mat ⟶ B := by
  classical
  let eB := (cycleOrbitFinEquiv hB.perm).symm; let dB := toCycleTuple B hB
  let D := R.mat; let e := R.edgeEquiv; let Edge := Σ i : Fin d.len, Fin (d.mult i)
  let f (st : Edge) : B.P.cells := (hB.perm ^ st.2.1) (base st.1)
  have hd_pos : ∀ i : Fin d.len, 0 < d.mult i :=
    fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (d.mult_pos i)
  have hdB_pos : ∀ j : Fin dB.len, 0 < dB.mult j :=
    fun j ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one (dB.mult_pos j)
  have hO_card : ∀ i : Fin d.len,
      (orbitFinset hB.perm (Quotient.mk (cycleOrbitSetoid hB.perm) (base i))).card =
        dB.mult (s.toFun i) := fun i ↦ by
    change (orbitFinset hB.perm (Quotient.mk (cycleOrbitSetoid hB.perm) (base i))).card =
      (orbitFinset hB.perm (eB (s.toFun i))).card
    rw [hbase i]
  have hO_pow : ∀ (i : Fin d.len) (k : ℕ),
      (hB.perm ^ (dB.mult (s.toFun i) * k)) (base i) = base i := fun i k ↦ by
    rw [pow_mul]; induction k with
    | zero => simp | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, ← hO_card i]
      exact (perm_orbit_period_props hB.perm (base i)).2.1
  have hf_step : ∀ st : Edge, f (e.symm (R.isCycle.perm (e st))) = hB.perm (f st) := by
    rintro ⟨i, m⟩; rw [R.perm_apply i m, e.symm_apply_apply]; dsimp only [f, nextFinMod]
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt m.2) with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt, pow_succ', Equiv.Perm.mul_apply]
    · obtain ⟨q, hq⟩ := s.dvd_mult i
      rw [show (m.1 + 1) % d.mult i = 0 by rw [← Nat.succ_eq_add_one, heq, Nat.mod_self],
        pow_zero, Equiv.Perm.coe_one, id_eq, ← Equiv.Perm.mul_apply, ← pow_succ']
      rw [Nat.succ_eq_add_one] at heq; rw [heq, hq, hO_pow]
  refine BalancedPartMatrixHom.mkOfIsBalancedMor (fun q ↦ f (e.symm q)) ⟨?_, ?_⟩
  · intro b
    let j := eB.symm (Quotient.mk (cycleOrbitSetoid hB.perm) b)
    let i := (s.surjective j).choose; have hi : s.toFun i = j := (s.surjective j).choose_spec
    have hbO : b ∈ orbitFinset hB.perm (Quotient.mk (cycleOrbitSetoid hB.perm) (base i)) :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ b, ((eB.apply_symm_apply _).symm.trans (congrArg eB hi.symm)).trans
          (hbase i).symm⟩
    obtain ⟨t, ht⟩ := (perm_orbit_period_props hB.perm (base i)).2.2.2 b hbO
    have ht_lt : t.1 < dB.mult (s.toFun i) := by rw [← hO_card i]; exact t.2
    refine ⟨e ⟨i, ⟨t.1, lt_of_lt_of_le ht_lt
      (Nat.le_of_dvd (hd_pos i) (s.dvd_mult i))⟩⟩, ?_⟩
    dsimp only; rw [e.symm_apply_apply]; exact ht
  · intro p p'
    have hinner : ∀ q : D.P.cells,
        (∑ q' : D.P.cells,
          let _ := Classical.propDecidable
          if f (e.symm q) = p ∧ f (e.symm q') = p' then Matrix.of D.mat q q' else 0) =
        if f (e.symm q) = p ∧ f (e.symm (R.isCycle.perm q)) = p'
        then d.val (e.symm q).1 else 0 := by
      intro q; rw [Finset.sum_eq_single (R.isCycle.perm q)]
      · simp only [Matrix.of_apply, D, R.mat_eq q (R.isCycle.perm q), ↓reduceIte]
        by_cases hcond : f (e.symm q) = p ∧ f (e.symm (R.isCycle.perm q)) = p' <;> simp [hcond, e]
      · intro q' _ hne
        simp only [Matrix.of_apply, D, R.mat_eq q q']
        split_ifs <;> simp_all
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp only [Matrix.of_apply]
    rw [isCyclePartMatrix_mat_eq_ite hB p p']
    have hinner_eq : (∑ q : D.P.cells, ∑ q' : D.P.cells,
        let _ := Classical.propDecidable
        if f (e.symm q) = p ∧ f (e.symm q') = p' then D.mat q q' else 0) =
        ∑ q : D.P.cells,
          if f (e.symm q) = p ∧ f (e.symm (R.isCycle.perm q)) = p'
          then d.val (e.symm q).1 else 0 :=
      Finset.sum_congr rfl fun q _ ↦ hinner q
    rw [hinner_eq]
    rw [← e.sum_comp (fun q : D.P.cells ↦ if f (e.symm q) = p ∧
      f (e.symm (R.isCycle.perm q)) = p' then d.val (e.symm q).1 else 0), Fintype.sum_sigma]
    simp_rw [e.symm_apply_apply, hf_step]
    split_ifs with hp'
    · subst hp'
      simp_rw [show ∀ st : Edge, (f st = p ∧ hB.perm (f st) = hB.perm p) ↔ f st = p from
        fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, congrArg hB.perm h⟩⟩]
      let j : Fin dB.len := eB.symm (Quotient.mk (cycleOrbitSetoid hB.perm) p)
      have hsum_i : ∀ i : Fin d.len,
          (∑ m : Fin (d.mult i), if f ⟨i, m⟩ = p then d.val i else 0) =
          if s.toFun i = j then ((d.mult i / dB.mult j : ℕ) : ℝ) * d.val i else 0 := by
        intro i; by_cases hi : s.toFun i = j
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
          have hpO : p ∈ orbitFinset hB.perm (Quotient.mk (cycleOrbitSetoid hB.perm) (base i)) :=
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ p, ((eB.apply_symm_apply _).symm.trans (congrArg eB hi.symm)).trans
                (hbase i).symm⟩
          obtain ⟨t₀, ht₀⟩ := (perm_orbit_period_props hB.perm (base i)).2.2.2 p hpO
          have ht₀_lt : t₀.1 < dB.mult j := by rw [← hi, ← hO_card i]; exact t₀.2
          obtain ⟨q, hq⟩ := hi ▸ s.dvd_mult i
          let g : Fin q → Fin (d.mult i) := fun k ↦ ⟨k.1 * dB.mult j + t₀.1, by
            have hk1 : k.1 + 1 ≤ q := Nat.succ_le_of_lt k.2
            have hmul : (k.1 + 1) * dB.mult j ≤ q * dB.mult j :=
              Nat.mul_le_mul_right (dB.mult j) hk1
            have hlt_q : k.1 * dB.mult j + dB.mult j ≤ d.mult i := by
              rw [add_mul, one_mul] at hmul; linarith
            omega⟩
          have hfilt_eq : Finset.univ.filter (fun m : Fin (d.mult i) ↦ f ⟨i, m⟩ = p) =
              Finset.univ.image g := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            refine ⟨fun hm ↦ ?_, ?_⟩
            · have hdvdO := (perm_orbit_period_props hB.perm (base i)).2.2.1
              rw [hO_card i, hi] at hdvdO
              have hmod : m.1 % dB.mult j = t₀.1 := by
                rcases le_or_gt t₀.1 m.1 with hle | hgt
                · obtain ⟨c, hc⟩ :=
                    hdvdO _ (perm_pow_sub_fix hB.perm (base i) hle (ht₀.trans hm.symm))
                  rw [show m.1 = dB.mult j * c + t₀.1 by omega, Nat.mul_add_mod,
                    Nat.mod_eq_of_lt ht₀_lt]
                · obtain ⟨c, hc⟩ :=
                    hdvdO _ (perm_pow_sub_fix hB.perm (base i) hgt.le (hm.trans ht₀.symm))
                  have := Nat.le_of_dvd (by omega : 0 < t₀.1 - m.1) ⟨c, hc⟩; omega
              refine ⟨⟨m.1 / dB.mult j, by
                rw [Nat.div_lt_iff_lt_mul (hdB_pos j), mul_comm, ← hq]; exact m.2⟩, Fin.ext ?_⟩
              dsimp [g]; have hdm := Nat.div_add_mod m.1 (dB.mult j)
              rw [mul_comm, hmod] at hdm; exact hdm
            · rintro ⟨k, -, rfl⟩
              dsimp only [f, g]
              rw [add_comm, pow_add, Equiv.Perm.mul_apply, mul_comm, ← hi, hO_pow, ht₀]
          rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, Finset.card_image_of_injective _
            (fun k₁ k₂ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right (hdB_pos j)
              (by have := congrArg Fin.val h; dsimp [g] at this; omega))),
            Finset.card_fin, nsmul_eq_mul, hq, Nat.mul_div_cancel_left q (hdB_pos j)]
        · simp only [hi, ↓reduceIte]; refine Finset.sum_eq_zero fun m _ ↦ ?_
          have hne : f ⟨i, m⟩ ≠ p := fun hfp ↦ hi (eB.injective ((hbase i).symm.trans
            ((Quotient.sound (s := cycleOrbitSetoid hB.perm) ⟨(m.1 : ℤ), by
                simp [f, zpow_natCast]⟩).trans
              ((congrArg (Quotient.mk (cycleOrbitSetoid hB.perm)) hfp).trans
                (eB.apply_symm_apply _).symm))))
          simp [hne]
      simp_rw [hsum_i, ← Finset.sum_filter]
      have hdB_ne : (dB.mult j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdB_pos j).ne'
      rw [Finset.sum_congr rfl (fun i hi ↦ by
        rw [Nat.cast_div ((Finset.mem_filter.mp hi).2 ▸ s.dvd_mult i) hdB_ne, div_mul_eq_mul_div]),
        ← Finset.sum_div, s.sum_fiber_eq j, mul_div_cancel_left₀ _ hdB_ne]
      obtain ⟨k, hk⟩ := Quotient.exact (s := cycleOrbitSetoid hB.perm)
        ((eB.apply_symm_apply (Quotient.mk (cycleOrbitSetoid hB.perm) p)).symm.trans
          (Quotient.out_eq (eB j)).symm)
      dsimp only [dB, toCycleTuple]; rw [← hk]; exact (isCyclePartMatrix_weight_zpow hB p k).symm
    · symm; exact Finset.sum_eq_zero fun st _ ↦ Finset.sum_eq_zero fun m _ ↦ by
        simp [show ¬(f ⟨st, m⟩ = p ∧ hB.perm (f ⟨st, m⟩) = p') from fun h ↦ hp' (h.1 ▸ h.2.symm)]

private lemma liftCycleTupleHomToMatrix_spec {V : Set ℝ} {μ : ProbabilityMeasure CantorSpace}
    {d : CycleTuple V 1} (R : RealizedCycleData μ d)
    {B : BalancedPartMatrix V μ} (hB : IsCyclePartMatrix B)
    (s : d ⟶ toCycleTuple B hB) (base : Fin d.len → B.P.cells)
    (hbase : ∀ i, Quotient.mk (cycleOrbitSetoid hB.perm) (base i) =
      (cycleOrbitFinEquiv hB.perm).symm (s.toFun i)) :
    R.iso.hom ≫ toCycleTupleHom R.isCycle hB (liftCycleTupleHomToMatrix R hB s base hbase) = s := by
  apply CycleTupleHom.ext; intro i
  have h1 :
      (R.iso.hom ≫ toCycleTupleHom R.isCycle hB
          (liftCycleTupleHomToMatrix R hB s base hbase)).toFun i =
        (toCycleTupleHom R.isCycle hB (liftCycleTupleHomToMatrix R hB s base hbase)).toFun
          (R.iso.hom.toFun i) := rfl
  rw [h1]
  apply (cycleOrbitFinEquiv hB.perm).symm.injective
  rw [toCycleTupleHom_toFun_eq, R.iso_hom_apply i, Equiv.symm_apply_apply, Quotient.lift_mk]
  have h2 : (liftCycleTupleHomToMatrix R hB s base hbase).toFun
      (R.edgeEquiv ⟨i, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (d.mult_pos i)⟩⟩) = base i := by
    change (hB.perm ^ (R.edgeEquiv.symm (R.edgeEquiv ⟨i, ⟨0, _⟩⟩)).2.1)
      (base (R.edgeEquiv.symm (R.edgeEquiv ⟨i, ⟨0, _⟩⟩)).1) = base i
    rw [R.edgeEquiv.symm_apply_apply]; rfl
  rw [h2, hbase i]

/-- Every cycle tuple `c : CycleTuple V 1` is realized by some cycle partition matrix
`A ∈ \mathcal{C}_V` with `toCycleTuple A hA ≅ c`. -/
theorem exists_cyclePartMatrix_of_cycleTuple {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V) (c : CycleTuple V 1) :
    ∃ (A : BalancedPartMatrix V μ) (hA : IsCyclePartMatrix A),
      Nonempty (toCycleTuple A hA ≅ c) :=
  let R := realizeCycleTuple hV hmax hVμ c; ⟨R.mat, R.isCycle, ⟨R.iso.symm⟩⟩

/-- Realizing a morphism `φ : c ⟶ toCycleTuple A hA` as a morphism `Φ : B ⟶ A` from a cycle
partition matrix `B` whose cycle tuple is isomorphic to `c` via `e : c ≅ toCycleTuple B hB`
satisfying `e.hom ≫ toCycleTupleHom hB hA Φ = φ`. -/
theorem exists_cyclePartMatrixHom_of_cycleTupleHom {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V)
    {A : BalancedPartMatrix V μ} (hA : IsCyclePartMatrix A)
    {c : CycleTuple V 1} (φ : c ⟶ toCycleTuple A hA) :
    ∃ (B : BalancedPartMatrix V μ) (hB : IsCyclePartMatrix B)
      (Φ : B ⟶ A) (e : c ≅ toCycleTuple B hB), e.hom ≫ toCycleTupleHom hB hA Φ = φ := by
  classical
  let R := realizeCycleTuple hV hmax hVμ c
  let eA := (cycleOrbitFinEquiv hA.perm).symm
  let Φ := liftCycleTupleHomToMatrix R hA φ (fun i ↦ (eA (φ.toFun i)).out)
    (fun _ ↦ Quotient.out_eq _)
  exact ⟨R.mat, R.isCycle, Φ, R.iso, liftCycleTupleHomToMatrix_spec R hA φ _ _⟩

/-- Directedness of `\mathcal{C}_V` is equivalent to directedness of `CycleTuple V 1`. -/
theorem isDirectedCat_cyclePartMatrix_iff_cycleTuple_one {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V) :
    IsDirectedCat
        (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix) ↔
      IsDirectedCat (CycleTuple V 1) := by
  classical
  refine ⟨fun hdir c d ↦ ?_, fun hdir A B ↦ ?_⟩
  · obtain ⟨A, hA, ⟨isoA⟩⟩ := exists_cyclePartMatrix_of_cycleTuple hV hmax hVμ c
    obtain ⟨B, hB, ⟨isoB⟩⟩ := exists_cyclePartMatrix_of_cycleTuple hV hmax hVμ d
    obtain ⟨C, ⟨φA⟩, ⟨φB⟩⟩ := hdir ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨toCycleTuple C.obj C.property, ⟨toCycleTupleHom C.property hA φA.hom ≫ isoA.hom⟩,
      ⟨toCycleTupleHom C.property hB φB.hom ≫ isoB.hom⟩⟩
  · obtain ⟨u, ⟨φA⟩, ⟨φB⟩⟩ := hdir (toCycleTuple A.obj A.property) (toCycleTuple B.obj B.property)
    let R := realizeCycleTuple hV hmax hVμ u
    let eA := (cycleOrbitFinEquiv A.property.perm).symm
    let eB := (cycleOrbitFinEquiv B.property.perm).symm
    exact ⟨⟨R.mat, R.isCycle⟩,
      ⟨⟨liftCycleTupleHomToMatrix R A.property φA (fun i ↦ (eA (φA.toFun i)).out)
        (fun _ ↦ Quotient.out_eq _)⟩⟩,
      ⟨⟨liftCycleTupleHomToMatrix R B.property φB (fun i ↦ (eB (φB.toFun i)).out)
        (fun _ ↦ Quotient.out_eq _)⟩⟩⟩

private theorem exists_joint_cyclePartMatrix_lift {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace} (hmax : IsMaximalMeasure μ)
    (hVμ : clopenValuesSet μ = V)
    {A B₀ B₁ : BalancedPartMatrix V μ} (hA : IsCyclePartMatrix A)
    (hB₀ : IsCyclePartMatrix B₀) (hB₁ : IsCyclePartMatrix B₁) (r₀ : B₀ ⟶ A) (r₁ : B₁ ⟶ A)
    {d : CycleTuple V 1} (s₀ : d ⟶ toCycleTuple B₀ hB₀) (s₁ : d ⟶ toCycleTuple B₁ hB₁)
    (hcomm : s₀ ≫ toCycleTupleHom hB₀ hA r₀ = s₁ ≫ toCycleTupleHom hB₁ hA r₁) :
    ∃ (D : BalancedPartMatrix V μ) (hD : IsCyclePartMatrix D) (Ψ₀ : D ⟶ B₀) (Ψ₁ : D ⟶ B₁),
      Nonempty (d ≅ toCycleTuple D hD) ∧ Ψ₀ ≫ r₀ = Ψ₁ ≫ r₁ := by
  classical
  let eA := (cycleOrbitFinEquiv hA.perm).symm
  let l_idx (i : Fin d.len) := (s₀ ≫ toCycleTupleHom hB₀ hA r₀).toFun i
  have hex_b : ∀ {B : BalancedPartMatrix V μ} (hB : IsCyclePartMatrix B) (r : B ⟶ A)
      (s : d ⟶ toCycleTuple B hB),
      (∀ i : Fin d.len, (s ≫ toCycleTupleHom hB hA r).toFun i = l_idx i) →
      ∀ i : Fin d.len, ∃ b : B.P.cells,
        Quotient.mk (cycleOrbitSetoid hB.perm) b =
          (cycleOrbitFinEquiv hB.perm).symm (s.toFun i) ∧
        r.toFun b = (eA (l_idx i)).out := by
    intro B hB r s hs_eq i
    let x := ((cycleOrbitFinEquiv hB.perm).symm (s.toFun i)).out
    have hqA : Quotient.mk (cycleOrbitSetoid hA.perm) (r.toFun x) =
        Quotient.mk (cycleOrbitSetoid hA.perm) (eA (l_idx i)).out := by
      have h1 : eA (l_idx i) = Quotient.mk (cycleOrbitSetoid hA.perm) (r.toFun x) := by
        rw [← hs_eq i]
        change (cycleOrbitFinEquiv hA.perm).symm
          ((toCycleTupleHom hB hA r).toFun (s.toFun i)) = _
        rw [toCycleTupleHom_toFun_eq,
          ← Quotient.out_eq ((cycleOrbitFinEquiv hB.perm).symm (s.toFun i)), Quotient.lift_mk]
      exact h1.symm.trans (Quotient.out_eq (eA (l_idx i))).symm
    obtain ⟨k, hk⟩ := Quotient.exact hqA
    refine ⟨(hB.perm ^ k) x, (Quotient.sound (s := cycleOrbitSetoid hB.perm) ⟨k, rfl⟩).symm.trans
      (Quotient.out_eq _), ?_⟩
    rw [perm_zpow_comm hB.perm hA.perm r.toFun (balancedPartMatrixHom_perm_comm hB hA r), hk]
  choose b₀ hb₀_orb hb₀_map using hex_b hB₀ r₀ s₀ (fun _ ↦ rfl)
  choose b₁ hb₁_orb hb₁_map using hex_b hB₁ r₁ s₁
    (fun i ↦ congrFun (congrArg CycleTupleHom.toFun hcomm.symm) i)
  let R := realizeCycleTuple hV hmax hVμ d
  refine ⟨R.mat, R.isCycle, liftCycleTupleHomToMatrix R hB₀ s₀ b₀ hb₀_orb,
    liftCycleTupleHomToMatrix R hB₁ s₁ b₁ hb₁_orb, ⟨R.iso⟩, ?_⟩
  apply BalancedPartMatrixHom.ext; intro q
  change r₀.toFun ((hB₀.perm ^ (R.edgeEquiv.symm q).2.1) (b₀ (R.edgeEquiv.symm q).1)) =
    r₁.toFun ((hB₁.perm ^ (R.edgeEquiv.symm q).2.1) (b₁ (R.edgeEquiv.symm q).1))
  have h0 := perm_zpow_comm hB₀.perm hA.perm r₀.toFun (balancedPartMatrixHom_perm_comm hB₀ hA r₀)
    ((R.edgeEquiv.symm q).2.1 : ℤ) (b₀ (R.edgeEquiv.symm q).1)
  have h1 := perm_zpow_comm hB₁.perm hA.perm r₁.toFun (balancedPartMatrixHom_perm_comm hB₁ hA r₁)
    ((R.edgeEquiv.symm q).2.1 : ℤ) (b₁ (R.edgeEquiv.symm q).1)
  simp only [zpow_natCast] at h0 h1; rw [h0, h1, hb₀_map, hb₁_map]

/-- Cofinal amalgamation in `\mathcal{C}_V` is equivalent to cofinal amalgamation in
`CycleTuple V 1`. -/
theorem hasCofinalAmalgamation_cyclePartMatrix_iff_cycleTuple_one {V : Set ℝ} (hV : IsGroupLike V)
    {μ : ProbabilityMeasure CantorSpace}
    (hmax : IsMaximalMeasure μ) (hVμ : clopenValuesSet μ = V) :
    HasCofinalAmalgamation
        (ObjectProperty.FullSubcategory (C := BalancedPartMatrix V μ) IsCyclePartMatrix) ↔
      HasCofinalAmalgamation (CycleTuple V 1) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hcof, hamalg⟩
    refine ⟨{ c | ∃ A ∈ S, Nonempty (toCycleTuple A.obj A.property ≅ c) }, fun c ↦ ?_, ?_⟩
    · obtain ⟨A, hA, ⟨isoA⟩⟩ := exists_cyclePartMatrix_of_cycleTuple hV hmax hVμ c
      obtain ⟨B, hBS, ⟨p⟩⟩ := hcof ⟨A, hA⟩
      exact ⟨toCycleTuple B.obj B.property, ⟨B, hBS, ⟨Iso.refl _⟩⟩,
        ⟨toCycleTupleHom B.property hA p.hom ≫ isoA.hom⟩⟩
    · rintro c d₀ d₁ ⟨A, hAS, ⟨isoA⟩⟩ ⟨B₀, hB₀S, ⟨isoB₀⟩⟩ ⟨B₁, hB₁S, ⟨isoB₁⟩⟩ r₀ r₁
      let ψ₀ := isoB₀.hom ≫ r₀ ≫ isoA.inv; let ψ₁ := isoB₁.hom ≫ r₁ ≫ isoA.inv
      obtain ⟨C₀, hC₀, Φ₀, e₀, hcomm₀⟩ :=
        exists_cyclePartMatrixHom_of_cycleTupleHom hV hmax hVμ A.property ψ₀
      obtain ⟨C₁, hC₁, Φ₁, e₁, hcomm₁⟩ :=
        exists_cyclePartMatrixHom_of_cycleTupleHom hV hmax hVμ A.property ψ₁
      obtain ⟨D₀, hD₀S, ⟨q₀⟩⟩ := hcof ⟨C₀, hC₀⟩; obtain ⟨D₁, hD₁S, ⟨q₁⟩⟩ := hcof ⟨C₁, hC₁⟩
      obtain ⟨E, hES, s₀, s₁, hcommE⟩ := hamalg hAS hD₀S hD₁S ⟨q₀.hom ≫ Φ₀⟩ ⟨q₁.hom ≫ Φ₁⟩
      refine ⟨toCycleTuple E.obj E.property, ⟨E, hES, ⟨Iso.refl _⟩⟩,
        toCycleTupleHom E.property D₀.property s₀.hom ≫ toCycleTupleHom D₀.property hC₀ q₀.hom ≫
          e₀.inv ≫ isoB₀.hom,
        toCycleTupleHom E.property D₁.property s₁.hom ≫ toCycleTupleHom D₁.property hC₁ q₁.hom ≫
          e₁.inv ≫ isoB₁.hom, ?_⟩
      have h1 : toCycleTupleHom E.property A.property (s₀.hom ≫ q₀.hom ≫ Φ₀) =
          toCycleTupleHom E.property A.property (s₁.hom ≫ q₁.hom ≫ Φ₁) :=
        congrArg (toCycleTupleHom E.property A.property) (congrArg InducedCategory.Hom.hom hcommE)
      rw [toCycleTupleHom_comp (hB := D₀.property), toCycleTupleHom_comp (hB := hC₀),
        toCycleTupleHom_comp (hB := D₁.property), toCycleTupleHom_comp (hB := hC₁)] at h1
      have h2 : (toCycleTupleHom E.property D₀.property s₀.hom ≫
            toCycleTupleHom D₀.property hC₀ q₀.hom ≫ e₀.inv) ≫ ψ₀ =
          (toCycleTupleHom E.property D₁.property s₁.hom ≫
            toCycleTupleHom D₁.property hC₁ q₁.hom ≫ e₁.inv) ≫ ψ₁ := by
        rw [← hcomm₀, ← hcomm₁]; simpa [Category.assoc] using h1
      dsimp only [ψ₀, ψ₁] at h2 ⊢; simpa [Category.assoc] using congrArg (fun f ↦ f ≫ isoA.hom) h2
  · rintro ⟨S', hcof', hamalg'⟩
    let S'' : Set (CycleTuple V 1) := { c | ∃ c' ∈ S', Nonempty (c ≅ c') }
    refine ⟨{ A | toCycleTuple A.obj A.property ∈ S'' }, fun A ↦ ?_, ?_⟩
    · obtain ⟨c', hc'S, ⟨φ⟩⟩ := hcof' (toCycleTuple A.obj A.property)
      obtain ⟨B, hB, Φ, e, _⟩ :=
        exists_cyclePartMatrixHom_of_cycleTupleHom hV hmax hVμ A.property φ
      exact ⟨⟨B, hB⟩, ⟨c', hc'S, ⟨e.symm⟩⟩, ⟨⟨Φ⟩⟩⟩
    · rintro A B₀ B₁ ⟨cA', hcA', ⟨eA⟩⟩ ⟨c₀', hc₀', ⟨e₀⟩⟩ ⟨c₁', hc₁', ⟨e₁⟩⟩ r₀ r₁
      obtain ⟨d', hd'S, s₀', s₁', hcomm'⟩ := hamalg' hcA' hc₀' hc₁'
        (e₀.symm.hom ≫ toCycleTupleHom B₀.property A.property r₀.hom ≫ eA.hom)
        (e₁.symm.hom ≫ toCycleTupleHom B₁.property A.property r₁.hom ≫ eA.hom)
      let s₀ := s₀' ≫ e₀.symm.hom; let s₁ := s₁' ≫ e₁.symm.hom
      have hcomm : s₀ ≫ toCycleTupleHom B₀.property A.property r₀.hom =
          s₁ ≫ toCycleTupleHom B₁.property A.property r₁.hom := by
        simpa [s₀, s₁, Category.assoc] using congrArg (fun f ↦ f ≫ eA.inv) hcomm'
      obtain ⟨D, hD, Ψ₀, Ψ₁, ⟨isoD⟩, hcommD⟩ := exists_joint_cyclePartMatrix_lift hV hmax hVμ
        A.property B₀.property B₁.property r₀.hom r₁.hom s₀ s₁ hcomm
      exact ⟨⟨D, hD⟩, ⟨d', hd'S, ⟨isoD.symm⟩⟩, ⟨Ψ₀⟩, ⟨Ψ₁⟩, InducedCategory.hom_ext hcommD⟩

end CycleBridge

end Papers.arxiv_2501_17098
