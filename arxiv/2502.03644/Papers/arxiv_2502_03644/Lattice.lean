module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred J. Hickernell, Nathan Kirk, Aleksei G.
   Sorokin, "Quasi-Monte Carlo Methods: What, Why, and How?", arXiv:2502.03644,
   https://arxiv.org/abs/2502.03644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Discrepancy.Sequence
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Digits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lattice Sequences, Van der Corput Sequences, Halton/Hammersley Nodes, and CBC Search

Formalization of Sections 3.1 ("Lattice Sequences"), 3.3 ("Halton sequences"), and 3.4 ("LD Nodes
by Optimization") of Fred J. Hickernell, Nathan Kirk, and Aleksei G. Sorokin, *Quasi-Monte Carlo
Methods: What, Why, and How?* (`arXiv:2502.03644`).

## Main declarations

* `modOneVec`, `modOneAdd`, `modOneNeg`, `modOneSub`: coordinatewise modulo-$1$ arithmetic on
  $[0, 1)^d$ and its group laws.
* `latticeNode`, `latticeNodeSet`, `extensibleLatticeSeq`: finite rank-$1$ lattice rules and
  extensible lattice sequences via the van der Corput radical inverse.
* `radicalInverse_eq_sum_digit`, `radicalInverse_eq_tsum_digit`, `realDigit_radicalInverse`,
  `radicalInverse_pow`, `radicalInverse_two_six`, `image_radicalInverse_range`,
  `radicalInverse_two_pow_add`: base-$b$ digit-reversal properties of `radicalInverse`.
* `haltonSeqWithBases`, `haltonSeqWithBases_primes_eq_haltonSeq`, `hammersleyNode`: Halton
  sequences and Hammersley node sets.
* `card_exhaustiveLatticeSearch`, `card_cbcLatticeSearch`, `cbc_lt_exhaustiveLatticeSearch`,
  `cbc_lt_exhaustiveLatticeSearch_of_three_le_dim`: exhaustive vs. CBC search-space cardinalities.

## Source correspondence

`HickernellMCQMC2024_QMCTutorialarxiv.tex` (`arXiv:2502.03644`):
* `\label{sec:lattice}` (`\eqref{eq:latticepts}`, `\eqref{eq:vdc}`, `\eqref{eq:extensiblelattice}`):
  `modOneVec`, `modOneAdd`, `modOneNeg`, `modOneSub`, `latticeNode`, `latticeNodeSet`,
  `latticeNode_add`, `latticeNode_sub`, `zero_mem_latticeNodeSet`, `modOneAdd_mem_latticeNodeSet`,
  `modOneNeg_mem_latticeNodeSet`, `modOneSub_mem_latticeNodeSet`, `latticeNode_sixteen_example_one`,
  `injOn_latticeNode_sixteen_example`, `radicalInverse_eq_sum_digit`,
  `radicalInverse_eq_tsum_digit`, `radicalInverse_two_six`, `image_radicalInverse_range`,
  `extensibleLatticeSeq`, `image_extensibleLatticeSeq_range`, `extensibleLatticeSeq_two_pow_add`,
  `extensibleLatticeSeq_two_example_two`, `extensibleLatticeSeq_two_example_four`,
  `extensibleLatticeSeq_two_example_eight`.
* `\label{sec:Halton}` (`\eqref{eq:Halton}`, `\eqref{eq:hammersley}`): `haltonSeqWithBases`,
  `haltonSeqWithBases_primes_eq_haltonSeq`, `hammersleyNode`, `hammersleyNode_mem_unitCube`.
* `\label{sec:optLD}`: `latticeNode_mod_int`, `card_exhaustiveLatticeSearch`,
  `card_cbcLatticeSearch`, `cbc_lt_exhaustiveLatticeSearch`,
  `cbc_lt_exhaustiveLatticeSearch_of_three_le_dim`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open NumberTheory.Discrepancy QMC PaperLib

namespace Papers.arxiv_2502_03644

/-! ### 1. Coordinatewise Modulo-1 Arithmetic and Lattice Constructions -/

private lemma fract_neg_fract (a : ℝ) : Int.fract (-Int.fract a) = Int.fract (-a) :=
  Int.fract_eq_fract.mpr ⟨⌊a⌋, by linarith [Int.fract_add_floor a]⟩

/-- Coordinatewise fractional-part reduction $x \bmod \boldsymbol{1} \in [0, 1)^d$. -/
noncomputable def modOneVec {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun j ↦ Int.fract (x j)

lemma modOneVec_def {d : ℕ} (x : Fin d → ℝ) : modOneVec x = fun j ↦ Int.fract (x j) := by rfl

@[simp, grind =] lemma modOneVec_apply {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    modOneVec x j = Int.fract (x j) := by rfl

/-- Coordinatewise addition modulo $1$ on $\mathbb{R}^d$, taking values in $[0, 1)^d$. -/
noncomputable def modOneAdd {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ := fun j ↦ Int.fract (x j + y j)

lemma modOneAdd_def {d : ℕ} (x y : Fin d → ℝ) :
    modOneAdd x y = fun j ↦ Int.fract (x j + y j) := by rfl

@[simp, grind =] lemma modOneAdd_apply {d : ℕ} (x y : Fin d → ℝ) (j : Fin d) :
    modOneAdd x y j = Int.fract (x j + y j) := by rfl

/-- Coordinatewise negation modulo $1$ on $\mathbb{R}^d$, taking values in $[0, 1)^d$. -/
noncomputable def modOneNeg {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun j ↦ Int.fract (-x j)

lemma modOneNeg_def {d : ℕ} (x : Fin d → ℝ) : modOneNeg x = fun j ↦ Int.fract (-x j) := by rfl

@[simp, grind =] lemma modOneNeg_apply {d : ℕ} (x : Fin d → ℝ) (j : Fin d) :
    modOneNeg x j = Int.fract (-x j) := by rfl

/-- Coordinatewise subtraction modulo $1$ on $\mathbb{R}^d$, taking values in $[0, 1)^d$. -/
noncomputable def modOneSub {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ := fun j ↦ Int.fract (x j - y j)

lemma modOneSub_def {d : ℕ} (x y : Fin d → ℝ) :
    modOneSub x y = fun j ↦ Int.fract (x j - y j) := by rfl

@[simp, grind =] lemma modOneSub_apply {d : ℕ} (x y : Fin d → ℝ) (j : Fin d) :
    modOneSub x y j = Int.fract (x j - y j) := by rfl

lemma modOneVec_mem_unitCube {d : ℕ} (x : Fin d → ℝ) : modOneVec x ∈ MeasureTheory.unitCube d :=
  MeasureTheory.mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma modOneAdd_mem_unitCube {d : ℕ} (x y : Fin d → ℝ) : modOneAdd x y ∈ MeasureTheory.unitCube d :=
  MeasureTheory.mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma modOneNeg_mem_unitCube {d : ℕ} (x : Fin d → ℝ) : modOneNeg x ∈ MeasureTheory.unitCube d :=
  MeasureTheory.mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

lemma modOneSub_mem_unitCube {d : ℕ} (x y : Fin d → ℝ) : modOneSub x y ∈ MeasureTheory.unitCube d :=
  MeasureTheory.mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

@[simp, grind =] lemma modOneVec_zero {d : ℕ} : modOneVec (0 : Fin d → ℝ) = 0 := by ext j; simp

lemma modOneVec_eq_self {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ MeasureTheory.unitCube d) :
    modOneVec x = x := by ext j; exact Int.fract_eq_self.mpr (MeasureTheory.mem_unitCube.mp hx j)

@[simp, grind =] lemma modOneVec_idem {d : ℕ} (x : Fin d → ℝ) :
    modOneVec (modOneVec x) = modOneVec x := modOneVec_eq_self (modOneVec_mem_unitCube x)

@[simp, grind =] lemma modOneAdd_modOneVec_left {d : ℕ} (x y : Fin d → ℝ) :
    modOneAdd (modOneVec x) y = modOneAdd x y := by ext j; exact Int.fract_fract_add (x j) (y j)

@[simp, grind =] lemma modOneAdd_modOneVec_right {d : ℕ} (x y : Fin d → ℝ) :
    modOneAdd x (modOneVec y) = modOneAdd x y := by ext j; exact Int.fract_add_fract (x j) (y j)

lemma modOneAdd_comm {d : ℕ} (x y : Fin d → ℝ) : modOneAdd x y = modOneAdd y x := by
  ext j; simp [add_comm]

lemma modOneAdd_assoc {d : ℕ} (x y z : Fin d → ℝ) :
    modOneAdd (modOneAdd x y) z = modOneAdd x (modOneAdd y z) := by
  ext j; simp only [modOneAdd_apply, Int.fract_fract_add, Int.fract_add_fract, add_assoc]

lemma modOneAdd_zero_left {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ MeasureTheory.unitCube d) :
    modOneAdd 0 x = x := by simpa [modOneAdd_def, modOneVec_def] using modOneVec_eq_self hx

lemma modOneAdd_zero_right {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ MeasureTheory.unitCube d) :
    modOneAdd x 0 = x := by rw [modOneAdd_comm]; exact modOneAdd_zero_left hx

@[simp, grind =] lemma modOneNeg_zero {d : ℕ} : modOneNeg (0 : Fin d → ℝ) = 0 := by ext j; simp

@[simp, grind =] lemma modOneNeg_modOneVec {d : ℕ} (x : Fin d → ℝ) :
    modOneNeg (modOneVec x) = modOneNeg x := by ext j; exact fract_neg_fract (x j)

@[simp, grind =] lemma modOneAdd_modOneNeg_self {d : ℕ} (x : Fin d → ℝ) :
    modOneAdd x (modOneNeg x) = 0 := by ext j; simp [Int.fract_add_fract]

@[simp, grind =] lemma modOneAdd_self_modOneNeg {d : ℕ} (x : Fin d → ℝ) :
    modOneAdd (modOneNeg x) x = 0 := by rw [modOneAdd_comm, modOneAdd_modOneNeg_self]

lemma modOneSub_eq_modOneAdd_modOneNeg {d : ℕ} (x y : Fin d → ℝ) :
    modOneSub x y = modOneAdd x (modOneNeg y) := by
  ext j; simp [Int.fract_add_fract, sub_eq_add_neg]

@[simp, grind =] lemma modOneSub_self {d : ℕ} (x : Fin d → ℝ) : modOneSub x x = 0 := by
  rw [modOneSub_eq_modOneAdd_modOneNeg, modOneAdd_modOneNeg_self]

@[simp, grind =] lemma modOneSub_modOneAdd_right {d : ℕ} (x y Δ : Fin d → ℝ) :
    modOneSub (modOneAdd x Δ) (modOneAdd y Δ) = modOneSub x y := by
  ext j
  simp only [modOneSub_apply, modOneAdd_apply, Int.fract_eq_fract]
  refine ⟨-(⌊x j + Δ j⌋ - ⌊y j + Δ j⌋), ?_⟩
  push_cast
  linarith [Int.fract_add_floor (x j + Δ j), Int.fract_add_floor (y j + Δ j)]

lemma modOneNeg_modOneSub {d : ℕ} (x y : Fin d → ℝ) :
    modOneNeg (modOneSub x y) = modOneSub y x := by
  ext j
  simp only [modOneNeg_apply, modOneSub_apply, fract_neg_fract, neg_sub]

lemma modOneAdd_modOneSub_cancel {d : ℕ} (x y : Fin d → ℝ) :
    modOneAdd (modOneSub x y) y = modOneVec x := by
  ext j
  simp only [modOneAdd_apply, modOneSub_apply, modOneVec_apply, Int.fract_fract_add, sub_add_cancel]

lemma modOneSub_modOneAdd_cancel {d : ℕ} (x y : Fin d → ℝ) :
    modOneSub (modOneAdd x y) y = modOneVec x := by
  rw [modOneSub_eq_modOneAdd_modOneNeg, modOneAdd_assoc, modOneAdd_modOneNeg_self]
  ext j; simp

lemma geomShift_eq_modOneAdd {d N : ℕ} (P : Fin N → Fin d → ℝ) (Δ : Fin d → ℝ) (i : Fin N) :
    geomShift P Δ i = modOneAdd (P i) Δ := by ext j; simp

/-- The $i$-th node $i \boldsymbol{h} / n \bmod \boldsymbol{1}$ of a rank-$1$ lattice rule. -/
noncomputable def latticeNode {d : ℕ} (n : ℕ) (h : Fin d → ℤ) (i : ℕ) : Fin d → ℝ :=
  fun j ↦ Int.fract ((i : ℝ) * (h j : ℝ) / (n : ℝ))

lemma latticeNode_def {d : ℕ} (n : ℕ) (h : Fin d → ℤ) (i : ℕ) :
    latticeNode n h i = fun j ↦ Int.fract ((i : ℝ) * (h j : ℝ) / (n : ℝ)) := by rfl

@[simp, grind =] lemma latticeNode_apply {d : ℕ} (n : ℕ) (h : Fin d → ℤ) (i : ℕ) (j : Fin d) :
    latticeNode n h i j = Int.fract ((i : ℝ) * (h j : ℝ) / (n : ℝ)) := by rfl

/-- The finite rank-$1$ lattice node set $\{\boldsymbol{x}_0^{\mathrm{lat}}, \ldots,
\boldsymbol{x}_{n-1}^{\mathrm{lat}}\} \subseteq [0, 1)^d$. -/
noncomputable def latticeNodeSet {d : ℕ} (n : ℕ) (h : Fin d → ℤ) : Set (Fin d → ℝ) :=
  (latticeNode n h) '' (Finset.range n : Set ℕ)

lemma latticeNodeSet_def {d : ℕ} (n : ℕ) (h : Fin d → ℤ) :
    latticeNodeSet n h = (latticeNode n h) '' (Finset.range n : Set ℕ) := by rfl

@[simp, grind =] lemma mem_latticeNodeSet {d n : ℕ} {h : Fin d → ℤ} {x : Fin d → ℝ} :
    x ∈ latticeNodeSet n h ↔ ∃ i < n, latticeNode n h i = x := by simp [latticeNodeSet]

@[simp, grind =] lemma latticeNode_zero {d : ℕ} (n : ℕ) (h : Fin d → ℤ) :
    latticeNode n h 0 = 0 := by ext j; simp

lemma latticeNode_mem_unitCube {d : ℕ} (n : ℕ) (h : Fin d → ℤ) (i : ℕ) :
    latticeNode n h i ∈ MeasureTheory.unitCube d :=
  MeasureTheory.mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Periodicity of `latticeNode n h` modulo $n$ for $n \ge 1$. -/
theorem latticeNode_mod {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ) (i : ℕ) :
    latticeNode n h (i % n) = latticeNode n h i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  ext j; simp only [latticeNode_apply, Int.fract_eq_fract]; let q : ℕ := i / n
  refine ⟨-(q : ℤ) * h j, ?_⟩
  have hdiv : (i : ℝ) = (n : ℝ) * (q : ℝ) + ((i % n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod i n).symm
  push_cast; rw [hdiv]; field_simp [hn0]; ring

/-- Reducing the generating vector $\boldsymbol{h}$ modulo $n$ preserves `latticeNode n h`. -/
theorem latticeNode_mod_int {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ) (i : ℕ) :
    latticeNode n (fun j ↦ h j % (n : ℤ)) i = latticeNode n h i := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  ext j; simp only [latticeNode_apply, Int.fract_eq_fract]
  refine ⟨-(i : ℤ) * (h j / (n : ℤ)), ?_⟩
  have hdiv : (h j : ℝ) = (n : ℝ) * ((h j / (n : ℤ) : ℤ) : ℝ) + ((h j % (n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast (Int.mul_ediv_add_emod (h j) (n : ℤ)).symm
  push_cast; rw [hdiv]; field_simp [hn0]; ring

/-- Addition modulo $1$ of lattice nodes corresponds to modular index addition $(i + k) \bmod n$. -/
theorem latticeNode_add {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ) (i k : ℕ) :
    modOneAdd (latticeNode n h i) (latticeNode n h k) = latticeNode n h ((i + k) % n) := by
  rw [latticeNode_mod hn]; ext j
  simp only [modOneAdd_apply, latticeNode_apply, Int.fract_fract_add, Int.fract_add_fract]
  congr 1; push_cast; ring

/-- Negation modulo $1$ of a lattice node corresponds to $(n - k \bmod n) \bmod n$. -/
theorem latticeNode_neg {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ) (k : ℕ) :
    modOneNeg (latticeNode n h k) = latticeNode n h ((n - k % n) % n) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [← latticeNode_mod hn h k, latticeNode_mod hn h (n - k % n)]
  have hlt : k % n < n := Nat.mod_lt k (by omega)
  ext j; simp only [modOneNeg_apply, latticeNode_apply]
  rw [fract_neg_fract, Int.fract_eq_fract]; refine ⟨-h j, ?_⟩
  rw [Nat.cast_sub hlt.le]; push_cast; field_simp [hn0]; ring

/-- Subtraction modulo $1$ of lattice nodes corresponds to $(i + n - k \bmod n) \bmod n$. -/
theorem latticeNode_sub {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ) (i k : ℕ) :
    modOneSub (latticeNode n h i) (latticeNode n h k) = latticeNode n h ((i + n - k % n) % n) := by
  have hlt : k % n < n := Nat.mod_lt k (by omega)
  rw [modOneSub_eq_modOneAdd_modOneNeg, latticeNode_neg hn, latticeNode_add hn,
    latticeNode_mod hn, ← latticeNode_mod hn h (i + (n - k % n) % n)]
  have hmod : (i + (n - k % n) % n) % n = (i + (n - k % n)) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hmod, show i + (n - k % n) = i + n - k % n by omega]

/-- For $n \ge 1$, the origin belongs to `latticeNodeSet n h`. -/
theorem zero_mem_latticeNodeSet {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ) :
    0 ∈ latticeNodeSet n h := mem_latticeNodeSet.mpr ⟨0, hn, latticeNode_zero n h⟩

/-- For $n \ge 1$, `latticeNodeSet n h` is closed under addition modulo $1$. -/
theorem modOneAdd_mem_latticeNodeSet {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ)
    {x y : Fin d → ℝ} (hx : x ∈ latticeNodeSet n h) (hy : y ∈ latticeNodeSet n h) :
    modOneAdd x y ∈ latticeNodeSet n h := by
  obtain ⟨i, _, rfl⟩ := mem_latticeNodeSet.mp hx
  obtain ⟨k, _, rfl⟩ := mem_latticeNodeSet.mp hy
  exact mem_latticeNodeSet.mpr
    ⟨(i + k) % n, Nat.mod_lt _ (by omega), (latticeNode_add hn h i k).symm⟩

/-- For $n \ge 1$, `latticeNodeSet n h` is closed under negation modulo $1$. -/
theorem modOneNeg_mem_latticeNodeSet {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ)
    {x : Fin d → ℝ} (hx : x ∈ latticeNodeSet n h) : modOneNeg x ∈ latticeNodeSet n h := by
  obtain ⟨k, _, rfl⟩ := mem_latticeNodeSet.mp hx
  exact mem_latticeNodeSet.mpr
    ⟨(n - k % n) % n, Nat.mod_lt _ (by omega), (latticeNode_neg hn h k).symm⟩

/-- For $n \ge 1$, `latticeNodeSet n h` is closed under subtraction modulo $1$. -/
theorem modOneSub_mem_latticeNodeSet {d n : ℕ} (hn : 1 ≤ n) (h : Fin d → ℤ)
    {x y : Fin d → ℝ} (hx : x ∈ latticeNodeSet n h) (hy : y ∈ latticeNodeSet n h) :
    modOneSub x y ∈ latticeNodeSet n h :=
  modOneSub_eq_modOneAdd_modOneNeg x y ▸
    modOneAdd_mem_latticeNodeSet hn h hx (modOneNeg_mem_latticeNodeSet hn h hy)

lemma injOn_latticeNode_of_coord_one {d n : ℕ} {h : Fin d → ℤ} {j₀ : Fin d} (hj₀ : h j₀ = 1) :
    Set.InjOn (latticeNode n h) (Finset.range n : Set ℕ) := by
  intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
  have hn : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfr : ∀ k < n, Int.fract ((k : ℝ) / (n : ℝ)) = (k : ℝ) / (n : ℝ) := fun k hk ↦
    Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast hk)⟩
  have hcoord := congr_fun heq j₀
  simp only [latticeNode_apply, hj₀, Int.cast_one, mul_one] at hcoord
  rw [hfr i₁ hi₁, hfr i₂ hi₂, div_eq_div_iff hn.ne' hn.ne'] at hcoord
  exact_mod_cast mul_right_cancel₀ hn.ne' hcoord

/-- Step $(1/16, 11/16)$ for the $16$-node lattice with $\boldsymbol{h} = (1, 11)$. -/
theorem latticeNode_sixteen_example_one : latticeNode 16 ![1, 11] 1 = ![1 / 16, 11 / 16] := by
  ext j; fin_cases j <;> simp <;> norm_num

/-- All $16$ nodes of the planar lattice ($n = 16$, $\boldsymbol{h} = (1, 11)$) are distinct. -/
theorem injOn_latticeNode_sixteen_example :
    Set.InjOn (latticeNode 16 ![1, 11]) (Finset.range 16 : Set ℕ) :=
  injOn_latticeNode_of_coord_one (j₀ := 0) rfl

/-! ### 2. Van der Corput Radical Inverse and Extensible Lattice Sequences -/

private lemma radicalInverse_eq_sum_digit_add_tail {b : ℕ} (hb : 1 < b) :
    ∀ (m i : ℕ), radicalInverse b i =
      (∑ r ∈ Finset.range m, (digit b i r : ℝ) / (b : ℝ) ^ (r + 1)) +
        radicalInverse b (i / b ^ m) / (b : ℝ) ^ m
  | 0, _ => by simp
  | m + 1, i => by
    rw [radicalInverse_rec hb i, radicalInverse_eq_sum_digit_add_tail hb m (i / b),
      Finset.sum_range_succ']
    have hdig0 : digit b i 0 = i % b := by simp [digit_def]
    have hdigS : ∀ r, digit b (i / b) r = digit b i (r + 1) := fun r ↦ by
      simp only [digit_def, pow_succ', Nat.div_div_eq_div_mul]
    have hdiv : i / b / b ^ m = i / b ^ (m + 1) := by rw [pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hdig0, hdigS, hdiv]
    have hsum_div :
        (∑ r ∈ Finset.range m, (digit b i (r + 1) : ℝ) / (b : ℝ) ^ (r + 1)) / (b : ℝ) =
          ∑ r ∈ Finset.range m, (digit b i (r + 1) : ℝ) / (b : ℝ) ^ (r + 1 + 1) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_div, ← pow_succ]
    rw [add_div, add_div, ← hsum_div, div_div, ← pow_succ]; ring

/-- Finite base-$b$ digit expansion of `radicalInverse b i` for $i < b^m$. -/
theorem radicalInverse_eq_sum_digit {b m i : ℕ} (hb : 1 < b) (hi : i < b ^ m) :
    radicalInverse b i = ∑ r ∈ Finset.range m, (digit b i r : ℝ) / (b : ℝ) ^ (r + 1) := by
  rw [radicalInverse_eq_sum_digit_add_tail hb m i, Nat.div_eq_of_lt hi, radicalInverse_zero,
    zero_div, add_zero]

/-- Infinite series expansion $\phi_b(i) = \sum_{r = 0}^\infty i_r b^{-(r + 1)}$. -/
theorem radicalInverse_eq_tsum_digit {b : ℕ} (hb : 1 < b) (i : ℕ) :
    radicalInverse b i = ∑' r : ℕ, (digit b i r : ℝ) / (b : ℝ) ^ (r + 1) := by
  rw [radicalInverse_eq_sum_digit hb (lt_pow_digitLen hb (k := i))]; symm
  refine tsum_eq_sum fun r hr ↦ ?_
  rw [Finset.mem_range, not_lt] at hr; simp [digit_eq_zero_of_ge_digitLen hb hr]

/-- The $a$-th base-$b$ fractional digit of `radicalInverse b i` is `digit b i a`. -/
theorem realDigit_radicalInverse {b : ℕ} (hb : 1 < b) (i a : ℕ) :
    realDigit b (radicalInverse b i) a = digit b i a := by
  let M := max (digitLen b i) (a + 1)
  have hi : i < b ^ M :=
    (lt_pow_digitLen hb).trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  rw [radicalInverse_eq_sum_digit hb hi]
  exact realDigit_sum_b_adic hb (digit b i) (fun r _ ↦ digit_lt (by omega) i r)
    (fun r hr ↦ digit_eq_zero_of_ge_digitLen hb ((le_max_left _ _).trans hr)) a

/-- Value of `radicalInverse b (b ^ m)` for $b > 1$. -/
theorem radicalInverse_pow {b : ℕ} (hb : 1 < b) (m : ℕ) :
    radicalInverse b (b ^ m) = 1 / (b : ℝ) ^ (m + 1) := by
  rw [radicalInverse_eq_sum_digit hb (Nat.pow_lt_pow_right hb (Nat.lt_succ_self m))]
  have hdig : ∀ r ∈ Finset.range (m + 1),
      (digit b (b ^ m) r : ℝ) / (b : ℝ) ^ (r + 1) =
        if r = m then 1 / (b : ℝ) ^ (m + 1) else 0 := fun r _ ↦ by
    have hmul := digit_mul_pow (q := 1) (m := m) (j := r) (by omega : 0 < b)
    rw [one_mul] at hmul; rw [hmul]
    by_cases hrm : r < m
    · simp [hrm, hrm.ne]
    · by_cases heq : r = m
      · subst heq; have hd0 : digit b 1 0 = 1 := by simp [digit_def, Nat.mod_eq_of_lt hb]
        simp [hd0]
      · have hgt : 1 < b ^ (r - m) := by
          have hr : 0 < r - m := by omega
          exact (rfl : 1 = b ^ 0).trans_lt (Nat.pow_lt_pow_right hb hr)
        simp [hrm, heq, digit_eq_zero_of_lt hgt]
  rw [Finset.sum_congr rfl hdig, Finset.sum_ite_eq']; simp

/-- Concrete radical-inverse example $\phi_2(6) = \phi_2(110_2) = 3 / 8$. -/
theorem radicalInverse_two_six : radicalInverse 2 6 = 3 / 8 := by
  rw [radicalInverse_eq_sum_digit (m := 3) (by omega) (by norm_num)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, digit_def]; norm_num

/-- Reversing the lowest $m$ base-$b$ digits of $i$. -/
def digitRev (b m i : ℕ) : ℕ := ∑ j ∈ Finset.range m, digit b i (m - 1 - j) * b ^ j

lemma digitRev_def (b m i : ℕ) :
    digitRev b m i = ∑ j ∈ Finset.range m, digit b i (m - 1 - j) * b ^ j := by rfl

lemma digitRev_lt_pow {b : ℕ} (hb : 1 < b) (m i : ℕ) : digitRev b m i < b ^ m :=
  sum_lt_pow_of_digits_lt (by omega) fun _ _ ↦ digit_lt (by omega) i _

lemma digit_digitRev {b m i j : ℕ} (hb : 1 < b) (hj : j < m) :
    digit b (digitRev b m i) j = digit b i (m - 1 - j) :=
  digit_sum_mul_pow (by omega) (fun _ _ ↦ digit_lt (by omega) i _) hj

lemma digitRev_involutive {b m i : ℕ} (hb : 1 < b) (hi : i < b ^ m) :
    digitRev b m (digitRev b m i) = i := by
  refine nat_eq_of_digit_eq hb fun j ↦ ?_
  by_cases hj : j < m
  · rw [digit_digitRev hb hj, digit_digitRev hb (by omega)]; congr 1; omega
  · push Not at hj
    have h1 : digitRev b m (digitRev b m i) < b ^ j :=
      (digitRev_lt_pow hb m _).trans_le (Nat.pow_le_pow_right (by omega) hj)
    have h2 : i < b ^ j := hi.trans_le (Nat.pow_le_pow_right (by omega) hj)
    rw [digit_eq_zero_of_lt h1, digit_eq_zero_of_lt h2]

lemma radicalInverse_eq_digitRev_div {b m i : ℕ} (hb : 1 < b) (hi : i < b ^ m) :
    radicalInverse b i = (digitRev b m i : ℝ) / (b : ℝ) ^ m := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [radicalInverse_eq_sum_digit hb hi, digitRev, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_nbij (fun r ↦ m - 1 - r)
    (fun r hr ↦ by rw [Finset.mem_range] at hr ⊢; omega)
    (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_coe, Finset.mem_range] at hr₁ hr₂; dsimp at h; omega)
    (fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨m - 1 - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
    fun r hr ↦ ?_
  rw [Finset.mem_range] at hr; push_cast
  rw [show m - 1 - (m - 1 - r) = r by omega,
    div_eq_div_iff (pow_pos hbpos (r + 1)).ne' (pow_pos hbpos m).ne', mul_assoc,
    ← pow_add, show m - 1 - r + (r + 1) = m by omega]

/-- For every $m \in \mathbb{N}$ and $b > 1$, the first $b^m$ van der Corput nodes coincide as a
set with $\{0, b^{-m}, \ldots, 1 - b^{-m}\}$. -/
theorem image_radicalInverse_range {b : ℕ} (hb : 1 < b) (m : ℕ) :
    (Finset.range (b ^ m)).image (radicalInverse b) =
      (Finset.range (b ^ m)).image (fun k : ℕ ↦ (k : ℝ) / (b : ℝ) ^ m) := by
  ext x; simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨digitRev b m i, digitRev_lt_pow hb m i,
      (radicalInverse_eq_digitRev_div hb hi).symm.trans h⟩,
    fun ⟨k, hk, h⟩ ↦ ⟨digitRev b m k, digitRev_lt_pow hb m k,
      by rw [radicalInverse_eq_digitRev_div hb (digitRev_lt_pow hb m k),
        digitRev_involutive hb hk, h]⟩⟩

/-- Shifted-block identity $\phi_2(2^m + i) = \phi_2(i) + \phi_2(2^m)$ for $i < 2^m$. -/
theorem radicalInverse_two_pow_add {m i : ℕ} (hi : i < 2 ^ m) :
    radicalInverse 2 (2 ^ m + i) = radicalInverse 2 i + radicalInverse 2 (2 ^ m) := by
  have hlt : 1 * 2 ^ m + i < 2 ^ (m + 1) := by rw [pow_succ']; omega
  rw [show 2 ^ m + i = 1 * 2 ^ m + i by ring, radicalInverse_eq_sum_digit (by omega) hlt,
    Finset.sum_range_succ, radicalInverse_eq_sum_digit (by omega) hi, radicalInverse_pow (by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr; rw [digit_mul_pow_add hi]; simp [hr]
  · rw [digit_mul_pow_add hi]; have hd1 : digit 2 1 0 = 1 := by simp [digit_def]
    simp [hd1]

/-- Extensible rank-$1$ lattice sequence $\boldsymbol{x}_i^{\mathrm{lat}} = \phi_b(i)\boldsymbol{h}
\bmod \boldsymbol{1}$ in base $b$. -/
noncomputable def extensibleLatticeSeq {d : ℕ} (b : ℕ) (h : Fin d → ℤ) (i : ℕ) : Fin d → ℝ :=
  fun j ↦ Int.fract (radicalInverse b i * (h j : ℝ))

lemma extensibleLatticeSeq_def {d : ℕ} (b : ℕ) (h : Fin d → ℤ) (i : ℕ) :
    extensibleLatticeSeq b h i = fun j ↦ Int.fract (radicalInverse b i * (h j : ℝ)) := by rfl

@[simp, grind =] lemma extensibleLatticeSeq_apply {d : ℕ} (b : ℕ) (h : Fin d → ℤ) (i : ℕ)
    (j : Fin d) : extensibleLatticeSeq b h i j = Int.fract (radicalInverse b i * (h j : ℝ)) :=
  by rfl

@[simp, grind =] lemma extensibleLatticeSeq_zero {d : ℕ} (b : ℕ) (h : Fin d → ℤ) :
    extensibleLatticeSeq b h 0 = 0 := by ext j; simp

lemma extensibleLatticeSeq_mem_unitCube {d : ℕ} (b : ℕ) (h : Fin d → ℤ) (i : ℕ) :
    extensibleLatticeSeq b h i ∈ MeasureTheory.unitCube d :=
  MeasureTheory.mem_unitCube.mpr fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- For every $m \in \mathbb{N}$ and $b > 1$, the first $b^m$ nodes of `extensibleLatticeSeq b h`
coincide as a set with `latticeNodeSet (b ^ m) h`. -/
theorem image_extensibleLatticeSeq_range {d b : ℕ} (hb : 1 < b) (h : Fin d → ℤ) (m : ℕ) :
    (extensibleLatticeSeq b h) '' (Finset.range (b ^ m) : Set ℕ) = latticeNodeSet (b ^ m) h := by
  have heq : ∀ {i : ℕ}, i < b ^ m →
      extensibleLatticeSeq b h i = latticeNode (b ^ m) h (digitRev b m i) := fun hi ↦ by
    ext j; simp [radicalInverse_eq_digitRev_div hb hi, div_mul_eq_mul_div]
  ext x; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range, mem_latticeNodeSet]
  exact ⟨fun ⟨i, hi, hx⟩ ↦ ⟨digitRev b m i, digitRev_lt_pow hb m i, (heq hi).symm.trans hx⟩,
    fun ⟨k, hk, hx⟩ ↦ ⟨digitRev b m k, digitRev_lt_pow hb m k,
      by rw [heq (digitRev_lt_pow hb m k), digitRev_involutive hb hk, hx]⟩⟩

/-- Closure of the first $b^m$ extensible lattice nodes under addition modulo $1$. -/
theorem modOneAdd_mem_image_extensibleLatticeSeq_range {d b : ℕ} (hb : 1 < b) (h : Fin d → ℤ)
    (m : ℕ) {x y : Fin d → ℝ}
    (hx : x ∈ (extensibleLatticeSeq b h) '' (Finset.range (b ^ m) : Set ℕ))
    (hy : y ∈ (extensibleLatticeSeq b h) '' (Finset.range (b ^ m) : Set ℕ)) :
    modOneAdd x y ∈ (extensibleLatticeSeq b h) '' (Finset.range (b ^ m) : Set ℕ) := by
  rw [image_extensibleLatticeSeq_range hb h m] at hx hy ⊢
  exact modOneAdd_mem_latticeNodeSet (Nat.one_le_pow m b (by omega)) h hx hy

/-- Closure of the first $b^m$ extensible lattice nodes under negation modulo $1$. -/
theorem modOneNeg_mem_image_extensibleLatticeSeq_range {d b : ℕ} (hb : 1 < b) (h : Fin d → ℤ)
    (m : ℕ) {x : Fin d → ℝ}
    (hx : x ∈ (extensibleLatticeSeq b h) '' (Finset.range (b ^ m) : Set ℕ)) :
    modOneNeg x ∈ (extensibleLatticeSeq b h) '' (Finset.range (b ^ m) : Set ℕ) := by
  rw [image_extensibleLatticeSeq_range hb h m] at hx ⊢
  exact modOneNeg_mem_latticeNodeSet (Nat.one_le_pow m b (by omega)) h hx

/-- Recursive shifted-copy identity in base $2$ for $i < 2^m$. -/
theorem extensibleLatticeSeq_two_pow_add {d m i : ℕ} (h : Fin d → ℤ) (hi : i < 2 ^ m) :
    extensibleLatticeSeq 2 h (2 ^ m + i) =
      modOneAdd (extensibleLatticeSeq 2 h i) (extensibleLatticeSeq 2 h (2 ^ m)) := by
  ext j; simp [Int.fract_fract_add, Int.fract_add_fract, radicalInverse_two_pow_add hi, add_mul]

/-- Shift $\phi_2(2)\boldsymbol{h} \bmod \boldsymbol{1} = (1/4, 3/4)$ for
$\boldsymbol{h} = (1, 11)$. -/
theorem extensibleLatticeSeq_two_example_two :
    extensibleLatticeSeq 2 ![1, 11] 2 = ![1 / 4, 3 / 4] := by
  have hr := radicalInverse_pow (b := 2) (by omega) 1; norm_num at hr
  ext j; fin_cases j <;> simp [hr] <;> norm_num

/-- Shift $\phi_2(4)\boldsymbol{h} \bmod \boldsymbol{1} = (1/8, 3/8)$ for
$\boldsymbol{h} = (1, 11)$. -/
theorem extensibleLatticeSeq_two_example_four :
    extensibleLatticeSeq 2 ![1, 11] 4 = ![1 / 8, 3 / 8] := by
  have hr := radicalInverse_pow (b := 2) (by omega) 2; norm_num at hr
  ext j; fin_cases j <;> simp [hr] <;> norm_num

/-- Shift $\phi_2(8)\boldsymbol{h} \bmod \boldsymbol{1} = (1/16, 11/16)$ for
$\boldsymbol{h} = (1, 11)$. -/
theorem extensibleLatticeSeq_two_example_eight :
    extensibleLatticeSeq 2 ![1, 11] 8 = ![1 / 16, 11 / 16] := by
  have hr := radicalInverse_pow (b := 2) (by omega) 3; norm_num at hr
  ext j; fin_cases j <;> simp [hr] <;> norm_num

/-! ### 3. Halton Sequences and Hammersley Node Sets -/

/-- $d$-dimensional Halton sequence $\boldsymbol{x}_i^{\mathrm{Hal}}$ with bases $b$. -/
noncomputable def haltonSeqWithBases {d : ℕ} (b : Fin d → ℕ) (i : ℕ) : Fin d → ℝ :=
  fun j ↦ radicalInverse (b j) i

lemma haltonSeqWithBases_def {d : ℕ} (b : Fin d → ℕ) (i : ℕ) :
    haltonSeqWithBases b i = fun j ↦ radicalInverse (b j) i := by rfl

@[simp, grind =] lemma haltonSeqWithBases_apply {d : ℕ} (b : Fin d → ℕ) (i : ℕ) (j : Fin d) :
    haltonSeqWithBases b i j = radicalInverse (b j) i := by rfl

@[simp, grind =] lemma haltonSeqWithBases_zero {d : ℕ} (b : Fin d → ℕ) :
    haltonSeqWithBases b 0 = 0 := by ext j; simp

lemma haltonSeqWithBases_mem_unitCube {d : ℕ} (b : Fin d → ℕ) (i : ℕ) :
    haltonSeqWithBases b i ∈ MeasureTheory.unitCube d :=
  MeasureTheory.mem_unitCube.mpr fun j ↦ radicalInverse_mem_Ico (b j) i

/-- Choosing the first $d$ prime numbers as bases recovers `haltonSeq d`. -/
theorem haltonSeqWithBases_primes_eq_haltonSeq (d : ℕ) :
    haltonSeqWithBases (fun j : Fin d ↦ Nat.nth Nat.Prime j.val) = haltonSeq d := by ext i j; simp

/-- $(d + 1)$-dimensional Hammersley node $(i / n, \phi_{b_1}(i), \ldots, \phi_{b_d}(i))$. -/
noncomputable def hammersleyNode {d : ℕ} (n : ℕ) (b : Fin d → ℕ) (i : Fin n) : Fin (d + 1) → ℝ :=
  Fin.cons ((i.val : ℝ) / (n : ℝ)) (haltonSeqWithBases b i.val)

lemma hammersleyNode_def {d : ℕ} (n : ℕ) (b : Fin d → ℕ) (i : Fin n) :
    hammersleyNode n b i = Fin.cons ((i.val : ℝ) / (n : ℝ)) (haltonSeqWithBases b i.val) := by rfl

@[simp, grind =] lemma hammersleyNode_zero_coord {d : ℕ} (n : ℕ) (b : Fin d → ℕ) (i : Fin n) :
    hammersleyNode n b i 0 = (i.val : ℝ) / (n : ℝ) := by rfl

@[simp, grind =] lemma hammersleyNode_succ_coord {d : ℕ} (n : ℕ) (b : Fin d → ℕ) (i : Fin n)
    (j : Fin d) : hammersleyNode n b i j.succ = radicalInverse (b j) i.val := by rfl

/-- Every Hammersley node lies in $[0, 1)^{d + 1}$. -/
lemma hammersleyNode_mem_unitCube {d : ℕ} (n : ℕ) (b : Fin d → ℕ) (i : Fin n) :
    hammersleyNode n b i ∈ MeasureTheory.unitCube (d + 1) := by
  refine MeasureTheory.mem_unitCube.mpr (Fin.cases ?_ fun j ↦ radicalInverse_mem_Ico (b j) i.val)
  simp only [hammersleyNode_zero_coord]
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_lt_one hn).mpr (by exact_mod_cast i.isLt)⟩

/-! ### 4. Exhaustive vs. Component-by-Component (CBC) Search Space Cardinality -/

/-- Exhaustive search over $\boldsymbol{h} \in \mathbb{Z}_n^d$ has search space size $n^d$. -/
theorem card_exhaustiveLatticeSearch (d n : ℕ) [NeZero n] : Fintype.card (Fin d → ZMod n) = n ^ d :=
  by simp [ZMod.card]

/-- Component-by-component (CBC) greedy search over $d$ coordinates has size $dn$. -/
theorem card_cbcLatticeSearch (d n : ℕ) [NeZero n] : Fintype.card (Fin d × ZMod n) = d * n := by
  simp [ZMod.card]

private lemma mul_lt_pow_of_base {d₀ n : ℕ} (hd₀ : 1 ≤ d₀) (hn : 2 ≤ n) (hbase : d₀ * n < n ^ d₀) :
    ∀ k : ℕ, (d₀ + k) * n < n ^ (d₀ + k)
  | 0 => by simpa using hbase
  | k + 1 => by
    have hstep := mul_lt_pow_of_base hd₀ hn hbase k
    have hpow : n ≤ n ^ (d₀ + k) :=
      (pow_one n).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [show d₀ + (k + 1) = (d₀ + k) + 1 by omega, pow_succ]
    calc ((d₀ + k) + 1) * n = (d₀ + k) * n + n := by ring
      _ < n ^ (d₀ + k) + n := Nat.add_lt_add_right hstep n
      _ ≤ n ^ (d₀ + k) * 2 := by omega
      _ ≤ n ^ (d₀ + k) * n := Nat.mul_le_mul_left _ hn

/-- For $d \ge 2$ and $n \ge 3$, the CBC search space size $dn$ is strictly smaller than $n^d$. -/
theorem cbc_lt_exhaustiveLatticeSearch {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) : d * n < n ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact mul_lt_pow_of_base (by omega) (by omega) (by nlinarith) k

/-- For $d \ge 3$ and $n \ge 2$, the CBC search space size $dn$ is strictly smaller than $n^d$. -/
theorem cbc_lt_exhaustiveLatticeSearch_of_three_le_dim {d n : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) :
    d * n < n ^ d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd; have hsq : 4 ≤ n * n := Nat.mul_le_mul hn hn
  exact mul_lt_pow_of_base (by omega) hn (by rw [show n ^ 3 = n * n * n by ring]; nlinarith) k

end Papers.arxiv_2502_03644
