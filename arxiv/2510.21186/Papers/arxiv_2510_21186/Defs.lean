module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Collins, Sho Matsumoto, "Weingarten
   Calculus with Virtual Isometries", arXiv:2510.21186v1, https://arxiv.org/abs/2510.21186, DOI:
   https://doi.org/10.3842/SIGMA.2026.077. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.UnitaryWeingarten.WeingartenFormula
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Definitions, Virtual Isometries, and Combinatorial Preliminaries (`arXiv:2510.21186v1`)

This module formalizes the foundational definitions, virtual-isometry constructions, sequence
multiplicities, and symmetric-group transition functions of Benoît Collins and Sho Matsumoto,
*"Weingarten Calculus with Virtual Isometries"* (`arXiv:2510.21186v1`, *SIGMA* 22 (2026), 077).

All declarations reside strictly inside `namespace Papers.arxiv_2510_21186` and build directly on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- `Matrix.unitaryGroup (Fin n) ℂ` with normalized Haar probability measure `TauCeti.haarProb`;
- `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` with `TauCeti.Probability.uniformSphereMeasure`;
- `Equiv.Perm (Fin k)` with symmetric-group convolution `Weingarten.permConv`, Gram function
  `Weingarten.gramFun`, and algebraic Weingarten function `Weingarten.weingartenFun`.

## Main declarations

- `risingFactorial`, `fallingFactorial`: complex rising factorial $a^{\uparrow k}$ and falling
  factorial $n^{\downarrow t}$.
- `paperInner`: the paper's first-argument-linear Hermitian inner product on $\mathbb{C}^n$,
  bridged to Mathlib's `⟪w, v⟫_ℂ`.
- `unitaryMoment_eq_zero_of_ne`, `unitaryWeingarten_formula`, `weingarten_eq_haar_col_moment`,
  `weingarten_eq_haar_row_moment`: Section 1.1 unitary Weingarten formulas.
- `VirtualIsometry`, `virtualIsometryFromSpheres`, `virtualIsometryFromSpheres_marginal_haar`:
  Neretin virtual isometries $(g_n)_{n \ge 1}$, inductive construction from unit-sphere sequences,
  and Haar consistency (Section 1.3).
- `seqMult`, `IsSeqPerm`, `rowSum`, `colSum`, `matSum`: multiplicity, sequence permutation
  equivalence, and exponent-matrix marginals (Sections 2.2–2.3).
- `fixedCount`, `ascensionFun`, `complexAscensionFun`, `descensionFun`, `pairFixedCount`,
  `equalDegreeKernel`: symmetric-group ascension, descension, and equal-degree transition functions.

## Source correspondence

- `CollinsMatsumoto20251024.tex:110-135`: `unitaryMoment_eq_zero_of_ne`,
  `unitaryWeingarten_formula`, `weingarten_eq_haar_col_moment`.
- `CollinsMatsumoto20251024.tex:173-210`: `VirtualIsometry`, `virtualIsometryFromSpheres`,
  `virtualIsometryFromSpheres_proj_succ`, `virtualIsometryFromSpheres_marginal_haar`.
- `CollinsMatsumoto20251024.tex:258-261`: `risingFactorial`.
- `CollinsMatsumoto20251024.tex:391-402`: `seqMult`, `IsSeqPerm`.
- `CollinsMatsumoto20251024.tex:479-488`: `rowSum`, `colSum`, `matSum`.
- `CollinsMatsumoto20251024.tex:894-905`: `ascensionFun`.
- `CollinsMatsumoto20251024.tex:1121-1136`: `descensionFun`.
- `CollinsMatsumoto20251024.tex:1251-1258`: `equalDegreeKernel`.

## Formalization Notes

None in the definitions and preliminaries covered by this module; see
`README.md#formalization-notes` for Section 3.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21186

open MeasureTheory Metric ProbabilityTheory Weingarten TauCeti TauCeti.Probability
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Rising and Falling Factorials and Inner Product Bridge -/

/-- The rising factorial $a^{\uparrow k} = \prod_{j=0}^{k-1} (a + j)$ for $a \in \mathbb{C}$ and
$k \in \mathbb{N}$, with $a^{\uparrow 0} = 1$. -/
def risingFactorial (a : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (a + (j : ℂ))

theorem risingFactorial_def (a : ℂ) (k : ℕ) :
    risingFactorial a k = ∏ j ∈ Finset.range k, (a + (j : ℂ)) := by
  rfl

@[simp, grind =]
theorem risingFactorial_zero (a : ℂ) : risingFactorial a 0 = 1 := by
  simp [risingFactorial_def]

@[simp, grind =]
theorem risingFactorial_one (a : ℂ) : risingFactorial a 1 = a := by
  simp [risingFactorial_def]

theorem risingFactorial_succ (a : ℂ) (k : ℕ) :
    risingFactorial a (k + 1) = risingFactorial a k * (a + (k : ℂ)) := by
  rw [risingFactorial_def, risingFactorial_def, Finset.prod_range_succ]

theorem risingFactorial_succ_left (a : ℂ) (k : ℕ) :
    risingFactorial a (k + 1) = a * risingFactorial (a + 1) k := by
  rw [risingFactorial_def, risingFactorial_def, Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring

theorem risingFactorial_add (a : ℂ) (k m : ℕ) :
    risingFactorial a (k + m) = risingFactorial a k * risingFactorial (a + (k : ℂ)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, risingFactorial_succ, ih, risingFactorial_succ]
    push_cast
    ring

theorem risingFactorial_natCast_eq_ascFactorial (n k : ℕ) :
    risingFactorial (n : ℂ) k = (n.ascFactorial k : ℂ) := by
  rw [risingFactorial_def, Nat.ascFactorial_eq_prod_range]
  push_cast
  rfl

@[simp]
theorem risingFactorial_one_left (k : ℕ) :
    risingFactorial (1 : ℂ) k = (k.factorial : ℂ) := by
  have h := risingFactorial_natCast_eq_ascFactorial 1 k
  simpa [Nat.one_ascFactorial] using h

theorem risingFactorial_natCast_ne_zero {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    risingFactorial (n : ℂ) k ≠ 0 := by
  rw [risingFactorial_def, Finset.prod_ne_zero_iff]
  intro j _
  exact_mod_cast (by omega : n + j ≠ 0)

/-- The falling factorial $n^{\downarrow t} = \prod_{j=0}^{t-1} (n - j)$ valued in $\mathbb{C}$,
matching Definition 3.6 without natural-number subtraction truncation. -/
def fallingFactorial (n t : ℕ) : ℂ :=
  ∏ j ∈ Finset.range t, ((n : ℂ) - (j : ℂ))

theorem fallingFactorial_def (n t : ℕ) :
    fallingFactorial n t = ∏ j ∈ Finset.range t, ((n : ℂ) - (j : ℂ)) := by
  rfl

@[simp, grind =]
theorem fallingFactorial_zero (n : ℕ) : fallingFactorial n 0 = 1 := by
  simp [fallingFactorial_def]

theorem fallingFactorial_succ (n t : ℕ) :
    fallingFactorial n (t + 1) = fallingFactorial n t * ((n : ℂ) - (t : ℂ)) := by
  rw [fallingFactorial_def, fallingFactorial_def, Finset.prod_range_succ]

theorem fallingFactorial_eq_natCast_descFactorial {n t : ℕ} (ht : t ≤ n) :
    fallingFactorial n t = (n.descFactorial t : ℂ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htl : t ≤ n := Nat.le_of_succ_le ht
    rw [fallingFactorial_succ, ih htl, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub htl, mul_comm]

theorem fallingFactorial_ne_zero {n t : ℕ} (ht : t ≤ n) :
    fallingFactorial n t ≠ 0 := by
  rw [fallingFactorial_def, Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  rw [sub_ne_zero]
  exact_mod_cast (by omega : n ≠ j)

theorem risingFactorial_neg_natCast (n t : ℕ) :
    risingFactorial (-(n : ℂ)) t = (-1 : ℂ) ^ t * fallingFactorial n t := by
  rw [risingFactorial_def, fallingFactorial_def]
  have hterm : ∀ j : ℕ, (-(n : ℂ) + (j : ℂ)) = (-1 : ℂ) * ((n : ℂ) - (j : ℂ)) := fun j ↦ by ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

/-- The paper's first-argument-linear scalar product $\langle v, w \rangle = \sum_j v_j
\overline{w_j}$ on $\mathbb{C}^n$. -/
def paperInner {n : ℕ} (v w : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ∑ j : Fin n, v j * starRingEnd ℂ (w j)

theorem paperInner_def {n : ℕ} (v w : EuclideanSpace ℂ (Fin n)) :
    paperInner v w = ∑ j : Fin n, v j * starRingEnd ℂ (w j) := by
  rfl

@[simp, grind =]
theorem paperInner_eq_inner {n : ℕ} (v w : EuclideanSpace ℂ (Fin n)) :
    paperInner v w = ⟪w, v⟫_ℂ := by
  rw [paperInner_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply]

/-! ### 2. Section 1.1: Unitary Weingarten Calculus Preliminaries -/

/-- Unbalanced polynomial moments on $\mathrm{U}(n)$ vanish when $k \ne l$
(`CollinsMatsumoto20251024.tex:110-115`). -/
theorem unitaryMoment_eq_zero_of_ne {n k l : ℕ} (hkl : k ≠ l)
    (i j : Fin k → Fin n) (i' j' : Fin l → Fin n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.1 (i r) (j r)) *
          (∏ s : Fin l, starRingEnd ℂ (U.1 (i' s) (j' s)))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) = 0 :=
  integral_prod_mul_conj_unitaryGroup_haarProb_eq_zero_of_ne hkl i j i' j'

/-- Balanced unitary Weingarten formula (`\label{eq:Wg_F}`, `CollinsMatsumoto20251024.tex:118-125`):
for any $n, k \in \mathbb{N}$ and index tuples $i, j, i', j' : \mathrm{Fin}\,k \to \mathrm{Fin}\,n$,
the Haar expectation of $\prod_r u_{i_r, j_r} \overline{u_{i'_r, j'_r}}$ equals the double sum over
$\mathfrak{S}_k$ weighted by `Weingarten.weingartenFun (n : ℂ) (σ * τ⁻¹)`. -/
theorem unitaryWeingarten_formula (n k : ℕ) (i j i' j' : Fin k → Fin n) :
    ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.1 (i r) (j r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.1 (i' r) (j' r)))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) =
      ∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
        (∏ r : Fin k, if i (σ r) = i' r then (1 : ℂ) else 0) *
          (∏ r : Fin k, if j (τ r) = j' r then (1 : ℂ) else 0) *
          weingartenFun (n : ℂ) (σ * τ⁻¹) :=
  integral_prod_mul_conj_unitaryGroup_haarProb_weingartenFun n k i j i' j'

/-- Column-permuted matrix-element formula for $\mathrm{Wg}_{k,n}(\sigma)$ when $k \le n$
(`CollinsMatsumoto20251024.tex:131-134`). -/
theorem weingarten_eq_haar_col_moment {n k : ℕ} (hk : k ≤ n) (σ : Equiv.Perm (Fin k)) :
    weingartenFun (n : ℂ) σ =
      ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.1 (Fin.castLE hk r) (Fin.castLE hk r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.1 (Fin.castLE hk (σ r)) (Fin.castLE hk r)))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) :=
  weingartenFun_eq_integral_haarProb hk σ

/-- Row-permuted matrix-element formula for $\mathrm{Wg}_{k,n}(\pi)$ when $k \le n$
(`CollinsMatsumoto20251024.tex:922-926`). -/
theorem weingarten_eq_haar_row_moment {n k : ℕ} (hk : k ≤ n) (π : Equiv.Perm (Fin k)) :
    weingartenFun (n : ℂ) π =
      ∫ U : Matrix.unitaryGroup (Fin n) ℂ,
        (∏ r : Fin k, U.1 (Fin.castLE hk r) (Fin.castLE hk r)) *
          (∏ r : Fin k, starRingEnd ℂ (U.1 (Fin.castLE hk r) (Fin.castLE hk (π r))))
        ∂haarProb (Matrix.unitaryGroup (Fin n) ℂ) :=
  weingartenFun_eq_integral_haarProb_row hk π

/-! ### 3. Section 1.3: Virtual Isometries and Inductive Construction -/

/-- A virtual isometry (`CollinsMatsumoto20251024.tex:173-181`) is a coherent tower
$(g_{m+1})_{m \in \mathbb{N}}$ of unitary matrices $g_{m+1} \in \mathrm{U}(m + 1)$ satisfying
Neretin's projection relation $\pi_{m+2}(g_{m+2}) = g_{m+1}$ at every level $m \in \mathbb{N}$. -/
@[ext]
structure VirtualIsometry where
  /-- The $m$-th level unitary matrix $g_{m+1} \in \mathrm{U}(m + 1)$. -/
  matrix : ∀ m : ℕ, Matrix.unitaryGroup (Fin (m + 1)) ℂ
  /-- Compatibility with Neretin's projection $\pi_{m+2} : \mathrm{U}(m + 2) \to \mathrm{U}(m + 1)$
  at every level $m$. -/
  proj_succ : ∀ m : ℕ, Matrix.neretinProj (matrix (m + 1)) = matrix m

/-- Inductive sequence of unitary matrices constructed from a sequence of unit-sphere vectors
$(x_{m+1})_{m \in \mathbb{N}}$ (`CollinsMatsumoto20251024.tex:199-202`). -/
def virtualIsometryMatrixSeq
    (x : ∀ m : ℕ, Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    ∀ m : ℕ, Matrix.unitaryGroup (Fin (m + 1)) ℂ
  | 0 => Matrix.reflectionUnitary (x 0)
  | m + 1 =>
    Matrix.reflectionUnitary (x (m + 1)) *
      Matrix.unitaryBlockDiagOne (virtualIsometryMatrixSeq x m)

@[simp]
theorem virtualIsometryMatrixSeq_zero
    (x : ∀ m : ℕ, Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    virtualIsometryMatrixSeq x 0 = Matrix.reflectionUnitary (x 0) := by
  rfl

@[simp]
theorem virtualIsometryMatrixSeq_succ
    (x : ∀ m : ℕ, Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) (m : ℕ) :
    virtualIsometryMatrixSeq x (m + 1) =
      Matrix.reflectionUnitary (x (m + 1)) *
        Matrix.unitaryBlockDiagOne (virtualIsometryMatrixSeq x m) := by
  rfl

/-- At dimension $1$, the $1 \times 1$ reflection matrix $g_1 = r_1$ has sole entry $(x_1)_1$
(`CollinsMatsumoto20251024.tex:200`). -/
theorem virtualIsometryMatrixSeq_zero_entry
    (x : ∀ m : ℕ, Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    (virtualIsometryMatrixSeq x 0).1 0 0 = (x 0 : EuclideanSpace ℂ (Fin 1)) 0 :=
  Matrix.reflectionMat_apply_last (mem_sphere_zero_iff_norm.mp (x 0).2) 0

/-- Neretin projection consistency $\pi_{m+2}(g_{m+2}) = g_{m+1}$ for the inductive reflection
construction (`CollinsMatsumoto20251024.tex:203`). -/
theorem virtualIsometryFromSpheres_proj_succ
    (x : ∀ m : ℕ, Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) (m : ℕ) :
    Matrix.neretinProj (virtualIsometryMatrixSeq x (m + 1)) = virtualIsometryMatrixSeq x m := by
  rw [virtualIsometryMatrixSeq_succ]
  exact Matrix.neretinProj_reflectionUnitary_mul_unitaryBlockDiagOne (x (m + 1))
    (virtualIsometryMatrixSeq x m)

/-- Bundled virtual isometry associated to a sequence of unit-sphere vectors
(`CollinsMatsumoto20251024.tex:198-203`). -/
def virtualIsometryFromSpheres
    (x : ∀ m : ℕ, Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) : VirtualIsometry where
  matrix := virtualIsometryMatrixSeq x
  proj_succ := virtualIsometryFromSpheres_proj_succ x

@[simp]
theorem virtualIsometryFromSpheres_matrix
    (x : ∀ m : ℕ, Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) (m : ℕ) :
    (virtualIsometryFromSpheres x).matrix m = virtualIsometryMatrixSeq x m := by
  rfl

/-- Every finite level $g_{m+1}$ of `virtualIsometryFromSpheres x` agrees with the finite
reflection product `Matrix.virtualIsometryProd (m + 1)` applied to the prefix
$(x_1, \dots, x_{m+1})$. -/
theorem virtualIsometryMatrixSeq_eq_virtualIsometryProd
    (x : ∀ m : ℕ, Metric.sphere (0 : EuclideanSpace ℂ (Fin (m + 1))) 1) :
    ∀ m : ℕ,
      virtualIsometryMatrixSeq x m =
        Matrix.virtualIsometryProd (m + 1) (fun k : Fin (m + 1) ↦ x k.1)
  | 0 => by
    rw [virtualIsometryMatrixSeq_zero, Matrix.virtualIsometryProd_succ,
      Matrix.virtualIsometryProd_zero, map_one, mul_one]
    rfl
  | m + 1 => by
    rw [virtualIsometryMatrixSeq_succ, Matrix.virtualIsometryProd_succ,
      virtualIsometryMatrixSeq_eq_virtualIsometryProd x m]
    rfl

/-- Consistency of the virtual isometry construction with Haar measure
(`CollinsMatsumoto20251024.tex:206-210`): under independent uniform unit-sphere vectors
$(X_1, \dots, X_{m+1}) \sim \bigotimes_{k=1}^{m+1} \sigma_k$, the induced unitary matrix $U_{m+1}$
follows the Haar probability measure on $\mathrm{U}(m + 1)$. -/
theorem virtualIsometryFromSpheres_marginal_haar (m : ℕ) :
    (sphereProdMeasure (m + 1)).map (Matrix.virtualIsometryProd (m + 1)) =
      haarProb (Matrix.unitaryGroup (Fin (m + 1)) ℂ) :=
  map_virtualIsometryProd_sphereProdMeasure (m + 1)

/-- Concrete non-trivial inhabitant of `VirtualIsometry` built from standard basis vectors
$x_{m+1} = e_1 \in S^{2m+1}$ (so $g_2 \ne I_2$). -/
def canonicalNontrivialVirtualIsometry : VirtualIsometry :=
  virtualIsometryFromSpheres fun _ ↦
    ⟨EuclideanSpace.single 0 (1 : ℂ), by simp⟩

theorem canonicalNontrivialVirtualIsometry_level_two_ne_one :
    canonicalNontrivialVirtualIsometry.matrix 1 ≠ 1 := by
  intro h
  have hentry := congrArg
    (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
      (Matrix.lastColSphere U : EuclideanSpace ℂ (Fin 2)) 0) h
  have hlhs :
      (Matrix.lastColSphere (canonicalNontrivialVirtualIsometry.matrix 1) :
        EuclideanSpace ℂ (Fin 2)) 0 = 1 := by
    simp only [canonicalNontrivialVirtualIsometry, virtualIsometryFromSpheres_matrix,
      virtualIsometryMatrixSeq_succ,
      Matrix.reflectionUnitary_mul_unitaryBlockDiagOne_lastColSphere]
    simp [EuclideanSpace.single]
  have hrhs :
      (Matrix.lastColSphere (1 : Matrix.unitaryGroup (Fin 2) ℂ) :
        EuclideanSpace ℂ (Fin 2)) 0 = 0 := by
    rw [Matrix.lastColSphere_apply]
    simp
  rw [hlhs, hrhs] at hentry
  exact one_ne_zero hentry

/-! ### 4. Sections 2.2–2.3: Sequence Multiplicities and Matrix Marginals -/

/-- Multiplicity $\mathsf{m}_k(\bm{i}) = |\{h \in \mathrm{Fin}\,m \mid i_h = k\}|$ of $k$ in a
tuple $\bm{i}$ (`CollinsMatsumoto20251024.tex:391-395`). -/
def seqMult {m n : ℕ} (k : Fin n) (i : Fin m → Fin n) : ℕ :=
  (Finset.univ.filter fun h : Fin m ↦ i h = k).card

theorem seqMult_def {m n : ℕ} (k : Fin n) (i : Fin m → Fin n) :
    seqMult k i = (Finset.univ.filter fun h : Fin m ↦ i h = k).card := by
  rfl

@[simp]
theorem seqMult_empty {n : ℕ} (k : Fin n) (i : Fin 0 → Fin n) : seqMult k i = 0 := by
  simp [seqMult_def]

/-- Multiplicity additivity $\mathsf{m}_k(\bm{i} \sqcup \bm{j}) = \mathsf{m}_k(\bm{i}) +
\mathsf{m}_k(\bm{j})$ (`CollinsMatsumoto20251024.tex:401`). -/
@[simp]
theorem seqMult_append {m l n : ℕ} (k : Fin n) (i : Fin m → Fin n) (j : Fin l → Fin n) :
    seqMult k (Fin.append i j) = seqMult k i + seqMult k j := by
  simp only [seqMult_def, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
  · rw [Fin.append_left]
  · rw [Fin.append_right]

/-- Sum of multiplicities over all $k \in \mathrm{Fin}\,n$ equals the length $m$. -/
theorem sum_seqMult {m n : ℕ} (i : Fin m → Fin n) :
    (∑ k : Fin n, seqMult k i) = m := by
  simp only [seqMult_def]
  rw [← Finset.card_biUnion]
  · have hunion :
        (Finset.univ.biUnion fun k : Fin n ↦ Finset.univ.filter fun h : Fin m ↦ i h = k) =
          Finset.univ := by
      ext h
      simp
    rw [hunion, Finset.card_univ, Fintype.card_fin]
  · intro a _ b _ hab
    change Disjoint (Finset.univ.filter fun h : Fin m ↦ i h = a)
      (Finset.univ.filter fun h : Fin m ↦ i h = b)
    rw [Finset.disjoint_left]
    intro h ha hb
    rw [Finset.mem_filter] at ha hb
    exact hab (ha.2.symm.trans hb.2)

/-- Two sequences $u, v : \mathrm{Fin}\,d \to \mathrm{Fin}\,n$ are permutations of one another if
$u \circ \sigma = v$ for some $\sigma \in \mathfrak{S}_d$ (`CollinsMatsumoto20251024.tex:416`). -/
def IsSeqPerm {d n : ℕ} (u v : Fin d → Fin n) : Prop :=
  ∃ σ : Equiv.Perm (Fin d), u ∘ σ = v

theorem isSeqPerm_def {d n : ℕ} (u v : Fin d → Fin n) :
    IsSeqPerm u v ↔ ∃ σ : Equiv.Perm (Fin d), u ∘ σ = v := by
  rfl

@[simp]
theorem isSeqPerm_refl {d n : ℕ} (u : Fin d → Fin n) : IsSeqPerm u u :=
  ⟨1, rfl⟩

theorem isSeqPerm_symm {d n : ℕ} {u v : Fin d → Fin n} (h : IsSeqPerm u v) : IsSeqPerm v u := by
  rw [isSeqPerm_def] at h ⊢
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ⁻¹, ?_⟩
  funext r
  simp

/-- Two tuples of the same length are permutations of one another if and only if they have the
same multiplicity at every symbol $k \in \mathrm{Fin}\,n$. -/
theorem isSeqPerm_iff_forall_seqMult_eq {d n : ℕ} (u v : Fin d → Fin n) :
    IsSeqPerm u v ↔ ∀ k : Fin n, seqMult k u = seqMult k v := by
  rw [isSeqPerm_def]
  constructor
  · rintro ⟨σ, rfl⟩ k
    simp only [seqMult_def, Function.comp_apply]
    refine Finset.card_bij (fun h _ ↦ σ.symm h) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨Finset.mem_univ _, by simpa using ha.2⟩
    · intro a _ b _ hab
      exact σ.symm.injective hab
    · intro b hb
      rw [Finset.mem_filter] at hb
      exact ⟨σ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, σ.symm_apply_apply b⟩
  · intro hmult
    have heq_card : ∀ k : Fin n,
        Fintype.card {h : Fin d // u h = k} = Fintype.card {h : Fin d // v h = k} := fun k ↦ by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← seqMult_def, ← seqMult_def]
      exact hmult k
    let e : ∀ k : Fin n, {h : Fin d // u h = k} ≃ {h : Fin d // v h = k} :=
      fun k ↦ Fintype.equivOfCardEq (heq_card k)
    have hcast_fwd :
        ∀ {k₁ k₂ : Fin n} (hk : k₁ = k₂) (x : Fin d) (hx : u x = k₁),
          (e k₁ ⟨x, hx⟩).1 = (e k₂ ⟨x, hk ▸ hx⟩).1 := by
      rintro _ _ rfl _ _
      rfl
    have hcast_rev :
        ∀ {k₁ k₂ : Fin n} (hk : k₁ = k₂) (x : Fin d) (hx : v x = k₁),
          ((e k₁).symm ⟨x, hx⟩).1 = ((e k₂).symm ⟨x, hk ▸ hx⟩).1 := by
      rintro _ _ rfl _ _
      rfl
    let f : Fin d → Fin d := fun h ↦ ((e (v h)).symm ⟨h, rfl⟩).1
    let g : Fin d → Fin d := fun h ↦ (e (u h) ⟨h, rfl⟩).1
    have hgf : ∀ h : Fin d, g (f h) = h := fun h ↦ by
      dsimp only [g]
      rw [hcast_fwd ((e (v h)).symm ⟨h, rfl⟩).2 (f h) rfl]
      exact congrArg Subtype.val ((e (v h)).apply_symm_apply ⟨h, rfl⟩)
    have hfg : ∀ h : Fin d, f (g h) = h := fun h ↦ by
      dsimp only [f]
      rw [hcast_rev (e (u h) ⟨h, rfl⟩).2 (g h) rfl]
      exact congrArg Subtype.val ((e (u h)).symm_apply_apply ⟨h, rfl⟩)
    refine ⟨⟨f, g, hgf, hfg⟩, ?_⟩
    funext h
    exact ((e (v h)).symm ⟨h, rfl⟩).2

/-- Row sum $a_{k \bullet} = \sum_j a_{k j}$ of an $n \times n$ exponent matrix
(`CollinsMatsumoto20251024.tex:483`). -/
def rowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : Fin n) : ℕ :=
  ∑ j : Fin n, A k j

theorem rowSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : Fin n) :
    rowSum A k = ∑ j : Fin n, A k j := by
  rfl

/-- Column sum $a_{\bullet k} = \sum_i a_{i k}$ of an $n \times n$ exponent matrix
(`CollinsMatsumoto20251024.tex:483`). -/
def colSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : Fin n) : ℕ :=
  ∑ i : Fin n, A i k

theorem colSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (k : Fin n) :
    colSum A k = ∑ i : Fin n, A i k := by
  rfl

/-- Total entry sum $\Sigma_A = \sum_{i, j} a_{i j}$ of an $n \times n$ exponent matrix
(`CollinsMatsumoto20251024.tex:487`). -/
def matSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j

theorem matSum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    matSum A = ∑ i : Fin n, ∑ j : Fin n, A i j := by
  rfl

@[simp]
theorem sum_rowSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    (∑ k : Fin n, rowSum A k) = matSum A := by
  rfl

@[simp]
theorem sum_colSum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    (∑ k : Fin n, colSum A k) = matSum A := by
  simp only [colSum_def, matSum_def]
  exact Finset.sum_comm

/-! ### 5. Section 3: Ascension, Descension, and Equal-Degree Kernels -/

/-- Number of fixed points $\mathsf{f}(\sigma) = |\{i \in \mathrm{Fin}\,k \mid \sigma(i) = i\}|$
of a permutation $\sigma \in \mathfrak{S}_k$ (`CollinsMatsumoto20251024.tex:762, 903`). -/
def fixedCount {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℕ :=
  (Finset.univ.filter fun i : Fin k ↦ σ i = i).card

theorem fixedCount_def {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    fixedCount σ = (Finset.univ.filter fun i : Fin k ↦ σ i = i).card := by
  rfl

theorem fixedCount_le {k : ℕ} (σ : Equiv.Perm (Fin k)) : fixedCount σ ≤ k := by
  rw [fixedCount_def]
  simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin k ↦ σ i = i)

@[simp]
theorem fixedCount_one (k : ℕ) : fixedCount (1 : Equiv.Perm (Fin k)) = k := by
  simp [fixedCount_def]

@[simp]
theorem fixedCount_inv {k : ℕ} (σ : Equiv.Perm (Fin k)) : fixedCount σ⁻¹ = fixedCount σ := by
  simp only [fixedCount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ by simpa using (congrArg (⇑σ) h).symm,
    fun h ↦ by simpa using (congrArg (⇑(σ⁻¹)) h).symm⟩

@[simp]
theorem fixedCount_conj {k : ℕ} (σ τ : Equiv.Perm (Fin k)) :
    fixedCount (τ * σ * τ⁻¹) = fixedCount σ := by
  simp only [fixedCount_def]
  refine Finset.card_bij (fun i _ ↦ τ⁻¹ i) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := congrArg (⇑(τ⁻¹)) ha.2
    simpa [Equiv.Perm.mul_apply] using h
  · intro a _ b _ h
    exact τ⁻¹.injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨τ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simp [Equiv.Perm.mul_apply, hj.2]

/-- **Definition 3.1**: the ascension function $\mathrm{as}_{k, n} : \mathfrak{S}_k \to \mathbb{C}$
(`\label{def:function_a}`, `CollinsMatsumoto20251024.tex:894-905`):
$\mathrm{as}_{k, n}(\sigma) = \sum_{t=0}^{\mathsf{f}(\sigma)} (-1)^{k-t}
\binom{\mathsf{f}(\sigma)}{t} \frac{1}{n^{\uparrow (k-t)}}$. -/
def ascensionFun (k n : ℕ) (σ : Equiv.Perm (Fin k)) : ℂ :=
  ∑ t ∈ Finset.range (fixedCount σ + 1),
    (-1 : ℂ) ^ (k - t) * (Nat.choose (fixedCount σ) t : ℂ) *
      (1 / risingFactorial (n : ℂ) (k - t))

theorem ascensionFun_def (k n : ℕ) (σ : Equiv.Perm (Fin k)) :
    ascensionFun k n σ =
      ∑ t ∈ Finset.range (fixedCount σ + 1),
        (-1 : ℂ) ^ (k - t) * (Nat.choose (fixedCount σ) t : ℂ) *
          (1 / risingFactorial (n : ℂ) (k - t)) := by
  rfl

/-- Complex-parameter extension $\mathrm{as}_{k, z} : \mathfrak{S}_k \to \mathbb{C}$
(`CollinsMatsumoto20251024.tex:1172-1176`). -/
def complexAscensionFun (k : ℕ) (z : ℂ) (σ : Equiv.Perm (Fin k)) : ℂ :=
  ∑ t ∈ Finset.range (fixedCount σ + 1),
    (-1 : ℂ) ^ (k - t) * (Nat.choose (fixedCount σ) t : ℂ) *
      (1 / risingFactorial z (k - t))

theorem complexAscensionFun_def (k : ℕ) (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    complexAscensionFun k z σ =
      ∑ t ∈ Finset.range (fixedCount σ + 1),
        (-1 : ℂ) ^ (k - t) * (Nat.choose (fixedCount σ) t : ℂ) *
          (1 / risingFactorial z (k - t)) := by
  rfl

@[simp]
theorem complexAscensionFun_natCast (k n : ℕ) :
    complexAscensionFun k (n : ℂ) = ascensionFun k n := by
  rfl

theorem complexAscensionFun_conj (k : ℕ) (z : ℂ) (σ τ : Equiv.Perm (Fin k)) :
    complexAscensionFun k z (τ * σ * τ⁻¹) = complexAscensionFun k z σ := by
  simp [complexAscensionFun_def]

theorem ascensionFun_conj (k n : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    ascensionFun k n (τ * σ * τ⁻¹) = ascensionFun k n σ := by
  simp [ascensionFun_def]

theorem ascensionFun_inv (k n : ℕ) (σ : Equiv.Perm (Fin k)) :
    ascensionFun k n σ⁻¹ = ascensionFun k n σ := by
  simp [ascensionFun_def]

/-- **Definition 3.6**: the descension function $\mathrm{ds}_{k, n} : \mathfrak{S}_k \to
\mathbb{C}$ (`\label{def:function_d}`, `CollinsMatsumoto20251024.tex:1121-1136`):
$\mathrm{ds}_{k, n}(\sigma) = (\mathrm{sgn}\,\sigma) \sum_{t=0}^{\mathsf{f}(\sigma)}
\binom{\mathsf{f}(\sigma)}{t} \frac{1}{n^{\downarrow (k-t)}}$. -/
def descensionFun (k n : ℕ) (σ : Equiv.Perm (Fin k)) : ℂ :=
  ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∑ t ∈ Finset.range (fixedCount σ + 1),
      (Nat.choose (fixedCount σ) t : ℂ) * (1 / fallingFactorial n (k - t))

theorem descensionFun_def (k n : ℕ) (σ : Equiv.Perm (Fin k)) :
    descensionFun k n σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ t ∈ Finset.range (fixedCount σ + 1),
          (Nat.choose (fixedCount σ) t : ℂ) * (1 / fallingFactorial n (k - t)) := by
  rfl

theorem descensionFun_conj (k n : ℕ) (σ τ : Equiv.Perm (Fin k)) :
    descensionFun k n (τ * σ * τ⁻¹) = descensionFun k n σ := by
  have hsign : Equiv.Perm.sign (τ * σ * τ⁻¹) = Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  rw [descensionFun_def, descensionFun_def, hsign, fixedCount_conj]

/-- Pair fixed-point count $\mathsf{f}(\pi, \tau) = |\{i \in \mathrm{Fin}(n - 1) \mid
\pi(\tau(i)) = i\}|$ (`CollinsMatsumoto20251024.tex:1256-1257`). -/
def pairFixedCount {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))) : ℕ :=
  (Finset.univ.filter fun i : Fin (n - 1) ↦
    π ⟨(τ i).1, Nat.lt_of_lt_pred (τ i).isLt⟩ = ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩).card

theorem pairFixedCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))) :
    pairFixedCount π τ =
      (Finset.univ.filter fun i : Fin (n - 1) ↦
        π ⟨(τ i).1, Nat.lt_of_lt_pred (τ i).isLt⟩ = ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩).card := by
  rfl

theorem pairFixedCount_le {n : ℕ} (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))) :
    pairFixedCount π τ ≤ n - 1 := by
  rw [pairFixedCount_def]
  simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin (n - 1) ↦
    π ⟨(τ i).1, Nat.lt_of_lt_pred (τ i).isLt⟩ = ⟨i.1, Nat.lt_of_lt_pred i.isLt⟩)

/-- Equal-degree transition function $a_n(\pi, \tau)$ (`\label{eq:def_new_a}`,
`CollinsMatsumoto20251024.tex:1251-1258`):
$a_n(\pi, \tau) = \sum_{t=0}^{\mathsf{f}(\pi, \tau)} (-1)^{n-t+1}
\binom{\mathsf{f}(\pi, \tau)}{t} \frac{1}{n^{\uparrow (n-t)}}$. -/
def equalDegreeKernel (n : ℕ) (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))) : ℂ :=
  ∑ t ∈ Finset.range (pairFixedCount π τ + 1),
    (-1 : ℂ) ^ (n - t + 1) * (Nat.choose (pairFixedCount π τ) t : ℂ) *
      (1 / risingFactorial (n : ℂ) (n - t))

theorem equalDegreeKernel_def (n : ℕ) (π : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (n - 1))) :
    equalDegreeKernel n π τ =
      ∑ t ∈ Finset.range (pairFixedCount π τ + 1),
        (-1 : ℂ) ^ (n - t + 1) * (Nat.choose (pairFixedCount π τ) t : ℂ) *
          (1 / risingFactorial (n : ℂ) (n - t)) := by
  rfl

end Papers.arxiv_2510_21186

end
