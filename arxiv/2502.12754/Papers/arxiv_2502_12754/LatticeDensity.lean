module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen-Thi Dang, Nihar Gargava, Jialun Li,
   "Density of shapes of periodic tori in the cubic case", arXiv:2502.12754,
   https://arxiv.org/abs/2502.12754. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2502_12754.Defs

import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

/-!
# Congruence Lattices for $(2, 3, 5)$ and Density of Auxiliary Lattice Shapes

Under standard Lean axioms, this module formalizes the $(2, 3, 5)$ congruence sublattices
$L_{c,d,r}$, their linear factorization $L_{c,d,r} = g \Lambda_{c,d,r}$, powers of $5$ modulo
$7 \cdot 2^k$, and the density of $\{[\Lambda_{c,d,r}]\}$ in
$\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$ from Sections 5.1–5.2 of Nguyen-Thi Dang,
Nihar Gargava, and Jialun Li, *Density of shapes of periodic tori in the cubic case*
(`arXiv:2502.12754`).

## Main declarations

- `Papers.arxiv_2502_12754.congruenceSublattice235Int`,
  `Papers.arxiv_2502_12754.congruenceSublattice235`,
  `Papers.arxiv_2502_12754.even_snd_of_mem_congruenceSublattice235Int`
- `Papers.arxiv_2502_12754.smithMatrixG`, `Papers.arxiv_2502_12754.smithGL2`,
  `Papers.arxiv_2502_12754.hyperplaneLattice235`, `Papers.arxiv_2502_12754.auxLattice235`,
  `Papers.arxiv_2502_12754.auxLatticeShape235`,
  `Papers.arxiv_2502_12754.congruenceSublattice235_eq_map_auxLattice235`,
  `Papers.arxiv_2502_12754.planarLatticeShape_congruenceSublattice235`
- `Papers.arxiv_2502_12754.irrational_mul_log_three_div_mul_log_five`,
  `Papers.arxiv_2502_12754.exists_nat_ge_abs_sub_lt_of_irrational_div`,
  `Papers.arxiv_2502_12754.fivePowersMod`, `Papers.arxiv_2502_12754.fivePowersMod_eq`,
  `Papers.arxiv_2502_12754.exists_mem_fivePowersMod_abs_sub_div_le`
- `Papers.arxiv_2502_12754.dense_auxLatticeShape235_of_ge`,
  `Papers.arxiv_2502_12754.dense_auxLatticeShape235_ge_four_two_two`,
  `Papers.arxiv_2502_12754.dense_auxLatticeShape235`

## Source correspondence

- `shape-density-periodic-tori.tex` (`arXiv:2502.12754`):
  - Section 5.1 (`eq:defi_of_L`, Lemma 5.1 `defin-Lcde`, lines 940–1118):
    `congruenceSublattice235Int`, `congruenceSublattice235`, `smithMatrixG`, `smithGL2`,
    `hyperplaneLattice235`, `auxLattice235`, `auxLatticeShape235`,
    `congruenceSublattice235_eq_map_auxLattice235`, `planarLatticeShape_congruenceSublattice235`.
  - Section 5.2 (Proposition 5.2 `theorm_density`, lines 1120–1284):
    `irrational_mul_log_three_div_mul_log_five`, `exists_nat_ge_abs_sub_lt_of_irrational_div`,
    `fivePowersMod`, `fivePowersMod_eq`, `exists_mem_fivePowersMod_abs_sub_div_le`,
    `dilation_smul_auxLatticeShape235_mem_closure`,
    `sl2UpperHorocycle_mem_closure_auxLatticeShape235`, `dense_auxLatticeShape235_of_ge`,
    `dense_auxLatticeShape235_ge_four_two_two`, `dense_auxLatticeShape235`.

## Formalization Notes

- In Lemma 5.1's proof (line 1019), $V = \begin{pmatrix} 1 & 1 \\ 0 & -1 \end{pmatrix}$ has
  $\det V = -1$ ($\mathrm{GL}(2, \mathbb{Z})$ rather than $\mathrm{SL}(2, \mathbb{Z})$); since
  $\det \begin{pmatrix} -1 & 1 \\ 2 & -1 \end{pmatrix} = -1$ as well, $\det g = 192 > 0$ and
  $L_{c,d,r} = g \Lambda_{c,d,r}$ holds for all $c \ge 4$, $d \ge 2$, and $r \in \mathbb{N}$.
- In Proposition 5.2 (lines 1201–1267), the text reuses $c \ge 3$ for $k = c - 4$ (and writes
  $d_n, r_n$ for $d_n - 2, r_n - 1$); we index `fivePowersMod k` by $k \ge 3$ with $c = k + 4$.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_12754

open Dynamics Filter Function Matrix Module Set Topology
open scoped MatrixGroups Pointwise

/-! ### 1. Congruence sublattice $L_{c,d,r}$ and full $\mathbb{Z}$-lattice criteria -/

/-- Coordinatewise $\mathbb{Z}$-linear inclusion $\mathbb{Z}^2 \to \mathbb{R}^2$. -/
def intPlaneCast : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℝ) where
  toFun z i := (z i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
@[simp, grind =] theorem intPlaneCast_apply (z : Fin 2 → ℤ) (i : Fin 2) :
    intPlaneCast z i = (z i : ℝ) := by rw [intPlaneCast]; rfl
private lemma discreteTopology_of_le_intPlaneCast {L : Submodule ℤ (Fin 2 → ℝ)}
    (hL : ∀ v ∈ L, ∃ z : Fin 2 → ℤ, intPlaneCast z = v) : DiscreteTopology L := by
  let Z0 : Submodule ℤ (Fin 2 → ℝ) := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2)))
  have : DiscreteTopology Z0 := ZSpan.discreteTopology_pi_basisFun
  have hle : ∀ x : L, x.1 ∈ Z0 := fun x ↦ by
    rcases hL x.1 x.2 with ⟨z, hz⟩; rw [← hz]
    exact ((Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ _).mpr fun i ↦ ⟨z i, by simp⟩
  exact DiscreteTopology.of_continuous_injective (f := fun x : L ↦ (⟨x.1, hle x⟩ : Z0))
    (continuous_subtype_val.subtype_mk hle)
    (fun _ _ hab ↦ Subtype.ext (congrArg (Subtype.val : Z0 → Fin 2 → ℝ) hab))
private lemma isZLattice_of_nat_multiple_std_basis {L : Submodule ℤ (Fin 2 → ℝ)}
    [DiscreteTopology L] (K : ℕ) (hK : 0 < K) (h0 : intPlaneCast ![(K : ℤ), 0] ∈ L)
    (h1 : intPlaneCast ![0, (K : ℤ)] ∈ L) : IsZLattice ℝ L where
  span_top := by
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    rw [eq_top_iff]; intro w _
    have hw : w = (w 0 / (K : ℝ)) • intPlaneCast ![(K : ℤ), 0] +
        (w 1 / (K : ℝ)) • intPlaneCast ![0, (K : ℤ)] := by
      ext i; fin_cases i <;> simp [div_mul_cancel₀ _ hKne]
    rw [hw]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h0))
      (Submodule.smul_mem _ _ (Submodule.subset_span h1))

/-- The $(2, 3, 5)$ congruence subgroup $L_{c,d,r} \le \mathbb{Z}^2$ defined by
$7 \cdot 2^{c-1} \mid m + n$, $8 \cdot 3^{d-1} \mid m - 2n$, and $24 \cdot 5^{r-1} \mid 2m - n$. -/
def congruenceSublattice235Int (c d r : ℕ) : AddSubgroup (Fin 2 → ℤ) where
  carrier := {v : Fin 2 → ℤ | (7 * 2 ^ (c - 1) : ℤ) ∣ v 0 + v 1 ∧
    (8 * 3 ^ (d - 1) : ℤ) ∣ v 0 - 2 * v 1 ∧ (24 * 5 ^ (r - 1) : ℤ) ∣ 2 * v 0 - v 1}
  zero_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' {u v} hu hv := ⟨by convert dvd_add hu.1 hv.1 using 1; simp only [Pi.add_apply]; ring,
    by convert dvd_add hu.2.1 hv.2.1 using 1; simp only [Pi.add_apply]; ring,
    by convert dvd_add hu.2.2 hv.2.2 using 1; simp only [Pi.add_apply]; ring⟩
  neg_mem' {u} hu := ⟨by convert hu.1.neg_right using 1; simp only [Pi.neg_apply]; ring,
    by convert hu.2.1.neg_right using 1; simp only [Pi.neg_apply]; ring,
    by convert hu.2.2.neg_right using 1; simp only [Pi.neg_apply]; ring⟩
theorem congruenceSublattice235Int_def (c d r : ℕ) :
    (congruenceSublattice235Int c d r : Set (Fin 2 → ℤ)) =
      {v : Fin 2 → ℤ | (7 * 2 ^ (c - 1) : ℤ) ∣ v 0 + v 1 ∧
        (8 * 3 ^ (d - 1) : ℤ) ∣ v 0 - 2 * v 1 ∧ (24 * 5 ^ (r - 1) : ℤ) ∣ 2 * v 0 - v 1} := by
  rw [congruenceSublattice235Int]; rfl
@[simp, grind =] theorem mem_congruenceSublattice235Int_iff {c d r : ℕ} {v : Fin 2 → ℤ} :
    v ∈ congruenceSublattice235Int c d r ↔
      (7 * 2 ^ (c - 1) : ℤ) ∣ v 0 + v 1 ∧ (8 * 3 ^ (d - 1) : ℤ) ∣ v 0 - 2 * v 1 ∧
        (24 * 5 ^ (r - 1) : ℤ) ∣ 2 * v 0 - v 1 := by
  rw [← SetLike.mem_coe, congruenceSublattice235Int_def]; rfl
/-- Every integer vector $(m, n) \in L_{c,d,r}$ has even second coordinate $n$. -/
theorem even_snd_of_mem_congruenceSublattice235Int {c d r : ℕ} {v : Fin 2 → ℤ}
    (hv : v ∈ congruenceSublattice235Int c d r) : Even (v 1) := by
  rcases (mem_congruenceSublattice235Int_iff.mp hv).2.2 with ⟨k, hk⟩
  exact ⟨v 0 - 12 * 5 ^ (r - 1) * k, by linarith⟩

/-- Real planar congruence sublattice $L_{c,d,r} \le \mathbb{R}^2$, obtained as the image of
`congruenceSublattice235Int c d r` under `intPlaneCast`. -/
def congruenceSublattice235 (c d r : ℕ) : Submodule ℤ (Fin 2 → ℝ) :=
  (congruenceSublattice235Int c d r).toIntSubmodule.map intPlaneCast
theorem congruenceSublattice235_def (c d r : ℕ) : congruenceSublattice235 c d r =
    (congruenceSublattice235Int c d r).toIntSubmodule.map intPlaneCast := by
  rw [congruenceSublattice235]
@[simp, grind =] theorem mem_congruenceSublattice235_iff {c d r : ℕ} {w : Fin 2 → ℝ} :
    w ∈ congruenceSublattice235 c d r ↔
      ∃ v ∈ congruenceSublattice235Int c d r, intPlaneCast v = w := by
  rw [congruenceSublattice235_def]; rfl
/-- `congruenceSublattice235 c d r` is discrete in $\mathbb{R}^2$. -/
instance instDiscreteTopologyCongruenceSublattice235 (c d r : ℕ) :
    DiscreteTopology (congruenceSublattice235 c d r) :=
  discreteTopology_of_le_intPlaneCast fun _ hv ↦
    let ⟨z, _, hz⟩ := mem_congruenceSublattice235_iff.mp hv; ⟨z, hz⟩
/-- `congruenceSublattice235 c d r` is a full $\mathbb{Z}$-lattice in $\mathbb{R}^2$. -/
instance instIsZLatticeCongruenceSublattice235 (c d r : ℕ) :
    IsZLattice ℝ (congruenceSublattice235 c d r) := by
  let K : ℕ := (7 * 2 ^ (c - 1)) * (8 * 3 ^ (d - 1)) * (24 * 5 ^ (r - 1))
  have hd1 : (7 * 2 ^ (c - 1) : ℤ) ∣ (K : ℤ) :=
    ⟨(8 * 3 ^ (d - 1)) * (24 * 5 ^ (r - 1)), by dsimp only [K]; push_cast; ring⟩
  have hd2 : (8 * 3 ^ (d - 1) : ℤ) ∣ (K : ℤ) :=
    ⟨(7 * 2 ^ (c - 1)) * (24 * 5 ^ (r - 1)), by dsimp only [K]; push_cast; ring⟩
  have hd3 : (24 * 5 ^ (r - 1) : ℤ) ∣ (K : ℤ) :=
    ⟨(7 * 2 ^ (c - 1)) * (8 * 3 ^ (d - 1)), by dsimp only [K]; push_cast; ring⟩
  exact isZLattice_of_nat_multiple_std_basis K (by positivity)
    (mem_congruenceSublattice235_iff.mpr ⟨![(K : ℤ), 0], mem_congruenceSublattice235Int_iff.mpr
      ⟨by simpa using hd1, by simpa using hd2,
        by simpa [mul_comm (2 : ℤ)] using dvd_mul_of_dvd_left hd3 2⟩, rfl⟩)
    (mem_congruenceSublattice235_iff.mpr ⟨![0, (K : ℤ)], mem_congruenceSublattice235Int_iff.mpr
      ⟨by simpa using hd1, by simpa [mul_comm (2 : ℤ)] using (dvd_mul_of_dvd_left hd2 2).neg_right,
        by simpa using hd3.neg_right⟩, rfl⟩)

/-! ### 2. Matrix $g \in \mathrm{GL}_2^+(\mathbb{R})$, $\Lambda_{c,d,r}$, and Lemma 5.1 -/

private lemma planarLatticeShape_congr {L₁ L₂ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ = L₂) :
    planarLatticeShape L₁ = planarLatticeShape L₂ := by subst h; congr

/-- Diagonal matrix $\mathrm{diag}(a, b) \in \mathrm{GL}(2, \mathbb{R})$ for $a, b \neq 0$. -/
def diagGL2 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![a, b])
    (by rw [Matrix.det_diagonal, Fin.prod_univ_two]; exact mul_ne_zero ha hb)
theorem diagGL2_def (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagGL2 a b ha hb : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![a, b] := by rw [diagGL2]; rfl
@[simp, grind =] theorem coe_diagGL2 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagGL2 a b ha hb : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![a, b] :=
  diagGL2_def a b ha hb
theorem det_diagGL2_val (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (diagGL2 a b ha hb).det.val = a * b := by
  rw [GeneralLinearGroup.val_det_apply, coe_diagGL2, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
/-- `diagGL2 a b` has positive determinant when $a > 0$ and $b > 0$. -/
theorem det_diagGL2_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (diagGL2 a b ha.ne' hb.ne').det.val := by rw [det_diagGL2_val]; exact mul_pos ha hb

/-- The fixed matrix $g = 8 \begin{pmatrix} 1 & 1 \\ 0 & -1 \end{pmatrix}
\begin{pmatrix} 3 & 0 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} -1 & 1 \\ 2 & -1 \end{pmatrix}$
relating $\Lambda_{c,d,r}$ and $L_{c,d,r}$. -/
def smithMatrixG : Matrix (Fin 2) (Fin 2) ℝ :=
  (8 : ℝ) • (Matrix.of ![![(1 : ℝ), 1], ![0, -1]] * Matrix.of ![![(3 : ℝ), 0], ![0, 1]] *
    Matrix.of ![![(-1 : ℝ), 1], ![2, -1]])
theorem smithMatrixG_def : smithMatrixG = (8 : ℝ) • (Matrix.of ![![(1 : ℝ), 1], ![0, -1]] *
    Matrix.of ![![(3 : ℝ), 0], ![0, 1]] * Matrix.of ![![(-1 : ℝ), 1], ![2, -1]]) := by
  rw [smithMatrixG]
/-- Explicit entry formula $g = \begin{pmatrix} -8 & 16 \\ -16 & 8 \end{pmatrix}$. -/
theorem smithMatrixG_eq : smithMatrixG = Matrix.of ![![(-8 : ℝ), 16], ![-16, 8]] := by
  rw [smithMatrixG_def]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
@[simp, grind =] theorem det_smithMatrixG : smithMatrixG.det = 192 := by
  rw [smithMatrixG_eq, Matrix.det_fin_two_of]; norm_num
/-- `smithMatrixG` has strictly positive determinant $192 > 0$. -/
theorem det_smithMatrixG_pos : 0 < smithMatrixG.det := by rw [det_smithMatrixG]; norm_num
/-- `smithMatrixG` packaged as an element of $\mathrm{GL}(2, \mathbb{R})$. -/
def smithGL2 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero smithMatrixG det_smithMatrixG_pos.ne'
theorem smithGL2_def :
    smithGL2 = Matrix.GeneralLinearGroup.mkOfDetNeZero smithMatrixG det_smithMatrixG_pos.ne' := by
  rw [smithGL2]
@[simp, grind =] theorem coe_smithGL2 :
    (smithGL2 : Matrix (Fin 2) (Fin 2) ℝ) = smithMatrixG := by rw [smithGL2_def]; rfl
theorem det_smithGL2_val : smithGL2.det.val = 192 := by
  rw [GeneralLinearGroup.val_det_apply, coe_smithGL2, det_smithMatrixG]
/-- `smithGL2` belongs to the identity component $\mathrm{GL}_2^+(\mathbb{R})$. -/
theorem det_smithGL2_pos : 0 < smithGL2.det.val := by rw [det_smithGL2_val]; norm_num

private def hyperplaneLattice235Int (c d r : ℕ) : AddSubgroup (Fin 2 → ℤ) where
  carrier := {v : Fin 2 → ℤ | (7 * 2 ^ (c - 4) : ℤ) ∣ 3 ^ (d - 2) * v 0 - 5 ^ (r - 1) * v 1}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change (7 * 2 ^ (c - 4) : ℤ) ∣ 3 ^ (d - 2) * (u 0 + v 0) - 5 ^ (r - 1) * (u 1 + v 1)
    convert dvd_add hu hv using 1; ring
  neg_mem' {u} hu := by
    change (7 * 2 ^ (c - 4) : ℤ) ∣ 3 ^ (d - 2) * (-u 0) - 5 ^ (r - 1) * (-u 1)
    convert hu.neg_right using 1; ring
/-- Integer hyperplane sublattice $H_{c,d,r} \le \mathbb{R}^2$ consisting of
$(y, z) \in \mathbb{Z}^2$ satisfying $7 \cdot 2^{c-4} \mid 3^{d-2} y - 5^{r-1} z$. -/
def hyperplaneLattice235 (c d r : ℕ) : Submodule ℤ (Fin 2 → ℝ) :=
  (hyperplaneLattice235Int c d r).toIntSubmodule.map intPlaneCast
theorem hyperplaneLattice235_def (c d r : ℕ) :
    (hyperplaneLattice235 c d r : Set (Fin 2 → ℝ)) = {w : Fin 2 → ℝ | ∃ v : Fin 2 → ℤ,
      (7 * 2 ^ (c - 4) : ℤ) ∣ 3 ^ (d - 2) * v 0 - 5 ^ (r - 1) * v 1 ∧ intPlaneCast v = w} := by
  ext w; rfl
@[simp, grind =] theorem mem_hyperplaneLattice235_iff {c d r : ℕ} {w : Fin 2 → ℝ} :
    w ∈ hyperplaneLattice235 c d r ↔ ∃ v : Fin 2 → ℤ,
      (7 * 2 ^ (c - 4) : ℤ) ∣ 3 ^ (d - 2) * v 0 - 5 ^ (r - 1) * v 1 ∧ intPlaneCast v = w := by
  rw [← SetLike.mem_coe, hyperplaneLattice235_def]; rfl
/-- `hyperplaneLattice235 c d r` is discrete in $\mathbb{R}^2$. -/
instance instDiscreteTopologyHyperplaneLattice235 (c d r : ℕ) :
    DiscreteTopology (hyperplaneLattice235 c d r) :=
  discreteTopology_of_le_intPlaneCast fun _ hw ↦
    let ⟨v, _, hv⟩ := mem_hyperplaneLattice235_iff.mp hw; ⟨v, hv⟩
/-- `hyperplaneLattice235 c d r` is a full $\mathbb{Z}$-lattice in $\mathbb{R}^2$. -/
instance instIsZLatticeHyperplaneLattice235 (c d r : ℕ) :
    IsZLattice ℝ (hyperplaneLattice235 c d r) := by
  let K : ℕ := 7 * 2 ^ (c - 4)
  exact isZLattice_of_nat_multiple_std_basis K (by positivity)
    (mem_hyperplaneLattice235_iff.mpr ⟨![(K : ℤ), 0],
      ⟨3 ^ (d - 2), by dsimp only [K]; push_cast; ring⟩, rfl⟩)
    (mem_hyperplaneLattice235_iff.mpr ⟨![0, (K : ℤ)],
      ⟨-(5 ^ (r - 1)), by dsimp only [K]; push_cast; ring⟩, rfl⟩)

/-- Auxiliary planar lattice
$\Lambda_{c,d,r} = \mathrm{diag}(3^{d-2}, 5^{r-1}) H_{c,d,r} \le \mathbb{R}^2$. -/
def auxLattice235 (c d r : ℕ) : Submodule ℤ (Fin 2 → ℝ) :=
  mapPlanarLattice (diagGL2 ((3 : ℝ) ^ (d - 2)) ((5 : ℝ) ^ (r - 1)) (by positivity) (by positivity))
    (hyperplaneLattice235 c d r)
theorem auxLattice235_def (c d r : ℕ) : auxLattice235 c d r = mapPlanarLattice
    (diagGL2 ((3 : ℝ) ^ (d - 2)) ((5 : ℝ) ^ (r - 1)) (by positivity) (by positivity))
    (hyperplaneLattice235 c d r) := by rw [auxLattice235]
@[simp, grind =] theorem mem_auxLattice235_iff {c d r : ℕ} {w : Fin 2 → ℝ} :
    w ∈ auxLattice235 c d r ↔ ∃ u ∈ hyperplaneLattice235 c d r,
      (diagGL2 ((3 : ℝ) ^ (d - 2)) ((5 : ℝ) ^ (r - 1)) (by positivity) (by positivity) :
        Matrix (Fin 2) (Fin 2) ℝ).mulVec u = w := by
  rw [auxLattice235_def, mem_mapPlanarLattice_iff]
/-- `auxLattice235 c d r` is discrete in $\mathbb{R}^2$. -/
instance instDiscreteTopologyAuxLattice235 (c d r : ℕ) :
    DiscreteTopology (auxLattice235 c d r) := by rw [auxLattice235_def]; infer_instance
/-- `auxLattice235 c d r` is a full $\mathbb{Z}$-lattice in $\mathbb{R}^2$. -/
instance instIsZLatticeAuxLattice235 (c d r : ℕ) : IsZLattice ℝ (auxLattice235 c d r) where
  span_top := by rw [auxLattice235_def]; exact IsZLattice.span_top
/-- Modular shape $[\Lambda_{c,d,r}] \in \mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$
of `auxLattice235 c d r`. -/
def auxLatticeShape235 (c d r : ℕ) : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 :=
  planarLatticeShape (auxLattice235 c d r)
theorem auxLatticeShape235_def (c d r : ℕ) :
    auxLatticeShape235 c d r = planarLatticeShape (auxLattice235 c d r) := by
  rw [auxLatticeShape235]

private lemma smithGL2_mulVec_diag (d r : ℕ) (y z : ℤ) :
    (smithGL2 : Matrix (Fin 2) (Fin 2) ℝ).mulVec
      ((diagGL2 ((3 : ℝ) ^ (d - 2)) ((5 : ℝ) ^ (r - 1)) (by positivity) (by positivity) :
          Matrix (Fin 2) (Fin 2) ℝ).mulVec (intPlaneCast ![y, z])) =
      intPlaneCast ![-8 * 3 ^ (d - 2) * y + 16 * 5 ^ (r - 1) * z,
        -16 * 3 ^ (d - 2) * y + 8 * 5 ^ (r - 1) * z] := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, coe_smithGL2,
    smithMatrixG_eq, coe_diagGL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), intPlaneCast_apply] <;>
    push_cast <;> ring

/-- For all $c \ge 4$, $d \ge 2$, and $r \in \mathbb{N}$, $L_{c,d,r} = g \Lambda_{c,d,r}$. -/
theorem congruenceSublattice235_eq_map_auxLattice235 {c d r : ℕ} (hc : 4 ≤ c) (hd : 2 ≤ d) :
    congruenceSublattice235 c d r = mapPlanarLattice smithGL2 (auxLattice235 c d r) := by
  have hc_pow : (7 * 2 ^ (c - 1) : ℤ) = 56 * 2 ^ (c - 4) := by
    nth_rw 1 [show c - 1 = (c - 4) + 3 by omega]; rw [pow_add]; ring
  have hd_pow : (8 * 3 ^ (d - 1) : ℤ) = 24 * 3 ^ (d - 2) := by
    nth_rw 1 [show d - 1 = (d - 2) + 1 by omega]; rw [pow_add]; ring
  have hcop : IsCoprime (7 * 2 ^ (c - 4) : ℤ) 3 :=
    IsCoprime.mul_left (⟨1, -2, by norm_num⟩ : IsCoprime (7 : ℤ) 3)
      (IsCoprime.pow_left (⟨-1, 1, by norm_num⟩ : IsCoprime (2 : ℤ) 3))
  ext w; rw [mem_congruenceSublattice235_iff, mem_mapPlanarLattice_iff, auxLattice235_def]
  constructor
  · rintro ⟨v, hv, rfl⟩; rw [mem_congruenceSublattice235Int_iff, hc_pow, hd_pow] at hv
    rcases hv with ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have hm : v 0 = -8 * 3 ^ (d - 2) * y + 16 * 5 ^ (r - 1) * z :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linarith)
    have hn : v 1 = -16 * 3 ^ (d - 2) * y + 8 * 5 ^ (r - 1) * z :=
      mul_left_cancel₀ (by norm_num : (3 : ℤ) ≠ 0) (by linarith)
    have hdvd_3 : (7 * 2 ^ (c - 4) : ℤ) ∣ 3 * (3 ^ (d - 2) * y - 5 ^ (r - 1) * z) :=
      ⟨-x, mul_left_cancel₀ (by norm_num : (8 : ℤ) ≠ 0) (by linarith)⟩
    have hv_eq : v = ![-8 * 3 ^ (d - 2) * y + 16 * 5 ^ (r - 1) * z,
        -16 * 3 ^ (d - 2) * y + 8 * 5 ^ (r - 1) * z] := by ext i; fin_cases i <;> simp [hm, hn]
    refine ⟨_, mem_mapPlanarLattice_iff.mpr ⟨intPlaneCast ![y, z],
      mem_hyperplaneLattice235_iff.mpr ⟨![y, z], hcop.dvd_of_dvd_mul_left hdvd_3, rfl⟩, rfl⟩, ?_⟩
    rw [smithGL2_mulVec_diag, ← hv_eq]
  · rintro ⟨u, hu, rfl⟩; rcases mem_mapPlanarLattice_iff.mp hu with ⟨u₀, hu₀, rfl⟩
    rcases mem_hyperplaneLattice235_iff.mp hu₀ with ⟨yz, ⟨k, hk⟩, rfl⟩
    rw [show yz = ![yz 0, yz 1] by ext i; fin_cases i <;> rfl, smithGL2_mulVec_diag]
    refine ⟨_, ?_, rfl⟩; rw [mem_congruenceSublattice235Int_iff, hc_pow, hd_pow]
    exact ⟨⟨-3 * k, by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith⟩,
      ⟨yz 0, by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩,
      ⟨yz 1, by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩⟩
/-- Shape corollary of $L_{c,d,r} = g \Lambda_{c,d,r}$: for $c \ge 4$ and $d \ge 2$,
$[L_{c,d,r}] = (\det g)^{-1/2} g \cdot [\Lambda_{c,d,r}]$ in
$\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem planarLatticeShape_congruenceSublattice235 {c d r : ℕ} (hc : 4 ≤ c) (hd : 2 ≤ d) :
    planarLatticeShape (congruenceSublattice235 c d r) =
      gl2PosToSL2 smithGL2 det_smithGL2_pos • auxLatticeShape235 c d r := by
  rw [planarLatticeShape_congr (congruenceSublattice235_eq_map_auxLattice235 (r := r) hc hd),
    planarLatticeShape_mapPlanarLattice smithGL2 det_smithGL2_pos, ← auxLatticeShape235_def]

/-! ### 3. Irrationality of $\frac{s_1 \log 3}{s_2 \log 5}$ and forward semigroup approximation -/

/-- For positive natural numbers $s_1, s_2 > 0$, $\frac{s_1 \log 3}{s_2 \log 5}$ is irrational. -/
theorem irrational_mul_log_three_div_mul_log_five {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) :
    Irrational (((s₁ : ℝ) * Real.log 3) / ((s₂ : ℝ) * Real.log 5)) := by
  rintro ⟨q, hq⟩
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hs₂R : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs₂
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr (Rat.cast_pos.mp
    (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); rw [hq]; positivity))
  let m : ℕ := q.num.toNat; let n : ℕ := q.den
  have hm_cast : (q.num : ℝ) = (m : ℝ) :=
    mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
  rw [Rat.cast_def, hm_cast,
    div_eq_div_iff (Nat.cast_ne_zero.mpr q.pos.ne') (mul_pos hs₂R hlog5).ne'] at hq
  have hlog_eq : Real.log ((3 : ℝ) ^ (s₁ * n)) = Real.log ((5 : ℝ) ^ (s₂ * m)) := by
    rw [Real.log_pow, Real.log_pow]; push_cast; linarith
  have hexp_eq : (3 : ℝ) ^ (s₁ * n) = (5 : ℝ) ^ (s₂ * m) := by
    have h := congrArg Real.exp hlog_eq
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h
  have hnat_eq : 3 ^ (s₁ * n) = 5 ^ (s₂ * m) := by exact_mod_cast hexp_eq
  have h35 : 3 ∣ 5 :=
    (by decide : Nat.Prime 3).dvd_of_dvd_pow (hnat_eq ▸ dvd_pow_self 3 (mul_pos hs₁ q.pos).ne')
  omega

private lemma exists_pos_nat_step_lt_of_irrational {γ : ℝ} (hirr : Irrational γ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (k : ℕ) (m : ℤ), 1 ≤ k ∧ (k : ℝ) * γ - (m : ℝ) ≠ 0 ∧ |(k : ℝ) * γ - (m : ℝ)| < δ := by
  let N : ℕ := Nat.ceil (1 / δ) + 1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hinv_lt : 1 / (N : ℝ) < δ := (one_div_lt hδ hNR_pos).mp <| by
    have h1 := Nat.le_ceil (1 / δ); dsimp only [N]; push_cast; linarith
  let g (n : ℕ) : ℝ := Int.fract ((n : ℝ) * γ) * (N : ℝ)
  let bin : Fin (N + 1) → Fin N := fun i ↦
    ⟨⌊g i.1⌋.toNat, by
      have hf0 : 0 ≤ ⌊g i.1⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg ((i.1 : ℝ) * γ)) hNR_pos.le)
      have hf1 : ⌊g i.1⌋ < (N : ℤ) := Int.floor_lt.mpr <| by
        dsimp only [g]; rw [Int.cast_natCast]; nth_rw 2 [← one_mul (N : ℝ)]
        exact mul_lt_mul_of_pos_right (Int.fract_lt_one ((i.1 : ℝ) * γ)) hNR_pos
      omega⟩
  obtain ⟨i, j, hij, hbin⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  obtain ⟨a, b, hab, hab_bin⟩ : ∃ a b : Fin (N + 1), a.1 < b.1 ∧ bin a = bin b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    exacts [⟨i, j, h, hbin⟩, ⟨j, i, h, hbin.symm⟩]
  have hbin_val : (bin a).1 = (bin b).1 := congrArg Fin.val hab_bin
  have hfl_a0 := Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg ((a.1 : ℝ) * γ)) hNR_pos.le)
  have hfl_b0 := Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg ((b.1 : ℝ) * γ)) hNR_pos.le)
  have hfl_eq : ⌊g a.1⌋ = ⌊g b.1⌋ := by dsimp only [bin, g] at hbin_val ⊢; omega
  have ha_le := Int.floor_le (g a.1); have ha_lt := Int.lt_floor_add_one (g a.1)
  have hb_le : (⌊g a.1⌋ : ℝ) ≤ g b.1 := hfl_eq ▸ Int.floor_le (g b.1)
  have hb_lt : g b.1 < (⌊g a.1⌋ : ℝ) + 1 := hfl_eq ▸ Int.lt_floor_add_one (g b.1)
  have hdiff_N : |(Int.fract ((b.1 : ℝ) * γ) - Int.fract ((a.1 : ℝ) * γ)) * (N : ℝ)| < 1 := by
    rw [sub_mul, abs_lt]; dsimp only [g] at ha_le ha_lt hb_le hb_lt; constructor <;> linarith
  have hdiff : |Int.fract ((b.1 : ℝ) * γ) - Int.fract ((a.1 : ℝ) * γ)| < δ := by
    rw [abs_mul, abs_of_pos hNR_pos] at hdiff_N
    exact lt_trans ((lt_div_iff₀ hNR_pos).mpr hdiff_N) hinv_lt
  let k : ℕ := b.1 - a.1; let m : ℤ := ⌊(b.1 : ℝ) * γ⌋ - ⌊(a.1 : ℝ) * γ⌋
  have hrewrite : Int.fract ((b.1 : ℝ) * γ) - Int.fract ((a.1 : ℝ) * γ) =
      (k : ℝ) * γ - (m : ℝ) := by
    have hba : (b.1 : ℝ) - (a.1 : ℝ) = (k : ℝ) := by dsimp only [k]; rw [Nat.cast_sub hab.le]
    rw [Int.fract, Int.fract]; dsimp only [m]; push_cast; linear_combination γ * hba
  have hne : (k : ℝ) * γ - (m : ℝ) ≠ 0 := fun h0 ↦ hirr.ne_rational m (k : ℤ) <| by
    simpa using (eq_div_iff (Nat.cast_ne_zero.mpr (by omega : k ≠ 0))).mpr (by linarith)
  exact ⟨k, m, by omega, hne, hrewrite ▸ hdiff⟩

private lemma exists_nat_mul_pos_approx {u v δ : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hvw : v < δ) :
    ∃ j : ℕ, |(j : ℝ) * v - u| < δ := by
  let j : ℕ := ⌊u / v⌋.toNat
  have hj_cast : (j : ℝ) = (⌊u / v⌋ : ℝ) :=
    mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg hu hv.le))
  have hj_le : (j : ℝ) * v ≤ u := by rw [hj_cast]; exact (le_div_iff₀ hv).mp (Int.floor_le _)
  have hj_lt : u < ((j : ℝ) + 1) * v := by
    rw [hj_cast]; exact (div_lt_iff₀ hv).mp (Int.lt_floor_add_one _)
  exact ⟨j, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Forward semigroup Kronecker approximation**: if $\alpha, \beta > 0$ have irrational ratio
$\alpha / \beta$, then for every $\theta \in \mathbb{R}$, $\varepsilon > 0$, and $M \in \mathbb{N}$,
there exist $p, q \ge M$ with $|p \alpha - q \beta - \theta| < \varepsilon$. -/
theorem exists_nat_ge_abs_sub_lt_of_irrational_div {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hirr : Irrational (α / β)) (θ : ℝ) (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ p q : ℕ, M ≤ p ∧ M ≤ q ∧ |(p : ℝ) * α - (q : ℝ) * β - θ| < ε := by
  set γ : ℝ := α / β; set φ : ℝ := θ / β; have hγ_pos : 0 < γ := div_pos hα hβ
  let δ : ℝ := min (1 / 2) (ε / β); have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hβ)
  let M₁ : ℕ := max M (Nat.ceil (((M : ℝ) + 1 + |φ|) / γ))
  have hM₁_large : (M : ℝ) + 1 ≤ (M₁ : ℝ) * γ - φ := by
    have h1 := le_trans (Nat.le_ceil (((M : ℝ) + 1 + |φ|) / γ))
      (Nat.cast_le.mpr (le_max_right M _))
    linarith [(div_le_iff₀ hγ_pos).mp h1, le_abs_self φ]
  obtain ⟨k, m, _, hη_ne, hη_lt⟩ := exists_pos_nat_step_lt_of_irrational hirr hδ_pos
  set η : ℝ := (k : ℝ) * γ - (m : ℝ); set τ : ℝ := φ - (M₁ : ℝ) * γ
  have hstep : ∃ (j : ℕ) (L : ℤ), |(j : ℝ) * η - (τ + (L : ℝ))| < δ := by
    let B : ℕ := Nat.ceil (|τ| + 1); have hB_gt : |τ| + 1 ≤ (B : ℝ) := Nat.le_ceil _
    rcases lt_trichotomy η 0 with hneg | hzero | hpos
    · let Lneg : ℤ := -(B : ℤ)
      obtain ⟨j, hj⟩ := exists_nat_mul_pos_approx (u := -(τ + (Lneg : ℝ))) (v := -η) (δ := δ)
        (by dsimp only [Lneg]; push_cast; linarith [neg_abs_le τ]) (neg_pos.mpr hneg)
        (by have := abs_lt.mp hη_lt; linarith)
      exact ⟨j, Lneg, by rwa [show (j : ℝ) * η - (τ + (Lneg : ℝ)) =
        -((j : ℝ) * (-η) - -(τ + (Lneg : ℝ))) by ring, abs_neg]⟩
    · exact absurd hzero hη_ne
    · obtain ⟨j, hj⟩ := exists_nat_mul_pos_approx (u := τ + ((B : ℤ) : ℝ)) (v := η) (δ := δ)
        (by push_cast; linarith [neg_abs_le τ]) hpos (abs_lt.mp hη_lt).2
      exact ⟨j, (B : ℤ), hj⟩
  rcases hstep with ⟨j, L, hjL⟩
  let p : ℕ := M₁ + j * k; let qInt : ℤ := (j : ℤ) * m + L
  have hp_ge_M₁ : M₁ ≤ p := Nat.le_add_right _ _
  have herr_γ : |(p : ℝ) * γ - (qInt : ℝ) - φ| < δ := by
    rwa [show (p : ℝ) * γ - (qInt : ℝ) - φ = (j : ℝ) * η - (τ + (L : ℝ)) by
      dsimp only [p, qInt, η, τ]; push_cast; ring]
  have herr_half := lt_of_lt_of_le herr_γ (min_le_left _ _)
  have herr_ε := lt_of_lt_of_le herr_γ (min_le_right _ _)
  have hqInt_gt : (M : ℝ) < (qInt : ℝ) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hp_ge_M₁) hγ_pos.le
    linarith [(abs_lt.mp herr_half).2]
  have hqInt_ge : (M : ℤ) ≤ qInt := le_of_lt (Int.cast_lt.mp (by simpa using hqInt_gt))
  let q : ℕ := qInt.toNat
  have hq_cast : (q : ℝ) = (qInt : ℝ) :=
    mod_cast Int.toNat_of_nonneg (le_trans (Nat.cast_nonneg M) hqInt_ge)
  refine ⟨p, q, le_trans (le_max_left _ _) hp_ge_M₁, by omega, ?_⟩
  rw [show (p : ℝ) * α - (q : ℝ) * β - θ = ((p : ℝ) * γ - (qInt : ℝ) - φ) * β by
    rw [hq_cast]; dsimp only [γ, φ]; field_simp [hβ.ne'], abs_mul, abs_of_pos hβ]
  exact (lt_div_iff₀ hβ).mp herr_ε

/-! ### 4. Powers of $5$ modulo $7 \cdot 2^k$ and bounded gaps -/

/-- Representatives in $[1, 7 \cdot 2^k]$ of positive powers of $5$ modulo $7 \cdot 2^k$. -/
def fivePowersMod (k : ℕ) : Set ℕ :=
  {f : ℕ | 1 ≤ f ∧ f ≤ 7 * 2 ^ k ∧ ∃ r : ℕ, 1 ≤ r ∧ f ≡ 5 ^ r [MOD 7 * 2 ^ k]}

theorem fivePowersMod_def (k : ℕ) : fivePowersMod k =
    {f : ℕ | 1 ≤ f ∧ f ≤ 7 * 2 ^ k ∧ ∃ r : ℕ, 1 ≤ r ∧ f ≡ 5 ^ r [MOD 7 * 2 ^ k]} := by
  rw [fivePowersMod]
@[simp, grind =] theorem mem_fivePowersMod_iff {k f : ℕ} : f ∈ fivePowersMod k ↔
    1 ≤ f ∧ f ≤ 7 * 2 ^ k ∧ ∃ r : ℕ, 1 ≤ r ∧ f ≡ 5 ^ r [MOD 7 * 2 ^ k] := by
  rw [fivePowersMod_def]; rfl

private lemma five_pow_two_pow_succ (n : ℕ) :
    ∃ u : ℕ, u % 2 = 1 ∧ 5 ^ (2 ^ (n + 1)) = 1 + u * 2 ^ (n + 3) := by
  induction n with
  | zero => exact ⟨3, by decide, by decide⟩
  | succ n ih =>
    rcases ih with ⟨u, hu_odd, hu_eq⟩; refine ⟨u * (1 + u * 2 ^ (n + 2)), ?_, ?_⟩
    · have h2 : (2 ^ (n + 2)) % 2 = 0 := by
        rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]; omega
      rw [Nat.mul_mod, hu_odd, one_mul, Nat.add_mod, Nat.mul_mod, h2]; norm_num
    · calc 5 ^ (2 ^ (n + 2)) = (5 ^ (2 ^ (n + 1))) ^ 2 := by rw [pow_succ, pow_mul]
        _ = (1 + u * 2 ^ (n + 3)) ^ 2 := by rw [hu_eq]
        _ = 1 + u * (1 + u * 2 ^ (n + 2)) * 2 ^ (n + 4) := by simp only [pow_succ]; ring
private lemma mod_two_mul_eq_or_add {a b M : ℕ} (hM : 0 < M) (h : a ≡ b [MOD M]) :
    a % (2 * M) = b % (2 * M) ∨ a % (2 * M) = (b + M) % (2 * M) := by
  let r₁ := a % (2 * M); let r₂ := b % (2 * M)
  have hr₁_lt : r₁ < 2 * M := Nat.mod_lt a (by omega)
  have hr₂_lt : r₂ < 2 * M := Nat.mod_lt b (by omega)
  have hmod : r₁ % M = r₂ % M := by
    dsimp only [r₁, r₂]; rw [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod]; exact h
  have hdiv₁ := (Nat.div_add_mod r₁ M).symm; have hdiv₂ := (Nat.div_add_mod r₂ M).symm
  have hq₁ : r₁ / M < 2 := (Nat.div_lt_iff_lt_mul hM).mpr (by omega)
  have hq₂ : r₂ / M < 2 := (Nat.div_lt_iff_lt_mul hM).mpr (by omega)
  have hshift_mod : (r₂ + M) % (2 * M) = (b + M) % (2 * M) := by
    dsimp only [r₂]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hcases : r₁ = r₂ ∨ r₁ = r₂ + M ∨ r₂ = r₁ + M := by
    interval_cases (r₁ / M) <;> interval_cases (r₂ / M) <;> omega
  rcases hcases with heq | h1 | h2
  · exact Or.inl heq
  · exact Or.inr (by rw [← hshift_mod, ← h1, Nat.mod_eq_of_lt hr₁_lt])
  · exact Or.inr (by rw [← hshift_mod, show r₂ + M = r₁ + 2 * M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr₁_lt])
private lemma exists_even_pow_five_modEq_two_pow (n : ℕ) {y : ℕ} (hy : y % 8 = 1) :
    ∃ t : ℕ, y ≡ 5 ^ (2 * t) [MOD 2 ^ (n + 3)] := by
  induction n with
  | zero => exact ⟨0, show y % 8 = 1 % 8 by omega⟩
  | succ n ih =>
    rcases ih with ⟨t, ht⟩; rcases five_pow_two_pow_succ n with ⟨u, hu_odd, hu_eq⟩
    have hpow_odd : (5 ^ (2 * t)) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have hp : 2 ^ (n + 4) = 2 * 2 ^ (n + 3) := by ring
    rcases hp ▸ mod_two_mul_eq_or_add (by positivity) ht with hsame | hshift
    · exact ⟨t, hsame⟩
    · refine ⟨t + 2 ^ n, ?_⟩
      change y % 2 ^ (n + 4) = 5 ^ (2 * (t + 2 ^ n)) % 2 ^ (n + 4)
      rw [hshift, show 2 * (t + 2 ^ n) = 2 * t + 2 ^ (n + 1) by ring,
        Nat.pow_add 5 (2 * t) (2 ^ (n + 1)), hu_eq]
      have hprod_odd : (5 ^ (2 * t) * u) % 2 = 1 := by rw [Nat.mul_mod, hpow_odd, hu_odd]
      let q : ℕ := (5 ^ (2 * t) * u) / 2
      have hq : 5 ^ (2 * t) * u = 2 * q + 1 := by dsimp only [q]; omega
      have hexp : 5 ^ (2 * t) * (1 + u * 2 ^ (n + 3)) =
          (5 ^ (2 * t) + 2 ^ (n + 3)) + q * 2 ^ (n + 4) := by
        calc 5 ^ (2 * t) * (1 + u * 2 ^ (n + 3))
            = 5 ^ (2 * t) + (5 ^ (2 * t) * u) * 2 ^ (n + 3) := by ring
          _ = (5 ^ (2 * t) + 2 ^ (n + 3)) + q * 2 ^ (n + 4) := by rw [hq]; ring
      rw [hexp, Nat.add_mul_mod_self_right]
private lemma five_pow_mod_56_mem (r : ℕ) : (5 ^ r) % 56 ∈ ({1, 5, 9, 13, 25, 45} : Set ℕ) := by
  have h6 : 5 ^ 6 ≡ 1 [MOD 56] := by decide
  have hmod : 5 ^ r ≡ 5 ^ (r % 6) [MOD 56] := by
    nth_rw 1 [(Nat.div_add_mod r 6).symm]; rw [pow_add, pow_mul]
    simpa using (h6.pow (r / 6)).mul_right (5 ^ (r % 6))
  rw [show (5 ^ r) % 56 = (5 ^ (r % 6)) % 56 from hmod]
  have := Nat.mod_lt r (by decide : 0 < 6); interval_cases r % 6 <;> simp

/-- Explicit modulo-$56$ decomposition of `fivePowersMod k` for $k \ge 3$:
$S_k = \{56 q + j \mid 0 \le q < 2^{k-3},\; j \in \{1, 5, 9, 13, 25, 45\}\}$. -/
theorem fivePowersMod_eq {k : ℕ} (hk : 3 ≤ k) :
    fivePowersMod k = {f : ℕ | ∃ q < 2 ^ (k - 3),
      ∃ j ∈ ({1, 5, 9, 13, 25, 45} : Set ℕ), f = 56 * q + j} := by
  have hk_pow : 7 * 2 ^ k = 56 * 2 ^ (k - 3) := by
    nth_rw 1 [show k = (k - 3) + 3 by omega]; rw [pow_add]; ring
  ext f; rw [mem_fivePowersMod_iff]; constructor
  · rintro ⟨_, hf_le, r, _, hmod⟩
    have h56 : f ≡ 5 ^ r [MOD 56] := hmod.of_dvd ⟨2 ^ (k - 3), hk_pow⟩
    have hj_mem : f % 56 ∈ ({1, 5, 9, 13, 25, 45} : Set ℕ) :=
      (show f % 56 = (5 ^ r) % 56 from h56) ▸ five_pow_mod_56_mem r
    have hj_pos : 1 ≤ f % 56 := by
      have hm := hj_mem; simp only [mem_insert_iff, mem_singleton_iff] at hm; omega
    refine ⟨f / 56, ?_, f % 56, hj_mem, (Nat.div_add_mod f 56).symm⟩
    have hdiv := (Nat.div_add_mod f 56).symm
    by_contra hge; push Not at hge; have := Nat.mul_le_mul_left 56 hge; omega
  · rintro ⟨q, hq_lt, j, hj_mem, rfl⟩
    have hj_cases : j = 1 ∨ j = 5 ∨ j = 9 ∨ j = 13 ∨ j = 25 ∨ j = 45 := by
      simpa only [mem_insert_iff, mem_singleton_iff] using hj_mem
    have hf2 : 56 * q + j ≤ 7 * 2 ^ k := by
      rw [hk_pow]; have := Nat.mul_le_mul_left 56 (show q + 1 ≤ 2 ^ (k - 3) from hq_lt); omega
    obtain ⟨a, ha_lt, hja⟩ : ∃ a : ℕ, a < 6 ∧ j = (5 ^ a) % 56 := by
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, by decide, by decide⟩, ⟨1, by decide, by decide⟩, ⟨4, by decide, by decide⟩,
        ⟨3, by decide, by decide⟩, ⟨2, by decide, by decide⟩, ⟨5, by decide, by decide⟩]
    have hf_mod56 : 56 * q + j ≡ 5 ^ a [MOD 56] := by
      change (56 * q + j) % 56 = (5 ^ a) % 56
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : j < 56), hja]
    let y : ℕ := 5 ^ (6 - a) * (56 * q + j)
    have hy_mod56 : y ≡ 1 [MOD 56] := (hf_mod56.mul_left (5 ^ (6 - a))).trans <| by
      rw [← pow_add, show 6 - a + a = 6 by omega]; decide
    obtain ⟨t, ht⟩ := exists_even_pow_five_modEq_two_pow (k - 3) (hy_mod56.of_dvd ⟨7, by decide⟩)
    rw [show k - 3 + 3 = k by omega] at ht
    rcases five_pow_two_pow_succ (k - 3) with ⟨u, _, hu_eq⟩
    rw [show k - 3 + 1 = k - 2 by omega, show k - 3 + 3 = k by omega] at hu_eq
    have h5_ord2 : 5 ^ (2 ^ (k - 2)) ≡ 1 [MOD 2 ^ k] := by
      change (5 ^ (2 ^ (k - 2))) % 2 ^ k = 1 % 2 ^ k; rw [hu_eq, Nat.add_mul_mod_self_right]
    have hpow2_mod3 : 2 ^ (k - 1) % 3 = 1 ∨ 2 ^ (k - 1) % 3 = 2 := by
      have : 2 ^ (k - 1) % 3 ≠ 0 := fun h0 ↦ by
        have := (by decide : Nat.Prime 3).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0); omega
      omega
    obtain ⟨m, hm1, hm3⟩ : ∃ m : ℕ, 1 ≤ m ∧ (t + m * 2 ^ (k - 1)) % 3 = 0 := by
      rcases hpow2_mod3 with h1 | h2
      exacts [⟨3 - t % 3, by omega, by rw [Nat.add_mod, Nat.mul_mod, h1]; omega⟩,
        ⟨2 * (3 - t % 3), by omega, by rw [Nat.add_mod, Nat.mul_mod, h2]; omega⟩]
    let T : ℕ := t + m * 2 ^ (k - 1)
    have hT_ge : 4 ≤ T := by
      have h4 : 2 ^ 2 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hm_pow := Nat.le_mul_of_pos_left (2 ^ (k - 1)) hm1; dsimp only [T]; omega
    have hy_2k : y ≡ 5 ^ (2 * T) [MOD 2 ^ k] := by
      have h2T : 2 * T = 2 * t + 2 ^ (k - 2) * (4 * m) := by
        dsimp only [T]; nth_rw 1 [show k - 1 = (k - 2) + 1 by omega]; rw [pow_succ]; ring
      rw [h2T, Nat.pow_add 5 (2 * t) _, Nat.pow_mul 5 (2 ^ (k - 2)) (4 * m)]
      have hmul := (h5_ord2.pow (4 * m)).mul_left (5 ^ (2 * t))
      rw [one_pow, mul_one] at hmul; exact ht.trans hmul.symm
    have hy_7 : y ≡ 5 ^ (2 * T) [MOD 7] := by
      have hpow7 : 5 ^ (2 * T) ≡ 1 [MOD 7] := by
        rw [show T = 3 * (T / 3) by omega, show 2 * (3 * (T / 3)) = 6 * (T / 3) by ring, pow_mul]
        simpa using (by decide : 5 ^ 6 ≡ 1 [MOD 7]).pow (T / 3)
      exact (hy_mod56.of_dvd ⟨8, by decide⟩).trans hpow7.symm
    have hy_mod : y ≡ 5 ^ (2 * T) [MOD 7 * 2 ^ k] :=
      (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 7 2).pow_right k)).mp
        ⟨hy_7, hy_2k⟩
    let r : ℕ := 2 * T - (6 - a)
    rw [show 2 * T = (6 - a) + r by dsimp only [r]; omega, pow_add] at hy_mod
    have hcop5 : Nat.Coprime (7 * 2 ^ k) (5 ^ (6 - a)) :=
      (((by decide : Nat.Coprime 5 7).mul_right
        ((by decide : Nat.Coprime 5 2).pow_right k)).pow_left (6 - a)).symm
    exact ⟨by omega, hf2, r, by dsimp only [r]; omega, hy_mod.cancel_left_of_coprime hcop5⟩

/-- Every $s \in [0, 1]$ lies within $\frac{20}{7 \cdot 2^k}$ of some $\frac{f}{7 \cdot 2^k}$
with $f \in S_k$ ($k \ge 3$). -/
theorem exists_mem_fivePowersMod_abs_sub_div_le {k : ℕ} (hk : 3 ≤ k) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ f ∈ fivePowersMod k, |s - (f : ℝ) / (7 * 2 ^ k : ℝ)| ≤ 20 / (7 * 2 ^ k : ℝ) := by
  let M : ℕ := 2 ^ (k - 3); have hM_pos : 1 ≤ M := Nat.one_le_pow _ 2 (by decide)
  have hk_pow : (7 * 2 ^ k : ℝ) = 56 * (M : ℝ) := by
    exact_mod_cast (show 7 * 2 ^ k = 56 * M by
      dsimp only [M]; nth_rw 1 [show k = (k - 3) + 3 by omega]; rw [pow_add]; ring)
  set x : ℝ := s * (7 * 2 ^ k : ℝ)
  have hx_top : x ≤ 56 * (M : ℝ) := by
    rw [← hk_pow]; simpa using mul_le_mul_of_nonneg_right hs.2 (by positivity)
  have hmem_of (q j : ℕ) (hq : q < M) (hj : j ∈ ({1, 5, 9, 13, 25, 45} : Set ℕ)) :
      56 * q + j ∈ fivePowersMod k := by rw [fivePowersMod_eq hk]; exact ⟨q, hq, j, hj, rfl⟩
  suffices ∃ f ∈ fivePowersMod k, |x - (f : ℝ)| ≤ 20 by
    rcases this with ⟨f, hf, hdist⟩; have hpos : (0 : ℝ) < (7 * 2 ^ k : ℝ) := by positivity
    refine ⟨f, hf, ?_⟩; rw [show s - (f : ℝ) / (7 * 2 ^ k : ℝ) = (x - (f : ℝ)) / (7 * 2 ^ k : ℝ) by
      dsimp only [x]; field_simp [hpos.ne'], abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right hdist hpos.le
  have htop_cast : ((56 * (M - 1) + 45 : ℕ) : ℝ) = 56 * (M : ℝ) - 11 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hM_pos]; push_cast; ring
  by_cases hhi : ((56 * (M - 1) + 45 : ℕ) : ℝ) ≤ x
  · refine ⟨56 * (M - 1) + 45, hmem_of (M - 1) 45 (by omega) (by simp), ?_⟩
    rw [htop_cast, abs_le]; rw [htop_cast] at hhi; constructor <;> linarith
  · push Not at hhi
    by_cases hlo : x ≤ 1
    · have hx0 : 0 ≤ x := mul_nonneg hs.1 (by positivity)
      exact ⟨1, hmem_of 0 1 hM_pos (by simp),
        by rw [Nat.cast_one, abs_le]; constructor <;> linarith⟩
    · push Not at hlo
      let n : ℕ := ⌊x⌋.toNat; have hfl_pos : 1 ≤ ⌊x⌋ := Int.le_floor.mpr (by norm_num; linarith)
      have hn_cast : (n : ℝ) = (⌊x⌋ : ℝ) := mod_cast Int.toNat_of_nonneg (by omega)
      have hn_le_x : (n : ℝ) ≤ x := hn_cast ▸ Int.floor_le x
      have hx_lt_n1 : x < (n : ℝ) + 1 := hn_cast ▸ Int.lt_floor_add_one x
      have hn_ub : n < 56 * (M - 1) + 45 :=
        Nat.cast_lt.mp (by linarith : (n : ℝ) < ((56 * (M - 1) + 45 : ℕ) : ℝ))
      let q : ℕ := n / 56; let r : ℕ := n % 56
      have hnq : n = 56 * q + r := (Nat.div_add_mod n 56).symm
      have hr_lt : r < 56 := Nat.mod_lt n (by decide)
      by_cases hr0 : r = 0
      · refine ⟨56 * (q - 1) + 45, hmem_of (q - 1) 45 (by omega) (by simp), ?_⟩
        have hreal : ((56 * (q - 1) + 45 : ℕ) : ℝ) + 11 = (n : ℝ) :=
          mod_cast (show 56 * (q - 1) + 45 + 11 = n by omega)
        rw [abs_le]; constructor <;> linarith
      · obtain ⟨j, hj_mem, hj_le_r, hr_le_j19⟩ :
            ∃ j ∈ ({1, 5, 9, 13, 25, 45} : Set ℕ), j ≤ r ∧ r ≤ j + 19 := by
          let j0 : ℕ := if r < 5 then 1 else if r < 9 then 5 else if r < 13 then 9
            else if r < 25 then 13 else if r < 45 then 25 else 45
          refine ⟨j0, ?_, ?_, ?_⟩ <;> dsimp only [j0] <;> split_ifs <;> simp_all <;> omega
        refine ⟨56 * q + j, hmem_of q j (by omega) hj_mem, ?_⟩
        have hf_le_n : ((56 * q + j : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
        have hn_le_f19 : (n : ℝ) ≤ ((56 * q + j : ℕ) : ℝ) + 19 := by
          simpa only [Nat.cast_add, Nat.cast_ofNat] using
            (Nat.cast_le.mpr (by omega : n ≤ (56 * q + j) + 19) :
              ((n : ℕ) : ℝ) ≤ (((56 * q + j) + 19 : ℕ) : ℝ))
        rw [abs_le]; constructor <;> linarith

/-! ### 5. Density of auxiliary lattice shapes in `SL(2, ℝ) / SL(2, ℤ)` -/

private lemma exists_pos_periods_mod_seven_two_pow (k : ℕ) :
    ∃ s₁ s₂ : ℕ, 0 < s₁ ∧ 0 < s₂ ∧ 3 ^ s₁ ≡ 1 [MOD 7 * 2 ^ k] ∧ 5 ^ s₂ ≡ 1 [MOD 7 * 2 ^ k] := by
  let M : ℕ := 7 * 2 ^ k; have : NeZero M := ⟨by positivity⟩
  have hpow (a : ℕ) (ha7 : Nat.Coprime a 7) (ha2 : Nat.Coprime a 2) :
      ∃ s : ℕ, 0 < s ∧ a ^ s ≡ 1 [MOD M] := by
    let u : (ZMod M)ˣ := ZMod.unitOfCoprime a (ha7.mul_right (ha2.pow_right k))
    have h1 := congrArg ((↑) : (ZMod M)ˣ → ZMod M) (pow_orderOf_eq_one u)
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h1
    exact ⟨orderOf u, orderOf_pos u,
      (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact h1)⟩
  rcases hpow 3 (by decide) (by decide) with ⟨s₁, hs₁, h3⟩
  rcases hpow 5 (by decide) (by decide) with ⟨s₂, hs₂, h5⟩
  exact ⟨s₁, s₂, hs₁, hs₂, h3, h5⟩
private lemma hyperplaneLattice235_shift {c d r s₁ s₂ : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hs₁ : 3 ^ s₁ ≡ 1 [MOD 7 * 2 ^ (c - 4)]) (hs₂ : 5 ^ s₂ ≡ 1 [MOD 7 * 2 ^ (c - 4)]) (p q : ℕ) :
    hyperplaneLattice235 c (d + s₁ * p) (r + s₂ * q) = hyperplaneLattice235 c d r := by
  have h3 : ((3 : ℤ) ^ (d + s₁ * p - 2)) ≡ (3 : ℤ) ^ (d - 2) [ZMOD (7 * 2 ^ (c - 4) : ℤ)] := by
    rw [show d + s₁ * p - 2 = (d - 2) + s₁ * p by omega, pow_add, pow_mul]
    simpa using ((Int.natCast_modEq_iff.mpr hs₁).pow p).mul_left ((3 : ℤ) ^ (d - 2))
  have h5 : ((5 : ℤ) ^ (r + s₂ * q - 1)) ≡ (5 : ℤ) ^ (r - 1) [ZMOD (7 * 2 ^ (c - 4) : ℤ)] := by
    rw [show r + s₂ * q - 1 = (r - 1) + s₂ * q by omega, pow_add, pow_mul]
    simpa using ((Int.natCast_modEq_iff.mpr hs₂).pow q).mul_left ((5 : ℤ) ^ (r - 1))
  ext w; simp only [mem_hyperplaneLattice235_iff]
  exact exists_congr fun v ↦ and_congr_left fun _ ↦
    ((h3.mul_right (v 0)).sub (h5.mul_right (v 1))).dvd_iff
private lemma gl2PosToSL2_diagGL2_eq_dilation (u v : ℝ) :
    gl2PosToSL2 (diagGL2 (Real.exp u) (Real.exp v) (Real.exp_pos u).ne' (Real.exp_pos v).ne')
      (det_diagGL2_pos (Real.exp_pos u) (Real.exp_pos v)) =
      Matrix.SpecialLinearGroup.dilation (u - v) := by
  have hsqrt : Real.sqrt (Real.exp u * Real.exp v) = Real.exp ((u + v) / 2) :=
    calc Real.sqrt (Real.exp u * Real.exp v) = Real.sqrt (Real.exp (u + v)) := by
          rw [← Real.exp_add]
      _ = Real.sqrt (Real.exp ((u + v) / 2) ^ 2) := by rw [sq, ← Real.exp_add, add_halves]
      _ = Real.exp ((u + v) / 2) := Real.sqrt_sq (Real.exp_pos _).le
  ext i j; rw [gl2PosToSL2_apply, det_diagGL2_val, hsqrt, coe_diagGL2, ← Real.exp_neg]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, ← Real.exp_add]; congr 1; ring
  · simp [Matrix.SpecialLinearGroup.coe_dilation]
  · simp [Matrix.SpecialLinearGroup.coe_dilation]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply,
      ← Real.exp_add]; congr 1; ring
private lemma continuous_dilation : Continuous Matrix.SpecialLinearGroup.dilation := by
  refine (IsInducing.subtypeVal
      (t := {A : Matrix (Fin 2) (Fin 2) ℝ | A.det = 1})).continuous_iff.mpr
    (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
  change Continuous fun a : ℝ ↦
    (Matrix.SpecialLinearGroup.dilation a : Matrix (Fin 2) (Fin 2) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop
/-- **Diagonal invariance step**: for $c_0 \in \mathbb{N}$, $d_0 \ge 2$, $r_0 \ge 1$, the closure
of $\{[\Lambda_{c,d,r}] \mid c \ge c_0,\; d \ge d_0,\; r \ge r_0\}$ is dilation-invariant. -/
theorem dilation_smul_auxLatticeShape235_mem_closure {c₀ d₀ r₀ : ℕ} (hd₀ : 2 ≤ d₀) (hr₀ : 1 ≤ r₀)
    (t : ℝ) {c d r : ℕ} (hc : c₀ ≤ c) (hd : d₀ ≤ d) (hr : r₀ ≤ r) :
    Matrix.SpecialLinearGroup.dilation t • auxLatticeShape235 c d r ∈ closure
      {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
        ∃ c' d' r' : ℕ, c₀ ≤ c' ∧ d₀ ≤ d' ∧ r₀ ≤ r' ∧ auxLatticeShape235 c' d' r' = x} := by
  obtain ⟨s₁, s₂, hs₁_pos, hs₂_pos, hs₁_mod, hs₂_mod⟩ :=
    exists_pos_periods_mod_seven_two_pow (c - 4)
  let α : ℝ := (s₁ : ℝ) * Real.log 3; let β : ℝ := (s₂ : ℝ) * Real.log 5
  have hα : 0 < α := mul_pos (Nat.cast_pos.mpr hs₁_pos) (Real.log_pos (by norm_num))
  have hβ : 0 < β := mul_pos (Nat.cast_pos.mpr hs₂_pos) (Real.log_pos (by norm_num))
  have hirr : Irrational (α / β) := irrational_mul_log_three_div_mul_log_five hs₁_pos hs₂_pos
  have hexists : ∀ n : ℕ, ∃ p q : ℕ, |(p : ℝ) * α - (q : ℝ) * β - t| < 1 / ((n : ℝ) + 1) :=
    fun n ↦ by
      obtain ⟨p, q, -, -, hpq⟩ := exists_nat_ge_abs_sub_lt_of_irrational_div hα hβ hirr t
        (1 / ((n : ℝ) + 1)) (by positivity) 1
      exact ⟨p, q, hpq⟩
  choose p q hpq using hexists; let τ : ℕ → ℝ := fun n ↦ (p n : ℝ) * α - (q n : ℝ) * β
  have hshape_n : ∀ n : ℕ, auxLatticeShape235 c (d + s₁ * p n) (r + s₂ * q n) =
      Matrix.SpecialLinearGroup.dilation (τ n) • auxLatticeShape235 c d r := fun n ↦ by
    have hhyp := hyperplaneLattice235_shift (le_trans hd₀ hd) (le_trans hr₀ hr)
      hs₁_mod hs₂_mod (p n) (q n)
    let u : ℝ := (p n : ℝ) * α; let v : ℝ := (q n : ℝ) * β
    have hexp_u : Real.exp u = (3 : ℝ) ^ (s₁ * p n) := by
      dsimp only [u, α]; rw [show (p n : ℝ) * ((s₁ : ℝ) * Real.log 3) =
        ((s₁ * p n : ℕ) : ℝ) * Real.log 3 by push_cast; ring, ← Real.log_pow,
        Real.exp_log (by positivity)]
    have hexp_v : Real.exp v = (5 : ℝ) ^ (s₂ * q n) := by
      dsimp only [v, β]; rw [show (q n : ℝ) * ((s₂ : ℝ) * Real.log 5) =
        ((s₂ * q n : ℕ) : ℝ) * Real.log 5 by push_cast; ring, ← Real.log_pow,
        Real.exp_log (by positivity)]
    let D_shift : GL (Fin 2) ℝ :=
      diagGL2 (Real.exp u) (Real.exp v) (Real.exp_pos u).ne' (Real.exp_pos v).ne'
    have hmap : auxLattice235 c (d + s₁ * p n) (r + s₂ * q n) =
        mapPlanarLattice D_shift (auxLattice235 c d r) := by
      rw [auxLattice235_def, auxLattice235_def, hhyp]; ext w; simp only [mem_mapPlanarLattice_iff]
      have hd_add : d + s₁ * p n - 2 = (d - 2) + s₁ * p n := by omega
      have hr_add : r + s₂ * q n - 1 = (r - 1) + s₂ * q n := by omega
      refine ⟨fun ⟨w₀, hw₀, hw⟩ ↦ ⟨_, ⟨w₀, hw₀, rfl⟩, ?_⟩,
        fun ⟨_, ⟨w₀, hw₀, rfl⟩, hw⟩ ↦ ⟨w₀, hw₀, ?_⟩⟩ <;> subst hw <;> ext i <;> fin_cases i <;>
        simp [D_shift, coe_diagGL2, Matrix.mulVec_diagonal, hexp_u, hexp_v,
          hd_add, hr_add, pow_add] <;> ring
    rw [auxLatticeShape235_def, planarLatticeShape_congr hmap,
      planarLatticeShape_mapPlanarLattice D_shift
        (det_diagGL2_pos (Real.exp_pos u) (Real.exp_pos v)),
      gl2PosToSL2_diagGL2_eq_dilation u v, ← auxLatticeShape235_def]
  have hτ_tendsto : Tendsto τ atTop (𝓝 t) := tendsto_sub_nhds_zero_iff.mp <| squeeze_zero_norm
    (fun n ↦ by simpa only [Real.norm_eq_abs] using (hpq n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont : Continuous fun a : ℝ ↦
      Matrix.SpecialLinearGroup.dilation a • auxLatticeShape235 c d r :=
    continuous_dilation.smul continuous_const
  exact isClosed_closure.mem_of_tendsto
    (((hcont.tendsto t).comp hτ_tendsto).congr fun n ↦ (hshape_n n).symm) <|
    Eventually.of_forall fun n ↦ subset_closure ⟨c, d + s₁ * p n, r + s₂ * q n, hc,
      le_trans hd (Nat.le_add_right _ _), le_trans hr (Nat.le_add_right _ _), rfl⟩

private lemma auxLatticeShape235_eq_upper_triangular_mod {k f d' r' : ℕ}
    (h3 : 3 ^ (d' - 2) ≡ 1 [MOD 7 * 2 ^ k]) (h5 : 5 ^ (r' - 1) ≡ f [MOD 7 * 2 ^ k]) :
    ∃ G : GL (Fin 2) ℝ, 0 < G.det.val ∧
      (G : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![1, (f : ℝ) / (7 * 2 ^ k : ℝ)],
        ![0, (5 : ℝ) ^ (r' - 1) / ((7 * 2 ^ k : ℝ) * (3 : ℝ) ^ (d' - 2))]] ∧
      auxLatticeShape235 (k + 4) d' r' = QuotientGroup.mk (gl2ToSL2 G) := by
  let MR : ℝ := (7 * 2 ^ k : ℝ); have hMR_pos : 0 < MR := by positivity
  let lamR : ℝ := (5 : ℝ) ^ (r' - 1) / (MR * (3 : ℝ) ^ (d' - 2))
  have hlam_pos : 0 < lamR := by positivity
  let G : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of ![![1, (f : ℝ) / MR], ![0, lamR]])
    (by rw [Matrix.det_fin_two_of]; simp [hlam_pos.ne'])
  have hG_det : 0 < G.det.val := by
    change 0 < (Matrix.of ![![1, (f : ℝ) / MR], ![0, lamR]]).det
    rw [Matrix.det_fin_two_of]; simpa using hlam_pos
  let c : ℝ := MR * (3 : ℝ) ^ (d' - 2); have hc_pos : 0 < c := by positivity
  let H : GL (Fin 2) ℝ := Units.mk0 c hc_pos.ne' • G
  have hlat : auxLattice235 (k + 4) d' r' = gl2Lattice H := by
    have h3z : ((3 : ℤ) ^ (d' - 2)) ≡ 1 [ZMOD (7 * 2 ^ k : ℤ)] := by
      simpa using Int.natCast_modEq_iff.mpr h3
    have h5z : ((5 : ℤ) ^ (r' - 1)) ≡ (f : ℤ) [ZMOD (7 * 2 ^ k : ℤ)] := by
      simpa using Int.natCast_modEq_iff.mpr h5
    have hcong (a b : ℤ) : (3 : ℤ) ^ (d' - 2) * a - (5 : ℤ) ^ (r' - 1) * b ≡
        a - (f : ℤ) * b [ZMOD (7 * 2 ^ k : ℤ)] := by
      simpa using (h3z.mul_right a).sub (h5z.mul_right b)
    ext w; rw [auxLattice235_def, mem_mapPlanarLattice_iff, mem_gl2Lattice_iff]
    have hH_coe : (H : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![MR * (3 : ℝ) ^ (d' - 2), (f : ℝ) * (3 : ℝ) ^ (d' - 2)],
          ![0, (5 : ℝ) ^ (r' - 1)]] := by
      ext i j; change (c • (G : Matrix (Fin 2) (Fin 2) ℝ)) i j = _
      fin_cases i <;> fin_cases j <;> simp [G, c, lamR] <;> field_simp [hMR_pos.ne', hc_pos.ne']
    rw [hH_coe]; constructor
    · rintro ⟨u₀, hu₀, rfl⟩; rcases mem_hyperplaneLattice235_iff.mp hu₀ with ⟨yz, hdvd, rfl⟩
      rw [show k + 4 - 4 = k by omega] at hdvd
      rcases (hcong (yz 0) (yz 1)).dvd_iff.mp hdvd with ⟨q, hq⟩
      have hy0 : yz 0 = (7 * 2 ^ k : ℤ) * q + (f : ℤ) * yz 1 := by linarith
      refine ⟨![q, yz 1], ?_⟩; ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, coe_diagGL2,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
          intPlaneCast_apply, hy0, MR]; push_cast; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coe_diagGL2]
    · rintro ⟨qz, rfl⟩
      let y : ℤ := (7 * 2 ^ k : ℤ) * qz 0 + (f : ℤ) * qz 1; let z : ℤ := qz 1
      have hdvd : (7 * 2 ^ (k + 4 - 4) : ℤ) ∣ (3 : ℤ) ^ (d' - 2) * y - (5 : ℤ) ^ (r' - 1) * z := by
        rw [show k + 4 - 4 = k by omega]
        exact (hcong y z).symm.dvd_iff.mp ⟨qz 0, by dsimp only [y, z]; ring⟩
      refine ⟨intPlaneCast ![y, z], mem_hyperplaneLattice235_iff.mpr ⟨![y, z], hdvd, rfl⟩, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, coe_diagGL2, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.diagonal_apply_eq,
          Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1), intPlaneCast_apply,
          Matrix.cons_val_zero, Matrix.of_apply, Matrix.cons_val_one, y, MR]; push_cast; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coe_diagGL2, z]
  refine ⟨G, hG_det, rfl, ?_⟩
  rw [auxLatticeShape235_def, planarLatticeShape_congr hlat, planarLatticeShape_gl2Lattice,
    show H = Units.mk0 c hc_pos.ne' • G from rfl, gl2ToModularLattice_pos_smul hc_pos,
    gl2ToModularLattice_def]

private lemma sl2UpperHorocycle_fivePowersMod_mem_closure {c₀ d₀ r₀ k f : ℕ}
    (hck : c₀ ≤ k + 4) (hf : f ∈ fivePowersMod k) :
    (QuotientGroup.mk (sl2UpperHorocycle ((f : ℝ) / (7 * 2 ^ k : ℝ))) :
      SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) ∈
      closure {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
        ∃ c d r : ℕ, c₀ ≤ c ∧ d₀ ≤ d ∧ r₀ ≤ r ∧ auxLatticeShape235 c d r = x} := by
  rcases (mem_fivePowersMod_iff.mp hf).2.2 with ⟨rf, _, hrf_mod⟩
  obtain ⟨s₁, s₂, hs₁_pos, hs₂_pos, hs₁_mod, hs₂_mod⟩ := exists_pos_periods_mod_seven_two_pow k
  let MR : ℝ := (7 * 2 ^ k : ℝ); have hMR_pos : 0 < MR := by positivity
  let α : ℝ := (s₂ : ℝ) * Real.log 5; let β : ℝ := (s₁ : ℝ) * Real.log 3
  have hα : 0 < α := mul_pos (Nat.cast_pos.mpr hs₂_pos) (Real.log_pos (by norm_num))
  have hβ : 0 < β := mul_pos (Nat.cast_pos.mpr hs₁_pos) (Real.log_pos (by norm_num))
  have hirr : Irrational (α / β) := by
    simpa [inv_div] using (irrational_mul_log_three_div_mul_log_five hs₁_pos hs₂_pos).inv
  let θ : ℝ := Real.log MR - (rf : ℝ) * Real.log 5; let B₀ : ℕ := max d₀ r₀ + 1
  have hexists : ∀ n : ℕ, ∃ q p : ℕ, B₀ ≤ q ∧ B₀ ≤ p ∧
      |(q : ℝ) * α - (p : ℝ) * β - θ| < 1 / ((n : ℝ) + 1) := fun n ↦
    exists_nat_ge_abs_sub_lt_of_irrational_div hα hβ hirr θ (1 / ((n : ℝ) + 1)) (by positivity) B₀
  choose q p hqB hpB hqp using hexists
  let dSeq : ℕ → ℕ := fun n ↦ 2 + s₁ * p n; let rSeq : ℕ → ℕ := fun n ↦ 1 + rf + s₂ * q n
  let err : ℕ → ℝ := fun n ↦ (q n : ℝ) * α - (p n : ℝ) * β - θ
  let lamSeq : ℕ → ℝ := fun n ↦ (5 : ℝ) ^ (rSeq n - 1) / (MR * (3 : ℝ) ^ (dSeq n - 2))
  have hlam_eq_exp : ∀ n : ℕ, lamSeq n = Real.exp (err n) := fun n ↦ by
    have h5 : (5 : ℝ) ^ (rSeq n - 1) = Real.exp ((rf : ℝ) * Real.log 5 + (q n : ℝ) * α) := by
      dsimp only [rSeq, α]; rw [show 1 + rf + s₂ * q n - 1 = rf + s₂ * q n by omega,
        show (rf : ℝ) * Real.log 5 + (q n : ℝ) * ((s₂ : ℝ) * Real.log 5) =
          ((rf + s₂ * q n : ℕ) : ℝ) * Real.log 5 by push_cast; ring,
        ← Real.log_pow, Real.exp_log (by positivity)]
    have h3 : MR * (3 : ℝ) ^ (dSeq n - 2) = Real.exp (Real.log MR + (p n : ℝ) * β) := by
      dsimp only [dSeq, β]; rw [show 2 + s₁ * p n - 2 = s₁ * p n by omega, Real.exp_add,
        Real.exp_log hMR_pos, show (p n : ℝ) * ((s₁ : ℝ) * Real.log 3) =
          ((s₁ * p n : ℕ) : ℝ) * Real.log 3 by push_cast; ring,
        ← Real.log_pow, Real.exp_log (by positivity)]
    dsimp only [lamSeq, err, θ]; rw [h5, h3, ← Real.exp_sub]; congr 1; ring
  have herr_zero : Tendsto err atTop (𝓝 0) := squeeze_zero_norm
    (fun n ↦ by simpa only [Real.norm_eq_abs] using (hqp n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlam_one : Tendsto lamSeq atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp herr_zero; rw [Real.exp_zero] at h
    exact h.congr fun n ↦ (hlam_eq_exp n).symm
  have hinv_sqrt_one : Tendsto (fun n : ℕ ↦ (Real.sqrt (lamSeq n))⁻¹) atTop (𝓝 1) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (lamSeq n)) atTop (𝓝 (Real.sqrt 1)) :=
      ((Real.continuous_sqrt.tendsto 1).comp hlam_one).congr fun _ ↦ rfl
    rw [Real.sqrt_one] at hsq; simpa using hsq.inv₀ one_ne_zero
  have hstep_n : ∀ n : ℕ, ∃ S_n : SL(2, ℝ),
      auxLatticeShape235 (k + 4) (dSeq n) (rSeq n) = QuotientGroup.mk S_n ∧
      (S_n : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![(Real.sqrt (lamSeq n))⁻¹,
        (Real.sqrt (lamSeq n))⁻¹ * ((f : ℝ) / MR)], ![0, (Real.sqrt (lamSeq n))⁻¹ * lamSeq n]] :=
    fun n ↦ by
      have h3_n : 3 ^ (dSeq n - 2) ≡ 1 [MOD 7 * 2 ^ k] := by
        dsimp only [dSeq]; rw [show 2 + s₁ * p n - 2 = s₁ * p n by omega, pow_mul]
        simpa using hs₁_mod.pow (p n)
      have h5_n : 5 ^ (rSeq n - 1) ≡ f [MOD 7 * 2 ^ k] := by
        dsimp only [rSeq]
        rw [show 1 + rf + s₂ * q n - 1 = rf + s₂ * q n by omega, pow_add, pow_mul]
        simpa using hrf_mod.symm.mul (hs₂_mod.pow (q n))
      obtain ⟨G, hG_pos, hG_coe, hshape⟩ := auxLatticeShape235_eq_upper_triangular_mod h3_n h5_n
      have hG_det_eq : G.det.val = lamSeq n := by
        rw [GeneralLinearGroup.val_det_apply, hG_coe, Matrix.det_fin_two_of]; simp [lamSeq, MR]
      refine ⟨gl2ToSL2 G, hshape, ?_⟩
      rw [gl2ToSL2_of_det_pos hG_pos]; ext i j; rw [gl2PosToSL2_apply, hG_det_eq, hG_coe]
      fin_cases i <;> fin_cases j <;> simp [lamSeq, MR]
  choose S_n hS_shape hS_coe using hstep_n
  have hS_tendsto : Tendsto S_n atTop (𝓝 (sl2UpperHorocycle ((f : ℝ) / MR))) := by
    have hentry (i j : Fin 2) (n : ℕ) :=
      (congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A i j) (hS_coe n)).symm
    rw [Matrix.SpecialLinearGroup.tendsto_iff_tendsto_apply]
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · simp only [sl2UpperHorocycle_apply, ↓reduceIte]
      exact hinv_sqrt_one.congr fun n ↦ by simpa using hentry 0 0 n
    · simp only [sl2UpperHorocycle_apply, Fin.isValue, zero_ne_one, ↓reduceIte, and_self]
      have h01 := hinv_sqrt_one.mul_const ((f : ℝ) / MR); rw [one_mul] at h01
      exact h01.congr fun n ↦ by simpa using hentry 0 1 n
    · simp only [sl2UpperHorocycle_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact tendsto_const_nhds.congr fun n ↦ by simpa using hentry 1 0 n
    · simp only [sl2UpperHorocycle_apply, ↓reduceIte]
      have h11 := hinv_sqrt_one.mul hlam_one; rw [one_mul] at h11
      exact h11.congr fun n ↦ by simpa using hentry 1 1 n
  have hcoset_tendsto : Tendsto (fun n : ℕ ↦ auxLatticeShape235 (k + 4) (dSeq n) (rSeq n)) atTop
      (𝓝 (QuotientGroup.mk (sl2UpperHorocycle ((f : ℝ) / (7 * 2 ^ k : ℝ))))) :=
    (((QuotientGroup.continuous_mk.tendsto _).comp hS_tendsto).congr fun n ↦ (hS_shape n).symm)
  refine isClosed_closure.mem_of_tendsto hcoset_tendsto <| Eventually.of_forall fun n ↦ ?_
  have hd_ge : d₀ ≤ dSeq n := by
    have := le_trans (le_trans (le_max_left d₀ r₀) (Nat.le_succ _)) (hpB n)
    have := Nat.le_mul_of_pos_left (p n) hs₁_pos; dsimp only [dSeq]; omega
  have hr_ge : r₀ ≤ rSeq n := by
    have := le_trans (le_trans (le_max_right d₀ r₀) (Nat.le_succ _)) (hqB n)
    have := Nat.le_mul_of_pos_left (q n) hs₂_pos; dsimp only [rSeq]; omega
  exact subset_closure ⟨k + 4, dSeq n, rSeq n, hck, hd_ge, hr_ge, rfl⟩

/-- **Horospherical step**: for any $c_0, d_0, r_0 \in \mathbb{N}$ and $s \in [0, 1]$,
`QuotientGroup.mk (sl2UpperHorocycle s)` lies in the closure of
$\{[\Lambda_{c,d,r}] \mid c \ge c_0,\; d \ge d_0,\; r \ge r_0\}$. -/
theorem sl2UpperHorocycle_mem_closure_auxLatticeShape235 (c₀ d₀ r₀ : ℕ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    QuotientGroup.mk (sl2UpperHorocycle s) ∈ closure {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ c d r : ℕ, c₀ ≤ c ∧ d₀ ≤ d ∧ r₀ ≤ r ∧ auxLatticeShape235 c d r = x} := by
  let K₀ : ℕ := max 3 c₀
  have happrox : ∀ m : ℕ, ∃ f ∈ fivePowersMod (m + K₀),
      |s - (f : ℝ) / (7 * 2 ^ (m + K₀) : ℝ)| ≤ 20 / (7 * 2 ^ (m + K₀) : ℝ) := fun m ↦
    exists_mem_fivePowersMod_abs_sub_div_le (le_trans (le_max_left 3 c₀) (Nat.le_add_left _ _)) hs
  choose f hf_mem hf_dist using happrox
  have hbound_zero : Tendsto (fun m : ℕ ↦ 20 / (7 * 2 ^ (m + K₀) : ℝ)) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun m : ℕ ↦ (20 : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul 20
    refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) hgeom
    rw [show (20 : ℝ) * (1 / 2 : ℝ) ^ m = 20 / (2 : ℝ) ^ m by rw [one_div, inv_pow]; ring]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m K₀))
      (Nat.le_mul_of_pos_left (2 ^ (m + K₀)) (by decide))
  have hrat_tendsto : Tendsto (fun m : ℕ ↦ (f m : ℝ) / (7 * 2 ^ (m + K₀) : ℝ)) atTop (𝓝 s) :=
    tendsto_sub_nhds_zero_iff.mp <| squeeze_zero_norm
      (fun m ↦ by rw [Real.norm_eq_abs, abs_sub_comm]; exact hf_dist m) hbound_zero
  have hcont_horo : Continuous fun u : ℝ ↦
      (QuotientGroup.mk (sl2UpperHorocycle u) : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2) :=
    QuotientGroup.continuous_mk.comp continuous_sl2UpperHorocycle
  exact isClosed_closure.mem_of_tendsto ((hcont_horo.tendsto s).comp hrat_tendsto) <|
    Eventually.of_forall fun m ↦
      sl2UpperHorocycle_fivePowersMod_mem_closure (by have := le_max_right 3 c₀; omega)
        (hf_mem m)

/-- For any $c_0, d_0, r_0 \in \mathbb{N}$, $\{[\Lambda_{c,d,r}] \mid c \ge c_0,\; d \ge d_0,\;
r \ge r_0\}$ is dense in $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem dense_auxLatticeShape235_of_ge (c₀ d₀ r₀ : ℕ) :
    Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ c d r : ℕ, c₀ ≤ c ∧ d₀ ≤ d ∧ r₀ ≤ r ∧ auxLatticeShape235 c d r = x} := by
  let c₁ : ℕ := max 4 c₀; let d₁ : ℕ := max 2 d₀; let r₁ : ℕ := max 1 r₀
  have hS₁ : Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ c d r : ℕ, c₁ ≤ c ∧ d₁ ≤ d ∧ r₁ ≤ r ∧ auxLatticeShape235 c d r = x} :=
    dense_of_dilation_smul_mem_closure_of_unitInterval_horocycle
      (fun t _ _ ⟨c, d, r, hc, hd, hr, hx⟩ ↦ hx ▸ dilation_smul_auxLatticeShape235_mem_closure
        (le_max_left 2 d₀) (le_max_left 1 r₀) t hc hd hr)
      (fun s hs ↦ sl2UpperHorocycle_mem_closure_auxLatticeShape235 c₁ d₁ r₁ hs)
  refine Dense.mono ?_ hS₁
  rintro _ ⟨c, d, r, hc, hd, hr, hx⟩
  exact ⟨c, d, r, le_trans (le_max_right 4 c₀) hc, le_trans (le_max_right 2 d₀) hd,
    le_trans (le_max_right 1 r₀) hr, hx⟩

/-- The family $\{[\Lambda_{c,d,r}] \mid c \ge 4,\; d \ge 2,\; r \ge 2\}$ is dense in
$\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem dense_auxLatticeShape235_ge_four_two_two :
    Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ c d r : ℕ, 4 ≤ c ∧ 2 ≤ d ∧ 2 ≤ r ∧ auxLatticeShape235 c d r = x} :=
  dense_auxLatticeShape235_of_ge 4 2 2

/-- The collection $\{[\Lambda_{c,d,r}] \mid c, d, r \ge 1\}$ of auxiliary lattice shapes is dense
in $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$. -/
theorem dense_auxLatticeShape235 :
    Dense {x : SL(2, ℝ) ⧸ specialLinearIntSubgroup 2 |
      ∃ c d r : ℕ, 1 ≤ c ∧ 1 ≤ d ∧ 1 ≤ r ∧ auxLatticeShape235 c d r = x} :=
  dense_auxLatticeShape235_of_ge 1 1 1

end Papers.arxiv_2502_12754
