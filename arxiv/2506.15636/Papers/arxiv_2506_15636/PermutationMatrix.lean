module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Quantum Error Correction
   Exploiting Degeneracy to Approach the Hashing Bound", arXiv:2506.15636,
   https://arxiv.org/abs/2506.15636, DOI: https://doi.org/10.1109/tit.2026.3747884. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Permutation Matrices, Affine/Circulant Subgroups, and Tanner Bipartite Graphs

Algebraic and graph-theoretic foundations of permutation-matrix-based LDPC codes for
`arXiv:2506.15636`: permutation matrices via `Matrix.permMatrixHom`, inverse-commutativity triples,
affine ($\mathcal{A}_P$) and circulant ($\mathcal{Q}_P$) permutation subgroups over `ZMod P` with
decidable fixed-point criteria, expanded binary parity-check matrices (`expandPermArray`), Tanner
bipartite graphs (`tannerGraph`) with girth at least `4`, and sparse check/variable support
neighborhoods (`rowSupport`, `colSupport`) with biregularity.

## Main declarations

- `permMatrixHom_entry`, `permMatrixHom_one`, `permMatrixHom_mul`, `transpose_permMatrixHom`,
  `permMatrixHom_eq_one_iff`, `permMatrixHom_eq_zero_iff`, `permMatrixHom_injective`,
  `commute_permMatrixHom_iff`, `commute_iff_commute_permMatrixHom_zmod2`, `commute_inv_triple`,
  `commute_permMatrixHom_transpose_triple`
- `affinePerm`, `circulantPerm`, `commute_affinePerm_iff`, `exists_affinePerm_eq_self_iff`,
  `bijective_mul_add_iff_isUnit`, `bijective_mul_add_iff_coprime`, `affinePermSubgroup`,
  `circulantPermSubgroup`, `circulantPermSubgroup_le_affinePermSubgroup`,
  `forall_commute_circulantPermSubgroup`, `exists_not_commute_affinePermSubgroup_five`,
  `example1AffinePerm`, `permMatrixHom_example1AffinePerm`,
  `transpose_permMatrixHom_example1AffinePerm`
- `expandPermArray`, `expandPermArray_mul_transpose_apply`,
  `expandPermArray_mul_transpose_eq_zero_iff`, `card_filter_expandPermArray_row_eq_one`,
  `card_filter_expandPermArray_col_eq_one`
- `tannerGraph`, `isBipartiteWith_tannerGraph`, `isBipartite_tannerGraph`,
  `even_length_of_walk_tannerGraph_closed`, `even_and_four_le_length_of_isCycle_tannerGraph`,
  `four_le_egirth_tannerGraph`, `rowSupport`, `colSupport`,
  `card_rowSupport_of_iff_expandPermArray`, `card_colSupport_of_iff_expandPermArray`,
  `card_rowSupport_and_colSupport_of_iff_expandPermArray`

## Source correspondence

- `arXiv:2506.15636`, Section II:
  - `main.tex:278–320` & `\label{lem:194543_14Jun25}`: `permMatrixHom_entry`,
    `permMatrixHom_eq_one_iff`, `permMatrixHom_mul`, `commute_iff_commute_permMatrixHom_zmod2`,
    `transpose_permMatrixHom`, `commute_inv_triple`, `commute_permMatrixHom_transpose_triple`.
  - `\label{subsec:144040_31May25}` (`main.tex:321–369`): `affinePerm`, `circulantPerm`,
    `exists_affinePerm_eq_self_iff`, `bijective_mul_add_iff_coprime`, `affinePermSubgroup`,
    `circulantPermSubgroup`, `forall_commute_circulantPermSubgroup`,
    `exists_not_commute_affinePermSubgroup_five`, `permMatrixHom_example1AffinePerm`,
    `transpose_permMatrixHom_example1AffinePerm`.
  - `\label{045449_15Feb25}` (`main.tex:371–379`) & Section VI.D:
    `expandPermArray`, `expandPermArray_mul_transpose_apply`,
    `card_filter_expandPermArray_row_eq_one`, `card_filter_expandPermArray_col_eq_one`,
    `tannerGraph`, `four_le_egirth_tannerGraph`, `rowSupport`, `colSupport`,
    `card_rowSupport_and_colSupport_of_iff_expandPermArray`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_15636

open Matrix

/-! ### 1. Permutation Matrices and Inverse-Commutativity -/

section PermMatrixHom
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R]
/-- Entrywise formula for `Matrix.permMatrixHom`: `(i, j)` is `1` when `f j = i` and `0` else. -/
@[scoped grind =] theorem permMatrixHom_entry (f : Equiv.Perm ι) (i j : ι) :
    Matrix.permMatrixHom (R := R) f i j = if f j = i then 1 else 0 := by
  simp only [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def]
  exact if_congr (by rw [Equiv.symm_apply_eq, eq_comm]) rfl rfl
/-- The identity permutation maps to the identity matrix under `Matrix.permMatrixHom`. -/
theorem permMatrixHom_one : Matrix.permMatrixHom (R := R) (1 : Equiv.Perm ι) = 1 :=
  map_one (Matrix.permMatrixHom (R := R))
/-- Composition of permutations corresponds to matrix multiplication under `permMatrixHom`. -/
theorem permMatrixHom_mul (f g : Equiv.Perm ι) : Matrix.permMatrixHom (R := R) (f * g) =
    Matrix.permMatrixHom (R := R) f * Matrix.permMatrixHom (R := R) g :=
  map_mul (Matrix.permMatrixHom (R := R)) f g
/-- Transposing the permutation matrix of `f` yields the permutation matrix of `f⁻¹`. -/
@[scoped grind =] theorem transpose_permMatrixHom (f : Equiv.Perm ι) :
    (Matrix.permMatrixHom (R := R) f)ᵀ = Matrix.permMatrixHom (R := R) f⁻¹ := by
  simp [Matrix.permMatrixHom_apply]
end PermMatrixHom

section PermMatrixHomNontrivial
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R] [Nontrivial R]
/-- Over a nontrivial semiring, `permMatrixHom f i j = 1` holds iff `f j = i`. -/
@[scoped grind =] theorem permMatrixHom_eq_one_iff (f : Equiv.Perm ι) (i j : ι) :
    Matrix.permMatrixHom (R := R) f i j = 1 ↔ f j = i := by
  rw [permMatrixHom_entry]; split_ifs with h <;> simp [h]
/-- Over a nontrivial semiring, `permMatrixHom f i j = 0` holds iff `f j ≠ i`. -/
@[scoped grind =] theorem permMatrixHom_eq_zero_iff (f : Equiv.Perm ι) (i j : ι) :
    Matrix.permMatrixHom (R := R) f i j = 0 ↔ f j ≠ i := by
  rw [permMatrixHom_entry]; split_ifs with h <;> simp [h]
variable (R) in
/-- Over any nontrivial semiring `R`, `Matrix.permMatrixHom (R := R)` is injective. -/
theorem permMatrixHom_injective : Function.Injective (Matrix.permMatrixHom (R := R) (n := ι)) := by
  intro f g hfg; ext j; have hentry := congr_fun (congr_fun hfg (f j)) j
  rw [permMatrixHom_entry, permMatrixHom_entry] at hentry; simp only [↓reduceIte] at hentry
  split_ifs at hentry with hgf
  · exact hgf.symm
  · exact False.elim (one_ne_zero hentry)
/-- Two permutation matrices over a nontrivial semiring commute iff their permutations commute. -/
@[scoped grind =] theorem commute_permMatrixHom_iff {f g : Equiv.Perm ι} :
    Commute (Matrix.permMatrixHom (R := R) f) (Matrix.permMatrixHom (R := R) g) ↔ Commute f g := by
  simp only [Commute, SemiconjBy, ← map_mul, (permMatrixHom_injective R).eq_iff]
end PermMatrixHomNontrivial

/-- Two permutations commute iff their binary permutation matrices over `ZMod 2` commute. -/
theorem commute_iff_commute_permMatrixHom_zmod2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : Equiv.Perm ι} : Commute f g ↔
      Commute (Matrix.permMatrixHom (R := ZMod 2) f) (Matrix.permMatrixHom (R := ZMod 2) g) :=
  commute_permMatrixHom_iff.symm

/-- If `f` and `g` commute, then `(f⁻¹, g⁻¹)`, `(f, g⁻¹)`, and `(f⁻¹, g)` all commute. -/
theorem commute_inv_triple {α : Type*} {f g : Equiv.Perm α} (h : Commute f g) :
    Commute f⁻¹ g⁻¹ ∧ Commute f g⁻¹ ∧ Commute f⁻¹ g := ⟨h.inv_inv, h.inv_right, h.inv_left⟩

/-- Matrix-transpose counterpart of `commute_inv_triple` for permutation matrices. -/
theorem commute_permMatrixHom_transpose_triple {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [NonAssocSemiring R] [Nontrivial R] {f g : Equiv.Perm ι}
    (h : Commute (Matrix.permMatrixHom (R := R) f) (Matrix.permMatrixHom (R := R) g)) :
    Commute (Matrix.permMatrixHom (R := R) f)ᵀ (Matrix.permMatrixHom (R := R) g)ᵀ ∧
      Commute (Matrix.permMatrixHom (R := R) f) (Matrix.permMatrixHom (R := R) g)ᵀ ∧
      Commute (Matrix.permMatrixHom (R := R) f)ᵀ (Matrix.permMatrixHom (R := R) g) := by
  obtain ⟨h₁, h₂, h₃⟩ := commute_inv_triple (commute_permMatrixHom_iff.mp h)
  simp only [transpose_permMatrixHom, commute_permMatrixHom_iff]; exact ⟨h₁, h₂, h₃⟩

/-! ### 2. Affine ($\mathcal{A}_P$) and Circulant ($\mathcal{Q}_P$) Permutation Subgroups -/

section ModP
variable {P : ℕ}
/-- The affine permutation $x \mapsto a x + b$ on `ZMod P` for a unit `a : (ZMod P)ˣ`. -/
def affinePerm (a : (ZMod P)ˣ) (b : ZMod P) : Equiv.Perm (ZMod P) where
  toFun x := (a : ZMod P) * x + b
  invFun y := (↑a⁻¹ : ZMod P) * (y - b)
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]
theorem affinePerm_def (a : (ZMod P)ˣ) (b x : ZMod P) :
    affinePerm a b x = (a : ZMod P) * x + b := by rfl
@[simp, grind =] theorem affinePerm_apply (a : (ZMod P)ˣ) (b x : ZMod P) :
    affinePerm a b x = (a : ZMod P) * x + b := by rfl
@[simp, grind =] theorem affinePerm_symm_apply (a : (ZMod P)ˣ) (b y : ZMod P) :
    (affinePerm a b).symm y = (↑a⁻¹ : ZMod P) * (y - b) := by rfl
@[simp, grind =] theorem affinePerm_one_zero : affinePerm (1 : (ZMod P)ˣ) (0 : ZMod P) = 1 := by
  ext; simp
@[simp, grind =] theorem affinePerm_mul (a₁ a₂ : (ZMod P)ˣ) (b₁ b₂ : ZMod P) :
    affinePerm a₁ b₁ * affinePerm a₂ b₂ = affinePerm (a₁ * a₂) ((a₁ : ZMod P) * b₂ + b₁) := by
  ext; simp [Units.val_mul]; ring
@[simp, grind =] theorem affinePerm_inv (a : (ZMod P)ˣ) (b : ZMod P) :
    (affinePerm a b)⁻¹ = affinePerm a⁻¹ (-(↑a⁻¹ : ZMod P) * b) := by
  ext y; change (affinePerm a b).symm y = _; simp; ring
@[simp, grind =] theorem affinePerm_eq_iff (a₁ a₂ : (ZMod P)ˣ) (b₁ b₂ : ZMod P) :
    affinePerm a₁ b₁ = affinePerm a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hb : b₁ = b₂ := by simpa using DFunLike.congr_fun h 0
  have ha : (a₁ : ZMod P) = (a₂ : ZMod P) := by simpa [hb] using DFunLike.congr_fun h 1
  exact ⟨Units.ext ha, hb⟩
/-- Two affine permutations on `ZMod P` commute iff `(a₁ : ZMod P) * b₂ + b₁ = a₂ * b₁ + b₂`. -/
@[grind =] theorem commute_affinePerm_iff (a₁ a₂ : (ZMod P)ˣ) (b₁ b₂ : ZMod P) :
    Commute (affinePerm a₁ b₁) (affinePerm a₂ b₂) ↔
      (a₁ : ZMod P) * b₂ + b₁ = (a₂ : ZMod P) * b₁ + b₂ := by
  simp [Commute, SemiconjBy, mul_comm a₁ a₂]
/-- Fixed-point criterion for an affine permutation on `ZMod P` (`[NeZero P]`): `affinePerm a b`
fixes some `x : ZMod P` if and only if `Nat.gcd ((a : ZMod P) - 1).val P ∣ (-b).val`. -/
theorem exists_affinePerm_eq_self_iff [NeZero P] (a : (ZMod P)ˣ) (b : ZMod P) :
    (∃ x : ZMod P, affinePerm a b x = x) ↔ Nat.gcd ((a : ZMod P) - 1).val P ∣ (-b).val := by
  let c : ZMod P := (a : ZMod P) - 1
  have hlin : ∀ x : ZMod P, affinePerm a b x = x ↔ c * x = -b := fun x ↦ by
    rw [affinePerm_apply]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  simp only [hlin]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hcast : ((c.val * x.val : ℕ) : ZMod P) = ((-b).val : ZMod P) := by
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val]; exact hx
    have hmod : (c.val * x.val) ≡ (-b).val [MOD Nat.gcd c.val P] :=
      ((ZMod.natCast_eq_natCast_iff _ _ P).mp hcast).of_dvd (Nat.gcd_dvd_right c.val P)
    have hdvd : Nat.gcd c.val P ∣ c.val * x.val :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left c.val P) x.val
    exact Nat.dvd_of_mod_eq_zero (Eq.trans hmod.symm (Nat.mod_eq_zero_of_dvd hdvd))
  · refine ⟨(Nat.gcdA c.val P : ZMod P) * (q : ZMod P), ?_⟩
    have hbez : (Nat.gcd c.val P : ZMod P) = c * (Nat.gcdA c.val P : ZMod P) := by
      have h := congr_arg (Int.cast (R := ZMod P)) (Nat.gcd_eq_gcd_ab c.val P)
      push_cast at h
      rwa [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val] at h
    have hy : (-b : ZMod P) = (Nat.gcd c.val P : ZMod P) * (q : ZMod P) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (-b), hq, Nat.cast_mul]
    rw [hy, hbez, mul_assoc]
/-- The circulant shift permutation $x \mapsto x + b$ on `ZMod P`. -/
def circulantPerm (b : ZMod P) : Equiv.Perm (ZMod P) := affinePerm 1 b
theorem circulantPerm_def (b : ZMod P) : circulantPerm b = affinePerm 1 b := by rfl
@[simp, grind =] theorem circulantPerm_apply (b x : ZMod P) : circulantPerm b x = x + b := by
  simp [circulantPerm]
@[simp, grind =] theorem circulantPerm_symm_apply (b y : ZMod P) :
    (circulantPerm b).symm y = y - b := by simp [circulantPerm]
@[simp, grind =] theorem circulantPerm_zero : circulantPerm (0 : ZMod P) = 1 := by ext; simp
@[simp, grind =] theorem circulantPerm_mul (b₁ b₂ : ZMod P) :
    circulantPerm b₁ * circulantPerm b₂ = circulantPerm (b₁ + b₂) := by
  ext; simp [add_assoc, add_comm b₂ b₁]
@[simp, grind =] theorem circulantPerm_inv (b : ZMod P) :
    (circulantPerm b)⁻¹ = circulantPerm (-b) := by
  ext y; change (circulantPerm b).symm y = _; simp [sub_eq_add_neg]
/-- Any two circulant shift permutations on `ZMod P` commute. -/
theorem circulantPerm_commute (b₁ b₂ : ZMod P) :
    Commute (circulantPerm b₁) (circulantPerm b₂) := by simp [Commute, SemiconjBy, add_comm]
/-- An affine map $x \mapsto a x + b$ on `ZMod P` is bijective iff `IsUnit a`. -/
theorem bijective_mul_add_iff_isUnit (a b : ZMod P) :
    Function.Bijective (fun x : ZMod P ↦ a * x + b) ↔ IsUnit a := by
  refine ⟨fun hbij ↦ ?_, fun ⟨u, h⟩ ↦ h ▸ (affinePerm u b).bijective⟩
  obtain ⟨x, hx⟩ := hbij.2 (b + 1); dsimp only at hx
  exact isUnit_iff_exists_inv.mpr ⟨x, by linear_combination hx⟩
/-- For `[NeZero P]`, $x \mapsto a x + b$ on `ZMod P` is bijective iff `Nat.Coprime a.val P`. -/
theorem bijective_mul_add_iff_coprime [NeZero P] (a b : ZMod P) :
    Function.Bijective (fun x : ZMod P ↦ a * x + b) ↔ Nat.Coprime a.val P := by
  rw [bijective_mul_add_iff_isUnit, ← ZMod.isUnit_iff_coprime a.val P, ZMod.natCast_zmod_val]
variable (P) in
/-- The subgroup $\mathcal{A}_P \le \mathrm{Perm}(\mathrm{ZMod}\ P)$ of affine permutations. -/
def affinePermSubgroup : Subgroup (Equiv.Perm (ZMod P)) where
  carrier := {f | ∃ (a : (ZMod P)ˣ) (b : ZMod P), f = affinePerm a b}
  one_mem' := ⟨1, 0, affinePerm_one_zero.symm⟩
  mul_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨_, _, affinePerm_mul a₁ a₂ b₁ b₂⟩
  inv_mem' := by rintro _ ⟨a, b, rfl⟩; exact ⟨a⁻¹, -(↑a⁻¹ : ZMod P) * b, affinePerm_inv a b⟩
@[simp, grind =] theorem mem_affinePermSubgroup_iff {f : Equiv.Perm (ZMod P)} :
    f ∈ affinePermSubgroup P ↔ ∃ (a : (ZMod P)ˣ) (b : ZMod P), f = affinePerm a b := by rfl
/-- Every `affinePerm` belongs to `affinePermSubgroup P`. -/
theorem affinePerm_mem_affinePermSubgroup (a : (ZMod P)ˣ) (b : ZMod P) :
    affinePerm a b ∈ affinePermSubgroup P := ⟨a, b, rfl⟩
variable (P) in
/-- The subgroup $\mathcal{Q}_P \le \mathrm{Perm}(\mathrm{ZMod}\ P)$ of circulant shifts. -/
def circulantPermSubgroup : Subgroup (Equiv.Perm (ZMod P)) where
  carrier := {f | ∃ b : ZMod P, f = circulantPerm b}
  one_mem' := ⟨0, circulantPerm_zero.symm⟩
  mul_mem' := by rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨b₁ + b₂, circulantPerm_mul b₁ b₂⟩
  inv_mem' := by rintro _ ⟨b, rfl⟩; exact ⟨-b, circulantPerm_inv b⟩
@[simp, grind =] theorem mem_circulantPermSubgroup_iff {f : Equiv.Perm (ZMod P)} :
    f ∈ circulantPermSubgroup P ↔ ∃ b : ZMod P, f = circulantPerm b := by rfl
/-- Every `circulantPerm` belongs to `circulantPermSubgroup P`. -/
theorem circulantPerm_mem_circulantPermSubgroup (b : ZMod P) :
    circulantPerm b ∈ circulantPermSubgroup P := ⟨b, rfl⟩
/-- Any two permutations in `circulantPermSubgroup P` commute. -/
theorem commute_of_mem_circulantPermSubgroup {f g : Equiv.Perm (ZMod P)}
    (hf : f ∈ circulantPermSubgroup P) (hg : g ∈ circulantPermSubgroup P) : Commute f g := by
  rcases hf with ⟨b₁, rfl⟩; rcases hg with ⟨b₂, rfl⟩; exact circulantPerm_commute b₁ b₂
variable (P) in
/-- The circulant subgroup $\mathcal{Q}_P$ is a subgroup of the affine subgroup $\mathcal{A}_P$. -/
theorem circulantPermSubgroup_le_affinePermSubgroup :
    circulantPermSubgroup P ≤ affinePermSubgroup P := by rintro _ ⟨b, rfl⟩; exact ⟨1, b, rfl⟩
variable (P) in
/-- Universal commutativity of the circulant permutation subgroup $\mathcal{Q}_P$. -/
theorem forall_commute_circulantPermSubgroup :
    ∀ f ∈ circulantPermSubgroup P, ∀ g ∈ circulantPermSubgroup P, Commute f g :=
  fun _ hf _ hg ↦ commute_of_mem_circulantPermSubgroup hf hg
end ModP

/-- Non-commutativity of the affine permutation subgroup $\mathcal{A}_5$ over `ZMod 5`. -/
theorem exists_not_commute_affinePermSubgroup_five :
    ∃ f ∈ affinePermSubgroup 5, ∃ g ∈ affinePermSubgroup 5, ¬ Commute f g := by
  refine ⟨affinePerm ⟨2, 3, by decide, by decide⟩ 1, affinePerm_mem_affinePermSubgroup _ _,
    affinePerm 1 1, affinePerm_mem_affinePermSubgroup _ _, fun hcomm ↦ ?_⟩
  rw [commute_affinePerm_iff] at hcomm; revert hcomm; decide
/-- The affine permutation $f(j) = 2j + 1$ over `ZMod 5`. -/
def example1AffinePerm : Equiv.Perm (ZMod 5) := affinePerm ⟨2, 3, by decide, by decide⟩ 1
theorem example1AffinePerm_def :
    example1AffinePerm = affinePerm ⟨2, 3, by decide, by decide⟩ 1 := by rfl
@[simp] theorem example1AffinePerm_apply (j : ZMod 5) : example1AffinePerm j = 2 * j + 1 := by rfl
/-- The inverse of $f(j) = 2j + 1$ over `ZMod 5` is $f^{-1}(i) = 3i + 2$. -/
theorem example1AffinePerm_inv :
    example1AffinePerm⁻¹ = affinePerm ⟨3, 2, by decide, by decide⟩ 2 := by
  ext i; change example1AffinePerm.symm i = _
  rw [example1AffinePerm, affinePerm_symm_apply, affinePerm_apply]; fin_cases i <;> decide
@[simp] theorem example1AffinePerm_inv_apply (i : ZMod 5) : example1AffinePerm⁻¹ i = 3 * i + 2 := by
  rw [example1AffinePerm_inv]; rfl
/-- Explicit $5 \times 5$ binary matrix over `ZMod 2` associated with $f(j) = 2j + 1 \pmod 5$. -/
def example1PermMatrix : Matrix (ZMod 5) (ZMod 5) (ZMod 2) :=
  Matrix.of fun i j : ZMod 5 ↦ match i.val, j.val with
    | 0, 2 | 1, 0 | 2, 3 | 3, 1 | 4, 4 => 1 | _, _ => 0
/-- Explicit $5 \times 5$ transposed binary matrix associated with $f^{-1}(i) = 3i + 2 \pmod 5$. -/
def example1PermMatrixTranspose : Matrix (ZMod 5) (ZMod 5) (ZMod 2) :=
  Matrix.of fun i j : ZMod 5 ↦ match i.val, j.val with
    | 0, 1 | 1, 3 | 2, 0 | 3, 2 | 4, 4 => 1 | _, _ => 0
/-- `Matrix.permMatrixHom (R := ZMod 2)` maps $f(j) = 2j + 1 \pmod 5$ to `example1PermMatrix`. -/
theorem permMatrixHom_example1AffinePerm :
    Matrix.permMatrixHom (R := ZMod 2) example1AffinePerm = example1PermMatrix := by
  ext i j; rw [permMatrixHom_entry, example1AffinePerm_apply]
  dsimp [example1PermMatrix]; fin_cases i <;> fin_cases j <;> decide
/-- The transpose of `permMatrixHom example1AffinePerm` equals `example1PermMatrixTranspose`. -/
theorem transpose_permMatrixHom_example1AffinePerm :
    (Matrix.permMatrixHom (R := ZMod 2) example1AffinePerm)ᵀ = example1PermMatrixTranspose := by
  rw [transpose_permMatrixHom]; ext i j
  rw [permMatrixHom_entry, example1AffinePerm_inv_apply]
  dsimp [example1PermMatrixTranspose]; fin_cases i <;> fin_cases j <;> decide

/-! ### 3. Permutation Arrays and Expanded Binary LDPC Matrices -/

section ExpandPermArray
variable {ρ κ ι : Type*} [DecidableEq ι]
/-- Binary block expansion of `H : ρ → κ → Equiv.Perm ι` into a `(ρ × ι) × (κ × ι)` matrix. -/
def expandPermArray (H : ρ → κ → Equiv.Perm ι) : Matrix (ρ × ι) (κ × ι) (ZMod 2) :=
  Matrix.of fun p q ↦ ((H p.1 q.1)⁻¹.permMatrix (ZMod 2)) p.2 q.2
theorem expandPermArray_def [Fintype ι] (H : ρ → κ → Equiv.Perm ι) : expandPermArray H =
    Matrix.of fun p q ↦ (Matrix.permMatrixHom (R := ZMod 2) (H p.1 q.1)) p.2 q.2 := by rfl
@[simp, grind =] theorem expandPermArray_apply (H : ρ → κ → Equiv.Perm ι) (p : ρ × ι) (q : κ × ι) :
    expandPermArray H p q = if H p.1 q.1 q.2 = p.2 then 1 else 0 := by
  simp only [expandPermArray, of_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.inv_def]
  exact if_congr (by rw [Equiv.symm_apply_eq, eq_comm]) rfl rfl
@[grind =] theorem expandPermArray_eq_one_iff (H : ρ → κ → Equiv.Perm ι)
    (j : ρ) (r : ι) (l : κ) (c : ι) : expandPermArray H (j, r) (l, c) = 1 ↔ H j l c = r := by
  rw [expandPermArray_apply]; split_ifs with h <;> simp [h]
@[grind =] theorem expandPermArray_eq_zero_iff (H : ρ → κ → Equiv.Perm ι)
    (j : ρ) (r : ι) (l : κ) (c : ι) : expandPermArray H (j, r) (l, c) = 0 ↔ H j l c ≠ r := by
  rw [expandPermArray_apply]; split_ifs with h <;> simp [h]
@[grind =] theorem expandPermArray_ne_zero_iff (H : ρ → κ → Equiv.Perm ι)
    (j : ρ) (r : ι) (l : κ) (c : ι) : expandPermArray H (j, r) (l, c) ≠ 0 ↔ H j l c = r := by
  rw [Ne, expandPermArray_eq_zero_iff, not_not]
@[simp, grind =] theorem transpose_expandPermArray (H : ρ → κ → Equiv.Perm ι) :
    (expandPermArray H)ᵀ = expandPermArray (fun l j ↦ (H j l)⁻¹) := by
  ext ⟨l, c⟩ ⟨j, r⟩; simp only [transpose_apply, expandPermArray_apply, Equiv.Perm.inv_def]
  exact if_congr (by rw [Equiv.symm_apply_eq, eq_comm]) rfl rfl
/-- Block-sum product formula for `expandPermArray H₁ * (expandPermArray H₂)ᵀ`. -/
theorem expandPermArray_mul_transpose_apply [Fintype κ] [Fintype ι]
    (H₁ H₂ : ρ → κ → Equiv.Perm ι) (j₁ j₂ : ρ) (r₁ r₂ : ι) :
    (expandPermArray H₁ * (expandPermArray H₂)ᵀ) (j₁, r₁) (j₂, r₂) =
      ∑ l : κ, (Matrix.permMatrixHom (R := ZMod 2) (H₁ j₁ l * (H₂ j₂ l)⁻¹)) r₁ r₂ := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [permMatrixHom_mul, ← transpose_permMatrixHom, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Matrix.transpose_apply, Matrix.transpose_apply]; rfl
/-- Orthogonality of expanded permutation arrays via vanishing block sums of `permMatrixHom`. -/
theorem expandPermArray_mul_transpose_eq_zero_iff [Fintype κ] [Fintype ι]
    (H₁ H₂ : ρ → κ → Equiv.Perm ι) : expandPermArray H₁ * (expandPermArray H₂)ᵀ = 0 ↔
      ∀ j₁ j₂ : ρ, ∑ l : κ, Matrix.permMatrixHom (R := ZMod 2) (H₁ j₁ l * (H₂ j₂ l)⁻¹) = 0 := by
  refine ⟨fun h0 j₁ j₂ ↦ ?_, fun hsum ↦ ?_⟩
  · ext r₁ r₂; have hentry := congr_fun (congr_fun h0 (j₁, r₁)) (j₂, r₂)
    rw [expandPermArray_mul_transpose_apply, Matrix.zero_apply] at hentry
    rwa [Matrix.sum_apply, Matrix.zero_apply]
  · ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩; rw [expandPermArray_mul_transpose_apply, Matrix.zero_apply]
    have hentry := congr_fun (congr_fun (hsum j₁ j₂) r₁) r₂
    rwa [Matrix.sum_apply, Matrix.zero_apply] at hentry
/-- Row regularity: every row `(j, r)` of `expandPermArray H` contains `Fintype.card κ` ones. -/
theorem card_filter_expandPermArray_row_eq_one [Fintype κ] [Fintype ι]
    (H : ρ → κ → Equiv.Perm ι) (j : ρ) (r : ι) :
    (Finset.univ.filter fun q : κ × ι ↦ expandPermArray H (j, r) q = 1).card = Fintype.card κ := by
  classical
  have hbij : (Finset.univ.filter fun q : κ × ι ↦ expandPermArray H (j, r) q = 1) =
      Finset.univ.image (fun l : κ ↦ (l, (H j l)⁻¹ r)) := by
    ext ⟨l, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, exists_eq_left, expandPermArray_eq_one_iff, Equiv.Perm.inv_def]
    rw [Equiv.symm_apply_eq, eq_comm]
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
/-- Column regularity: every column `(l, c)` of `expandPermArray H` has `Fintype.card ρ` ones. -/
theorem card_filter_expandPermArray_col_eq_one [Fintype ρ] [Fintype ι]
    (H : ρ → κ → Equiv.Perm ι) (l : κ) (c : ι) :
    (Finset.univ.filter fun p : ρ × ι ↦ expandPermArray H p (l, c) = 1).card = Fintype.card ρ := by
  classical
  have hbij : (Finset.univ.filter fun p : ρ × ι ↦ expandPermArray H p (l, c) = 1) =
      Finset.univ.image (fun j : ρ ↦ (j, H j l c)) := by ext ⟨j, r⟩; simp [eq_comm]
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_univ]
end ExpandPermArray

/-! ### 4. Tanner Bipartite Graph and Even-Cycle Lower Bound -/

section TannerGraph
variable {R C α : Type*} [Zero α]
/-- The Tanner bipartite graph of `M : Matrix R C α` on check nodes `Sum.inl i` and variable nodes
`Sum.inr j`, with an edge iff `M i j ≠ 0`. -/
def tannerGraph (M : Matrix R C α) : SimpleGraph (R ⊕ C) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => M i j ≠ 0 | Sum.inr j, Sum.inl i => M i j ≠ 0 | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') <;> simp⟩
  loopless := ⟨fun u ↦ by rcases u with i | j <;> simp⟩
theorem tannerGraph_def (M : Matrix R C α) (u v : R ⊕ C) : (tannerGraph M).Adj u v ↔
    match u, v with
    | Sum.inl i, Sum.inr j => M i j ≠ 0 | Sum.inr j, Sum.inl i => M i j ≠ 0 | _, _ => False := by
  rfl
@[simp, grind =] theorem tannerGraph_adj_inl_inr (M : Matrix R C α) (i : R) (j : C) :
    (tannerGraph M).Adj (Sum.inl i) (Sum.inr j) ↔ M i j ≠ 0 := by rfl
@[simp, grind =] theorem tannerGraph_adj_inr_inl (M : Matrix R C α) (j : C) (i : R) :
    (tannerGraph M).Adj (Sum.inr j) (Sum.inl i) ↔ M i j ≠ 0 := by rfl
@[simp] theorem not_tannerGraph_adj_inl_inl (M : Matrix R C α) (i₁ i₂ : R) :
    ¬ (tannerGraph M).Adj (Sum.inl i₁) (Sum.inl i₂) := by intro h; exact h
@[simp] theorem not_tannerGraph_adj_inr_inr (M : Matrix R C α) (j₁ j₂ : C) :
    ¬ (tannerGraph M).Adj (Sum.inr j₁) (Sum.inr j₂) := by intro h; exact h
/-- `tannerGraph M` is bipartite between check nodes and variable nodes. -/
theorem isBipartiteWith_tannerGraph (M : Matrix R C α) :
    (tannerGraph M).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by rw [Set.disjoint_iff]; rintro x ⟨⟨i, rfl⟩, ⟨j, h⟩⟩; cases h
  mem_of_adj := by
    rintro (i | j) (i' | j') huv
    · exact False.elim (not_tannerGraph_adj_inl_inl M i i' huv)
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact False.elim (not_tannerGraph_adj_inr_inr M j j' huv)
/-- Every Tanner graph is 2-colorable (`SimpleGraph.IsBipartite`). -/
theorem isBipartite_tannerGraph (M : Matrix R C α) : (tannerGraph M).IsBipartite :=
  SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mpr
    ⟨Set.range Sum.inl, Set.range Sum.inr, isBipartiteWith_tannerGraph M⟩
/-- Along any walk in `tannerGraph M`, vertex `k ≤ w.length` lies on the same side of `R ⊕ C` as
the starting vertex `u` if and only if `Even k`. -/
theorem isLeft_getVert_walk_tannerGraph_eq_iff_even {M : Matrix R C α} {u v : R ⊕ C}
    (w : (tannerGraph M).Walk u v) :
    ∀ {k : ℕ}, k ≤ w.length → ((Sum.isLeft (w.getVert k) = Sum.isLeft u) ↔ Even k) := by
  induction w with
  | nil => intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
  | @cons a b c hab w' ih =>
    intro k hk; rcases k with _ | k
    · simp
    · simp only [SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right] at hk
      have hflip : Sum.isLeft a = !Sum.isLeft b := by
        rcases a with i | j <;> rcases b with i' | j' <;> simp_all
      rw [SimpleGraph.Walk.getVert_cons_succ, hflip, Nat.even_add_one, ← ih hk]
      cases Sum.isLeft (w'.getVert k) <;> cases Sum.isLeft b <;> simp
/-- Every closed walk in `tannerGraph M` has even length. -/
theorem even_length_of_walk_tannerGraph_closed {M : Matrix R C α} {u : R ⊕ C}
    (w : (tannerGraph M).Walk u u) : Even w.length :=
  (isLeft_getVert_walk_tannerGraph_eq_iff_even w le_rfl).mp (by simp)
/-- Every cycle in `tannerGraph M` has even length at least `4`. -/
theorem even_and_four_le_length_of_isCycle_tannerGraph {M : Matrix R C α} {u : R ⊕ C}
    {w : (tannerGraph M).Walk u u} (hw : w.IsCycle) : Even w.length ∧ 4 ≤ w.length := by
  have heven := even_length_of_walk_tannerGraph_closed w
  have h3 := hw.three_le_length
  rcases even_iff_exists_two_mul.mp heven with ⟨k, hk⟩; exact ⟨heven, by omega⟩
/-- The extended girth of any Tanner graph `tannerGraph M` is at least `4`. -/
theorem four_le_egirth_tannerGraph (M : Matrix R C α) : 4 ≤ (tannerGraph M).egirth :=
  SimpleGraph.le_egirth.mpr fun _ _ hw ↦
    by exact_mod_cast (even_and_four_le_length_of_isCycle_tannerGraph hw).2
end TannerGraph

section TannerGraphExpandPermArray
variable {ρ κ ι : Type*} [DecidableEq ι] (H : ρ → κ → Equiv.Perm ι)
@[grind =] theorem tannerGraph_expandPermArray_adj_inl_inr (j : ρ) (r : ι) (l : κ) (c : ι) :
    (tannerGraph (expandPermArray H)).Adj (Sum.inl (j, r)) (Sum.inr (l, c)) ↔ H j l c = r := by
  rw [tannerGraph_adj_inl_inr, expandPermArray_ne_zero_iff]
@[grind =] theorem tannerGraph_expandPermArray_adj_inr_inl (l : κ) (c : ι) (j : ρ) (r : ι) :
    (tannerGraph (expandPermArray H)).Adj (Sum.inr (l, c)) (Sum.inl (j, r)) ↔ H j l c = r := by
  rw [tannerGraph_adj_inr_inl, expandPermArray_ne_zero_iff]
end TannerGraphExpandPermArray

/-! ### 5. Check/Variable Support Neighborhoods and Biregularity -/

section Support
variable {M N α : Type*}
/-- Check-node row support $\partial(i) = \{j \in N \mid H_{ij} \ne 0\}$ of a matrix $H$. -/
def rowSupport [Fintype N] [Zero α] [DecidableEq α] (H : Matrix M N α) (i : M) : Finset N :=
  Finset.univ.filter (fun j ↦ H i j ≠ 0)
theorem rowSupport_def [Fintype N] [Zero α] [DecidableEq α] (H : Matrix M N α) (i : M) :
    rowSupport H i = Finset.univ.filter (fun j ↦ H i j ≠ 0) := by rfl
@[simp, grind =] theorem mem_rowSupport_iff [Fintype N] [Zero α] [DecidableEq α]
    {H : Matrix M N α} {i : M} {j : N} : j ∈ rowSupport H i ↔ H i j ≠ 0 := by
  rw [rowSupport_def, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
/-- Variable-node column support $\partial(j) = \{i \in M \mid H_{ij} \ne 0\}$ of a matrix $H$. -/
def colSupport [Fintype M] [Zero α] [DecidableEq α] (H : Matrix M N α) (j : N) : Finset M :=
  Finset.univ.filter (fun i ↦ H i j ≠ 0)
theorem colSupport_def [Fintype M] [Zero α] [DecidableEq α] (H : Matrix M N α) (j : N) :
    colSupport H j = Finset.univ.filter (fun i ↦ H i j ≠ 0) := by rfl
@[simp, grind =] theorem mem_colSupport_iff [Fintype M] [Zero α] [DecidableEq α]
    {H : Matrix M N α} {j : N} {i : M} : i ∈ colSupport H j ↔ H i j ≠ 0 := by
  rw [colSupport_def, Finset.mem_filter, and_iff_right (Finset.mem_univ i)]
/-- Bipartite incidence duality $j \in \partial(i) \iff i \in \partial(j)$. -/
theorem mem_rowSupport_iff_mem_colSupport [Fintype M] [Fintype N] [Zero α] [DecidableEq α]
    (H : Matrix M N α) (i : M) (j : N) : j ∈ rowSupport H i ↔ i ∈ colSupport H j := by
  rw [mem_rowSupport_iff, mem_colSupport_iff]
@[simp] theorem rowSupport_transpose [Fintype M] [Zero α] [DecidableEq α]
    (H : Matrix M N α) (j : N) : rowSupport Hᵀ j = colSupport H j := by ext i; simp
@[simp] theorem colSupport_transpose [Fintype N] [Zero α] [DecidableEq α]
    (H : Matrix M N α) (i : M) : colSupport Hᵀ i = rowSupport H i := by ext j; simp
/-- Restricting $\sum_{j \in N} H_{ij} \xi_j$ to `rowSupport H i` preserves its value. -/
theorem sum_mul_eq_sum_rowSupport [Fintype N] [Semiring α] [DecidableEq α]
    (H : Matrix M N α) (i : M) (ξ : N → α) :
    ∑ j : N, H i j * ξ j = ∑ j ∈ rowSupport H i, H i j * ξ j := by
  refine (Finset.sum_subset (Finset.subset_univ (rowSupport H i)) fun j _ hj ↦ ?_).symm
  rw [mem_rowSupport_iff, not_not] at hj; rw [hj, zero_mul]
/-- Entrywise `mulVec` formula over the sparse check neighborhood `rowSupport H i`. -/
theorem mulVec_apply_eq_sum_rowSupport [Fintype N] [Semiring α] [DecidableEq α]
    (H : Matrix M N α) (ξ : N → α) (i : M) :
    H.mulVec ξ i = ∑ j ∈ rowSupport H i, H i j * ξ j := sum_mul_eq_sum_rowSupport H i ξ
end Support

section PermArraySupportRegularity
variable {ρ κ ι Fq : Type*} [DecidableEq ι] [Zero Fq] [DecidableEq Fq]
/-- Row-degree regularity $\#\partial(p) = |\kappa|$ for any matrix sharing the support of
`expandPermArray A`. -/
theorem card_rowSupport_of_iff_expandPermArray [Fintype κ] [Fintype ι]
    (A : ρ → κ → Equiv.Perm ι) (H : Matrix (ρ × ι) (κ × ι) Fq)
    (hsupp : ∀ p q, H p q ≠ 0 ↔ expandPermArray A p q ≠ 0) (p : ρ × ι) :
    (rowSupport H p).card = Fintype.card κ := by
  have heq : rowSupport H p =
      Finset.univ.filter (fun q : κ × ι ↦ expandPermArray A p q = 1) := by
    ext ⟨l, c⟩; rw [mem_rowSupport_iff, hsupp, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      expandPermArray_ne_zero_iff, expandPermArray_eq_one_iff]
  rw [heq]; exact card_filter_expandPermArray_row_eq_one A p.1 p.2
/-- Column-degree regularity $\#\partial(q) = |\rho|$ for any matrix sharing the support of
`expandPermArray A`. -/
theorem card_colSupport_of_iff_expandPermArray [Fintype ρ] [Fintype ι]
    (A : ρ → κ → Equiv.Perm ι) (H : Matrix (ρ × ι) (κ × ι) Fq)
    (hsupp : ∀ p q, H p q ≠ 0 ↔ expandPermArray A p q ≠ 0) (q : κ × ι) :
    (colSupport H q).card = Fintype.card ρ := by
  have heq : colSupport H q =
      Finset.univ.filter (fun p : ρ × ι ↦ expandPermArray A p q = 1) := by
    ext ⟨j, r⟩; rw [mem_colSupport_iff, hsupp, Finset.mem_filter, and_iff_right (Finset.mem_univ _),
      expandPermArray_ne_zero_iff, expandPermArray_eq_one_iff]
  rw [heq]; exact card_filter_expandPermArray_col_eq_one A q.1 q.2
/-- Combined $(J, L)$-biregularity $\#\partial(p) = |\kappa| \land \#\partial(q) = |\rho|$ for
matrices sharing the support of `expandPermArray A`. -/
theorem card_rowSupport_and_colSupport_of_iff_expandPermArray [Fintype ρ] [Fintype κ] [Fintype ι]
    (A : ρ → κ → Equiv.Perm ι) (H : Matrix (ρ × ι) (κ × ι) Fq)
    (hsupp : ∀ p q, H p q ≠ 0 ↔ expandPermArray A p q ≠ 0) (p : ρ × ι) (q : κ × ι) :
    (rowSupport H p).card = Fintype.card κ ∧ (colSupport H q).card = Fintype.card ρ :=
  ⟨card_rowSupport_of_iff_expandPermArray A H hsupp p,
    card_colSupport_of_iff_expandPermArray A H hsupp q⟩
end PermArraySupportRegularity

end Papers.arxiv_2506_15636

end
