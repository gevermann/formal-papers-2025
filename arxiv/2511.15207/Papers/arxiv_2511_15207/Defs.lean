module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import TauCeti.InformationTheory.Coding.ParityExtension

import Mathlib.Tactic.Ring

/-!
# Linear Block Metric Codes: Representations, Metrics, and Parameters

Core representations, block metrics, code operations, and parameter predicates for linear block
metric codes from Guan, Luo, Luo, Fei, and Wang, *Generalized Repetition Codes and Their
Application to HARQ* (`arXiv:2511.15207v1`):

* **Block representation**: `blockEquiv`, `toBlockArray`, `toBlockMatrix` ($\phi_m$), and
  `toBlockArrayLinearCode`.
* **Block metric**: `blockWeight` ($\mathrm{w}_m$), `blockDist` ($\mathrm{d}_m$), `blockMinDist`,
  metric axioms, column characterization via $\phi_m$, `m = 1` Hamming reductions, and array-code
  bridges.
* **Code operations & parameters**: `juxtaposeCodes`, `extendedCode` ($\widehat{C}$),
  `codewordSupport`, `codeSupport`, `effectiveLength` ($n(C)$), `IsFullLength`, `projSum` ($N_m$),
  `blockGriesmerBound` ($g_{q, m}$), `IsBlockMDS`, `IsFractionalBlockMDS`, `IsBlockGriesmerCode`,
  and `IsOptimalBlockCode`.

## Source correspondence

* Section II of `arXiv:2511.15207v1`: block metric, matrix unfolding $\phi_m$, juxtaposition,
  extended code, support, effective length, full-length codes, projective sum $N_m$, block
  Griesmer sum $g_{q, m}$, and block MDS / fractional MDS / Griesmer / optimal block codes.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_15207

private lemma eq_finProdFinEquiv_of_symm_eq {m n : ℕ} {k : Fin (m * n)} {r : Fin m} {i : Fin n}
    (h : finProdFinEquiv.symm k = (r, i)) : k = finProdFinEquiv (r, i) :=
  (finProdFinEquiv.apply_symm_apply k).symm.trans (congrArg finProdFinEquiv h)

/-! ### Block representation, matrix unfolding, and array-code bridge -/

section BlockRepresentation

/-- Product equivalence `Fin m × Fin n ≃ Fin (m * n)` arranging `m` blocks of length `n`. -/
def blockEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv

/-- Definitional expansion of `blockEquiv`. -/
theorem blockEquiv_def (m n : ℕ) : blockEquiv m n = finProdFinEquiv := by rfl

/-- Forward evaluation of `blockEquiv`. -/
@[simp, grind =] theorem blockEquiv_apply (m n : ℕ) (p : Fin m × Fin n) :
    blockEquiv m n p = finProdFinEquiv p := by rfl

/-- Inverse evaluation of `blockEquiv`. -/
@[simp, grind =] theorem blockEquiv_symm_apply (m n : ℕ) (k : Fin (m * n)) :
    (blockEquiv m n).symm k = finProdFinEquiv.symm k := by rfl

/-- Linear equivalence grouping `v : Fin (m * n) → F` into `n` block columns `Fin n → Fin m → F`.
-/
def toBlockArray (F : Type*) [Semiring F] (m n : ℕ) :
    (Fin (m * n) → F) ≃ₗ[F] (Fin n → Fin m → F) where
  toFun v i r := v (finProdFinEquiv (r, i))
  invFun A k := A (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  left_inv v := by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  right_inv A := by ext i r; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `toBlockArray`. -/
theorem toBlockArray_def (F : Type*) [Semiring F] (m n : ℕ) (v : Fin (m * n) → F) :
    toBlockArray F m n v = fun i r ↦ v (finProdFinEquiv (r, i)) := by rfl

/-- Forward evaluation of `toBlockArray`. -/
@[simp, grind =] theorem toBlockArray_apply (F : Type*) [Semiring F] (m n : ℕ)
    (v : Fin (m * n) → F) (i : Fin n) (r : Fin m) :
    toBlockArray F m n v i r = v (finProdFinEquiv (r, i)) := by rfl

/-- Inverse evaluation of `toBlockArray`. -/
@[simp, grind =] theorem toBlockArray_symm_apply (F : Type*) [Semiring F] (m n : ℕ)
    (A : Fin n → Fin m → F) (k : Fin (m * n)) :
    (toBlockArray F m n).symm A k =
      A (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by rfl

/-- Matrix unfolding $\phi_m$ sending `v : Fin (m * n) → F` to an `m × n` matrix over `F`. -/
def toBlockMatrix (F : Type*) [Semiring F] (m n : ℕ) :
    (Fin (m * n) → F) ≃ₗ[F] Matrix (Fin m) (Fin n) F where
  toFun v := Matrix.of fun r i ↦ v (finProdFinEquiv (r, i))
  invFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv v := by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  right_inv M := by ext r i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `toBlockMatrix`. -/
theorem toBlockMatrix_def (F : Type*) [Semiring F] (m n : ℕ) (v : Fin (m * n) → F) :
    toBlockMatrix F m n v = Matrix.of fun r i ↦ v (finProdFinEquiv (r, i)) := by rfl

/-- Forward evaluation of `toBlockMatrix`. -/
@[simp, grind =] theorem toBlockMatrix_apply (F : Type*) [Semiring F] (m n : ℕ)
    (v : Fin (m * n) → F) (r : Fin m) (i : Fin n) :
    toBlockMatrix F m n v r i = v (finProdFinEquiv (r, i)) := by rfl

/-- Inverse evaluation of `toBlockMatrix`. -/
@[simp, grind =] theorem toBlockMatrix_symm_apply (F : Type*) [Semiring F] (m n : ℕ)
    (M : Matrix (Fin m) (Fin n) F) (k : Fin (m * n)) :
    (toBlockMatrix F m n).symm M k =
      M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

/-- Order isomorphism identifying `TauCeti.LinearCode F (Fin (m * n))` with
`TauCeti.LinearArrayCode F (Fin n) (Fin m)`. -/
def toBlockArrayLinearCode (F : Type*) [Semiring F] (m n : ℕ) :
    TauCeti.LinearCode F (Fin (m * n)) ≃o TauCeti.LinearArrayCode F (Fin n) (Fin m) :=
  Submodule.orderIsoMapComap (toBlockArray F m n)

/-- Definitional expansion of `toBlockArrayLinearCode`. -/
theorem toBlockArrayLinearCode_def (F : Type*) [Semiring F] (m n : ℕ) :
    toBlockArrayLinearCode F m n = Submodule.orderIsoMapComap (toBlockArray F m n) := by rfl

/-- Forward evaluation of `toBlockArrayLinearCode`. -/
@[simp, grind =] theorem toBlockArrayLinearCode_apply (F : Type*) [Semiring F] (m n : ℕ)
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    toBlockArrayLinearCode F m n C = C.map (toBlockArray F m n).toLinearMap := by rfl

/-- Membership characterization for `toBlockArrayLinearCode`. -/
theorem mem_toBlockArrayLinearCode {F : Type*} [Semiring F] {m n : ℕ}
    {C : TauCeti.LinearCode F (Fin (m * n))} {A : Fin n → Fin m → F} :
    A ∈ toBlockArrayLinearCode F m n C ↔ (toBlockArray F m n).symm A ∈ C := by
  rw [toBlockArrayLinearCode_apply, Submodule.mem_map]
  exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ by simpa using hv, fun h ↦ ⟨_, h, by simp⟩⟩

end BlockRepresentation

/-! ### Block weight, block distance, and minimum block distance -/

section BlockMetric

/-- Block weight $\mathrm{w}_m(\mathbf{v})$ counting block columns `i : Fin n` with a nonzero
entry across the `m` blocks. -/
@[expose]
def blockWeight (m n : ℕ) {F : Type*} [Zero F] [DecidableEq F] (v : Fin (m * n) → F) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ ∃ r : Fin m, v (finProdFinEquiv (r, i)) ≠ 0).card

/-- Block distance $\mathrm{d}_m(\mathbf{u}, \mathbf{v})$ counting block columns `i : Fin n`
where `u` and `v` differ in at least one block. -/
@[expose]
def blockDist (m n : ℕ) {F : Type*} [DecidableEq F] (u v : Fin (m * n) → F) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦
    ∃ r : Fin m, u (finProdFinEquiv (r, i)) ≠ v (finProdFinEquiv (r, i))).card

/-- Minimum block distance of a code `C : Set (Fin (m * n) → F)`. -/
noncomputable def blockMinDist (m n : ℕ) {F : Type*} [DecidableEq F]
    (C : Set (Fin (m * n) → F)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ blockDist m n x y = d}

/-- Definitional expansion of `blockWeight`. -/
theorem blockWeight_def (m n : ℕ) {F : Type*} [Zero F] [DecidableEq F] (v : Fin (m * n) → F) :
    blockWeight m n v =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ r : Fin m, v (finProdFinEquiv (r, i)) ≠ 0).card := by rfl

/-- Definitional expansion of `blockDist`. -/
theorem blockDist_def (m n : ℕ) {F : Type*} [DecidableEq F] (u v : Fin (m * n) → F) :
    blockDist m n u v =
      (Finset.univ.filter fun i : Fin n ↦
        ∃ r : Fin m, u (finProdFinEquiv (r, i)) ≠ v (finProdFinEquiv (r, i))).card := by rfl

/-- Definitional expansion of `blockMinDist`. -/
theorem blockMinDist_def (m n : ℕ) {F : Type*} [DecidableEq F] (C : Set (Fin (m * n) → F)) :
    blockMinDist m n C = sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ blockDist m n x y = d} := by rfl

/-- Block weight $\mathrm{w}_m(\mathbf{v})$ equals the number of nonzero columns of
$\phi_m(\mathbf{v}) = \text{toBlockMatrix } F\ m\ n\ v$. -/
theorem blockWeight_eq_card_nonzero_col_toBlockMatrix (m n : ℕ) {F : Type*} [Semiring F]
    [DecidableEq F] (v : Fin (m * n) → F) :
    blockWeight m n v =
      (Finset.univ.filter fun i : Fin n ↦ (toBlockMatrix F m n v).col i ≠ 0).card := by
  rw [blockWeight_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff, Matrix.col_apply,
    toBlockMatrix_apply, Pi.zero_apply, not_forall]

/-- The zero vector has block weight `0`. -/
@[simp, grind =] theorem blockWeight_zero (m n : ℕ) {F : Type*} [Zero F] [DecidableEq F] :
    blockWeight m n (0 : Fin (m * n) → F) = 0 := by simp [blockWeight_def]

/-- `blockWeight m n v = 0 ↔ v = 0`. -/
@[simp] theorem blockWeight_eq_zero_iff (m n : ℕ) {F : Type*}
    [Zero F] [DecidableEq F] {v : Fin (m * n) → F} : blockWeight m n v = 0 ↔ v = 0 := by
  rw [blockWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ ?_, fun h i _ ⟨r, hr⟩ ↦ hr (by simp [h])⟩
  ext k; rcases hpi : finProdFinEquiv.symm k with ⟨r, i⟩
  rw [eq_finProdFinEquiv_of_symm_eq hpi]; by_contra hne; exact h (Finset.mem_univ i) ⟨r, hne⟩

/-- `0 < blockWeight m n v ↔ v ≠ 0`. -/
@[simp] theorem blockWeight_pos_iff (m n : ℕ) {F : Type*}
    [Zero F] [DecidableEq F] {v : Fin (m * n) → F} : 0 < blockWeight m n v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, blockWeight_eq_zero_iff]

/-- Negation preserves block weight. -/
@[simp, grind =] theorem blockWeight_neg (m n : ℕ) {F : Type*} [SubtractionMonoid F]
    [DecidableEq F] (v : Fin (m * n) → F) : blockWeight m n (-v) = blockWeight m n v := by
  simp only [blockWeight_def, Pi.neg_apply, neg_ne_zero]

/-- Scalar multiplication does not increase block weight. -/
theorem blockWeight_smul_le (m n : ℕ) {R F : Type*} [Zero R] [Zero F]
    [SMulWithZero R F] [DecidableEq F] (a : R) (v : Fin (m * n) → F) :
    blockWeight m n (a • v) ≤ blockWeight m n v := by
  rw [blockWeight_def, blockWeight_def, Finset.card_filter, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; obtain ⟨r, hr⟩ := h1; exact h2 ⟨r, fun h0 ↦ hr (by simp [h0])⟩
  · exact Nat.zero_le 1
  · exact le_rfl

/-- Block weight of a length-`m * n` vector is at most `n`. -/
theorem blockWeight_le (m n : ℕ) {F : Type*} [Zero F] [DecidableEq F] (v : Fin (m * n) → F) :
    blockWeight m n v ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

/-- Block distance is reflexive. -/
@[simp, grind =] theorem blockDist_self (m n : ℕ) {F : Type*} [DecidableEq F]
    (v : Fin (m * n) → F) : blockDist m n v v = 0 := by simp [blockDist_def]

/-- Block distance is symmetric. -/
theorem blockDist_comm (m n : ℕ) {F : Type*} [DecidableEq F] (u v : Fin (m * n) → F) :
    blockDist m n u v = blockDist m n v u := by simp only [blockDist_def, ne_comm]

/-- `blockDist m n u v = 0 ↔ u = v`. -/
@[simp] theorem blockDist_eq_zero_iff (m n : ℕ) {F : Type*}
    [DecidableEq F] {u v : Fin (m * n) → F} : blockDist m n u v = 0 ↔ u = v := by
  rw [blockDist_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  refine ⟨fun h ↦ ?_, fun h i _ ⟨r, hr⟩ ↦ hr (by simp [h])⟩
  ext k; rcases hpi : finProdFinEquiv.symm k with ⟨r, i⟩
  rw [eq_finProdFinEquiv_of_symm_eq hpi]; by_contra hne; exact h (Finset.mem_univ i) ⟨r, hne⟩

/-- Triangle inequality for block distance. -/
theorem blockDist_triangle (m n : ℕ) {F : Type*} [DecidableEq F] (u v w : Fin (m * n) → F) :
    blockDist m n u w ≤ blockDist m n u v + blockDist m n v w := by
  rw [blockDist_def, blockDist_def, blockDist_def]
  refine (Finset.card_le_card fun i hi ↦ ?_).trans (Finset.card_union_le _ _)
  rw [Finset.mem_filter] at hi; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  obtain ⟨r, hr⟩ := hi.2
  by_cases huv : u (finProdFinEquiv (r, i)) = v (finProdFinEquiv (r, i))
  · exact Or.inr ⟨Finset.mem_univ i, r, huv ▸ hr⟩
  · exact Or.inl ⟨Finset.mem_univ i, r, huv⟩

/-- Over an additive group, `blockDist m n u v = blockWeight m n (u - v)`. -/
theorem blockDist_eq_blockWeight_sub (m n : ℕ) {F : Type*} [AddGroup F] [DecidableEq F]
    (u v : Fin (m * n) → F) : blockDist m n u v = blockWeight m n (u - v) := by
  simp only [blockDist_def, blockWeight_def, Pi.sub_apply, sub_ne_zero]

/-- Block weight satisfies the triangle inequality `blockWeight (u + v) ≤ ...` over `AddGroup`. -/
theorem blockWeight_add_le (m n : ℕ) {F : Type*} [AddGroup F] [DecidableEq F]
    (u v : Fin (m * n) → F) :
    blockWeight m n (u + v) ≤ blockWeight m n u + blockWeight m n v := by
  have h1 : u + v = u - (-v) := (sub_neg_eq_add u v).symm
  rw [h1, ← blockDist_eq_blockWeight_sub]
  have h2 := blockDist_triangle m n u 0 (-v)
  rwa [blockDist_eq_blockWeight_sub m n u 0, sub_zero,
    blockDist_eq_blockWeight_sub m n 0 (-v), zero_sub, neg_neg] at h2

/-- Block distance between two length-`m * n` vectors is at most `n`. -/
theorem blockDist_le (m n : ℕ) {F : Type*} [DecidableEq F] (u v : Fin (m * n) → F) :
    blockDist m n u v ≤ n := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)

private def oneMulFinEquiv (n : ℕ) : Fin n ≃ Fin (1 * n) where
  toFun i := finProdFinEquiv (0, i)
  invFun k := (finProdFinEquiv.symm k).2
  left_inv i := by simp
  right_inv k := by
    rcases hpi : finProdFinEquiv.symm k with ⟨r, i⟩
    have hr : r = 0 := Subsingleton.elim r 0
    have h2 : (finProdFinEquiv.symm k).2 = i := congrArg Prod.snd hpi
    subst hr; dsimp only; rw [h2]; exact (eq_finProdFinEquiv_of_symm_eq hpi).symm

/-- At `m = 1`, `blockWeight 1 n v = hammingNorm v`. -/
@[simp, grind =] theorem blockWeight_one_eq_hammingNorm (n : ℕ) {F : Type*} [Zero F] [DecidableEq F]
    (v : Fin (1 * n) → F) : blockWeight 1 n v = hammingNorm v := by
  rw [blockWeight_def, hammingNorm]
  refine Finset.card_bij (fun i _ ↦ oneMulFinEquiv n i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (oneMulFinEquiv n).injective h) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢; obtain ⟨r, hr⟩ := hi.2
    have hr0 : r = 0 := Subsingleton.elim r 0; subst hr0; exact ⟨Finset.mem_univ _, hr⟩
  · rw [Finset.mem_filter] at hk
    refine ⟨(oneMulFinEquiv n).symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_⟩,
      (oneMulFinEquiv n).apply_symm_apply k⟩
    change v (oneMulFinEquiv n ((oneMulFinEquiv n).symm k)) ≠ 0
    rw [(oneMulFinEquiv n).apply_symm_apply k]; exact hk.2

/-- At `m = 1`, `blockDist 1 n u v = hammingDist u v`. -/
@[simp, grind =] theorem blockDist_one_eq_hammingDist (n : ℕ) {F : Type*} [DecidableEq F]
    (u v : Fin (1 * n) → F) : blockDist 1 n u v = hammingDist u v := by
  rw [blockDist_def, hammingDist]
  refine Finset.card_bij (fun i _ ↦ oneMulFinEquiv n i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ (oneMulFinEquiv n).injective h) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter] at hi ⊢; obtain ⟨r, hr⟩ := hi.2
    have hr0 : r = 0 := Subsingleton.elim r 0; subst hr0; exact ⟨Finset.mem_univ _, hr⟩
  · rw [Finset.mem_filter] at hk
    refine ⟨(oneMulFinEquiv n).symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, ?_⟩,
      (oneMulFinEquiv n).apply_symm_apply k⟩
    change u (oneMulFinEquiv n ((oneMulFinEquiv n).symm k)) ≠
      v (oneMulFinEquiv n ((oneMulFinEquiv n).symm k))
    rw [(oneMulFinEquiv n).apply_symm_apply k]; exact hk.2

/-- At `m = 1`, `blockMinDist 1 n C = Set.hammingMinDist C`. -/
@[simp, grind =] theorem blockMinDist_one_eq_hammingMinDist (n : ℕ) {F : Type*} [DecidableEq F]
    (C : Set (Fin (1 * n) → F)) : blockMinDist 1 n C = Set.hammingMinDist C := by
  rw [blockMinDist_def, Set.hammingMinDist_def]; simp only [blockDist_one_eq_hammingDist]

/-- Block weight equals `hammingNorm (toBlockArray F m n v)`. -/
theorem blockWeight_eq_hammingNorm_toBlockArray (m n : ℕ) {F : Type*} [Semiring F] [DecidableEq F]
    (v : Fin (m * n) → F) : blockWeight m n v = hammingNorm (toBlockArray F m n v) := by
  rw [blockWeight_def, hammingNorm]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff,
    Pi.zero_apply, toBlockArray_apply, not_forall]

/-- Block distance equals `hammingDist (toBlockArray F m n u) (toBlockArray F m n v)`. -/
theorem blockDist_eq_hammingDist_toBlockArray (m n : ℕ) {F : Type*} [Semiring F] [DecidableEq F]
    (u v : Fin (m * n) → F) :
    blockDist m n u v = hammingDist (toBlockArray F m n u) (toBlockArray F m n v) := by
  rw [blockDist_def, hammingDist]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, funext_iff,
    toBlockArray_apply, not_forall]

/-- Minimum block distance of `C` equals `Set.hammingMinDist (toBlockArrayLinearCode F m n C)`. -/
theorem blockMinDist_eq_hammingMinDist_toBlockArrayLinearCode (m n : ℕ) {F : Type*}
    [Semiring F] [DecidableEq F] (C : TauCeti.LinearCode F (Fin (m * n))) :
    blockMinDist m n (C : Set (Fin (m * n) → F)) =
      Set.hammingMinDist (toBlockArrayLinearCode F m n C : Set (Fin n → Fin m → F)) := by
  rw [blockMinDist_def, Set.hammingMinDist_def]; congr 1; ext d; constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨toBlockArray F m n x, Submodule.mem_map_of_mem hx, toBlockArray F m n y,
      Submodule.mem_map_of_mem hy, (toBlockArray F m n).injective.ne hxy,
      (blockDist_eq_hammingDist_toBlockArray m n x y).symm⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    rw [SetLike.mem_coe, mem_toBlockArrayLinearCode] at hx hy
    exact ⟨(toBlockArray F m n).symm x, hx, (toBlockArray F m n).symm y, hy,
      (toBlockArray F m n).symm.injective.ne hxy,
      by rw [blockDist_eq_hammingDist_toBlockArray]; simp⟩

/-- Minimum block distance bounds `blockDist m n x y` for distinct `x, y ∈ C`. -/
theorem blockMinDist_le {m n : ℕ} {F : Type*} [DecidableEq F]
    {C : Set (Fin (m * n) → F)} {x y : Fin (m * n) → F}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) : blockMinDist m n C ≤ blockDist m n x y :=
  Nat.sInf_le ⟨x, hx, y, hy, hxy, rfl⟩

/-- Minimum block distance bounds `blockWeight m n c` for `c ∈ C`, `c ≠ 0`. -/
theorem blockMinDist_le_blockWeight {m n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin (m * n))} {c : Fin (m * n) → F} (hc : c ∈ C) (hc0 : c ≠ 0) :
    blockMinDist m n (C : Set (Fin (m * n) → F)) ≤ blockWeight m n c := by
  have h := blockMinDist_le (m := m) (n := n) hc C.zero_mem hc0
  rwa [blockDist_eq_blockWeight_sub, sub_zero] at h

/-- Every nontrivial code attains its minimum block distance. -/
theorem exists_blockDist_eq_blockMinDist {m n : ℕ} {F : Type*} [DecidableEq F]
    {C : Set (Fin (m * n) → F)} (hC : C.Nontrivial) :
    ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ blockDist m n x y = blockMinDist m n C := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ blockDist m n x y = d})
    ⟨_, x, hx, y, hy, hxy, rfl⟩

/-- Lower-bound characterization for minimum block distance of a nontrivial code. -/
theorem le_blockMinDist_iff {m n : ℕ} {F : Type*} [DecidableEq F]
    {C : Set (Fin (m * n) → F)} (hC : C.Nontrivial) {d : ℕ} :
    d ≤ blockMinDist m n C ↔ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ blockDist m n x y := by
  refine ⟨fun hd x hx y hy hxy ↦ hd.trans (blockMinDist_le hx hy hxy), fun hd ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := exists_blockDist_eq_blockMinDist hC
  exact hdist ▸ hd x hx y hy hxy

/-- Every nonzero linear code attains `blockMinDist` as `blockWeight m n c` for some `c ≠ 0`. -/
theorem exists_blockWeight_eq_blockMinDist {m n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin (m * n))} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ blockWeight m n c = blockMinDist m n (C : Set (Fin (m * n) → F)) := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ :=
    exists_blockDist_eq_blockMinDist (C := (C : Set _)) ⟨z, hz, 0, C.zero_mem, hz0⟩
  exact ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy,
    by rw [← blockDist_eq_blockWeight_sub, hdist]⟩

/-- Lower-bound characterization for `blockMinDist` of a nonzero linear code via `blockWeight`. -/
theorem le_blockMinDist_iff_blockWeight {m n : ℕ} {F : Type*} [Ring F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin (m * n))} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ blockMinDist m n (C : Set (Fin (m * n) → F)) ↔
      ∀ c ∈ C, c ≠ 0 → d ≤ blockWeight m n c := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  rw [le_blockMinDist_iff (C := (C : Set (Fin (m * n) → F))) (d := d)
    ⟨z, hz, 0, C.zero_mem, hz0⟩]
  refine ⟨fun h c hc hc0 ↦ ?_, fun h x hx y hy hxy ↦ ?_⟩
  · have h1 := h c hc 0 C.zero_mem hc0; rwa [blockDist_eq_blockWeight_sub, sub_zero] at h1
  · rw [blockDist_eq_blockWeight_sub]; exact h (x - y) (C.sub_mem hx hy) (sub_ne_zero.mpr hxy)

/-- Minimum block distance of any code in `Fin (m * n) → F` is at most `n`. -/
theorem blockMinDist_le_card {m n : ℕ} {F : Type*} [DecidableEq F]
    (C : Set (Fin (m * n) → F)) : blockMinDist m n C ≤ n := by
  rcases C.subsingleton_or_nontrivial with hC | ⟨x, hx, y, hy, hxy⟩
  · have hempty : {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ blockDist m n x y = d} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hC hx hy)
    rw [blockMinDist_def, hempty, Nat.sInf_empty]; exact Nat.zero_le n
  · exact (blockMinDist_le hx hy hxy).trans (blockDist_le m n x y)

end BlockMetric

/-! ### Juxtaposition, extended code, support, effective length, and parameter classes -/

section CodeOperationsAndSums

/-- Juxtaposition code $C_0 \times \cdots \times C_{m-1}$ of vectors whose `r`-th block lies in
`C r`. -/
def juxtaposeCodes {F : Type*} [Semiring F] {m n : ℕ}
    (C : Fin m → TauCeti.LinearCode F (Fin n)) : TauCeti.LinearCode F (Fin (m * n)) where
  carrier := {v | ∀ r : Fin m, (fun i ↦ v (finProdFinEquiv (r, i))) ∈ C r}
  zero_mem' r := (C r).zero_mem
  add_mem' hu hv r := (C r).add_mem (hu r) (hv r)
  smul_mem' _ _ hv r := (C r).smul_mem _ (hv r)

/-- Definitional expansion of `juxtaposeCodes`. -/
theorem juxtaposeCodes_def {F : Type*} [Semiring F] {m n : ℕ}
    (C : Fin m → TauCeti.LinearCode F (Fin n)) :
    (juxtaposeCodes C : Set (Fin (m * n) → F)) =
      {v | ∀ r : Fin m, (fun i ↦ v (finProdFinEquiv (r, i))) ∈ C r} := by rfl

/-- Membership characterization for `juxtaposeCodes`. -/
@[simp, grind =] theorem mem_juxtaposeCodes {F : Type*} [Semiring F] {m n : ℕ}
    {C : Fin m → TauCeti.LinearCode F (Fin n)} {v : Fin (m * n) → F} :
    v ∈ juxtaposeCodes C ↔ ∀ r : Fin m, (fun i ↦ v (finProdFinEquiv (r, i))) ∈ C r := by rfl

/-- Parity extension $\widehat{C}$ of `C : TauCeti.LinearCode F (Fin n)` to `Fin (n + 1) → F`,
placing the negative coordinate sum $-\sum_{i=0}^{n-1} c_i$ in the final coordinate `Fin.last n`
and `c` on `Fin.castSucc` (`0 .. n-1`). -/
noncomputable def extendedCode {F : Type*} [Ring F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) : TauCeti.LinearCode F (Fin (n + 1)) where
  carrier := {v | (fun i : Fin n ↦ v i.castSucc) ∈ C ∧ v (Fin.last n) = -∑ i : Fin n, v i.castSucc}
  zero_mem' := ⟨C.zero_mem, by simp⟩
  add_mem' {u w} hu hw := by
    refine ⟨C.add_mem hu.1 hw.1, ?_⟩
    simp [hu.2, hw.2, Finset.sum_add_distrib, neg_add_rev, add_comm]
  smul_mem' a {u} hu := by
    refine ⟨C.smul_mem a hu.1, ?_⟩
    simp [hu.2, Finset.mul_sum]

/-- Definitional expansion of `extendedCode`. -/
theorem extendedCode_def {F : Type*} [Ring F] {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) :
    (extendedCode C : Set (Fin (n + 1) → F)) =
      {v | (fun i : Fin n ↦ v i.castSucc) ∈ C ∧ v (Fin.last n) = -∑ i : Fin n, v i.castSucc} :=
  by rfl

/-- Membership characterization for `extendedCode` matching Eq. (2) of the source paper. -/
@[simp, grind =] theorem mem_extendedCode {F : Type*} [Ring F] {n : ℕ}
    {C : TauCeti.LinearCode F (Fin n)} {v : Fin (n + 1) → F} :
    v ∈ extendedCode C ↔
      (fun i : Fin n ↦ v i.castSucc) ∈ C ∧ v (Fin.last n) = -∑ i : Fin n, v i.castSucc := by rfl

/-- Extending a codeword `c : Fin n → F` by appending `-∑ i, c i` at `Fin.last n`. -/
def extendWord {F : Type*} [Ring F] {n : ℕ} (c : Fin n → F) : Fin (n + 1) → F :=
  Fin.snoc c (-∑ i : Fin n, c i)

/-- Definitional expansion of `extendWord`. -/
theorem extendWord_def {F : Type*} [Ring F] {n : ℕ} (c : Fin n → F) :
    extendWord c = Fin.snoc c (-∑ i : Fin n, c i) := by rfl

/-- Evaluation of `extendWord` on `Fin.castSucc i`. -/
@[simp, grind =] theorem extendWord_castSucc {F : Type*} [Ring F] {n : ℕ} (c : Fin n → F)
    (i : Fin n) : extendWord c i.castSucc = c i := by
  simp [extendWord_def]

/-- Evaluation of `extendWord` at `Fin.last n`. -/
@[simp, grind =] theorem extendWord_last {F : Type*} [Ring F] {n : ℕ} (c : Fin n → F) :
    extendWord c (Fin.last n) = -∑ i : Fin n, c i := by
  simp [extendWord_def]

/-- Linear equivalence between `C` and `extendedCode C`. -/
def extendedCodeEquiv {F : Type*} [Ring F] {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) :
    C ≃ₗ[F] extendedCode C where
  toFun c := ⟨extendWord c.1, by simp [c.2]⟩
  invFun v := ⟨fun i ↦ v.1 i.castSucc, v.2.1⟩
  left_inv c := by ext i; simp
  right_inv v := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [v.2.2]
    · simp
  map_add' u w := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [Finset.sum_add_distrib, neg_add_rev, add_comm]
    · simp
  map_smul' a u := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp [Finset.mul_sum]
    · simp

/-- Parity extension preserves dimension over a field. -/
@[simp] theorem finrank_extendedCode {F : Type*} [Field F] {n : ℕ}
    (C : TauCeti.LinearCode F (Fin n)) :
    Module.finrank F (extendedCode C) = Module.finrank F C :=
  (extendedCodeEquiv C).symm.finrank_eq

/-- Support $\mathrm{Supp}(\mathbf{c})$ of a word `c : Fin n → F`. -/
def codewordSupport {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (c : Fin n → F) :
    Finset (Fin n) := Finset.univ.filter fun i ↦ c i ≠ 0

/-- Definitional expansion of `codewordSupport`. -/
theorem codewordSupport_def {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (c : Fin n → F) :
    codewordSupport c = Finset.univ.filter fun i ↦ c i ≠ 0 := by rfl

/-- Membership characterization for `codewordSupport`. -/
@[simp, grind =] theorem mem_codewordSupport {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    {c : Fin n → F} {i : Fin n} : i ∈ codewordSupport c ↔ c i ≠ 0 := by
  simp [codewordSupport_def]

/-- Support $\mathrm{Supp}(C)$ of a code `C : Set (Fin n → F)`. -/
noncomputable def codeSupport {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (C : Set (Fin n → F)) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ ∃ c ∈ C, i ∈ codewordSupport c)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `codeSupport`. -/
theorem codeSupport_def {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (C : Set (Fin n → F)) :
    codeSupport C = @Finset.filter (Fin n) (fun i ↦ ∃ c ∈ C, i ∈ codewordSupport c)
      (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `codeSupport`. -/
@[simp, grind =] theorem mem_codeSupport {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    {C : Set (Fin n → F)} {i : Fin n} : i ∈ codeSupport C ↔ ∃ c ∈ C, c i ≠ 0 := by
  rw [codeSupport_def, @Finset.mem_filter (Fin n) (s := Finset.univ)
    (p := fun i ↦ ∃ c ∈ C, i ∈ codewordSupport c) (Classical.decPred _) i]; simp

/-- Effective length $n(C) = |\mathrm{Supp}(C)|$ of `C : Set (Fin n → F)`. -/
noncomputable def effectiveLength {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (C : Set (Fin n → F)) : ℕ := (codeSupport C).card

/-- Definitional expansion of `effectiveLength`. -/
theorem effectiveLength_def {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (C : Set (Fin n → F)) :
    effectiveLength C = (codeSupport C).card := by rfl

/-- Effective length of a code in `Fin n → F` is at most `n`. -/
theorem effectiveLength_le {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (C : Set (Fin n → F)) :
    effectiveLength C ≤ n :=
  (@Finset.card_filter_le (Fin n) Finset.univ _ (Classical.decPred _)).trans_eq
    (Fintype.card_fin n)

/-- A code in `Fin n → F` is full length when `effectiveLength C = n`. -/
def IsFullLength {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (C : Set (Fin n → F)) : Prop :=
  effectiveLength C = n

/-- Definitional expansion of `IsFullLength`. -/
theorem isFullLength_def {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (C : Set (Fin n → F)) :
    IsFullLength C ↔ effectiveLength C = n := by rfl

/-- Full-length characterization via coordinate support. -/
theorem isFullLength_iff {F : Type*} [Zero F] [DecidableEq F] {n : ℕ} (C : Set (Fin n → F)) :
    IsFullLength C ↔ ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0 := by
  suffices h : (codeSupport C).card = (Finset.univ : Finset (Fin n)).card ↔
      ∀ i : Fin n, ∃ c ∈ C, c i ≠ 0 by simpa [isFullLength_def, effectiveLength_def] using h
  rw [codeSupport_def, @Finset.card_filter_eq_iff (Fin n) (s := Finset.univ)
    (p := fun i ↦ ∃ c ∈ C, i ∈ codewordSupport c) (Classical.decPred _)]; simp

/-- Projective cardinality sum $N_m = \sum_{i=0}^{m-1} q^i$. -/
@[expose]
def projSum (q m : ℕ) : ℕ := ∑ i ∈ Finset.range m, q ^ i

/-- Definitional expansion of `projSum`. -/
theorem projSum_def (q m : ℕ) : projSum q m = ∑ i ∈ Finset.range m, q ^ i := by rfl

/-- `projSum q 0 = 0`. -/
@[simp, grind =] theorem projSum_zero (q : ℕ) : projSum q 0 = 0 := by simp [projSum_def]

/-- `projSum q 1 = 1`. -/
theorem projSum_one (q : ℕ) : projSum q 1 = 1 := by simp [projSum_def]

/-- One-step recursion for `projSum`. -/
@[simp, grind =] theorem projSum_succ (q m : ℕ) : projSum q (m + 1) = projSum q m + q ^ m :=
  Finset.sum_range_succ (fun i ↦ q ^ i) m

/-- Geometric sum identity `(q - 1) * projSum q m = q ^ m - 1` for `1 ≤ q`. -/
theorem sub_one_mul_projSum {q : ℕ} (hq : 1 ≤ q) (m : ℕ) : (q - 1) * projSum q m = q ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [projSum_succ, mul_add, ih, pow_succ']
    have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q hq
    have h2 : q ^ m ≤ q * q ^ m := Nat.le_mul_of_pos_left (q ^ m) hq
    have hmul : (q - 1) * q ^ m = q * q ^ m - q ^ m := Nat.sub_one_mul q (q ^ m)
    omega

/-- Block Griesmer sum $g_{q, m}(k, d) = \sum_{i=0}^{k-1} \lceil \frac{q^{m-1} d}{q^i} \rceil$.
-/
@[expose]
def blockGriesmerBound (q m k d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (q ^ (m - 1) * d + q ^ i - 1) / q ^ i

/-- Definitional expansion of `blockGriesmerBound`. -/
theorem blockGriesmerBound_def (q m k d : ℕ) :
    blockGriesmerBound q m k d =
      ∑ i ∈ Finset.range k, (q ^ (m - 1) * d + q ^ i - 1) / q ^ i := by rfl

/-- Reduction of `blockGriesmerBound` to `TauCeti.griesmerBound`. -/
theorem blockGriesmerBound_eq_griesmerBound (q m k d : ℕ) :
    blockGriesmerBound q m k d = TauCeti.griesmerBound q k (q ^ (m - 1) * d) := by
  rw [blockGriesmerBound_def, TauCeti.griesmerBound_def]

/-- `blockGriesmerBound q m 1 d = q ^ (m - 1) * d`. -/
@[simp, grind =] theorem blockGriesmerBound_one (q m d : ℕ) :
    blockGriesmerBound q m 1 d = q ^ (m - 1) * d := by simp [blockGriesmerBound_def]

/-- `blockGriesmerBound q 1 k d = TauCeti.griesmerBound q k d`. -/
@[simp, grind =] theorem blockGriesmerBound_one_block (q k d : ℕ) :
    blockGriesmerBound q 1 k d = TauCeti.griesmerBound q k d := by
  simp [blockGriesmerBound_eq_griesmerBound]

/-- One-step recursion for `blockGriesmerBound` in `k` (`1 ≤ q`). -/
theorem blockGriesmerBound_succ {q : ℕ} (hq : 1 ≤ q) (m k d : ℕ) :
    blockGriesmerBound q m (k + 1) d =
      q ^ (m - 1) * d + TauCeti.griesmerBound q k ((q ^ (m - 1) * d + q - 1) / q) := by
  rw [blockGriesmerBound_eq_griesmerBound]
  exact TauCeti.griesmerBound_succ hq k (q ^ (m - 1) * d)

/-- Splitting off the top `(k - 1)`-th term of `blockGriesmerBound q m k d` (`1 ≤ k`). -/
theorem blockGriesmerBound_succ_right {k : ℕ} (hk : 1 ≤ k) (q m d : ℕ) :
    blockGriesmerBound q m k d =
      blockGriesmerBound q m (k - 1) d + (q ^ (m - 1) * d + q ^ (k - 1) - 1) / q ^ (k - 1) := by
  conv_lhs => rw [blockGriesmerBound_def, ← Nat.sub_add_cancel hk, Finset.sum_range_succ]
  rfl

/-- Monotonicity of `blockGriesmerBound` in `d`. -/
theorem blockGriesmerBound_mono_dist {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (q m k : ℕ) :
    blockGriesmerBound q m k d₁ ≤ blockGriesmerBound q m k d₂ := by
  rw [blockGriesmerBound_eq_griesmerBound, blockGriesmerBound_eq_griesmerBound]
  exact TauCeti.griesmerBound_mono_right (Nat.mul_le_mul_left _ hd) q k

/-- An `[(n, m), k, d_m]_q` linear block metric code is **block MDS** if `1 ≤ m`, `C ≠ ⊥`, and it
attains the block Singleton bound `m * d_m + k = m * (n + 1)` (equivalently
`d_m = n - k / m + 1` in `ℚ`). -/
def IsBlockMDS {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) : Prop :=
  1 ≤ m ∧ C ≠ ⊥ ∧
    m * blockMinDist m n (C : Set (Fin (m * n) → F)) + Module.finrank F C = m * (n + 1)

/-- Definitional expansion of `IsBlockMDS`. -/
theorem isBlockMDS_def {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    IsBlockMDS C ↔ 1 ≤ m ∧ C ≠ ⊥ ∧
      m * blockMinDist m n (C : Set (Fin (m * n) → F)) + Module.finrank F C = m * (n + 1) := by rfl

/-- An `[(n, m), k, d_m]_q` linear block metric code is **fractional MDS** if `1 ≤ m`, `C ≠ ⊥`,
and `d_m = n - ⌈k / m⌉ + 1`. -/
def IsFractionalBlockMDS {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) : Prop :=
  1 ≤ m ∧ C ≠ ⊥ ∧
    blockMinDist m n (C : Set (Fin (m * n) → F)) =
      n - (Module.finrank F C + m - 1) / m + 1

/-- Definitional expansion of `IsFractionalBlockMDS`. -/
theorem isFractionalBlockMDS_def {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    IsFractionalBlockMDS C ↔ 1 ≤ m ∧ C ≠ ⊥ ∧
      blockMinDist m n (C : Set (Fin (m * n) → F)) =
        n - (Module.finrank F C + m - 1) / m + 1 := by rfl

/-- An `[(n, m), k, d_m]_q` linear block metric code is a **block Griesmer code** if `1 ≤ m`,
`C ≠ ⊥`, and `n * N_m = g_{q, m}(k, d_m)`. -/
def IsBlockGriesmerCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) : Prop :=
  1 ≤ m ∧ C ≠ ⊥ ∧
    n * projSum (Fintype.card F) m =
      blockGriesmerBound (Fintype.card F) m (Module.finrank F C)
        (blockMinDist m n (C : Set (Fin (m * n) → F)))

/-- Definitional expansion of `IsBlockGriesmerCode`. -/
theorem isBlockGriesmerCode_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    IsBlockGriesmerCode C ↔ 1 ≤ m ∧ C ≠ ⊥ ∧
      n * projSum (Fintype.card F) m =
        blockGriesmerBound (Fintype.card F) m (Module.finrank F C)
          (blockMinDist m n (C : Set (Fin (m * n) → F))) := by rfl

/-- An `[(n, m), k, d_m]_q` linear block metric code `C` is **optimal** if no `[(n, m), k, d_m + 1]`
linear block metric code exists over `F`. -/
def IsOptimalBlockCode {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) : Prop :=
  ¬ ∃ D : TauCeti.LinearCode F (Fin (m * n)),
    Module.finrank F D = Module.finrank F C ∧
      blockMinDist m n (D : Set (Fin (m * n) → F)) =
        blockMinDist m n (C : Set (Fin (m * n) → F)) + 1

/-- Definitional expansion of `IsOptimalBlockCode`. -/
theorem isOptimalBlockCode_def {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    IsOptimalBlockCode C ↔
      ¬ ∃ D : TauCeti.LinearCode F (Fin (m * n)),
        Module.finrank F D = Module.finrank F C ∧
          blockMinDist m n (D : Set (Fin (m * n) → F)) =
            blockMinDist m n (C : Set (Fin (m * n) → F)) + 1 := by rfl

end CodeOperationsAndSums

end Papers.arxiv_2511_15207
