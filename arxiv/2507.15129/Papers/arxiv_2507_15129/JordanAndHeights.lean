module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Counting Matrices in SL3(Z)
   with Fixed Completely Split Character Polynomial: Preliminary Upper Bounds",
   arXiv:2507.15129, https://arxiv.org/abs/2507.15129. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2507_15129.GeneralDim
public import Papers.arxiv_2507_15129.UnipotentCubic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic
public import TauCeti.LinearAlgebra.End.JordanChain.Partition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jordan Partition Strata and Entrywise $\ell^p$ Height Equivalence

This module formalizes Sections 7 (`sec:jordan-refined`) and 8 (`sec:heights`) of Igor Rivin,
*Counting Matrices in $\mathrm{SL}_3(\mathbb{Z})$ with Fixed Completely Split Character Polynomial:
Preliminary Upper Bounds* (`arXiv:2507.15129`).

## Main declarations

* `Papers.arxiv_2507_15129.InJordanStratum` and
  `Papers.arxiv_2507_15129.jordanStratumCount`: define the stratum of matrices in
  $\mathrm{SL}_{a+b}(\mathbb{Z})$ with characteristic polynomial $(x - 1)^a (x + 1)^b$ whose
  rational generalized eigenspaces at $+1$ and $-1$ have prescribed Jordan partitions
  $(\lambda^{(+)}, \lambda^{(-)})$ via `Module.End.jordanPartition`, together with concrete
  inhabitants `inJordanStratum_semisimple` and `inJordanStratum_unipotentUpperTri_101`.
* `Papers.arxiv_2507_15129.jordan_block_param_identity`,
  `Papers.arxiv_2507_15129.partition_param_identity`,
  `Papers.arxiv_2507_15129.two_partition_param_identity`, and
  `Papers.arxiv_2507_15129.not_literal_lem_free_entries_jordan_normalized`: formalize Lemma 7.1
  (`lem:free-entries-jordan`), establishing the exact block-sum identity
  $\sum_i \binom{\lambda_i}{2} + \sum_{i < j} \lambda_i \lambda_j = \binom{m}{2}$ while refuting the
  claim that normalizing internal Jordan blocks leaves $\binom{a+b}{2}$ free cross-block entries
  when a nontrivial Jordan block is present.
* `Papers.arxiv_2507_15129.indiscrete3_stratum_lower_bound_log` and
  `Papers.arxiv_2507_15129.not_literal_cor_jordan_refined`: prove that the single regular
  unipotent Jordan stratum $\lambda^{(+)} = (3), \lambda^{(-)} = \emptyset$ in
  $\mathrm{SL}_3(\mathbb{Z})$ contains at least $\frac{1}{96} H^3 \log H$ matrices of height at
  most $H$ ($H \ge 3$), refuting the Section 7 Corollary.
* `Papers.arxiv_2507_15129.infHeight_le_lpHeight`,
  `Papers.arxiv_2507_15129.lpHeight_le_rpow_infHeight`,
  `Papers.arxiv_2507_15129.frobeniusHeight_bounds`,
  `Papers.arxiv_2507_15129.charpolyCount_lp_sandwich`, and
  `Papers.arxiv_2507_15129.not_isBigO_splitTwoEigen_countLp`: establish the entrywise $\ell^p$
  and Frobenius height norm equivalences of Section 8 and transfer the $\Omega(H^{\binom{n}{2}}
  \log H)$ lower bound and non-$O(H^{\binom{n}{2}})$ asymptotics to all $\ell^p$ heights
  ($p \ge 1$).

## Source correspondence

* `main.tex` lines 392--418 (`sec:jordan-refined`,
  `lem:free-entries-jordan`, and the Section 7 Corollary).
* `main.tex` lines 421--431 (`sec:heights`).

## Formalization Notes

See `README.md#formalization-notes` for details on `lem:free-entries-jordan` and the Section 7
Corollary.
-/

public section

namespace Papers.arxiv_2507_15129

open Matrix Polynomial Filter Asymptotics

/-! ### Section 7: Jordan partition strata for $(x - 1)^a (x + 1)^b$ -/

/-- Rational linear endomorphism of `Fin n → ℚ` induced by $A \in \mathrm{SL}_n(\mathbb{Z})$. -/
noncomputable def qLinOfSL {n : ℕ} (A : SpecialLinearGroup (Fin n) ℤ) :
    Module.End ℚ (Fin n → ℚ) :=
  Matrix.toLin' ((A : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ))

/-- Generalized $+1$-eigenspace $\ker((A_{\mathbb{Q}} - I)^a)$ inside `Fin (a + b) → ℚ`. -/
noncomputable def genEigenspacePlus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    Submodule ℚ (Fin (a + b) → ℚ) :=
  LinearMap.ker ((qLinOfSL A - 1) ^ a)

/-- Generalized $-1$-eigenspace $\ker((A_{\mathbb{Q}} + I)^b)$ inside `Fin (a + b) → ℚ`. -/
noncomputable def genEigenspaceMinus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    Submodule ℚ (Fin (a + b) → ℚ) :=
  LinearMap.ker ((qLinOfSL A + 1) ^ b)

private theorem mapsTo_ker_pow_self {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (g : Module.End K V) (m : ℕ) :
    ∀ x ∈ LinearMap.ker (g ^ m), g x ∈ LinearMap.ker (g ^ m) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  have hcomm : (g ^ m) (g x) = g ((g ^ m) x) := by
    change ((g ^ m) * g) x = (g * (g ^ m)) x
    rw [← pow_succ, ← pow_succ']
  rw [hcomm, hx, map_zero]

private theorem restrict_pow_val {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (g : Module.End K V) {S : Submodule K V} (hS : ∀ x ∈ S, g x ∈ S) :
    ∀ (k : ℕ) (v : S), (((LinearMap.restrict g hS) ^ k) v).1 = ((g ^ k) v.1)
  | 0, v => rfl
  | k + 1, v => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.restrict_apply]
    exact congrArg g (restrict_pow_val g hS k v)

private theorem mapsTo_genEigenspacePlus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    ∀ x ∈ genEigenspacePlus a b A, (qLinOfSL A - 1) x ∈ genEigenspacePlus a b A :=
  mapsTo_ker_pow_self (qLinOfSL A - 1) a

private theorem mapsTo_genEigenspaceMinus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    ∀ x ∈ genEigenspaceMinus a b A, (qLinOfSL A + 1) x ∈ genEigenspaceMinus a b A :=
  mapsTo_ker_pow_self (qLinOfSL A + 1) b

/-- Restriction of $A_{\mathbb{Q}} - I$ to `genEigenspacePlus a b A`. -/
noncomputable def nilpotentPartPlus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    Module.End ℚ (genEigenspacePlus a b A) :=
  LinearMap.restrict (qLinOfSL A - 1) (mapsTo_genEigenspacePlus a b A)

/-- Restriction of $A_{\mathbb{Q}} + I$ to `genEigenspaceMinus a b A`. -/
noncomputable def nilpotentPartMinus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    Module.End ℚ (genEigenspaceMinus a b A) :=
  LinearMap.restrict (qLinOfSL A + 1) (mapsTo_genEigenspaceMinus a b A)

private theorem nilpotentPartPlus_pow_val (a b k : ℕ)
    (A : SpecialLinearGroup (Fin (a + b)) ℤ) (v : genEigenspacePlus a b A) :
    (((nilpotentPartPlus a b A) ^ k) v).1 = ((qLinOfSL A - 1) ^ k) v.1 :=
  restrict_pow_val (qLinOfSL A - 1) (mapsTo_genEigenspacePlus a b A) k v

private theorem nilpotentPartMinus_pow_val (a b k : ℕ)
    (A : SpecialLinearGroup (Fin (a + b)) ℤ) (v : genEigenspaceMinus a b A) :
    (((nilpotentPartMinus a b A) ^ k) v).1 = ((qLinOfSL A + 1) ^ k) v.1 :=
  restrict_pow_val (qLinOfSL A + 1) (mapsTo_genEigenspaceMinus a b A) k v

/-- `nilpotentPartPlus a b A` is nilpotent of index at most $a$. -/
theorem isNilpotent_nilpotentPartPlus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    IsNilpotent (nilpotentPartPlus a b A) := by
  refine ⟨a, ?_⟩
  ext v u
  have hv : ((qLinOfSL A - 1) ^ a) v.1 = 0 := v.2
  have hval := congrArg (fun f : Fin (a + b) → ℚ ↦ f u) (nilpotentPartPlus_pow_val a b a A v)
  simpa [hv] using hval

/-- `nilpotentPartMinus a b A` is nilpotent of index at most $b$. -/
theorem isNilpotent_nilpotentPartMinus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    IsNilpotent (nilpotentPartMinus a b A) := by
  refine ⟨b, ?_⟩
  ext v u
  have hv : ((qLinOfSL A + 1) ^ b) v.1 = 0 := v.2
  have hval := congrArg (fun f : Fin (a + b) → ℚ ↦ f u) (nilpotentPartMinus_pow_val a b b A v)
  simpa [hv] using hval

/-- Multiset of Jordan block sizes of $A_{\mathbb{Q}}$ at eigenvalue $+1$. -/
noncomputable def jordanPartsPlus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    Multiset ℕ :=
  ((nilpotentPartPlus a b A).jordanPartition (isNilpotent_nilpotentPartPlus a b A)).parts

/-- Multiset of Jordan block sizes of $A_{\mathbb{Q}}$ at eigenvalue $-1$. -/
noncomputable def jordanPartsMinus (a b : ℕ) (A : SpecialLinearGroup (Fin (a + b)) ℤ) :
    Multiset ℕ :=
  ((nilpotentPartMinus a b A).jordanPartition (isNilpotent_nilpotentPartMinus a b A)).parts

/-- Membership of $A \in \mathrm{SL}_{a+b}(\mathbb{Z})$ in the Jordan stratum indexed by partitions
$\lambda^{(+)} \vdash a$ and $\lambda^{(-)} \vdash b$. -/
def InJordanStratum {a b : ℕ} (lamPlus : a.Partition) (lamMinus : b.Partition)
    (A : SpecialLinearGroup (Fin (a + b)) ℤ) : Prop :=
  (A : Matrix (Fin (a + b)) (Fin (a + b)) ℤ).charpoly = splitTwoEigenPoly a b ∧
    jordanPartsPlus a b A = lamPlus.parts ∧
    jordanPartsMinus a b A = lamMinus.parts

@[simp]
theorem inJordanStratum_iff {a b : ℕ} {lamPlus : a.Partition} {lamMinus : b.Partition}
    {A : SpecialLinearGroup (Fin (a + b)) ℤ} :
    InJordanStratum lamPlus lamMinus A ↔
      (A : Matrix (Fin (a + b)) (Fin (a + b)) ℤ).charpoly = splitTwoEigenPoly a b ∧
        jordanPartsPlus a b A = lamPlus.parts ∧
        jordanPartsMinus a b A = lamMinus.parts := by
  rfl

/-- Counting function for matrices in a fixed Jordan stratum $(\lambda^{(+)}, \lambda^{(-)})$ with
supremum height at most $H$. -/
noncomputable def jordanStratumCount {a b : ℕ}
    (lamPlus : a.Partition) (lamMinus : b.Partition) (H : ℝ) : ℕ :=
  Set.ncard {A : SpecialLinearGroup (Fin (a + b)) ℤ |
    InJordanStratum lamPlus lamMinus A ∧
      infHeight (A : Matrix (Fin (a + b)) (Fin (a + b)) ℤ) ≤ H}

theorem jordanStratumCount_def {a b : ℕ}
    (lamPlus : a.Partition) (lamMinus : b.Partition) (H : ℝ) :
    jordanStratumCount lamPlus lamMinus H =
      Set.ncard {A : SpecialLinearGroup (Fin (a + b)) ℤ |
        InJordanStratum lamPlus lamMinus A ∧
          infHeight (A : Matrix (Fin (a + b)) (Fin (a + b)) ℤ) ≤ H} := by
  rfl

/-! ### Constructive Jordan stratum producers (`R17a`) -/

private theorem qLinOfSL_upperBlock_zero_inl {a b : ℕ} (hb : Even b)
    (v : Fin (a + b) → ℚ) (i : Fin a) :
    qLinOfSL (upperBlockSL hb 0 0 0
      (isStrictlyUpperTriangularInt_zero (Fin a)) (isStrictlyUpperTriangularInt_zero (Fin b))) v
        (finSumFinEquiv (Sum.inl i)) =
      v (finSumFinEquiv (Sum.inl i)) := by
  unfold qLinOfSL
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inl i))]
  · rw [coe_upperBlockSL, upperBlockMatrix_def, Matrix.map_apply, Matrix.submatrix_apply,
      finSumFinEquiv.symm_apply_apply]
    simp
  · intro u _ hu
    obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
    rw [coe_upperBlockSL, upperBlockMatrix_def, Matrix.map_apply, Matrix.submatrix_apply,
      finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
    match su with
    | Sum.inl i' =>
      have hne : i ≠ i' := fun h ↦ hu (congrArg (finSumFinEquiv ∘ Sum.inl) h.symm)
      simp [Matrix.one_apply_ne hne]
    | Sum.inr _ => simp
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem qLinOfSL_upperBlock_zero_inr {a b : ℕ} (hb : Even b)
    (v : Fin (a + b) → ℚ) (j : Fin b) :
    qLinOfSL (upperBlockSL hb 0 0 0
      (isStrictlyUpperTriangularInt_zero (Fin a)) (isStrictlyUpperTriangularInt_zero (Fin b))) v
        (finSumFinEquiv (Sum.inr j)) =
      -v (finSumFinEquiv (Sum.inr j)) := by
  unfold qLinOfSL
  rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (finSumFinEquiv (Sum.inr j))]
  · rw [coe_upperBlockSL, upperBlockMatrix_def, Matrix.map_apply, Matrix.submatrix_apply,
      finSumFinEquiv.symm_apply_apply]
    simp
  · intro u _ hu
    obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
    rw [coe_upperBlockSL, upperBlockMatrix_def, Matrix.map_apply, Matrix.submatrix_apply,
      finSumFinEquiv.symm_apply_apply, finSumFinEquiv.symm_apply_apply]
    match su with
    | Sum.inl _ => simp
    | Sum.inr j' =>
      have hne : j ≠ j' := fun h ↦ hu (congrArg (finSumFinEquiv ∘ Sum.inr) h.symm)
      simp [Matrix.one_apply_ne hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem sub_one_pow_upperBlock_zero {a b : ℕ} (hb : Even b) :
    ∀ (k : ℕ) (v : Fin (a + b) → ℚ),
      (∀ i : Fin a, 1 ≤ k →
        (((qLinOfSL (upperBlockSL hb 0 0 0
          (isStrictlyUpperTriangularInt_zero (Fin a))
          (isStrictlyUpperTriangularInt_zero (Fin b))) - 1) ^ k) v)
            (finSumFinEquiv (Sum.inl i)) = 0) ∧
      (∀ j : Fin b,
        (((qLinOfSL (upperBlockSL hb 0 0 0
          (isStrictlyUpperTriangularInt_zero (Fin a))
          (isStrictlyUpperTriangularInt_zero (Fin b))) - 1) ^ k) v)
            (finSumFinEquiv (Sum.inr j)) =
          (-2 : ℚ) ^ k * v (finSumFinEquiv (Sum.inr j)))
  | 0, v => ⟨fun _ hk ↦ by omega, fun _ ↦ by simp⟩
  | k + 1, v => by
    rcases sub_one_pow_upperBlock_zero hb k v with ⟨_, hinr⟩
    refine ⟨?_, ?_⟩
    · intro i _
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply,
        qLinOfSL_upperBlock_zero_inl, sub_self]
    · intro j
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply,
        qLinOfSL_upperBlock_zero_inr, hinr j]
      ring

private theorem add_one_pow_upperBlock_zero {a b : ℕ} (hb : Even b) :
    ∀ (k : ℕ) (v : Fin (a + b) → ℚ),
      (∀ i : Fin a,
        (((qLinOfSL (upperBlockSL hb 0 0 0
          (isStrictlyUpperTriangularInt_zero (Fin a))
          (isStrictlyUpperTriangularInt_zero (Fin b))) + 1) ^ k) v)
            (finSumFinEquiv (Sum.inl i)) =
          (2 : ℚ) ^ k * v (finSumFinEquiv (Sum.inl i))) ∧
      (∀ j : Fin b, 1 ≤ k →
        (((qLinOfSL (upperBlockSL hb 0 0 0
          (isStrictlyUpperTriangularInt_zero (Fin a))
          (isStrictlyUpperTriangularInt_zero (Fin b))) + 1) ^ k) v)
            (finSumFinEquiv (Sum.inr j)) = 0)
  | 0, v => ⟨fun _ ↦ by simp, fun _ hk ↦ by omega⟩
  | k + 1, v => by
    rcases add_one_pow_upperBlock_zero hb k v with ⟨hinl, _⟩
    refine ⟨?_, ?_⟩
    · intro i
      rw [pow_succ', mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, Pi.add_apply,
        qLinOfSL_upperBlock_zero_inl, hinl i]
      ring
    · intro j _
      rw [pow_succ', mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, Pi.add_apply,
        qLinOfSL_upperBlock_zero_inr, neg_add_cancel]

/-- Semisimple Jordan stratum producer: for every $a, b \in \mathbb{N}$ with $b$ even, the diagonal
block matrix $\mathrm{diag}(I_a, -I_b) \in \mathrm{SL}_{a+b}(\mathbb{Z})$ inhabits the semisimple
stratum `(TauCeti.Nat.Partition.ones a, TauCeti.Nat.Partition.ones b)`. -/
theorem inJordanStratum_semisimple {a b : ℕ} (hb : Even b) :
    InJordanStratum (TauCeti.Nat.Partition.ones a) (TauCeti.Nat.Partition.ones b)
      (upperBlockSL hb 0 0 0
        (isStrictlyUpperTriangularInt_zero (Fin a))
        (isStrictlyUpperTriangularInt_zero (Fin b))) := by
  let A0 := upperBlockSL hb 0 0 0
    (isStrictlyUpperTriangularInt_zero (Fin a)) (isStrictlyUpperTriangularInt_zero (Fin b))
  refine ⟨by
    rw [coe_upperBlockSL]
    exact charpoly_upperBlockMatrix 0
      (isStrictlyUpperTriangularInt_zero (Fin a))
      (isStrictlyUpperTriangularInt_zero (Fin b)), ?_, ?_⟩
  · have hnil0 : nilpotentPartPlus a b A0 = 0 := by
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · ext ⟨v, hv⟩ u
        have hv0 : v = 0 := by simpa [genEigenspacePlus] using hv
        have hv_sub : (⟨v, hv⟩ : genEigenspacePlus 0 b A0) = 0 := Subtype.ext hv0
        rw [hv_sub, map_zero]
        rfl
      · ext ⟨v, hv⟩ u
        obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
        rw [LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply]
        change ((qLinOfSL A0 - 1) v) (finSumFinEquiv su) = 0
        match su with
        | Sum.inl i =>
          dsimp only [A0]
          rw [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply,
            qLinOfSL_upperBlock_zero_inl, sub_self]
        | Sum.inr j =>
          have hv_mem : (((qLinOfSL A0 - 1) ^ a) v) (finSumFinEquiv (Sum.inr j)) = 0 := by
            rw [LinearMap.mem_ker.mp hv, Pi.zero_apply]
          rw [(sub_one_pow_upperBlock_zero hb a v).2 j] at hv_mem
          have hpow_ne : (-2 : ℚ) ^ a ≠ 0 := pow_ne_zero a (by norm_num)
          have hvj : v (finSumFinEquiv (Sum.inr j)) = 0 :=
            (mul_eq_zero.mp hv_mem).resolve_left hpow_ne
          dsimp only [A0]
          rw [LinearMap.sub_apply, one_apply_eq_self, Pi.sub_apply,
            qLinOfSL_upperBlock_zero_inr, hvj]
          ring
    have hfin : Module.finrank ℚ (genEigenspacePlus a b A0) = a := by
      rcases Nat.eq_zero_or_pos a with rfl | ha_pos
      · have hbot : genEigenspacePlus 0 b A0 = ⊥ := by
          ext v
          simp [genEigenspacePlus]
        rw [hbot]
        exact finrank_bot ℚ (Fin (0 + b) → ℚ)
      · have hmem_iff : ∀ v : Fin (a + b) → ℚ,
            v ∈ genEigenspacePlus a b A0 ↔
              ∀ j : Fin b, v (finSumFinEquiv (Sum.inr j)) = 0 := by
          intro v
          rw [genEigenspacePlus, LinearMap.mem_ker]
          constructor
          · intro hv j
            have hj : (((qLinOfSL A0 - 1) ^ a) v) (finSumFinEquiv (Sum.inr j)) = 0 := by
              rw [hv, Pi.zero_apply]
            rw [(sub_one_pow_upperBlock_zero hb a v).2 j] at hj
            exact (mul_eq_zero.mp hj).resolve_left (pow_ne_zero a (by norm_num))
          · intro hv
            ext u
            obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
            match su with
            | Sum.inl i => exact (sub_one_pow_upperBlock_zero hb a v).1 i ha_pos
            | Sum.inr j =>
              rw [Pi.zero_apply]
              dsimp only [A0]
              rw [(sub_one_pow_upperBlock_zero hb a v).2 j, hv j, mul_zero]
        let e : (Fin a → ℚ) ≃ₗ[ℚ] genEigenspacePlus a b A0 :=
          { toFun := fun w ↦
              ⟨fun u ↦ match finSumFinEquiv.symm u with
                | Sum.inl i => w i
                | Sum.inr _ => 0, by
                rw [hmem_iff]
                intro j
                simp⟩
            map_add' := fun w₁ w₂ ↦ by
              ext u
              obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
              match su with
              | Sum.inl i => simp
              | Sum.inr _ => simp
            map_smul' := fun c w ↦ by
              ext u
              obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
              match su with
              | Sum.inl i => simp
              | Sum.inr _ => simp
            invFun := fun v i ↦ v.1 (finSumFinEquiv (Sum.inl i))
            left_inv := fun w ↦ by
              ext i
              simp
            right_inv := fun ⟨v, hv⟩ ↦ by
              ext u
              obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
              match su with
              | Sum.inl i => simp
              | Sum.inr j =>
                change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j)) with
                  | Sum.inl i => v (finSumFinEquiv (Sum.inl i))
                  | Sum.inr _ => 0) = v (finSumFinEquiv (Sum.inr j))
                rw [finSumFinEquiv.symm_apply_apply]
                exact ((hmem_iff v).mp hv j).symm }
        rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    unfold jordanPartsPlus
    have hzero_part :
        ((nilpotentPartPlus a b A0).jordanPartition
          (isNilpotent_nilpotentPartPlus a b A0)).parts =
          ((0 : Module.End ℚ (genEigenspacePlus a b A0)).jordanPartition
            IsNilpotent.zero).parts := by
      rw [Module.End.jordanPartition_parts_eq_iff]
      intro k
      rw [hnil0]
    rw [hzero_part, Module.End.jordanPartition_zero, hfin]
  · have hnil0 : nilpotentPartMinus a b A0 = 0 := by
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · ext ⟨v, hv⟩ u
        have hv0 : v = 0 := by simpa [genEigenspaceMinus] using hv
        have hv_sub : (⟨v, hv⟩ : genEigenspaceMinus a 0 A0) = 0 := Subtype.ext hv0
        rw [hv_sub, map_zero]
        rfl
      · ext ⟨v, hv⟩ u
        obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
        rw [LinearMap.zero_apply, Submodule.coe_zero, Pi.zero_apply]
        change ((qLinOfSL A0 + 1) v) (finSumFinEquiv su) = 0
        match su with
        | Sum.inl i =>
          have hv_mem : (((qLinOfSL A0 + 1) ^ b) v) (finSumFinEquiv (Sum.inl i)) = 0 := by
            rw [LinearMap.mem_ker.mp hv, Pi.zero_apply]
          rw [(add_one_pow_upperBlock_zero hb b v).1 i] at hv_mem
          have hvi : v (finSumFinEquiv (Sum.inl i)) = 0 :=
            (mul_eq_zero.mp hv_mem).resolve_left (pow_ne_zero b (by norm_num))
          dsimp only [A0]
          rw [LinearMap.add_apply, one_apply_eq_self, Pi.add_apply,
            qLinOfSL_upperBlock_zero_inl, hvi]
          ring
        | Sum.inr j =>
          dsimp only [A0]
          rw [LinearMap.add_apply, one_apply_eq_self, Pi.add_apply,
            qLinOfSL_upperBlock_zero_inr, neg_add_cancel]
    have hfin : Module.finrank ℚ (genEigenspaceMinus a b A0) = b := by
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · have hbot : genEigenspaceMinus a 0 A0 = ⊥ := by
          ext v
          simp [genEigenspaceMinus]
        rw [hbot]
        exact finrank_bot ℚ (Fin (a + 0) → ℚ)
      · have hmem_iff : ∀ v : Fin (a + b) → ℚ,
            v ∈ genEigenspaceMinus a b A0 ↔
              ∀ i : Fin a, v (finSumFinEquiv (Sum.inl i)) = 0 := by
          intro v
          rw [genEigenspaceMinus, LinearMap.mem_ker]
          constructor
          · intro hv i
            have hi : (((qLinOfSL A0 + 1) ^ b) v) (finSumFinEquiv (Sum.inl i)) = 0 := by
              rw [hv, Pi.zero_apply]
            rw [(add_one_pow_upperBlock_zero hb b v).1 i] at hi
            exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero b (by norm_num))
          · intro hv
            ext u
            obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
            match su with
            | Sum.inl i =>
              rw [Pi.zero_apply]
              dsimp only [A0]
              rw [(add_one_pow_upperBlock_zero hb b v).1 i, hv i, mul_zero]
            | Sum.inr j => exact (add_one_pow_upperBlock_zero hb b v).2 j hb_pos
        let e : (Fin b → ℚ) ≃ₗ[ℚ] genEigenspaceMinus a b A0 :=
          { toFun := fun w ↦
              ⟨fun u ↦ match finSumFinEquiv.symm u with
                | Sum.inl _ => 0
                | Sum.inr j => w j, by
                rw [hmem_iff]
                intro i
                simp⟩
            map_add' := fun w₁ w₂ ↦ by
              ext u
              obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
              match su with
              | Sum.inl _ => simp
              | Sum.inr _ => simp
            map_smul' := fun c w ↦ by
              ext u
              obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
              match su with
              | Sum.inl _ => simp
              | Sum.inr _ => simp
            invFun := fun v j ↦ v.1 (finSumFinEquiv (Sum.inr j))
            left_inv := fun w ↦ by
              ext j
              simp
            right_inv := fun ⟨v, hv⟩ ↦ by
              ext u
              obtain ⟨su, rfl⟩ := finSumFinEquiv.surjective u
              match su with
              | Sum.inl i =>
                change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i)) with
                  | Sum.inl _ => 0
                  | Sum.inr j => v (finSumFinEquiv (Sum.inr j))) = v (finSumFinEquiv (Sum.inl i))
                rw [finSumFinEquiv.symm_apply_apply]
                exact ((hmem_iff v).mp hv i).symm
              | Sum.inr _ => simp }
        rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
    unfold jordanPartsMinus
    have hzero_part :
        ((nilpotentPartMinus a b A0).jordanPartition
          (isNilpotent_nilpotentPartMinus a b A0)).parts =
          ((0 : Module.End ℚ (genEigenspaceMinus a b A0)).jordanPartition
            IsNilpotent.zero).parts := by
      rw [Module.End.jordanPartition_parts_eq_iff]
      intro k
      rw [hnil0]
    rw [hzero_part, Module.End.jordanPartition_zero, hfin]

/-- Criterion for the regular unipotent Jordan stratum $\lambda^{(+)} = (3)$,
$\lambda^{(-)} = \emptyset$ in $\mathrm{SL}_3(\mathbb{Z})$: any matrix with characteristic
polynomial $(x - 1)^3$ and $(A - I_3)^2 \ne 0$ belongs to
`InJordanStratum (Nat.Partition.indiscrete 3) (ones 0)`. -/
theorem inJordanStratum_indiscrete_three_of_sq_ne_zero
    (A : SpecialLinearGroup (Fin 3) ℤ)
    (hchar : (A : Matrix (Fin 3) (Fin 3) ℤ).charpoly = unipotentCubicPoly)
    (hsq : ((A : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ 2 ≠ 0) :
    InJordanStratum (Nat.Partition.indiscrete 3) (TauCeti.Nat.Partition.ones 0) A := by
  have hchar30 : (A : Matrix (Fin 3) (Fin 3) ℤ).charpoly = splitTwoEigenPoly 3 0 := by
    rw [splitTwoEigenPoly_zero_right, unipotentPoly_three]
    exact hchar
  let MQ : Matrix (Fin 3) (Fin 3) ℚ := (A : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℚ)
  have htoLin1 : Matrix.toLin' (1 : Matrix (Fin 3) (Fin 3) ℚ) = 1 := by
    ext j i
    simp
  have hlin_sub : qLinOfSL A - 1 = Matrix.toLin' (MQ - 1) := by
    unfold qLinOfSL
    change Matrix.toLin' MQ - 1 = Matrix.toLin' (MQ - 1)
    rw [map_sub, htoLin1]
  have hMQ_cubed : (MQ - 1) ^ 3 = 0 := by
    have hMQ_char : MQ.charpoly = (X - 1) ^ 3 := by
      rw [Matrix.charpoly_map, hchar, unipotentCubicPoly_def]
      simp
    have haeval := Matrix.aeval_self_charpoly MQ
    rw [hMQ_char] at haeval
    simpa [Algebra.algebraMap_eq_smul_one] using haeval
  have htop : genEigenspacePlus 3 0 A = ⊤ := by
    ext v
    simp only [genEigenspacePlus, LinearMap.mem_ker, Submodule.mem_top, iff_true]
    rw [hlin_sub, ← Matrix.toLin'_pow, hMQ_cubed, map_zero, LinearMap.zero_apply]
  have hfin3 : Module.finrank ℚ (genEigenspacePlus 3 0 A) = 3 := by
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hker2_ne_top : LinearMap.ker ((nilpotentPartPlus 3 0 A) ^ 2) ≠ ⊤ := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hsq
    obtain ⟨j₀, hij₀⟩ := Function.ne_iff.mp hi₀
    rw [Matrix.zero_apply] at hij₀
    have hMQ_sq_entry : (((MQ - 1) ^ (2 : ℕ) : Matrix (Fin 3) (Fin 3) ℚ)) i₀ j₀ ≠ 0 := by
      have hmap_sub : MQ - 1 = ((A : Matrix (Fin 3) (Fin 3) ℤ) - 1).map (Int.castRingHom ℚ) := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [MQ]
        · simp [MQ, Matrix.one_apply_ne hij]
      have hmap_sq :
          (MQ - 1) ^ (2 : ℕ) =
            (((A : Matrix (Fin 3) (Fin 3) ℤ) - 1) ^ (2 : ℕ)).map (Int.castRingHom ℚ) := by
        rw [hmap_sub, sq, sq, Matrix.map_mul]
      rw [hmap_sq, Matrix.map_apply, Int.coe_castRingHom]
      exact Int.cast_ne_zero.mpr hij₀
    intro hker_top
    let e_j : genEigenspacePlus 3 0 A := ⟨Pi.single j₀ 1, htop.symm ▸ Submodule.mem_top⟩
    have he_mem : e_j ∈ LinearMap.ker ((nilpotentPartPlus 3 0 A) ^ 2) := by
      rw [hker_top]
      trivial
    rw [LinearMap.mem_ker] at he_mem
    have hval0 : (((nilpotentPartPlus 3 0 A) ^ 2) e_j).1 = 0 :=
      congrArg Subtype.val he_mem
    rw [nilpotentPartPlus_pow_val, hlin_sub, ← Matrix.toLin'_pow] at hval0
    have hentry := congrArg (fun f : Fin 3 → ℚ ↦ f i₀) hval0
    dsimp only [e_j] at hentry
    simp only [Pi.zero_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hentry
    exact hMQ_sq_entry hentry
  have hfin_ker2_ne : Module.finrank ℚ (LinearMap.ker ((nilpotentPartPlus 3 0 A) ^ 2)) ≠ 3 := by
    intro hfin_eq
    apply hker2_ne_top
    apply Submodule.eq_top_of_finrank_eq
    rw [hfin_eq, hfin3]
  let pRaw := (nilpotentPartPlus 3 0 A).jordanPartition (isNilpotent_nilpotentPartPlus 3 0 A)
  let p : Nat.Partition 3 := Equiv.cast (congrArg Nat.Partition hfin3) pRaw
  have hp_parts : p.parts = pRaw.parts := TauCeti.parts_equivCast hfin3 pRaw
  have hsum_min_ne : (p.parts.map (min 2)).sum ≠ 3 := by
    rw [hp_parts, ← Module.End.finrank_ker_pow_eq_sum_jordanPartition]
    exact hfin_ker2_ne
  have hex_ge3 : ∃ x ∈ p.parts, 3 ≤ x := by
    by_contra hno
    push Not at hno
    apply hsum_min_ne
    have hmap_id : p.parts.map (min 2) = p.parts := by
      conv_rhs => rw [← Multiset.map_id p.parts]
      refine Multiset.map_congr rfl ?_
      intro x hx
      have hlt : x < 3 := hno x hx
      exact Nat.min_eq_right (by omega)
    rw [hmap_id, p.parts_sum]
  obtain ⟨x, hx_mem, hx_ge3⟩ := hex_ge3
  obtain ⟨r, hp_cons⟩ := Multiset.exists_cons_of_mem hx_mem
  have hsum3 : x + r.sum = 3 := by
    have hs := p.parts_sum
    rw [hp_cons, Multiset.sum_cons] at hs
    exact hs
  have hx_eq3 : x = 3 := by omega
  have hr_sum0 : r.sum = 0 := by omega
  have hr_empty : r = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro y hy
    have hy_in_p : y ∈ p.parts := by
      rw [hp_cons]
      exact Multiset.mem_cons_of_mem hy
    have hy_pos : 0 < y := p.parts_pos hy_in_p
    have hy_le : y ≤ r.sum := Multiset.le_sum_of_mem hy
    omega
  have hp_ind : p.parts = (Nat.Partition.indiscrete 3).parts := by
    rw [hp_cons, hx_eq3, hr_empty, Nat.Partition.indiscrete_parts (by decide : 3 ≠ 0)]
    rfl
  refine ⟨hchar30, ?_, ?_⟩
  · unfold jordanPartsPlus
    exact hp_parts.symm.trans hp_ind
  · have hbot : genEigenspaceMinus 3 0 A = ⊥ := by
      ext v
      simp [genEigenspaceMinus]
    have hfin0 : Module.finrank ℚ (genEigenspaceMinus 3 0 A) = 0 := by
      rw [hbot]
      exact finrank_bot ℚ (Fin 3 → ℚ)
    let qRaw := (nilpotentPartMinus 3 0 A).jordanPartition (isNilpotent_nilpotentPartMinus 3 0 A)
    let q : Nat.Partition 0 := Equiv.cast (congrArg Nat.Partition hfin0) qRaw
    have hq_parts : q.parts = qRaw.parts := TauCeti.parts_equivCast hfin0 qRaw
    have hq_eq : q = TauCeti.Nat.Partition.ones 0 := Subsingleton.elim _ _
    unfold jordanPartsMinus
    rw [← hq_parts, hq_eq]

/-- Concrete regular-unipotent producer for `InJordanStratum`: $U(1, 0, 1) \in
\mathrm{SL}_3(\mathbb{Z})$ belongs to the single-block Jordan stratum $\lambda^{(+)} = (3),
\lambda^{(-)} = \emptyset$. -/
theorem inJordanStratum_unipotentUpperTri_101 :
    InJordanStratum (Nat.Partition.indiscrete 3) (TauCeti.Nat.Partition.ones 0)
      (unipotentUpperTri 1 0 1) := by
  refine inJordanStratum_indiscrete_three_of_sq_ne_zero (unipotentUpperTri 1 0 1)
    (by simp) ?_
  rw [coe_unipotentUpperTri, Ne, unipotentUpperTriMat_sub_one_sq_eq_zero_iff]
  decide

/-! ### Lemma 7.1 (`lem:free-entries-jordan`): Combinatorial identity vs. normalized count -/

/-- Sum of pairwise products $\sum_{i < j} l_i l_j$ of a list of block sizes. -/
def crossBlockPairs : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * xs.sum + crossBlockPairs xs

@[simp]
theorem crossBlockPairs_nil : crossBlockPairs [] = 0 := by
  rfl

@[simp]
theorem crossBlockPairs_cons (x : ℕ) (xs : List ℕ) :
    crossBlockPairs (x :: xs) = x * xs.sum + crossBlockPairs xs := by
  rfl

/-- Combinatorial block-parameter identity of Lemma 7.1 (`lem:free-entries-jordan`, `main.tex`
lines 404--405): for any list of Jordan block sizes $l = (\lambda_1, \dots, \lambda_r)$ with sum
$m$, $\sum_i \binom{\lambda_i}{2} + \sum_{i < j} \lambda_i \lambda_j = \binom{m}{2}$. -/
theorem jordan_block_param_identity :
    ∀ l : List ℕ, (l.map (·.choose 2)).sum + crossBlockPairs l = l.sum.choose 2
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, crossBlockPairs_cons]
    have hih := jordan_block_param_identity xs
    have hstep := upperBlock_param_count x xs.sum
    omega

/-- Partition form of Lemma 7.1 (`lem:free-entries-jordan`): for any partition $\lambda \vdash m$,
the internal strictly upper block entries plus the cross-block upper entries sum to
$\binom{m}{2}$. -/
theorem partition_param_identity {m : ℕ} (lam : m.Partition) :
    (lam.parts.map (·.choose 2)).sum + crossBlockPairs (lam.parts.sort (· ≥ ·)) = m.choose 2 := by
  have hlist := jordan_block_param_identity (lam.parts.sort (· ≥ ·))
  have hmap_sum :
      ((lam.parts.sort (· ≥ ·)).map (·.choose 2)).sum = (lam.parts.map (·.choose 2)).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
  rw [hmap_sum, Nat.Partition.sum_sort_parts] at hlist
  exact hlist

/-- Two-eigenvalue partition identity (`main.tex` lines 404--406): combining internal and
cross-block entries for $\lambda^{(+)} \vdash a$, $\lambda^{(-)} \vdash b$, and the $a \times b$
off-diagonal block yields $\binom{a+b}{2}$. -/
theorem two_partition_param_identity {a b : ℕ}
    (lamPlus : a.Partition) (lamMinus : b.Partition) :
    (lamPlus.parts.map (·.choose 2)).sum + crossBlockPairs (lamPlus.parts.sort (· ≥ ·)) +
        a * b +
        ((lamMinus.parts.map (·.choose 2)).sum + crossBlockPairs (lamMinus.parts.sort (· ≥ ·))) =
      (a + b).choose 2 := by
  rw [partition_param_identity lamPlus, partition_param_identity lamMinus]
  exact upperBlock_param_count a b

/-- Refutation of the literal wording in Lemma 7.1 (`lem:free-entries-jordan`, `main.tex`
lines 400--403) asserting that *after* normalizing each Jordan block to standard superdiagonal
$1$'s and $0$'s, the remaining free cross-block upper entries still number $\binom{a+b}{2}$: for
$a + b \ge 2$ with a nontrivial Jordan block (such as $\lambda^{(+)} = (2)$ and
$\lambda^{(-)} = \emptyset$), normalizing the diagonal block eliminates $\sum \binom{\lambda_i}{2}
> 0$ internal parameters. -/
theorem not_literal_lem_free_entries_jordan_normalized :
    ¬ ∀ (a b : ℕ) (lamPlus : a.Partition) (lamMinus : b.Partition),
        crossBlockPairs (lamPlus.parts.sort (· ≥ ·)) + a * b +
          crossBlockPairs (lamMinus.parts.sort (· ≥ ·)) = (a + b).choose 2 := by
  intro h
  have h20 := h 2 0 (Nat.Partition.indiscrete 2) (TauCeti.Nat.Partition.ones 0)
  have hcomb := two_partition_param_identity (Nat.Partition.indiscrete 2)
    (TauCeti.Nat.Partition.ones 0)
  have hind2 : ((Nat.Partition.indiscrete 2).parts.map (·.choose 2)).sum = 1 := by
    rw [Nat.Partition.indiscrete_parts (by decide : 2 ≠ 0)]
    decide
  rw [hind2] at hcomb
  omega

/-! ### Refutation of the Section 7 Corollary (`not_literal_cor_jordan_refined`) -/

private def embedRank2In3Mat (P : Matrix (Fin 2) (Fin 2) ℤ) (b₁ b₂ : ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => P 0 0 | 0, 1 => P 0 1 | 0, 2 => b₁
    | 1, 0 => P 1 0 | 1, 1 => P 1 1 | 1, 2 => b₂
    | 2, 0 => 0     | 2, 1 => 0     | 2, 2 => 1

private theorem det_embedRank2In3Mat (P : Matrix (Fin 2) (Fin 2) ℤ) (b₁ b₂ : ℤ) :
    (embedRank2In3Mat P b₁ b₂).det = P.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  dsimp [embedRank2In3Mat]
  ring

private theorem charpoly_embedRank2In3Mat_of_unip2 {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : P.charpoly = (X - 1) ^ 2) (b₁ b₂ : ℤ) :
    (embedRank2In3Mat P b₁ b₂).charpoly = unipotentCubicPoly := by
  have hblock :
      embedRank2In3Mat P b₁ b₂ =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks P (Matrix.of fun i (_ : Fin 1) ↦ if i = 0 then b₁ else b₂)
            0 (1 : Matrix (Fin 1) (Fin 1) ℤ)) := by
    refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  rw [hblock, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₂₁, hP,
    Matrix.charpoly_one, Fintype.card_fin, pow_one, unipotentCubicPoly_def]
  ring

private theorem embedRank2In3Mat_injective :
    Function.Injective
      (fun t : Matrix (Fin 2) (Fin 2) ℤ × ℤ × ℤ ↦ embedRank2In3Mat t.1 t.2.1 t.2.2) := by
  rintro ⟨P₁, b₁₁, b₁₂⟩ ⟨P₂, b₂₁, b₂₂⟩ hEq
  have hP : P₁ = P₂ := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => exact congrArg (fun M ↦ M 0 0) hEq
    | 0, 1 => exact congrArg (fun M ↦ M 0 1) hEq
    | 1, 0 => exact congrArg (fun M ↦ M 1 0) hEq
    | 1, 1 => exact congrArg (fun M ↦ M 1 1) hEq
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  have hb₁ : b₁₁ = b₂₁ := congrArg (fun M ↦ M 0 2) hEq
  have hb₂ : b₁₂ = b₂₂ := congrArg (fun M ↦ M 1 2) hEq
  rw [hP, hb₁, hb₂]

private theorem sq_sub_one_embedRank2In3Mat_col2 (P : Matrix (Fin 2) (Fin 2) ℤ) (b₁ b₂ : ℤ) :
    ((((embedRank2In3Mat P b₁ b₂ - 1) ^ (2 : ℕ) : Matrix (Fin 3) (Fin 3) ℤ)) 0 2 =
      (P 0 0 - 1) * b₁ + P 0 1 * b₂) ∧
      ((((embedRank2In3Mat P b₁ b₂ - 1) ^ (2 : ℕ) : Matrix (Fin 3) (Fin 3) ℤ)) 1 2 =
        P 1 0 * b₁ + (P 1 1 - 1) * b₂) := by
  rw [sq]
  constructor
  · simp only [embedRank2In3Mat, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply]
    norm_num
  · simp only [embedRank2In3Mat, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply]
    norm_num

private theorem card_filter_linear_ne_zero {K : ℕ} (a₀ c₀ : ℤ) (ha₀ : a₀ ≠ 0) :
    2 * K ≤ ((Finset.Icc (-(K : ℤ)) (K : ℤ)).filter fun x ↦ a₀ * x + c₀ ≠ 0).card := by
  let I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let Z := I.filter fun x ↦ a₀ * x + c₀ = 0
  have hZ_le : Z.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x₁ hx₁ x₂ hx₂
    have h₁ : a₀ * x₁ + c₀ = 0 := (Finset.mem_filter.mp hx₁).2
    have h₂ : a₀ * x₂ + c₀ = 0 := (Finset.mem_filter.mp hx₂).2
    have hmul : a₀ * x₁ = a₀ * x₂ := by linarith
    exact mul_left_cancel₀ ha₀ hmul
  have hI_card : I.card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  have hEq : (I.filter fun x ↦ a₀ * x + c₀ ≠ 0) = I \ Z := by
    ext x
    simp only [Z, Finset.mem_filter, Finset.mem_sdiff, not_and]
    exact ⟨fun ⟨hx, hne⟩ ↦ ⟨hx, fun _ ↦ hne⟩, fun ⟨hx, himp⟩ ↦ ⟨hx, himp hx⟩⟩
  have hinter : (Z ∩ I).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans hZ_le
  rw [hEq, Finset.card_sdiff, hI_card]
  omega

/-- Quantitative $\Omega(H^3 \log H)$ lower bound on a single Jordan stratum in
$\mathrm{SL}_3(\mathbb{Z})$: for every $H \ge 3$, the single-block regular unipotent stratum
$\lambda^{(+)} = (3), \lambda^{(-)} = \emptyset$ has at least $\frac{1}{96} H^3 \log H$ matrices of
supremum height at most $H$. -/
theorem indiscrete3_stratum_lower_bound_log {H : ℝ} (hH : 3 ≤ H) :
    (1 / 96 : ℝ) * H ^ 3 * Real.log H ≤
      (jordanStratumCount (Nat.Partition.indiscrete 3) (TauCeti.Nat.Partition.ones 0) H : ℝ) := by
  classical
  let K : ℕ := ⌊H⌋₊
  have hH0 : 0 ≤ H := by linarith
  have hK_ge3 : 3 ≤ K := (Nat.le_floor_iff hH0).mpr (by norm_num [hH])
  have hK_le_H : (K : ℝ) ≤ H := Nat.floor_le hH0
  have hH_lt_K1 : H < (K : ℝ) + 1 := Nat.lt_floor_add_one H
  let SAllSet : Set (SpecialLinearGroup (Fin 2) ℤ) :=
    {P | (P : Matrix (Fin 2) (Fin 2) ℤ).charpoly = (X - 1) ^ 2 ∧
      infHeight (P : Matrix (Fin 2) (Fin 2) ℤ) ≤ H}
  have hSAll_fin : SAllSet.Finite := (finite_sl_infHeight_le 2 H).subset fun _ h ↦ h.2
  let SAll : Finset (SpecialLinearGroup (Fin 2) ℤ) := hSAll_fin.toFinset
  let SNonid : Finset (SpecialLinearGroup (Fin 2) ℤ) := SAll.erase 1
  have h1_mem : (1 : SpecialLinearGroup (Fin 2) ℤ) ∈ SAll := by
    rw [hSAll_fin.mem_toFinset]
    refine ⟨?_, ?_⟩
    · rw [SpecialLinearGroup.coe_one, Matrix.charpoly_one, Fintype.card_fin]
    · rw [SpecialLinearGroup.coe_one, infHeight_le_iff hH0]
      intro i j
      by_cases hij : i = j
      · subst hij
        simpa using (by linarith : (1 : ℝ) ≤ H)
      · simp [Matrix.one_apply_ne hij, hH0]
  let U₂ : SpecialLinearGroup (Fin 2) ℤ :=
    ⟨Matrix.of ![![1, 1], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  have hU₂_mem : U₂ ∈ SAll := by
    rw [hSAll_fin.mem_toFinset]
    refine ⟨?_, ?_⟩
    · have htri : U₂.val.IsUpperTriangular := by
        intro ⟨i, hi⟩ ⟨j, hj⟩ hij
        change j < i at hij
        match i, j with
        | 1, 0 => rfl
        | 0, _ => omega
        | 1, _ + 1 => omega
        | _ + 2, _ => omega
      rw [Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_two]
      simp [U₂, sq]
    · rw [infHeight_le_iff hH0]
      intro ⟨i, hi⟩ ⟨j, hj⟩
      match i, j with
      | 0, 0 =>
        norm_num [U₂]
        linarith
      | 0, 1 =>
        norm_num [U₂]
        linarith
      | 1, 0 =>
        norm_num [U₂]
        linarith
      | 1, 1 =>
        norm_num [U₂]
        linarith
      | _ + 2, _ => omega
      | _, _ + 2 => omega
  have hU₂_ne1 : U₂ ≠ 1 := by
    intro hEq
    have h01 := congrArg (fun x : SpecialLinearGroup (Fin 2) ℤ ↦ x.val 0 1) hEq
    norm_num [U₂] at h01
  have hSAll_ge2 : 2 ≤ SAll.card := by
    refine Finset.one_lt_card.mpr ⟨1, h1_mem, U₂, hU₂_mem, hU₂_ne1.symm⟩
  have hSNonid_card : SNonid.card = SAll.card - 1 := Finset.card_erase_of_mem h1_mem
  have hSAll_eq_count : SAll.card = charpolyCount 2 ((X - C (1 : ℤ)) ^ 2) H := by
    rw [map_one, charpolyCount_def, Set.ncard_eq_toFinset_card SAllSet hSAll_fin]
  let I : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let GoodCols : SpecialLinearGroup (Fin 2) ℤ → Finset (ℤ × ℤ) := fun P ↦
    (I ×ˢ I).filter fun b ↦
      (P.val 0 0 - 1) * b.1 + P.val 0 1 * b.2 ≠ 0 ∨
        P.val 1 0 * b.1 + (P.val 1 1 - 1) * b.2 ≠ 0
  have hGood_card : ∀ P ∈ SNonid, 2 * K * (2 * K + 1) ≤ (GoodCols P).card := by
    intro P hP
    have hP_ne1 : P ≠ 1 := (Finset.mem_erase.mp hP).1
    have hCol_nz :
        (P.val 0 0 - 1 ≠ 0 ∨ P.val 1 0 ≠ 0) ∨ (P.val 0 1 ≠ 0 ∨ P.val 1 1 - 1 ≠ 0) := by
      by_contra hall
      push Not at hall
      apply hP_ne1
      apply Subtype.ext
      ext ⟨i, hi⟩ ⟨j, hj⟩
      match i, j with
      | 0, 0 =>
        change P.val 0 0 = 1
        linarith [hall.1.1]
      | 0, 1 =>
        change P.val 0 1 = 0
        exact hall.2.1
      | 1, 0 =>
        change P.val 1 0 = 0
        exact hall.1.2
      | 1, 1 =>
        change P.val 1 1 = 1
        linarith [hall.2.2]
      | _ + 2, _ => omega
      | _, _ + 2 => omega
    have hI_card : I.card = 2 * K + 1 := by
      dsimp [I]
      rw [Int.card_Icc]
      omega
    rcases hCol_nz with hcol0 | hcol1
    · let S_fib : ℤ → Finset ℤ := fun b₂ ↦
        I.filter fun b₁ ↦
          (P.val 0 0 - 1) * b₁ + P.val 0 1 * b₂ ≠ 0 ∨
            P.val 1 0 * b₁ + (P.val 1 1 - 1) * b₂ ≠ 0
      let Sig := I.sigma S_fib
      have hfib_ge : ∀ b₂ ∈ I, 2 * K ≤ (S_fib b₂).card := by
        intro b₂ _
        rcases hcol0 with ha00 | ha10
        · refine (card_filter_linear_ne_zero (K := K) (P.val 0 0 - 1)
            (P.val 0 1 * b₂) ha00).trans (Finset.card_le_card ?_)
          intro b₁ hb₁
          rcases Finset.mem_filter.mp hb₁ with ⟨hmem, hne⟩
          exact Finset.mem_filter.mpr ⟨hmem, Or.inl hne⟩
        · refine (card_filter_linear_ne_zero (K := K) (P.val 1 0)
            ((P.val 1 1 - 1) * b₂) ha10).trans (Finset.card_le_card ?_)
          intro b₁ hb₁
          rcases Finset.mem_filter.mp hb₁ with ⟨hmem, hne⟩
          exact Finset.mem_filter.mpr ⟨hmem, Or.inr hne⟩
      have hSig_card : 2 * K * (2 * K + 1) ≤ Sig.card := by
        rw [Finset.card_sigma]
        calc
          2 * K * (2 * K + 1) = ∑ _b₂ ∈ I, 2 * K := by
            rw [Finset.sum_const, hI_card, smul_eq_mul, mul_comm]
          _ ≤ ∑ b₂ ∈ I, (S_fib b₂).card := Finset.sum_le_sum hfib_ge
      have hinj : Function.Injective (fun s : Σ _ : ℤ, ℤ ↦ (s.2, s.1)) := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rfl
      refine hSig_card.trans ?_
      rw [← Finset.card_image_of_injective Sig hinj]
      refine Finset.card_le_card ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨b₂, b₁⟩, hs, rfl⟩
      rcases Finset.mem_sigma.mp hs with ⟨hb₂, hb₁⟩
      rcases Finset.mem_filter.mp hb₁ with ⟨hb₁_I, hcond⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁_I, hb₂⟩, hcond⟩
    · let S_fib : ℤ → Finset ℤ := fun b₁ ↦
        I.filter fun b₂ ↦
          (P.val 0 0 - 1) * b₁ + P.val 0 1 * b₂ ≠ 0 ∨
            P.val 1 0 * b₁ + (P.val 1 1 - 1) * b₂ ≠ 0
      let Sig := I.sigma S_fib
      have hfib_ge : ∀ b₁ ∈ I, 2 * K ≤ (S_fib b₁).card := by
        intro b₁ _
        rcases hcol1 with ha01 | ha11
        · have hlin := card_filter_linear_ne_zero (K := K) (P.val 0 1)
            ((P.val 0 0 - 1) * b₁) ha01
          refine hlin.trans (Finset.card_le_card ?_)
          intro b₂ hb₂
          rcases Finset.mem_filter.mp hb₂ with ⟨hmem, hne⟩
          refine Finset.mem_filter.mpr ⟨hmem, Or.inl ?_⟩
          intro h0
          exact hne (by linarith)
        · have hlin := card_filter_linear_ne_zero (K := K) (P.val 1 1 - 1)
            (P.val 1 0 * b₁) ha11
          refine hlin.trans (Finset.card_le_card ?_)
          intro b₂ hb₂
          rcases Finset.mem_filter.mp hb₂ with ⟨hmem, hne⟩
          refine Finset.mem_filter.mpr ⟨hmem, Or.inr ?_⟩
          intro h0
          exact hne (by linarith)
      have hSig_card : 2 * K * (2 * K + 1) ≤ Sig.card := by
        rw [Finset.card_sigma]
        calc
          2 * K * (2 * K + 1) = ∑ _b₁ ∈ I, 2 * K := by
            rw [Finset.sum_const, hI_card, smul_eq_mul, mul_comm]
          _ ≤ ∑ b₁ ∈ I, (S_fib b₁).card := Finset.sum_le_sum hfib_ge
      have hinj : Function.Injective (fun s : Σ _ : ℤ, ℤ ↦ (s.1, s.2)) := by
        rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        rfl
      refine hSig_card.trans ?_
      rw [← Finset.card_image_of_injective Sig hinj]
      refine Finset.card_le_card ?_
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨b₁, b₂⟩, hs, rfl⟩
      rcases Finset.mem_sigma.mp hs with ⟨hb₁, hb₂⟩
      rcases Finset.mem_filter.mp hb₂ with ⟨hb₂_I, hcond⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb₁, hb₂_I⟩, hcond⟩
  let Fam := SNonid.sigma GoodCols
  let mk3 : (Σ _ : SpecialLinearGroup (Fin 2) ℤ, ℤ × ℤ) → SpecialLinearGroup (Fin 3) ℤ :=
    fun s ↦ ⟨embedRank2In3Mat s.1.val s.2.1 s.2.2, by rw [det_embedRank2In3Mat, s.1.prop]⟩
  have hmk3_inj : Function.Injective mk3 := by
    rintro ⟨P₁, b₁₁, b₁₂⟩ ⟨P₂, b₂₁, b₂₂⟩ hEq
    have hMat := congrArg Subtype.val hEq
    have hInj := embedRank2In3Mat_injective (a₁ := (P₁.val, b₁₁, b₁₂))
      (a₂ := (P₂.val, b₂₁, b₂₂)) hMat
    rcases Prod.mk.inj hInj with ⟨hPv, hbEq⟩
    rcases Prod.mk.inj hbEq with ⟨rfl, rfl⟩
    have hP_eq : P₁ = P₂ := Subtype.ext hPv
    subst hP_eq
    rfl
  have hmk3_mem : ∀ s ∈ Fam,
      InJordanStratum (Nat.Partition.indiscrete 3) (TauCeti.Nat.Partition.ones 0) (mk3 s) ∧
        infHeight (mk3 s : Matrix (Fin 3) (Fin 3) ℤ) ≤ H := by
    rintro ⟨P, b₁, b₂⟩ hs
    rcases Finset.mem_sigma.mp hs with ⟨hP_nonid, hb_good⟩
    have hP_SAll : P ∈ SAllSet :=
      hSAll_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hP_nonid)
    rcases Finset.mem_filter.mp hb_good with ⟨hb_prod, hcol_nz⟩
    rcases Finset.mem_product.mp hb_prod with ⟨hb₁_I, hb₂_I⟩
    have hchar3 : (mk3 ⟨P, b₁, b₂⟩).val.charpoly = unipotentCubicPoly :=
      charpoly_embedRank2In3Mat_of_unip2 hP_SAll.1 b₁ b₂
    have hsq_ne : ((mk3 ⟨P, b₁, b₂⟩).val - 1) ^ 2 ≠ 0 := by
      rcases sq_sub_one_embedRank2In3Mat_col2 P.val b₁ b₂ with ⟨h02, h12⟩
      intro h0
      rcases hcol_nz with hc0 | hc1
      · apply hc0
        have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 0 2) h0
        dsimp only [mk3] at h
        rw [h02] at h
        exact h
      · apply hc1
        have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ ↦ M 1 2) h0
        dsimp only [mk3] at h
        rw [h12] at h
        exact h
    refine ⟨inJordanStratum_indiscrete_three_of_sq_ne_zero _ hchar3 hsq_ne, ?_⟩
    rw [infHeight_le_iff hH0]
    have hP_ent := (infHeight_le_iff hH0).mp hP_SAll.2
    have hb₁_abs : |(b₁ : ℝ)| ≤ H := by
      have hZ : |b₁| ≤ (K : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hb₁_I)
      have hR : |(b₁ : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hZ
      exact hR.trans hK_le_H
    have hb₂_abs : |(b₂ : ℝ)| ≤ H := by
      have hZ : |b₂| ≤ (K : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hb₂_I)
      have hR : |(b₂ : ℝ)| ≤ (K : ℝ) := by exact_mod_cast hZ
      exact hR.trans hK_le_H
    intro ⟨i, hi⟩ ⟨j, hj⟩
    match i, j with
    | 0, 0 => exact hP_ent 0 0
    | 0, 1 => exact hP_ent 0 1
    | 0, 2 => exact hb₁_abs
    | 1, 0 => exact hP_ent 1 0
    | 1, 1 => exact hP_ent 1 1
    | 1, 2 => exact hb₂_abs
    | 2, 0 => simp [mk3, embedRank2In3Mat, hH0]
    | 2, 1 => simp [mk3, embedRank2In3Mat, hH0]
    | 2, 2 =>
      dsimp only [mk3, embedRank2In3Mat, Matrix.of_apply]
      norm_num
      linarith
    | _ + 3, _ => omega
    | _, _ + 3 => omega
  have hFam_card_ge : SNonid.card * (2 * K * (2 * K + 1)) ≤ Fam.card := by
    rw [Finset.card_sigma]
    calc
      SNonid.card * (2 * K * (2 * K + 1))
          = ∑ _P ∈ SNonid, 2 * K * (2 * K + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ SNonid, (GoodCols P).card := Finset.sum_le_sum hGood_card
  have hncard_ge :
      Fam.card ≤
        jordanStratumCount (Nat.Partition.indiscrete 3) (TauCeti.Nat.Partition.ones 0) H := by
    rw [jordanStratumCount_def, ← Set.ncard_coe_finset Fam,
      ← Set.ncard_image_of_injective _ hmk3_inj]
    refine Set.ncard_le_ncard ?_ ?_
    · rintro A ⟨s, hs, rfl⟩
      exact hmk3_mem s hs
    · exact (finite_sl_infHeight_le 3 H).subset fun _ h ↦ h.2
  have hSNonid_real :
      (1 / 96 : ℝ) * H * Real.log H ≤ (SNonid.card : ℝ) := by
    have h2_low := parabolic2_count_lower_bound 1 (by norm_num) hH
    rw [← hSAll_eq_count] at h2_low
    have hhalf : ((SAll.card : ℝ) / 2) ≤ (SNonid.card : ℝ) := by
      have hge2_R : (2 : ℝ) ≤ (SAll.card : ℝ) := by exact_mod_cast hSAll_ge2
      have hsub_R : (SNonid.card : ℝ) = (SAll.card : ℝ) - 1 := by
        rw [hSNonid_card, Nat.cast_sub (by omega : 1 ≤ SAll.card)]
        simp
      linarith
    linarith
  have hK_sq_ge : H ^ 2 ≤ ((2 * K * (2 * K + 1) : ℕ) : ℝ) := by
    have h2K_ge_H : H ≤ ((2 * K : ℕ) : ℝ) := by
      have hK3_R : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
      push_cast
      linarith
    have h2K1_ge_H : H ≤ ((2 * K + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    calc
      H ^ 2 = H * H := sq H
      _ ≤ ((2 * K : ℕ) : ℝ) * ((2 * K + 1 : ℕ) : ℝ) :=
          mul_le_mul h2K_ge_H h2K1_ge_H hH0 (Nat.cast_nonneg _)
      _ = ((2 * K * (2 * K + 1) : ℕ) : ℝ) := by
          push_cast
          ring
  have hcast_le :
      (SNonid.card : ℝ) * ((2 * K * (2 * K + 1) : ℕ) : ℝ) ≤
        (jordanStratumCount (Nat.Partition.indiscrete 3) (TauCeti.Nat.Partition.ones 0) H : ℝ) := by
    rw [← Nat.cast_mul]
    exact_mod_cast hFam_card_ge.trans hncard_ge
  calc
    (1 / 96 : ℝ) * H ^ 3 * Real.log H
        = ((1 / 96 : ℝ) * H * Real.log H) * H ^ 2 := by ring
    _ ≤ (SNonid.card : ℝ) * ((2 * K * (2 * K + 1) : ℕ) : ℝ) :=
        mul_le_mul hSNonid_real hK_sq_ge (by positivity) (Nat.cast_nonneg _)
    _ ≤ (jordanStratumCount (Nat.Partition.indiscrete 3) (TauCeti.Nat.Partition.ones 0) H : ℝ) :=
        hcast_le

/-- Refutation of the Section 7 Corollary (`main.tex` lines 408--414): it is not true that for
every fixed pair of Jordan partitions $(\lambda^{(+)}, \lambda^{(-)})$, the stratum counting
function is $O\bigl(H^{\binom{a+b}{2}}\bigr)$. -/
theorem not_literal_cor_jordan_refined :
    ¬ ∀ (a b : ℕ), Even b →
        ∀ (lamPlus : a.Partition) (lamMinus : b.Partition),
          ((fun H : ℝ ↦ (jordanStratumCount lamPlus lamMinus H : ℝ)) =O[atTop]
            fun H : ℝ ↦ H ^ (a + b).choose 2) := by
  intro hall
  have h30 := hall 3 0 Even.zero (Nat.Partition.indiscrete 3) (TauCeti.Nat.Partition.ones 0)
  have hchoose : (3 + 0 : ℕ).choose 2 = 3 := by decide
  rw [hchoose] at h30
  refine not_isBigO_pow_of_log_lower_bound (c := 1 / 96) (by norm_num) ?_ h30
  intro H hH
  exact indiscrete3_stratum_lower_bound_log hH

/-! ### Section 8 (`sec:heights`): Entrywise $\ell^p$ and Frobenius height equivalence -/

/-- Lower norm comparison (`main.tex` lines 421--425): for $n \ge 1$ and $1 \le p < \infty$,
$\|A\|_\infty \le H_p(A)$ for every $A \in M_n(\mathbb{Z})$. -/
theorem infHeight_le_lpHeight {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    infHeight A ≤ lpHeight p A := by
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i₀, j₀⟩, _, hsup⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne (fun ij : Fin n × Fin n ↦ (A ij.1 ij.2).natAbs)
  have hmax : infHeight A = |(A i₀ j₀ : ℝ)| := by
    rw [infHeight_def, hsup, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p_nn : 0 ≤ 1 / p := by positivity
  have hterm_le :
      |(A i₀ j₀ : ℝ)| ^ p ≤ ∑ ij : Fin n × Fin n, |(A ij.1 ij.2 : ℝ)| ^ p := by
    refine Finset.single_le_sum (f := fun ij : Fin n × Fin n ↦ |(A ij.1 ij.2 : ℝ)| ^ p) ?_
      (Finset.mem_univ (i₀, j₀))
    intro ij _
    exact Real.rpow_nonneg (abs_nonneg _) p
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) p) hterm_le h1p_nn
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hrpow
  rw [hmax, lpHeight_def]
  exact hrpow

/-- Upper norm comparison (`main.tex` lines 421--425): for every $n \in \mathbb{N}$ and
$1 \le p < \infty$, $H_p(A) \le (n^2)^{1/p} \|A\|_\infty$ for all $A \in M_n(\mathbb{Z})$. -/
theorem lpHeight_le_rpow_infHeight (n : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    lpHeight p A ≤ ((n ^ 2 : ℕ) : ℝ) ^ (1 / p) * infHeight A := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have h1p_nn : 0 ≤ 1 / p := by positivity
  have hsum_le :
      ∑ ij : Fin n × Fin n, |(A ij.1 ij.2 : ℝ)| ^ p ≤
        ((n ^ 2 : ℕ) : ℝ) * (infHeight A) ^ p := by
    calc
      ∑ ij : Fin n × Fin n, |(A ij.1 ij.2 : ℝ)| ^ p
          ≤ ∑ _ij : Fin n × Fin n, (infHeight A) ^ p := by
            refine Finset.sum_le_sum ?_
            intro ij _
            exact Real.rpow_le_rpow (abs_nonneg _)
              (abs_entry_le_infHeight A ij.1 ij.2) hp_pos.le
      _ = ((n ^ 2 : ℕ) : ℝ) * (infHeight A) ^ p := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, ← sq]
  have hsum_nn : 0 ≤ ∑ ij : Fin n × Fin n, |(A ij.1 ij.2 : ℝ)| ^ p := by
    refine Finset.sum_nonneg ?_
    intro ij _
    exact Real.rpow_nonneg (abs_nonneg _) p
  rw [lpHeight_def]
  calc
    (∑ ij : Fin n × Fin n, |(A ij.1 ij.2 : ℝ)| ^ p) ^ (1 / p)
        ≤ (((n ^ 2 : ℕ) : ℝ) * (infHeight A) ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow hsum_nn hsum_le h1p_nn
    _ = ((n ^ 2 : ℕ) : ℝ) ^ (1 / p) * ((infHeight A) ^ p) ^ (1 / p) :=
          Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (infHeight_nonneg A) p)
    _ = ((n ^ 2 : ℕ) : ℝ) ^ (1 / p) * infHeight A := by
          rw [← Real.rpow_mul (infHeight_nonneg A), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Frobenius norm ($p = 2$) specialization (`main.tex` line 424):
$\|A\|_\infty \le \|A\|_2 \le n \|A\|_\infty$ for $n \ge 1$. -/
theorem frobeniusHeight_bounds {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    infHeight A ≤ frobeniusHeight A ∧ frobeniusHeight A ≤ (n : ℝ) * infHeight A := by
  rw [frobeniusHeight_def]
  refine ⟨infHeight_le_lpHeight hn (by norm_num) A, ?_⟩
  have hup := lpHeight_le_rpow_infHeight n (p := 2) (by norm_num) A
  have hrpow_sq : ((n ^ 2 : ℕ) : ℝ) ^ (1 / (2 : ℝ)) = (n : ℝ) := by
    have hcast : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
      rw [Nat.cast_pow]
      norm_num
    rw [hcast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rwa [hrpow_sq] at hup

/-- Finiteness of $\{A \in \mathrm{SL}_n(\mathbb{Z}) : H_q(A) \le H\}$ for $n \ge 1$ and
$q \ge 1$. -/
theorem finite_sl_lpHeight_le {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 ≤ q) (H : ℝ) :
    {A : SpecialLinearGroup (Fin n) ℤ |
      lpHeight q (A : Matrix (Fin n) (Fin n) ℤ) ≤ H}.Finite := by
  refine (finite_sl_infHeight_le n H).subset ?_
  intro A hA
  exact (infHeight_le_lpHeight hn hq A.val).trans hA

/-- Section 8 counting-function sandwich (`main.tex` lines 426--430): for $n \ge 1$ and
$q \ge 1$,
$N_f\bigl(H / (n^2)^{1/q}\bigr) \le N_{f, \ell^q}(H) \le N_f(H)$. -/
theorem charpolyCount_lp_sandwich {n : ℕ} (hn : 1 ≤ n) {q : ℝ} (hq : 1 ≤ q)
    (f : ℤ[X]) (H : ℝ) :
    charpolyCount n f (H / ((n ^ 2 : ℕ) : ℝ) ^ (1 / q)) ≤ charpolyCountLp n q f H ∧
      charpolyCountLp n q f H ≤ charpolyCount n f H := by
  have hc_pos : 0 < ((n ^ 2 : ℕ) : ℝ) ^ (1 / q) := by
    have hn_pos : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
      exact_mod_cast this
    exact Real.rpow_pos_of_pos hn_pos _
  refine ⟨?_, ?_⟩
  · rw [charpolyCount_def, charpolyCountLp_def]
    refine Set.ncard_le_ncard ?_ ((finite_sl_lpHeight_le hn hq H).subset fun _ h ↦ h.2)
    intro A hA
    refine ⟨hA.1, ?_⟩
    calc
      lpHeight q A.val ≤ ((n ^ 2 : ℕ) : ℝ) ^ (1 / q) * infHeight A.val :=
        lpHeight_le_rpow_infHeight n hq A.val
      _ ≤ ((n ^ 2 : ℕ) : ℝ) ^ (1 / q) * (H / ((n ^ 2 : ℕ) : ℝ) ^ (1 / q)) :=
        mul_le_mul_of_nonneg_left hA.2 hc_pos.le
      _ = H := mul_div_cancel₀ H hc_pos.ne'
  · rw [charpolyCountLp_def, charpolyCount_def]
    refine Set.ncard_le_ncard ?_ ((finite_sl_infHeight_le n H).subset fun _ h ↦ h.2)
    intro A hA
    exact ⟨hA.1, (infHeight_le_lpHeight hn hq A.val).trans hA.2⟩

/-- Transfer of non-$O\bigl(H^{\binom{n}{2}}\bigr)$ asymptotics to all entrywise $\ell^q$ heights
($q \ge 1$) for $n \ge 2$, $a + b = n$, and $b$ even (`main.tex` Section 8). -/
theorem not_isBigO_splitTwoEigen_countLp {n a b : ℕ}
    (hn : 2 ≤ n) (hab : a + b = n) (hb : Even b) {q : ℝ} (hq : 1 ≤ q) :
    ¬ ((fun H : ℝ ↦ (charpolyCountLp n q (splitTwoEigenPoly a b) H : ℝ)) =O[atTop]
        fun H : ℝ ↦ H ^ n.choose 2) := by
  intro hBigO
  rw [Asymptotics.isBigO_iff'] at hBigO
  obtain ⟨C, hC_pos, hEv⟩ := hBigO
  obtain ⟨B, hB⟩ := eventually_atTop.mp hEv
  let c : ℝ := ((n ^ 2 : ℕ) : ℝ) ^ (1 / q)
  have hc_pos : 0 < c := by
    have hn_pos : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
      exact_mod_cast this
    exact Real.rpow_pos_of_pos hn_pos _
  apply not_isBigO_splitTwoEigen_count hn hab hb
  rw [Asymptotics.isBigO_iff']
  refine ⟨C * c ^ n.choose 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (|B| / c + 1))] with H hH
  have hH1 : 1 ≤ H := (le_max_left _ _).trans hH
  have hHB : B ≤ c * H := by
    have hdiv : |B| / c + 1 ≤ H := (le_max_right _ _).trans hH
    have habs_le : |B| ≤ c * H := by
      have := (div_le_iff₀ hc_pos).mp (by linarith : |B| / c ≤ H)
      rwa [mul_comm] at this
    exact (le_abs_self B).trans habs_le
  have hsand := (charpolyCount_lp_sandwich (by omega : 1 ≤ n) hq
    (splitTwoEigenPoly a b) (c * H)).1
  have hdiv_eq : c * H / c = H := mul_div_cancel_left₀ H hc_pos.ne'
  rw [hdiv_eq] at hsand
  have hLp_le := hB (c * H) hHB
  have hcH_nn : 0 ≤ c * H := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg hcH_nn _)] at hLp_le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
  have hsand_R :
      (charpolyCount n (splitTwoEigenPoly a b) H : ℝ) ≤
        (charpolyCountLp n q (splitTwoEigenPoly a b) (c * H) : ℝ) := by
    exact_mod_cast hsand
  calc
    (charpolyCount n (splitTwoEigenPoly a b) H : ℝ)
        ≤ (charpolyCountLp n q (splitTwoEigenPoly a b) (c * H) : ℝ) := hsand_R
    _ ≤ C * (c * H) ^ n.choose 2 := hLp_le
    _ = C * c ^ n.choose 2 * H ^ n.choose 2 := by
        rw [mul_pow]
        ring

end Papers.arxiv_2507_15129
