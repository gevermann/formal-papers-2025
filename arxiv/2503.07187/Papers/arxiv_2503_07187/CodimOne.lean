module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez,
   "Regular evolution algebras are closed under subalgebras", arXiv:2503.07187v1,
   https://arxiv.org/abs/2503.07187v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2503_07187.Basic
public import Papers.arxiv_2503_07187.NaturalBasis

/-!
# Codimension-One Subalgebras of Regular Evolution Algebras

Classification and existence criteria for codimension-one non-unital subalgebras of
finite-dimensional perfect (regular) evolution algebras over an arbitrary field `K`, together with
three-dimensional cubic equivalences over algebraically closed and real closed fields and sharp
counterexamples to the unquantified pair formulations in the source paper.

## Main declarations

- **Master closure criterion** (`Papers.arxiv_2503_07187`): `codimOneSubalgebra`,
  `toSubmodule_codimOneSubalgebra`, `isCodimOneSubalgebra_codimOneSubalgebra`,
  `exists_subalgebra_codimOneSubspace_iff`.
- **Rank-one necessity** (`Papers.arxiv_2503_07187`):
  `rank_codimOneSubmatrix_le_one_of_codimOneSubspace`,
  `exists_rank_codimOneSubmatrix_le_one_of_isCodimOneSubalgebra`,
  `exists_lt_rank_codimOneSubmatrix_le_one_of_isCodimOneSubalgebra`.
- **Rank-one characterization** (`Papers.arxiv_2503_07187`):
  `exists_row_codimOneSubmatrix_ne_zero_of_rank_eq_one`, `codimOneSubspace_rank_eq_one_iff`,
  `exists_subalgebra_codimOneSubspace_of_rank_eq_one_iff`, `eq_codimOneSubspace_of_row_ne_zero`.
- **Rank-zero characterization** (`Papers.arxiv_2503_07187`): `rank_codimOneSubmatrix_eq_zero_iff`,
  `codimOneSubspace_sloped_rank_eq_zero_iff`, `codimOneSubspace_ne_right_rank_eq_zero_iff`,
  `codimOneSubspace_ne_left_rank_eq_zero_iff`, `exists_codimOneSubspace_of_rank_eq_zero_iff`.
- **Global classification and existence** (`Papers.arxiv_2503_07187`):
  `exists_isCodimOneSubalgebra_toSubmodule_eq_iff`, `isCodimOneSubalgebra_iff_exists_pair`,
  `exists_isCodimOneSubalgebra_iff`.
- **Fixed-pair boundary disproofs** (`Papers.arxiv_2503_07187`): `prop5aCounterexampleMatrix`,
  `prop5aCounterexampleMatrix_def`, `prop5aCounterexampleMatrix_apply`,
  `not_prop5a_global_rat`, `not_prop5b_global_rat`.
- **Cubic criterion and 3D equivalences** (`Papers.arxiv_2503_07187`):
  `structureMatrix_cubic_of_codimOneSubspace`, `exists_codimOneSubspace_iff_cubic_of_isAlgClosed`,
  `exists_codimOneSubspace_iff_cubic_of_isRealClosed`, `exists_codimOneSubspace_iff_cubic_real`.

## Source correspondence

- `main.tex`:
  - Master conditions (Equations (3), (5), and (6), lines 226–247):
    `codimOneSubalgebra`, `toSubmodule_codimOneSubalgebra`,
    `isCodimOneSubalgebra_codimOneSubalgebra`, `exists_subalgebra_codimOneSubspace_iff`.
  - Proposition 5 necessity (lines 206–209):
    `rank_codimOneSubmatrix_le_one_of_codimOneSubspace`,
    `exists_rank_codimOneSubmatrix_le_one_of_isCodimOneSubalgebra`,
    `exists_lt_rank_codimOneSubmatrix_le_one_of_isCodimOneSubalgebra`.
  - Proposition 5(a) (Equation (3), lines 211–218):
    `exists_row_codimOneSubmatrix_ne_zero_of_rank_eq_one`, `codimOneSubspace_rank_eq_one_iff`,
    `exists_subalgebra_codimOneSubspace_of_rank_eq_one_iff`, `eq_codimOneSubspace_of_row_ne_zero`,
    `not_prop5a_global_rat`.
  - Proposition 5(b) (Equation (4), lines 219–224):
    `rank_codimOneSubmatrix_eq_zero_iff`, `codimOneSubspace_sloped_rank_eq_zero_iff`,
    `codimOneSubspace_ne_right_rank_eq_zero_iff`, `codimOneSubspace_ne_left_rank_eq_zero_iff`,
    `exists_codimOneSubspace_of_rank_eq_zero_iff`, `not_prop5b_global_rat`,
    `exists_isCodimOneSubalgebra_toSubmodule_eq_iff`, `isCodimOneSubalgebra_iff_exists_pair`,
    `exists_isCodimOneSubalgebra_iff`. See `README.md` (Note 3) for the pair-quantification
    refinement.
  - Corollary 7 (lines 255–262): `structureMatrix_cubic_of_codimOneSubspace`,
    `exists_codimOneSubspace_iff_cubic_of_isAlgClosed`,
    `exists_codimOneSubspace_iff_cubic_of_isRealClosed`, `exists_codimOneSubspace_iff_cubic_real`.
-/

@[expose] public section

namespace Papers.arxiv_2503_07187

open EvolutionAlgebra

/-! ### 1. Master codimension-one closure criterion -/

section MasterClosure
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

private lemma mem_span_pair_iff_coords (b : Module.Basis ι K A) (p q : ι) {v : A} :
    v ∈ Submodule.span K {b p, b q} ↔ ∃ α β : K, v = α • b p + β • b q := by
  rw [Submodule.mem_span_pair]
  exact ⟨fun ⟨a, c, h⟩ ↦ ⟨a, c, h.symm⟩, fun ⟨a, c, h⟩ ↦ ⟨a, c, h.symm⟩⟩

private lemma exists_coords_ne_zero_of_mem_span_pair (b : Module.Basis ι K A) (p q : ι) {v : A}
    (hv : v ∈ Submodule.span K {b p, b q}) (hv0 : v ≠ 0) :
    ∃ α β : K, (α ≠ 0 ∨ β ≠ 0) ∧ v = α • b p + β • b q := by
  obtain ⟨α, β, rfl⟩ := (mem_span_pair_iff_coords b p q).mp hv
  refine ⟨α, β, ?_, rfl⟩
  by_contra h; push Not at h; exact hv0 (by simp [h.1, h.2])

private lemma lin_comb_pair_ne_zero (b : Module.Basis ι K A) {p q : ι} (hpq : p ≠ q)
    {α β : K} (hαβ : α ≠ 0 ∨ β ≠ 0) : α • b p + β • b q ≠ 0 := by
  intro h0; rcases hαβ with hα | hβ
  · have hp := congrArg (fun z ↦ b.repr z p) h0; simp [b.repr_self, hpq, hα] at hp
  · have hq := congrArg (fun z ↦ b.repr z q) h0; simp [b.repr_self, hpq.symm, hβ] at hq

private lemma codimOneSubspace_smul (b : Module.Basis ι K A) (p q : ι)
    {c : K} (hc : c ≠ 0) (v : A) :
    codimOneSubspace b p q (c • v) = codimOneSubspace b p q v := by
  rw [codimOneSubspace_def, codimOneSubspace_def, Submodule.span_union, Submodule.span_union,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hc)]

private lemma codimOneSubspace_basis_left (b : Module.Basis ι K A) {p q : ι} (hpq : p ≠ q) :
    codimOneSubspace b p q (b p) = Submodule.span K (b '' {i : ι | i ≠ q}) := by
  rw [codimOneSubspace_def]; congr 1; ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨i, ⟨_, hiq⟩, hx⟩ ↦ ⟨i, hiq, hx⟩) (fun hx ↦ ⟨p, hpq, hx.symm⟩),
    fun ⟨i, hiq, hx⟩ ↦ ?_⟩
  by_cases hip : i = p
  · exact Or.inr (hx ▸ hip ▸ rfl)
  · exact Or.inl ⟨i, ⟨hip, hiq⟩, hx⟩

private lemma codimOneSubspace_basis_right (b : Module.Basis ι K A) {p q : ι} (hpq : p ≠ q) :
    codimOneSubspace b p q (b q) = Submodule.span K (b '' {i : ι | i ≠ p}) := by
  rw [codimOneSubspace_def]; congr 1; ext x
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨i, ⟨hip, _⟩, hx⟩ ↦ ⟨i, hip, hx⟩)
    (fun hx ↦ ⟨q, hpq.symm, hx.symm⟩), fun ⟨i, hip, hx⟩ ↦ ?_⟩
  by_cases hiq : i = q
  · exact Or.inr (hx ▸ hiq ▸ rfl)
  · exact Or.inl ⟨i, ⟨hip, hiq⟩, hx⟩

private lemma isCodimOneSubalgebra_of_codimOneSubspace {b : Module.Basis ι K A} {p q : ι}
    (hpq : p ≠ q) {v : A} (hv : v ∈ Submodule.span K {b p, b q}) (hv0 : v ≠ 0)
    {U : NonUnitalSubalgebra K A} (hU : U.toSubmodule = codimOneSubspace b p q v) :
    IsCodimOneSubalgebra U := by
  rw [isCodimOneSubalgebra_iff, hU]; exact finrank_quot_codimOneSubspace b hpq hv hv0

private lemma repr_mul_lin_comb_pair [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q) (α β : K) (k : ι) :
    b.repr ((α • b p + β • b q) * (α • b p + β • b q)) k =
      α ^ 2 * structureMatrix b p k + β ^ 2 * structureMatrix b q k := by
  have hmul : (α • b p + β • b q) * (α • b p + β • b q) =
      α ^ 2 • (b p * b p) + β ^ 2 • (b q * b q) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hb p q hpq, hb q p hpq.symm,
      smul_zero, add_zero, zero_add, smul_smul, sq]
  rw [hmul, map_add, map_smul, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, structureMatrix_apply,
    structureMatrix_apply]

/-- Codimension-one non-unital subalgebra `codimOneSubspace b p q (α • b p + β • b q)` attached
to a natural basis `b`, distinct indices `p ≠ q`, and scalars `α, β : K` satisfying the column and
cubic closure conditions. -/
noncomputable def codimOneSubalgebra [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q) (α β : K)
    (hcols : ∀ i : ι, i ≠ p → i ≠ q →
      ∃ c : K, structureMatrix b i p = c * α ∧ structureMatrix b i q = c * β)
    (hcubic : α ^ 2 * β * structureMatrix b p p + β ^ 3 * structureMatrix b q p =
      α ^ 3 * structureMatrix b p q + α * β ^ 2 * structureMatrix b q q) :
    NonUnitalSubalgebra K A :=
  (codimOneSubspace b p q (α • b p + β • b q)).toNonUnitalSubalgebra fun x y hx hy ↦ by
    classical
    rw [mem_codimOneSubspace_iff b hpq] at hx hy ⊢
    obtain ⟨cx, hxp, hxq⟩ := hx; obtain ⟨cy, hyp, hyq⟩ := hy
    let S : Finset ι := insert p (insert q (b.repr x).support)
    have hS_repr (j : ι) : b.repr (x * y) j =
        (b.repr x p * b.repr y p) * structureMatrix b p j +
          (b.repr x q * b.repr y q) * structureMatrix b q j +
          ∑ i ∈ (S.erase p).erase q, (b.repr x i * b.repr y i) * structureMatrix b i j := by
      rw [hb.mul_eq_sum_repr, map_sum]
      have hsum_j : (∑ i ∈ (b.repr x).support, b.repr ((b.repr x i * b.repr y i) • (b i * b i))) j =
          ∑ i ∈ (b.repr x).support, (b.repr x i * b.repr y i) * structureMatrix b i j := by
        change Finsupp.applyAddHom j
            (∑ i ∈ (b.repr x).support, b.repr ((b.repr x i * b.repr y i) • (b i * b i))) = _
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Finsupp.applyAddHom_apply, smul_eq_mul, structureMatrix_apply]
      have h2 : ∑ i ∈ (b.repr x).support, (b.repr x i * b.repr y i) * structureMatrix b i j =
          ∑ i ∈ S, (b.repr x i * b.repr y i) * structureMatrix b i j :=
        Finset.sum_subset ((Finset.subset_insert q _).trans (Finset.subset_insert p _))
          fun i _ hni ↦ by simp [Finsupp.notMem_support_iff.mp hni]
      rw [hsum_j, h2, ← Finset.add_sum_erase S _ (Finset.mem_insert_self p _),
        ← Finset.add_sum_erase (S.erase p) _
          (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_insert_of_mem (Finset.mem_insert_self q _)⟩),
        add_assoc]
    let c_off : ι → K := fun i ↦
      if hip : i = p then 0 else if hiq : i = q then 0 else (hcols i hip hiq).choose
    have hc_off (i : ι) (hip : i ≠ p) (hiq : i ≠ q) :
        structureMatrix b i p = c_off i * α ∧ structureMatrix b i q = c_off i * β := by
      simp only [c_off, hip, hiq, ↓reduceDIte]; exact (hcols i hip hiq).choose_spec
    let coff_sum : K := ∑ i ∈ (S.erase p).erase q, (b.repr x i * b.repr y i) * c_off i
    have hsum_off (j : ι) (γ : K) (hγ : ∀ i, i ≠ p → i ≠ q → structureMatrix b i j = c_off i * γ) :
        ∑ i ∈ (S.erase p).erase q, (b.repr x i * b.repr y i) * structureMatrix b i j =
          coff_sum * γ := by
      dsimp only [coff_sum]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hγ i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          (Finset.mem_erase.mp hi).1, ← mul_assoc]
    have hsum_p := hsum_off p α fun i hp hq ↦ (hc_off i hp hq).1
    have hsum_q := hsum_off q β fun i hp hq ↦ (hc_off i hp hq).2
    by_cases hαβ : α ≠ 0 ∨ β ≠ 0
    · obtain ⟨k, hk1, hk2⟩ : ∃ k : K,
          α ^ 2 * structureMatrix b p p + β ^ 2 * structureMatrix b q p = k * α ∧
            α ^ 2 * structureMatrix b p q + β ^ 2 * structureMatrix b q q = k * β := by
        rcases hαβ with hα | hβ
        · exact ⟨(α ^ 2 * structureMatrix b p p + β ^ 2 * structureMatrix b q p) * α⁻¹,
            (inv_mul_cancel_right₀ hα _).symm,
            mul_left_cancel₀ hα (by field_simp; linear_combination -hcubic)⟩
        · exact ⟨(α ^ 2 * structureMatrix b p q + β ^ 2 * structureMatrix b q q) * β⁻¹,
            mul_left_cancel₀ hβ (by field_simp; linear_combination hcubic),
            (inv_mul_cancel_right₀ hβ _).symm⟩
      exact ⟨cx * cy * k + coff_sum,
        by rw [hS_repr p, hsum_p, hxp, hyp, hxq, hyq]; linear_combination (cx * cy) * hk1,
        by rw [hS_repr q, hsum_q, hxp, hyp, hxq, hyq]; linear_combination (cx * cy) * hk2⟩
    · push Not at hαβ; rcases hαβ with ⟨rfl, rfl⟩
      exact ⟨coff_sum, by rw [hS_repr p, hsum_p, hxp, hxq]; simp,
        by rw [hS_repr q, hsum_q, hxp, hxq]; simp⟩

@[simp, grind =]
theorem toSubmodule_codimOneSubalgebra [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q) (α β : K)
    (hcols : ∀ i : ι, i ≠ p → i ≠ q →
      ∃ c : K, structureMatrix b i p = c * α ∧ structureMatrix b i q = c * β)
    (hcubic : α ^ 2 * β * structureMatrix b p p + β ^ 3 * structureMatrix b q p =
      α ^ 3 * structureMatrix b p q + α * β ^ 2 * structureMatrix b q q) :
    (codimOneSubalgebra b hb hpq α β hcols hcubic).toSubmodule =
      codimOneSubspace b p q (α • b p + β • b q) := rfl

/-- When `α ≠ 0 ∨ β ≠ 0`, `codimOneSubalgebra` is a codimension-one non-unital subalgebra of `A`. -/
theorem isCodimOneSubalgebra_codimOneSubalgebra [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    {p q : ι} (hpq : p ≠ q) {α β : K} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hcols : ∀ i : ι, i ≠ p → i ≠ q →
      ∃ c : K, structureMatrix b i p = c * α ∧ structureMatrix b i q = c * β)
    (hcubic : α ^ 2 * β * structureMatrix b p p + β ^ 3 * structureMatrix b q p =
      α ^ 3 * structureMatrix b p q + α * β ^ 2 * structureMatrix b q q) :
    IsCodimOneSubalgebra (codimOneSubalgebra b hb hpq α β hcols hcubic) :=
  isCodimOneSubalgebra_of_codimOneSubspace hpq ((mem_span_pair_iff_coords b p q).mpr ⟨α, β, rfl⟩)
    (lin_comb_pair_ne_zero b hpq hαβ) (toSubmodule_codimOneSubalgebra b hb hpq α β hcols hcubic)

/-- Master characterization of when `codimOneSubspace b p q (α • b p + β • b q)` (for `p ≠ q`) is
the underlying submodule of a non-unital subalgebra of `A`. -/
theorem exists_subalgebra_codimOneSubspace_iff [IsScalarTower K A A] [SMulCommClass K A A]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q) {α β : K} :
    (∃ U : NonUnitalSubalgebra K A,
        U.toSubmodule = codimOneSubspace b p q (α • b p + β • b q)) ↔
      (∀ i : ι, i ≠ p → i ≠ q →
        ∃ c : K, structureMatrix b i p = c * α ∧ structureMatrix b i q = c * β) ∧
      α ^ 2 * β * structureMatrix b p p + β ^ 3 * structureMatrix b q p =
        α ^ 3 * structureMatrix b p q + α * β ^ 2 * structureMatrix b q q := by
  refine ⟨fun ⟨U, hU⟩ ↦ ⟨fun i hip hiq ↦ ?_, ?_⟩, fun ⟨hcols, hcubic⟩ ↦
    ⟨codimOneSubalgebra b hb hpq α β hcols hcubic,
      toSubmodule_codimOneSubalgebra b hb hpq α β hcols hcubic⟩⟩
  · have hbi : b i ∈ U := by
      rw [← NonUnitalSubalgebra.mem_toSubmodule, hU]
      exact basis_mem_codimOneSubspace b (α • b p + β • b q) hip hiq
    have hsq : b i * b i ∈ codimOneSubspace b p q (α • b p + β • b q) := by
      rw [← hU, NonUnitalSubalgebra.mem_toSubmodule]; exact U.mul_mem hbi hbi
    simpa only [structureMatrix_apply] using (mem_codimOneSubspace_iff b hpq).mp hsq
  · have hv : α • b p + β • b q ∈ U := by
      rw [← NonUnitalSubalgebra.mem_toSubmodule, hU]; exact mem_codimOneSubspace_self b p q _
    have hsq : (α • b p + β • b q) * (α • b p + β • b q) ∈
        codimOneSubspace b p q (α • b p + β • b q) := by
      rw [← hU, NonUnitalSubalgebra.mem_toSubmodule]; exact U.mul_mem hv hv
    obtain ⟨k, hkp, hkq⟩ := (mem_codimOneSubspace_iff b hpq).mp hsq
    rw [repr_mul_lin_comb_pair b hb hpq α β p] at hkp
    rw [repr_mul_lin_comb_pair b hb hpq α β q] at hkq
    linear_combination β * hkp - α * hkq

end MasterClosure

/-! ### 2. Rank-one necessity -/

section RankNecessity
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- If `codimOneSubspace b p q v` is a subalgebra for some `v ∈ span {b p, b q}` with `p ≠ q`,
then `(codimOneSubmatrix b p q).rank ≤ 1`. -/
theorem rank_codimOneSubmatrix_le_one_of_codimOneSubspace [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q) {v : A}
    (hv : v ∈ Submodule.span K {b p, b q})
    (hsub : ∃ U : NonUnitalSubalgebra K A, U.toSubmodule = codimOneSubspace b p q v) :
    (codimOneSubmatrix b p q).rank ≤ 1 := by
  obtain ⟨α, β, rfl⟩ := (mem_span_pair_iff_coords b p q).mp hv
  obtain ⟨hcols, _⟩ := (exists_subalgebra_codimOneSubspace_iff b hb hpq).mp hsub
  let M := codimOneSubmatrix b p q
  let w : Fin 2 → K := Fin.cases α (fun _ ↦ β)
  have hrange_le : Submodule.span K (Set.range M.row) ≤ Submodule.span K {w} := by
    rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
    obtain ⟨c, hcp, hcq⟩ := hcols r.1 r.2.1 r.2.2
    refine Submodule.mem_span_singleton.mpr ⟨c, (funext_iff.trans Fin.forall_fin_two).mpr ?_⟩
    exact ⟨by change c * α = codimOneSubmatrix b p q r 0; rw [codimOneSubmatrix_zero, hcp],
      by change c * β = codimOneSubmatrix b p q r 1; rw [codimOneSubmatrix_one, hcq]⟩
  have : Module.Finite K (Fin 2 → K) := Module.Finite.pi
  rw [Matrix.rank_eq_finrank_span_row]; refine le_trans (Submodule.finrank_mono hrange_le) ?_
  by_cases hw : w = 0
  · rw [hw, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
  · rw [finrank_span_singleton hw]

/-- In a finite-dimensional perfect evolution algebra of dimension at least `2` with natural basis
`b`, every codimension-one subalgebra forces `(codimOneSubmatrix b p q).rank ≤ 1` for some
distinct `p ≠ q`. -/
theorem exists_rank_codimOneSubmatrix_le_one_of_isCodimOneSubalgebra [Fintype ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (hcard : 2 ≤ Fintype.card ι)
    {U : NonUnitalSubalgebra K A} (hU : IsCodimOneSubalgebra U) :
    ∃ p q : ι, p ≠ q ∧ (codimOneSubmatrix b p q).rank ≤ 1 := by
  have hdim := (isCodimOneSubalgebra_iff_finrank_add_one b U).mp hU
  obtain ⟨p, q, v, hpq, hv, _, hU_eq⟩ :=
    exists_span_diff_pair_union_singleton_of_finrank_add_one b hb hperf hcard hdim
  rw [← codimOneSubspace_def] at hU_eq
  exact ⟨p, q, hpq, rank_codimOneSubmatrix_le_one_of_codimOneSubspace b hb hpq hv ⟨U, hU_eq⟩⟩

/-- Linearly ordered variant of `exists_rank_codimOneSubmatrix_le_one_of_isCodimOneSubalgebra`
producing `p < q`. -/
theorem exists_lt_rank_codimOneSubmatrix_le_one_of_isCodimOneSubalgebra [Fintype ι] [LinearOrder ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (hcard : 2 ≤ Fintype.card ι)
    {U : NonUnitalSubalgebra K A} (hU : IsCodimOneSubalgebra U) :
    ∃ p q : ι, p < q ∧ (codimOneSubmatrix b p q).rank ≤ 1 := by
  have hdim := (isCodimOneSubalgebra_iff_finrank_add_one b U).mp hU
  obtain ⟨p, q, v, hpq, hv, _, hU_eq⟩ :=
    exists_lt_span_diff_pair_union_singleton_of_finrank_add_one b hb hperf hcard hdim
  rw [← codimOneSubspace_def] at hU_eq
  exact ⟨p, q, hpq, rank_codimOneSubmatrix_le_one_of_codimOneSubspace b hb hpq.ne hv ⟨U, hU_eq⟩⟩

end RankNecessity

/-! ### 3. Rank-one characterization -/

section RankOne
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- If `(codimOneSubmatrix b p q).rank = 1`, then `codimOneSubmatrix b p q` has a nonzero row. -/
theorem exists_row_codimOneSubmatrix_ne_zero_of_rank_eq_one [Finite ι]
    (b : Module.Basis ι K A) {p q : ι} (hrank : (codimOneSubmatrix b p q).rank = 1) :
    ∃ r : {i : ι // i ≠ p ∧ i ≠ q}, codimOneSubmatrix b p q r ≠ 0 := by
  by_contra h; push Not at h
  have hbot : Submodule.span K (Set.range (codimOneSubmatrix b p q).row) = ⊥ := by
    rw [Submodule.span_eq_bot]; rintro _ ⟨r, rfl⟩; exact h r
  rw [Matrix.rank_eq_finrank_span_row, hbot, finrank_bot] at hrank
  exact zero_ne_one hrank

private lemma row_ne_zero_coords_or {f : Fin 2 → K} (hf : f ≠ 0) : f 0 ≠ 0 ∨ f 1 ≠ 0 := by
  by_contra h; push Not at h
  exact hf ((funext_iff.trans Fin.forall_fin_two).mpr ⟨h.1, h.2⟩)

private lemma cols_proportional_of_rank_eq_one [Finite ι]
    (b : Module.Basis ι K A) {p q : ι} (hrank : (codimOneSubmatrix b p q).rank = 1)
    {r : {i : ι // i ≠ p ∧ i ≠ q}} (hr : codimOneSubmatrix b p q r ≠ 0) :
    ∀ i : ι, i ≠ p → i ≠ q →
      ∃ c : K, structureMatrix b i p = c * codimOneSubmatrix b p q r 0 ∧
        structureMatrix b i q = c * codimOneSubmatrix b p q r 1 := by
  let M := codimOneSubmatrix b p q
  have : Module.Finite K (Fin 2 → K) := Module.Finite.pi
  have hle : Submodule.span K {M.row r} ≤ Submodule.span K (Set.range M.row) :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨r, rfl⟩)
  have hfin : Module.finrank K (Submodule.span K (Set.range M.row)) =
      Module.finrank K (Submodule.span K {M.row r}) := by
    rw [← Matrix.rank_eq_finrank_span_row, hrank, finrank_span_singleton (show M.row r ≠ 0 from hr)]
  have heq : Submodule.span K {M.row r} = Submodule.span K (Set.range M.row) :=
    Submodule.eq_of_le_of_finrank_eq hle hfin.symm
  intro i hip hiq
  have hmem : M.row ⟨i, hip, hiq⟩ ∈ Submodule.span K {M.row r} := by
    rw [heq]; exact Submodule.subset_span ⟨⟨i, hip, hiq⟩, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, by simpa only [M, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, codimOneSubmatrix_zero]
      using (congrFun hc 0).symm,
    by simpa only [M, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, codimOneSubmatrix_one] using
      (congrFun hc 1).symm⟩

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- In the rank-one case `(codimOneSubmatrix b p q).rank = 1`, for any nonzero row `r`, the
candidate `codimOneSubspace b p q (M r 0 • b p + M r 1 • b q)` supports a subalgebra if and only
if the cubic compatibility equation holds. -/
theorem codimOneSubspace_rank_eq_one_iff [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q)
    (hrank : (codimOneSubmatrix b p q).rank = 1)
    {r : {i : ι // i ≠ p ∧ i ≠ q}} (hr : codimOneSubmatrix b p q r ≠ 0) :
    (∃ U : NonUnitalSubalgebra K A,
        U.toSubmodule = codimOneSubspace b p q
          (codimOneSubmatrix b p q r 0 • b p + codimOneSubmatrix b p q r 1 • b q)) ↔
      codimOneSubmatrix b p q r 0 ^ 2 * codimOneSubmatrix b p q r 1 * structureMatrix b p p +
          codimOneSubmatrix b p q r 1 ^ 3 * structureMatrix b q p =
        codimOneSubmatrix b p q r 0 ^ 3 * structureMatrix b p q +
          codimOneSubmatrix b p q r 0 * codimOneSubmatrix b p q r 1 ^ 2 *
            structureMatrix b q q := by
  rw [exists_subalgebra_codimOneSubspace_iff b hb hpq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨cols_proportional_of_rank_eq_one b hrank hr, h⟩⟩

/-- For any nonzero row `r` of `codimOneSubmatrix b p q`, any subalgebra of the form
`codimOneSubspace b p q v` (`v ∈ span {b p, b q}`, `v ≠ 0`) coincides with
`codimOneSubspace b p q (M r 0 • b p + M r 1 • b q)` and has codimension one. -/
theorem eq_codimOneSubspace_of_row_ne_zero
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q)
    {r : {i : ι // i ≠ p ∧ i ≠ q}} (hr : codimOneSubmatrix b p q r ≠ 0)
    {v : A} (hv : v ∈ Submodule.span K {b p, b q}) (hv0 : v ≠ 0)
    {U : NonUnitalSubalgebra K A} (hU : U.toSubmodule = codimOneSubspace b p q v) :
    U.toSubmodule = codimOneSubspace b p q
      (codimOneSubmatrix b p q r 0 • b p + codimOneSubmatrix b p q r 1 • b q) ∧
      IsCodimOneSubalgebra U := by
  obtain ⟨γ, δ, rfl⟩ := (mem_span_pair_iff_coords b p q).mp hv
  obtain ⟨hcols, _⟩ := (exists_subalgebra_codimOneSubspace_iff b hb hpq).mp ⟨U, hU⟩
  obtain ⟨c, hcp, hcq⟩ := hcols r.1 r.2.1 r.2.2
  have hc0 : c ≠ 0 := by
    rintro rfl; apply hr; rw [funext_iff, Fin.forall_fin_two]
    exact ⟨by rw [codimOneSubmatrix_zero, hcp, zero_mul, Pi.zero_apply],
      by rw [codimOneSubmatrix_one, hcq, zero_mul, Pi.zero_apply]⟩
  have hvec : codimOneSubmatrix b p q r 0 • b p + codimOneSubmatrix b p q r 1 • b q =
      c • (γ • b p + δ • b q) := by
    rw [codimOneSubmatrix_zero, codimOneSubmatrix_one, hcp, hcq, smul_add, smul_smul, smul_smul]
  exact ⟨by rw [hU, hvec, codimOneSubspace_smul b p q hc0],
    isCodimOneSubalgebra_of_codimOneSubspace hpq hv hv0 hU⟩

/-- In the rank-one case `(codimOneSubmatrix b p q).rank = 1` with nonzero row `r`, there exists a
codimension-one subalgebra of the form `codimOneSubspace b p q v` (`v ∈ span {b p, b q}`, `v ≠ 0`)
if and only if the cubic compatibility equation holds for `(M r 0, M r 1)`. -/
theorem exists_subalgebra_codimOneSubspace_of_rank_eq_one_iff [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q)
    (hrank : (codimOneSubmatrix b p q).rank = 1)
    {r : {i : ι // i ≠ p ∧ i ≠ q}} (hr : codimOneSubmatrix b p q r ≠ 0) :
    (∃ (U : NonUnitalSubalgebra K A) (v : A),
        IsCodimOneSubalgebra U ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
          U.toSubmodule = codimOneSubspace b p q v) ↔
      codimOneSubmatrix b p q r 0 ^ 2 * codimOneSubmatrix b p q r 1 * structureMatrix b p p +
          codimOneSubmatrix b p q r 1 ^ 3 * structureMatrix b q p =
        codimOneSubmatrix b p q r 0 ^ 3 * structureMatrix b p q +
          codimOneSubmatrix b p q r 0 * codimOneSubmatrix b p q r 1 ^ 2 *
            structureMatrix b q q := by
  refine ⟨fun ⟨U, v, _, hv, hv0, hU⟩ ↦ (codimOneSubspace_rank_eq_one_iff b hb hpq hrank hr).mp
    ⟨U, (eq_codimOneSubspace_of_row_ne_zero b hb hpq hr hv hv0 hU).1⟩, fun hcubic ↦ ?_⟩
  obtain ⟨U, hU⟩ := (codimOneSubspace_rank_eq_one_iff b hb hpq hrank hr).mpr hcubic
  have hv := (mem_span_pair_iff_coords b p q).mpr
    ⟨codimOneSubmatrix b p q r 0, codimOneSubmatrix b p q r 1, rfl⟩
  have hv0 := lin_comb_pair_ne_zero b hpq (row_ne_zero_coords_or hr)
  exact ⟨U, _, isCodimOneSubalgebra_of_codimOneSubspace hpq hv hv0 hU, hv, hv0, hU⟩

end RankOne

/-! ### 4. Rank-zero characterization -/

section RankZero
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- `(codimOneSubmatrix b p q).rank = 0` holds if and only if every off-`(p, q)` row of columns
`p` and `q` in `structureMatrix b` vanishes identically. -/
theorem rank_codimOneSubmatrix_eq_zero_iff [Finite ι]
    (b : Module.Basis ι K A) {p q : ι} :
    (codimOneSubmatrix b p q).rank = 0 ↔
      ∀ i : ι, i ≠ p → i ≠ q → structureMatrix b i p = 0 ∧ structureMatrix b i q = 0 := by
  rw [Matrix.rank_eq_finrank_span_row, Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  constructor
  · intro h i hip hiq
    have hr := h _ ⟨⟨i, hip, hiq⟩, rfl⟩
    exact ⟨by simpa only [Matrix.row_apply, codimOneSubmatrix_zero, Pi.zero_apply] using
        congrFun hr 0,
      by simpa only [Matrix.row_apply, codimOneSubmatrix_one, Pi.zero_apply] using congrFun hr 1⟩
  · rintro h _ ⟨r, rfl⟩
    obtain ⟨hp0, hq0⟩ := h r.1 r.2.1 r.2.2; rw [funext_iff, Fin.forall_fin_two]
    exact ⟨by simpa only [Matrix.row_apply, codimOneSubmatrix_zero, Pi.zero_apply] using hp0,
      by simpa only [Matrix.row_apply, codimOneSubmatrix_one, Pi.zero_apply] using hq0⟩

private lemma cols_proportional_of_rank_eq_zero [Finite ι]
    (b : Module.Basis ι K A) {p q : ι} (hrank : (codimOneSubmatrix b p q).rank = 0)
    (α β : K) (i : ι) (hip : i ≠ p) (hiq : i ≠ q) :
    ∃ c : K, structureMatrix b i p = c * α ∧ structureMatrix b i q = c * β := by
  obtain ⟨hp0, hq0⟩ := (rank_codimOneSubmatrix_eq_zero_iff b).mp hrank i hip hiq
  exact ⟨0, by rw [hp0, zero_mul], by rw [hq0, zero_mul]⟩

variable [IsScalarTower K A A] [SMulCommClass K A A]

/-- In the rank-zero case `(codimOneSubmatrix b p q).rank = 0`,
`codimOneSubspace b p q (b p + lam • b q)` supports a subalgebra if and only if `lam` satisfies
the cubic polynomial condition `a_{qp} lam^3 - a_{qq} lam^2 + a_{pp} lam - a_{pq} = 0`. -/
theorem codimOneSubspace_sloped_rank_eq_zero_iff [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q)
    (hrank : (codimOneSubmatrix b p q).rank = 0) (lam : K) :
    (∃ U : NonUnitalSubalgebra K A,
        U.toSubmodule = codimOneSubspace b p q (b p + lam • b q)) ↔
      structureMatrix b q p * lam ^ 3 - structureMatrix b q q * lam ^ 2 +
        structureMatrix b p p * lam - structureMatrix b p q = 0 := by
  rw [show b p + lam • b q = (1 : K) • b p + lam • b q by rw [one_smul],
    exists_subalgebra_codimOneSubspace_iff b hb hpq]
  exact ⟨fun ⟨_, h⟩ ↦ by linear_combination h,
    fun h ↦ ⟨cols_proportional_of_rank_eq_zero b hrank 1 lam, by linear_combination h⟩⟩

/-- In the rank-zero case `(codimOneSubmatrix b p q).rank = 0`, `span {b i | i ≠ q}` supports a
subalgebra if and only if `structureMatrix b p q = 0`. -/
theorem codimOneSubspace_ne_right_rank_eq_zero_iff [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q)
    (hrank : (codimOneSubmatrix b p q).rank = 0) :
    (∃ U : NonUnitalSubalgebra K A,
        U.toSubmodule = Submodule.span K (b '' {i : ι | i ≠ q})) ↔
      structureMatrix b p q = 0 := by
  rw [← codimOneSubspace_basis_left b hpq, show b p = (1 : K) • b p + (0 : K) • b q by simp,
    exists_subalgebra_codimOneSubspace_iff b hb hpq]
  exact ⟨fun ⟨_, h⟩ ↦ by linear_combination -h,
    fun h ↦ ⟨cols_proportional_of_rank_eq_zero b hrank 1 0, by rw [h]; ring⟩⟩

/-- In the rank-zero case `(codimOneSubmatrix b p q).rank = 0`, `span {b i | i ≠ p}` supports a
subalgebra if and only if `structureMatrix b q p = 0`. -/
theorem codimOneSubspace_ne_left_rank_eq_zero_iff [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q)
    (hrank : (codimOneSubmatrix b p q).rank = 0) :
    (∃ U : NonUnitalSubalgebra K A,
        U.toSubmodule = Submodule.span K (b '' {i : ι | i ≠ p})) ↔
      structureMatrix b q p = 0 := by
  rw [← codimOneSubspace_basis_right b hpq, show b q = (0 : K) • b p + (1 : K) • b q by simp,
    exists_subalgebra_codimOneSubspace_iff b hb hpq]
  exact ⟨fun ⟨_, h⟩ ↦ by linear_combination h,
    fun h ↦ ⟨cols_proportional_of_rank_eq_zero b hrank 0 1, by rw [h]; ring⟩⟩

/-- In the rank-zero case `(codimOneSubmatrix b p q).rank = 0`, a subspace `W : Submodule K A` is
the underlying submodule of a codimension-one subalgebra of the form `codimOneSubspace b p q v`
(`v ∈ span {b p, b q}`, `v ≠ 0`) if and only if `W` belongs to one of the three rank-zero
subalgebra families (sloped cubic root `lam : Kˣ`, `span {b i | i ≠ q}` when `a_{pq} = 0`, or
`span {b i | i ≠ p}` when `a_{qp} = 0`). -/
theorem exists_codimOneSubspace_of_rank_eq_zero_iff [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q)
    (hrank : (codimOneSubmatrix b p q).rank = 0) (W : Submodule K A) :
    (∃ (U : NonUnitalSubalgebra K A) (v : A),
        IsCodimOneSubalgebra U ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
          U.toSubmodule = W ∧ W = codimOneSubspace b p q v) ↔
      (∃ lam : Kˣ,
          structureMatrix b q p * (lam : K) ^ 3 - structureMatrix b q q * (lam : K) ^ 2 +
              structureMatrix b p p * (lam : K) - structureMatrix b p q = 0 ∧
            W = codimOneSubspace b p q (b p + (lam : K) • b q)) ∨
        (structureMatrix b p q = 0 ∧ W = Submodule.span K (b '' {i : ι | i ≠ q})) ∨
        (structureMatrix b q p = 0 ∧ W = Submodule.span K (b '' {i : ι | i ≠ p})) := by
  constructor
  · rintro ⟨U, v, _, hv, hv0, hUW, rfl⟩
    obtain ⟨α, β, hαβ, rfl⟩ := exists_coords_ne_zero_of_mem_span_pair b p q hv hv0
    by_cases hα : α = 0
    · subst hα
      have hβ : β ≠ 0 := hαβ.resolve_left (not_not.mpr rfl)
      have hsub : codimOneSubspace b p q ((0 : K) • b p + β • b q) =
          Submodule.span K (b '' {i : ι | i ≠ p}) := by
        rw [zero_smul, zero_add, codimOneSubspace_smul b p q hβ, codimOneSubspace_basis_right b hpq]
      exact Or.inr (Or.inr ⟨(codimOneSubspace_ne_left_rank_eq_zero_iff b hb hpq hrank).mp
        ⟨U, hUW.trans hsub⟩, hsub⟩)
    · by_cases hβ : β = 0
      · subst hβ
        have hsub : codimOneSubspace b p q (α • b p + (0 : K) • b q) =
            Submodule.span K (b '' {i : ι | i ≠ q}) := by
          rw [zero_smul, add_zero, codimOneSubspace_smul b p q hα,
            codimOneSubspace_basis_left b hpq]
        exact Or.inr (Or.inl ⟨(codimOneSubspace_ne_right_rank_eq_zero_iff b hb hpq hrank).mp
          ⟨U, hUW.trans hsub⟩, hsub⟩)
      · let lam : Kˣ := Units.mk0 (α⁻¹ * β) (mul_ne_zero (inv_ne_zero hα) hβ)
        have hsub : codimOneSubspace b p q (α • b p + β • b q) =
            codimOneSubspace b p q (b p + (lam : K) • b q) := by
          have hvec : α • b p + β • b q = α • (b p + (lam : K) • b q) := by
            rw [smul_add, smul_smul, show α * (lam : K) = β by
              simp only [lam, Units.val_mk0]; exact mul_inv_cancel_left₀ hα β]
          rw [hvec, codimOneSubspace_smul b p q hα]
        exact Or.inl ⟨lam, (codimOneSubspace_sloped_rank_eq_zero_iff b hb hpq hrank (lam : K)).mp
          ⟨U, hUW.trans hsub⟩, hsub⟩
  · rintro (⟨lam, hlam, rfl⟩ | ⟨hapq, rfl⟩ | ⟨haqp, rfl⟩)
    · obtain ⟨U, hU⟩ := (codimOneSubspace_sloped_rank_eq_zero_iff b hb hpq hrank (lam : K)).mpr hlam
      have hv : b p + (lam : K) • b q ∈ Submodule.span K {b p, b q} :=
        (mem_span_pair_iff_coords b p q).mpr ⟨1, (lam : K), by rw [one_smul]⟩
      have hv0 : b p + (lam : K) • b q ≠ 0 := by
        rw [← one_smul K (b p)]; exact lin_comb_pair_ne_zero b hpq (Or.inl one_ne_zero)
      exact ⟨U, b p + (lam : K) • b q, isCodimOneSubalgebra_of_codimOneSubspace hpq hv hv0 hU,
        hv, hv0, hU, rfl⟩
    · obtain ⟨U, hU⟩ := (codimOneSubspace_ne_right_rank_eq_zero_iff b hb hpq hrank).mpr hapq
      have hsub := (codimOneSubspace_basis_left b hpq).symm
      have hv : b p ∈ Submodule.span K {b p, b q} :=
        (mem_span_pair_iff_coords b p q).mpr ⟨1, 0, by simp⟩
      exact ⟨U, b p, isCodimOneSubalgebra_of_codimOneSubspace hpq hv (b.ne_zero p) (hU.trans hsub),
        hv, b.ne_zero p, hU, hsub⟩
    · obtain ⟨U, hU⟩ := (codimOneSubspace_ne_left_rank_eq_zero_iff b hb hpq hrank).mpr haqp
      have hsub := (codimOneSubspace_basis_right b hpq).symm
      have hv : b q ∈ Submodule.span K {b p, b q} :=
        (mem_span_pair_iff_coords b p q).mpr ⟨0, 1, by simp⟩
      exact ⟨U, b q, isCodimOneSubalgebra_of_codimOneSubspace hpq hv (b.ne_zero q) (hU.trans hsub),
        hv, b.ne_zero q, hU, hsub⟩

end RankZero

/-! ### 5. Global codimension-one classification and existence across all pairs -/

section GlobalClassification
variable {ι K A : Type*} [Fintype ι] [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- Global characterization of subspaces `W : Submodule K A` that form codimension-one non-unital
subalgebras of a finite-dimensional perfect evolution algebra of dimension at least `2` across all
distinct basis index pairs `(p, q)`. -/
theorem exists_isCodimOneSubalgebra_toSubmodule_eq_iff
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (hcard : 2 ≤ Fintype.card ι) (W : Submodule K A) :
    (∃ U : NonUnitalSubalgebra K A, IsCodimOneSubalgebra U ∧ U.toSubmodule = W) ↔
      ∃ p q : ι, p ≠ q ∧
        (((codimOneSubmatrix b p q).rank = 1 ∧
          ∃ r : {i : ι // i ≠ p ∧ i ≠ q}, codimOneSubmatrix b p q r ≠ 0 ∧
            codimOneSubmatrix b p q r 0 ^ 2 * codimOneSubmatrix b p q r 1 * structureMatrix b p p +
              codimOneSubmatrix b p q r 1 ^ 3 * structureMatrix b q p =
              codimOneSubmatrix b p q r 0 ^ 3 * structureMatrix b p q +
                codimOneSubmatrix b p q r 0 * codimOneSubmatrix b p q r 1 ^ 2 *
                  structureMatrix b q q ∧
            W = codimOneSubspace b p q
              (codimOneSubmatrix b p q r 0 • b p + codimOneSubmatrix b p q r 1 • b q)) ∨
        ((codimOneSubmatrix b p q).rank = 0 ∧
          ((∃ lam : Kˣ,
              structureMatrix b q p * (lam : K) ^ 3 - structureMatrix b q q * (lam : K) ^ 2 +
                structureMatrix b p p * (lam : K) - structureMatrix b p q = 0 ∧
              W = codimOneSubspace b p q (b p + (lam : K) • b q)) ∨
            (structureMatrix b p q = 0 ∧ W = Submodule.span K (b '' {i : ι | i ≠ q})) ∨
            (structureMatrix b q p = 0 ∧ W = Submodule.span K (b '' {i : ι | i ≠ p}))))) := by
  constructor
  · rintro ⟨U, hU, rfl⟩
    have hdim := (isCodimOneSubalgebra_iff_finrank_add_one b U).mp hU
    obtain ⟨p, q, v, hpq, hv, hv0, hU_eq⟩ :=
      exists_span_diff_pair_union_singleton_of_finrank_add_one b hb hperf hcard hdim
    rw [← codimOneSubspace_def] at hU_eq
    have hrank_le := rank_codimOneSubmatrix_le_one_of_codimOneSubspace b hb hpq hv ⟨U, hU_eq⟩
    refine ⟨p, q, hpq, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrank_le with hrank0 | hrank1
    · exact Or.inr ⟨hrank0, (exists_codimOneSubspace_of_rank_eq_zero_iff b hb hpq hrank0
        U.toSubmodule).mp ⟨U, v, hU, hv, hv0, rfl, hU_eq⟩⟩
    · obtain ⟨r, hr⟩ := exists_row_codimOneSubmatrix_ne_zero_of_rank_eq_one b hrank1
      have hU_can := (eq_codimOneSubspace_of_row_ne_zero b hb hpq hr hv hv0 hU_eq).1
      exact Or.inl ⟨hrank1, r, hr,
        (codimOneSubspace_rank_eq_one_iff b hb hpq hrank1 hr).mp ⟨U, hU_can⟩, hU_can⟩
  · rintro ⟨p, q, hpq, ⟨hrank1, r, hr, hcubic, rfl⟩ | ⟨hrank0, hfam⟩⟩
    · obtain ⟨U, hU⟩ := (codimOneSubspace_rank_eq_one_iff b hb hpq hrank1 hr).mpr hcubic
      exact ⟨U, isCodimOneSubalgebra_of_codimOneSubspace hpq
        ((mem_span_pair_iff_coords b p q).mpr ⟨_, _, rfl⟩)
        (lin_comb_pair_ne_zero b hpq (row_ne_zero_coords_or hr)) hU, hU⟩
    · obtain ⟨U, _, hU, _, _, hUW, _⟩ :=
        (exists_codimOneSubspace_of_rank_eq_zero_iff b hb hpq hrank0 W).mpr hfam
      exact ⟨U, hU, hUW⟩

/-- Global classification of codimension-one non-unital subalgebras of a finite-dimensional perfect
evolution algebra of dimension at least `2` across all distinct basis index pairs `(p, q)`. -/
theorem isCodimOneSubalgebra_iff_exists_pair
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (hcard : 2 ≤ Fintype.card ι)
    (U : NonUnitalSubalgebra K A) :
    IsCodimOneSubalgebra U ↔
      ∃ p q : ι, p ≠ q ∧
        (((codimOneSubmatrix b p q).rank = 1 ∧
          ∃ r : {i : ι // i ≠ p ∧ i ≠ q}, codimOneSubmatrix b p q r ≠ 0 ∧
            codimOneSubmatrix b p q r 0 ^ 2 * codimOneSubmatrix b p q r 1 * structureMatrix b p p +
              codimOneSubmatrix b p q r 1 ^ 3 * structureMatrix b q p =
              codimOneSubmatrix b p q r 0 ^ 3 * structureMatrix b p q +
                codimOneSubmatrix b p q r 0 * codimOneSubmatrix b p q r 1 ^ 2 *
                  structureMatrix b q q ∧
            U.toSubmodule = codimOneSubspace b p q
              (codimOneSubmatrix b p q r 0 • b p + codimOneSubmatrix b p q r 1 • b q)) ∨
        ((codimOneSubmatrix b p q).rank = 0 ∧
          ((∃ lam : Kˣ,
              structureMatrix b q p * (lam : K) ^ 3 - structureMatrix b q q * (lam : K) ^ 2 +
                structureMatrix b p p * (lam : K) - structureMatrix b p q = 0 ∧
              U.toSubmodule = codimOneSubspace b p q (b p + (lam : K) • b q)) ∨
            (structureMatrix b p q = 0 ∧ U.toSubmodule = Submodule.span K (b '' {i : ι | i ≠ q})) ∨
            (structureMatrix b q p = 0 ∧
              U.toSubmodule = Submodule.span K (b '' {i : ι | i ≠ p}))))) := by
  refine ⟨fun hU ↦ (exists_isCodimOneSubalgebra_toSubmodule_eq_iff b hb hperf hcard
      U.toSubmodule).mp ⟨U, hU, rfl⟩, fun h ↦ ?_⟩
  obtain ⟨U', hU', hsub⟩ :=
    (exists_isCodimOneSubalgebra_toSubmodule_eq_iff b hb hperf hcard U.toSubmodule).mpr h
  rwa [NonUnitalSubalgebra.toSubmodule_injective hsub] at hU'

/-- Global existence criterion for codimension-one non-unital subalgebras of a finite-dimensional
perfect evolution algebra of dimension at least `2` across all distinct index pairs `(p, q)`. -/
theorem exists_isCodimOneSubalgebra_iff
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b)
    (hperf : NonAssocAlgebra.IsPerfect K A) (hcard : 2 ≤ Fintype.card ι) :
    (∃ U : NonUnitalSubalgebra K A, IsCodimOneSubalgebra U) ↔
      ∃ p q : ι, p ≠ q ∧
        (((codimOneSubmatrix b p q).rank = 1 ∧
          ∃ r : {i : ι // i ≠ p ∧ i ≠ q}, codimOneSubmatrix b p q r ≠ 0 ∧
            codimOneSubmatrix b p q r 0 ^ 2 * codimOneSubmatrix b p q r 1 * structureMatrix b p p +
              codimOneSubmatrix b p q r 1 ^ 3 * structureMatrix b q p =
              codimOneSubmatrix b p q r 0 ^ 3 * structureMatrix b p q +
                codimOneSubmatrix b p q r 0 * codimOneSubmatrix b p q r 1 ^ 2 *
                  structureMatrix b q q) ∨
        ((codimOneSubmatrix b p q).rank = 0 ∧
          ((∃ lam : Kˣ,
              structureMatrix b q p * (lam : K) ^ 3 - structureMatrix b q q * (lam : K) ^ 2 +
                structureMatrix b p p * (lam : K) - structureMatrix b p q = 0) ∨
            structureMatrix b p q = 0 ∨ structureMatrix b q p = 0))) := by
  constructor
  · rintro ⟨U, hU⟩
    obtain ⟨p, q, hpq, ⟨hrank1, r, hr, hcubic, _⟩ | ⟨hrank0, hfam⟩⟩ :=
      (isCodimOneSubalgebra_iff_exists_pair b hb hperf hcard U).mp hU
    · exact ⟨p, q, hpq, Or.inl ⟨hrank1, r, hr, hcubic⟩⟩
    · refine ⟨p, q, hpq, Or.inr ⟨hrank0, ?_⟩⟩
      rcases hfam with ⟨lam, hlam, _⟩ | ⟨hapq, _⟩ | ⟨haqp, _⟩
      exacts [Or.inl ⟨lam, hlam⟩, Or.inr (Or.inl hapq), Or.inr (Or.inr haqp)]
  · have mk := fun W hW ↦ (exists_isCodimOneSubalgebra_toSubmodule_eq_iff b hb hperf hcard W).mpr hW
    rintro ⟨p, q, hpq, ⟨hrank1, r, hr, hcubic⟩ | ⟨hrank0, ⟨lam, hlam⟩ | hapq | haqp⟩⟩
    · obtain ⟨U, hU, _⟩ := mk _ ⟨p, q, hpq, Or.inl ⟨hrank1, r, hr, hcubic, rfl⟩⟩; exact ⟨U, hU⟩
    · obtain ⟨U, hU, _⟩ := mk _ ⟨p, q, hpq, Or.inr ⟨hrank0, Or.inl ⟨lam, hlam, rfl⟩⟩⟩; exact ⟨U, hU⟩
    · obtain ⟨U, hU, _⟩ := mk _ ⟨p, q, hpq, Or.inr ⟨hrank0, Or.inr (Or.inl ⟨hapq, rfl⟩)⟩⟩
      exact ⟨U, hU⟩
    · obtain ⟨U, hU, _⟩ := mk _ ⟨p, q, hpq, Or.inr ⟨hrank0, Or.inr (Or.inr ⟨haqp, rfl⟩)⟩⟩
      exact ⟨U, hU⟩

end GlobalClassification

/-! ### 6. Fixed-pair boundary disproofs -/

section FixedPairDisproofs

/-- Three-dimensional structure matrix over `ℚ` with rows `(1, 1, 0)`, `(0, 1, 0)`, `(1, 0, 1)`,
witnessing a regular evolution algebra where the fixed-pair rank-one cubic condition fails for
`(0, 1)` despite the existence of the codimension-one subalgebra `span {e₀, e₁}` (from `(1, 2)`). -/
def prop5aCounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 2 => 1 | _, _ => 0

theorem prop5aCounterexampleMatrix_def :
    prop5aCounterexampleMatrix =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 2 => 1 | _, _ => 0 := rfl

@[simp, grind =]
theorem prop5aCounterexampleMatrix_apply (i j : Fin 3) :
    prop5aCounterexampleMatrix i j =
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 1 => 1 | 2, 0 => 1 | 2, 2 => 1 | _, _ => 0 := rfl

private lemma fin3_pair12_subalgebra (M : Matrix (Fin 3) (Fin 3) ℚ)
    (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) :
    ∃ U : NonUnitalSubalgebra ℚ (OfMatrix M), IsCodimOneSubalgebra U ∧
      U.toSubmodule = codimOneSubspace (stdBasis M) 1 2
        ((1 : ℚ) • stdBasis M 1 + (0 : ℚ) • stdBasis M 2) := by
  let b := stdBasis M
  have hcols : ∀ i : Fin 3, i ≠ 1 → i ≠ 2 →
      ∃ c : ℚ, structureMatrix b i 1 = c * 1 ∧ structureMatrix b i 2 = c * 0 := fun i hi1 hi2 ↦ by
    have hi0 : i = 0 := by omega
    subst hi0; rw [structureMatrix_stdBasis]; exact ⟨M 0 1, by simp, by simp [h02]⟩
  have hcubic : (1 : ℚ) ^ 2 * 0 * structureMatrix b 1 1 + 0 ^ 3 * structureMatrix b 2 1 =
      (1 : ℚ) ^ 3 * structureMatrix b 1 2 + 1 * 0 ^ 2 * structureMatrix b 2 2 := by
    rw [structureMatrix_stdBasis]; simp [h12]
  exact ⟨codimOneSubalgebra b (isNaturalBasis_stdBasis M) (by decide) 1 0 hcols hcubic,
    isCodimOneSubalgebra_codimOneSubalgebra b (isNaturalBasis_stdBasis M) (by decide)
      (Or.inl one_ne_zero) hcols hcubic, rfl⟩

/-- Disproof of the unquantified fixed-pair existence claim in the rank-one case: on the
three-dimensional regular rational evolution algebra `OfMatrix prop5aCounterexampleMatrix`, the
pair `(0, 1)` has `rank = 1`, row `2` is `(1, 0) ≠ 0`, and the cubic equation fails (`0 ≠ 1`), yet
a codimension-one subalgebra (`span {e₀, e₁}`) exists. -/
theorem not_prop5a_global_rat :
    let b := stdBasis prop5aCounterexampleMatrix
    let r : {i : Fin 3 // i ≠ 0 ∧ i ≠ 1} := ⟨2, by decide, by decide⟩
    NonAssocAlgebra.IsPerfect ℚ (OfMatrix prop5aCounterexampleMatrix) ∧
      (codimOneSubmatrix b 0 1).rank = 1 ∧
      codimOneSubmatrix b 0 1 r ≠ 0 ∧
      codimOneSubmatrix b 0 1 r 0 ^ 2 * codimOneSubmatrix b 0 1 r 1 * structureMatrix b 0 0 +
          codimOneSubmatrix b 0 1 r 1 ^ 3 * structureMatrix b 1 0 ≠
        codimOneSubmatrix b 0 1 r 0 ^ 3 * structureMatrix b 0 1 +
          codimOneSubmatrix b 0 1 r 0 * codimOneSubmatrix b 0 1 r 1 ^ 2 *
            structureMatrix b 1 1 ∧
      ∃ U : NonUnitalSubalgebra ℚ (OfMatrix prop5aCounterexampleMatrix),
        IsCodimOneSubalgebra U := by
  dsimp only
  let M := prop5aCounterexampleMatrix; let b := stdBasis M
  let r : {i : Fin 3 // i ≠ 0 ∧ i ≠ 1} := ⟨2, by decide, by decide⟩
  have hperf : NonAssocAlgebra.IsPerfect ℚ (OfMatrix M) := by
    rw [isPerfect_ofMatrix_iff_det_ne_zero, Matrix.det_fin_three]; simp [M]
  have hr0 : codimOneSubmatrix b 0 1 r 0 = 1 := by
    rw [codimOneSubmatrix_zero, structureMatrix_stdBasis]; rfl
  have hr1 : codimOneSubmatrix b 0 1 r 1 = 0 := by
    rw [codimOneSubmatrix_one, structureMatrix_stdBasis]; rfl
  have hr_ne : codimOneSubmatrix b 0 1 r ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0 : Fin 2); simp [hr0] at h0
  have hrank : (codimOneSubmatrix b 0 1).rank = 1 := le_antisymm
    ((codimOneSubmatrix b 0 1).rank_le_card_height.trans_eq (by rw [Fintype.card_subtype]; decide))
    (by rw [Matrix.rank_eq_finrank_span_row, Nat.succ_le_iff, Module.finrank_pos_iff_exists_ne_zero]
        exact ⟨⟨(codimOneSubmatrix b 0 1).row r, Submodule.subset_span ⟨r, rfl⟩⟩,
          fun h0 ↦ hr_ne (congrArg Subtype.val h0)⟩)
  obtain ⟨U, hU, _⟩ := fin3_pair12_subalgebra M (by simp [M]) (by simp [M])
  exact ⟨hperf, hrank, hr_ne, by rw [hr0, hr1, structureMatrix_stdBasis]; simp, U, hU⟩

/-- Disproof of the unquantified fixed-pair classification claim in the rank-zero case: on
`OfMatrix (diagMatrix (Fin 3) ℚ)`, the pair `(0, 1)` has `rank = 0`, yet `span {e₀, e₁}` is a
codimension-one subalgebra avoiding `e₂`, and therefore equals neither `codimOneSubspace b 0 1 v`
nor `span {b i | i ≠ 1}` nor `span {b i | i ≠ 0}`. -/
theorem not_prop5b_global_rat :
    let M := diagMatrix (Fin 3) ℚ
    let b := stdBasis M
    NonAssocAlgebra.IsPerfect ℚ (OfMatrix M) ∧
      (codimOneSubmatrix b 0 1).rank = 0 ∧
      ∃ U : NonUnitalSubalgebra ℚ (OfMatrix M), IsCodimOneSubalgebra U ∧ b 2 ∉ U ∧
        (¬ ∃ v : OfMatrix M, U.toSubmodule = codimOneSubspace b 0 1 v) ∧
        U.toSubmodule ≠ Submodule.span ℚ (b '' {i : Fin 3 | i ≠ 1}) ∧
        U.toSubmodule ≠ Submodule.span ℚ (b '' {i : Fin 3 | i ≠ 0}) := by
  dsimp only
  let M := diagMatrix (Fin 3) ℚ; let b := stdBasis M
  have hperf : NonAssocAlgebra.IsPerfect ℚ (OfMatrix M) := by
    rw [isPerfect_ofMatrix_iff_det_ne_zero]; simp [M, diagMatrix_def]
  have hrank : (codimOneSubmatrix b 0 1).rank = 0 := by
    rw [rank_codimOneSubmatrix_eq_zero_iff]; intro i hi0 hi1; have hi2 : i = 2 := by omega
    subst hi2; rw [structureMatrix_stdBasis]; simp [M, diagMatrix_apply]
  obtain ⟨U, hU, hU_sub⟩ :=
    fin3_pair12_subalgebra M (by simp [M, diagMatrix_apply]) (by simp [M, diagMatrix_apply])
  have hb2_not : b 2 ∉ U := fun hmem ↦ by
    rw [← NonUnitalSubalgebra.mem_toSubmodule, hU_sub,
      mem_codimOneSubspace_iff b (by decide)] at hmem
    obtain ⟨_, _, hc2⟩ := hmem; simp [b, Module.Basis.repr_self] at hc2
  exact ⟨hperf, hrank, U, hU, hb2_not,
    fun ⟨v, hv⟩ ↦ hb2_not (by rw [← NonUnitalSubalgebra.mem_toSubmodule, hv]
                              exact basis_mem_codimOneSubspace b v (by decide) (by decide)),
    fun h ↦ hb2_not (by rw [← NonUnitalSubalgebra.mem_toSubmodule, h]
                        exact Submodule.subset_span ⟨2, by decide, rfl⟩),
    fun h ↦ hb2_not (by rw [← NonUnitalSubalgebra.mem_toSubmodule, h]
                        exact Submodule.subset_span ⟨2, by decide, rfl⟩)⟩

end FixedPairDisproofs

/-! ### 7. Cubic compatibility criterion and three-dimensional equivalences -/

section CubicAndDimThree
variable {ι K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- If `codimOneSubspace b p q v` is the underlying submodule of a subalgebra for some
`v ∈ span {b p, b q}` (even `v = 0`) with `p ≠ q`, then every `i ≠ p, q` satisfies the cubic
structure-constant identity. -/
theorem structureMatrix_cubic_of_codimOneSubspace
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) {p q : ι} (hpq : p ≠ q) {v : A}
    (hv : v ∈ Submodule.span K {b p, b q})
    (hsub : ∃ U : NonUnitalSubalgebra K A, U.toSubmodule = codimOneSubspace b p q v) :
    ∀ i : ι, i ≠ p → i ≠ q →
      structureMatrix b i p ^ 2 * structureMatrix b i q * structureMatrix b p p +
          structureMatrix b i q ^ 3 * structureMatrix b q p =
        structureMatrix b i p ^ 3 * structureMatrix b p q +
          structureMatrix b i p * structureMatrix b i q ^ 2 * structureMatrix b q q := by
  obtain ⟨α, β, rfl⟩ := (mem_span_pair_iff_coords b p q).mp hv
  obtain ⟨hcols, hcubic⟩ := (exists_subalgebra_codimOneSubspace_iff b hb hpq).mp hsub
  intro i hip hiq
  obtain ⟨c, hcp, hcq⟩ := hcols i hip hiq
  rw [hcp, hcq]; linear_combination c ^ 3 * hcubic

private lemma exists_unique_off_pair_of_card_eq_three [Fintype ι]
    (hcard : Fintype.card ι = 3) {p q : ι} (hpq : p ≠ q) :
    ∃ r : ι, r ≠ p ∧ r ≠ q ∧ ∀ i : ι, i ≠ p → i ≠ q → i = r := by
  classical
  have hcard_sdiff : (Finset.univ \ ({p, q} : Finset ι)).card = 1 := by
    rw [Finset.card_sdiff, Finset.card_univ, Finset.inter_univ, hcard, Finset.card_pair hpq]
  obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
  have hr_not : r ∉ ({p, q} : Finset ι) :=
    (Finset.mem_sdiff.mp (hr_eq ▸ Finset.mem_singleton_self r)).2
  refine ⟨r, fun h ↦ hr_not (by simp [h]), fun h ↦ hr_not (by simp [h]), fun i hip hiq ↦ ?_⟩
  have hi_mem : i ∈ Finset.univ \ ({p, q} : Finset ι) :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [hip, hiq]⟩
  rwa [hr_eq, Finset.mem_singleton] at hi_mem

private lemma cubic_poly_natDegree_eq_three (a b c d : K) (ha : a ≠ 0) :
    (Polynomial.C a * Polynomial.X ^ 3 - Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C c * Polynomial.X - Polynomial.C d).natDegree = 3 := by
  have h1 : (-Polynomial.C b * Polynomial.X ^ 2).natDegree ≤ 2 := by
    rw [neg_mul]
    exact (Polynomial.natDegree_neg _).le.trans (Polynomial.natDegree_C_mul_X_pow_le b 2)
  have h2 : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_C_mul_X_pow_le c 1
  have h12 : (-Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le h1 (h2.trans (by omega)))
  have hg : (-Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X -
      Polynomial.C d).natDegree < (Polynomial.C a * Polynomial.X ^ 3).natDegree := by
    rw [Polynomial.natDegree_C_mul_X_pow 3 a ha]
    exact ((Polynomial.natDegree_sub_le _ _).trans (max_le h12 (by simp))).trans_lt (by omega)
  rw [show Polynomial.C a * Polynomial.X ^ 3 - Polynomial.C b * Polynomial.X ^ 2 +
        Polynomial.C c * Polynomial.X - Polynomial.C d = Polynomial.C a * Polynomial.X ^ 3 +
        (-Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X -
          Polynomial.C d) by ring,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hg, Polynomial.natDegree_C_mul_X_pow 3 a ha]

private lemma codimOne_witness_from_pair {b : Module.Basis ι K A} (hb : IsNaturalBasis b)
    {p q : ι} (hpq : p ≠ q) {α β : K} (hαβ : α ≠ 0 ∨ β ≠ 0)
    (hcols : ∀ i : ι, i ≠ p → i ≠ q →
      ∃ c : K, structureMatrix b i p = c * α ∧ structureMatrix b i q = c * β)
    (hcubic : α ^ 2 * β * structureMatrix b p p + β ^ 3 * structureMatrix b q p =
      α ^ 3 * structureMatrix b p q + α * β ^ 2 * structureMatrix b q q) :
    ∃ (U : NonUnitalSubalgebra K A) (v : A),
      IsCodimOneSubalgebra U ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
        U.toSubmodule = codimOneSubspace b p q v :=
  ⟨codimOneSubalgebra b hb hpq α β hcols hcubic, α • b p + β • b q,
    isCodimOneSubalgebra_codimOneSubalgebra b hb hpq hαβ hcols hcubic,
    (mem_span_pair_iff_coords b p q).mpr ⟨α, β, rfl⟩, lin_comb_pair_ne_zero b hpq hαβ,
    toSubmodule_codimOneSubalgebra b hb hpq α β hcols hcubic⟩

private lemma exists_codimOneSubspace_iff_cubic_of_cubicRoot [Fintype ι]
    (hroot : ∀ f : Polynomial K, f.natDegree = 3 → ∃ x : K, f.IsRoot x)
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 3)
    {p q : ι} (hpq : p ≠ q) :
    (∃ (U : NonUnitalSubalgebra K A) (v : A),
        IsCodimOneSubalgebra U ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
          U.toSubmodule = codimOneSubspace b p q v) ↔
      ∀ i : ι, i ≠ p → i ≠ q →
        structureMatrix b i p ^ 2 * structureMatrix b i q * structureMatrix b p p +
            structureMatrix b i q ^ 3 * structureMatrix b q p =
          structureMatrix b i p ^ 3 * structureMatrix b p q +
            structureMatrix b i p * structureMatrix b i q ^ 2 * structureMatrix b q q := by
  refine ⟨fun ⟨U, v, _, hv, _, hU⟩ ↦ structureMatrix_cubic_of_codimOneSubspace b hb hpq hv ⟨U, hU⟩,
    fun hcubic_all ↦ ?_⟩
  obtain ⟨r, hrp, hrq, hr_uniq⟩ := exists_unique_off_pair_of_card_eq_three hcard hpq
  by_cases hr_nz : structureMatrix b r p ≠ 0 ∨ structureMatrix b r q ≠ 0
  · exact codimOne_witness_from_pair hb hpq hr_nz
      (fun i hip hiq ↦ by rw [hr_uniq i hip hiq]; exact ⟨1, (one_mul _).symm, (one_mul _).symm⟩)
      (hcubic_all r hrp hrq)
  · push Not at hr_nz
    have hcols (α β : K) (i : ι) (hip : i ≠ p) (hiq : i ≠ q) :
        ∃ c : K, structureMatrix b i p = c * α ∧ structureMatrix b i q = c * β := by
      rw [hr_uniq i hip hiq]; exact ⟨0, by rw [hr_nz.1, zero_mul], by rw [hr_nz.2, zero_mul]⟩
    by_cases hapq : structureMatrix b p q = 0
    · exact codimOne_witness_from_pair hb hpq (Or.inl one_ne_zero) (hcols 1 0) (by rw [hapq]; ring)
    · by_cases haqp : structureMatrix b q p = 0
      · exact codimOne_witness_from_pair hb hpq (Or.inr one_ne_zero) (hcols 0 1)
          (by rw [haqp]; ring)
      · let f : Polynomial K := Polynomial.C (structureMatrix b q p) * Polynomial.X ^ 3 -
          Polynomial.C (structureMatrix b q q) * Polynomial.X ^ 2 +
          Polynomial.C (structureMatrix b p p) * Polynomial.X - Polynomial.C (structureMatrix b p q)
        obtain ⟨lam, hlam⟩ := hroot f (cubic_poly_natDegree_eq_three _ _ _ _ haqp)
        have heval : structureMatrix b q p * lam ^ 3 - structureMatrix b q q * lam ^ 2 +
            structureMatrix b p p * lam - structureMatrix b p q = 0 := by
          simpa [f, Polynomial.IsRoot] using hlam
        exact codimOne_witness_from_pair hb hpq (Or.inl one_ne_zero) (hcols 1 lam)
          (by linear_combination heval)

/-- Three-dimensional codimension-one cubic equivalence over any algebraically closed field `K`
(without assuming perfection). -/
theorem exists_codimOneSubspace_iff_cubic_of_isAlgClosed [Fintype ι] [IsAlgClosed K]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 3)
    {p q : ι} (hpq : p ≠ q) :
    (∃ (U : NonUnitalSubalgebra K A) (v : A),
        IsCodimOneSubalgebra U ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
          U.toSubmodule = codimOneSubspace b p q v) ↔
      ∀ i : ι, i ≠ p → i ≠ q →
        structureMatrix b i p ^ 2 * structureMatrix b i q * structureMatrix b p p +
            structureMatrix b i q ^ 3 * structureMatrix b q p =
          structureMatrix b i p ^ 3 * structureMatrix b p q +
            structureMatrix b i p * structureMatrix b i q ^ 2 * structureMatrix b q q :=
  exists_codimOneSubspace_iff_cubic_of_cubicRoot (fun f _ ↦ IsAlgClosed.exists_root f
    ((Polynomial.natDegree_pos_iff_degree_pos.mp (by omega : 0 < f.natDegree)).ne')) b hb hcard hpq

/-- Three-dimensional codimension-one cubic equivalence over any real closed field `K` (without
assuming perfection). -/
theorem exists_codimOneSubspace_iff_cubic_of_isRealClosed [Fintype ι] [IsRealClosed K]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 3)
    {p q : ι} (hpq : p ≠ q) :
    (∃ (U : NonUnitalSubalgebra K A) (v : A),
        IsCodimOneSubalgebra U ∧ v ∈ Submodule.span K {b p, b q} ∧ v ≠ 0 ∧
          U.toSubmodule = codimOneSubspace b p q v) ↔
      ∀ i : ι, i ≠ p → i ≠ q →
        structureMatrix b i p ^ 2 * structureMatrix b i q * structureMatrix b p p +
            structureMatrix b i q ^ 3 * structureMatrix b q p =
          structureMatrix b i p ^ 3 * structureMatrix b p q +
            structureMatrix b i p * structureMatrix b i q ^ 2 * structureMatrix b q q :=
  exists_codimOneSubspace_iff_cubic_of_cubicRoot
    (fun _ hdeg ↦ IsRealClosed.exists_isRoot_of_odd_natDegree (by rw [hdeg]; decide)) b hb hcard hpq

end CubicAndDimThree

/-- Three-dimensional codimension-one cubic equivalence over `ℝ` (without assuming perfection). -/
theorem exists_codimOneSubspace_iff_cubic_real {ι A : Type*} [Fintype ι]
    [NonUnitalNonAssocRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    (b : Module.Basis ι ℝ A) (hb : IsNaturalBasis b) (hcard : Fintype.card ι = 3)
    {p q : ι} (hpq : p ≠ q) :
    (∃ (U : NonUnitalSubalgebra ℝ A) (v : A),
        IsCodimOneSubalgebra U ∧ v ∈ Submodule.span ℝ {b p, b q} ∧ v ≠ 0 ∧
          U.toSubmodule = codimOneSubspace b p q v) ↔
      ∀ i : ι, i ≠ p → i ≠ q →
        structureMatrix b i p ^ 2 * structureMatrix b i q * structureMatrix b p p +
            structureMatrix b i q ^ 3 * structureMatrix b q p =
          structureMatrix b i p ^ 3 * structureMatrix b p q +
            structureMatrix b i p * structureMatrix b i q ^ 2 * structureMatrix b q q :=
  exists_codimOneSubspace_iff_cubic_of_isRealClosed b hb hcard hpq

end Papers.arxiv_2503_07187
