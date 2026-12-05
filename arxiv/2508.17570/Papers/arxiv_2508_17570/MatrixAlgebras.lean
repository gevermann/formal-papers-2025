module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Kutzschebauch, Tran Nam Son, Pham Duy
   Vinh (arXiv metadata: Pham Duy Vin), "On the injectivity of evaluation maps induced by
   polynomials on certain algebras", arXiv:2508.17570v1, https://arxiv.org/abs/2508.17570v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.FinSuppMatrix
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Papers.arxiv_2508_17570.Evaluation
public import TauCeti.FieldTheory.RealClosure.AlgebraicClosed
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Polynomial Evaluation Maps on Matrix Algebras

This module formalizes the theory of univariate polynomial evaluation maps
$\mathrm{eva}_{f, \mathrm{M}_n(F)}$ on finite matrix algebras $\mathrm{M}_n(F)$, matrix algebras
$\mathrm{M}_n(\mathcal{A})$ over unital and non-unital associative $F$-algebras containing a
(possibly non-central) algebraically closed or real closed intermediate $F$-field, the non-unital
finitary matrix algebra $\mathrm{M}_\infty(F)$ (`Matrix.FinSuppMatrix ℕ F`), and the induced
vector-space maps $\overline{f} : F^{n^2} \to F^{n^2}$ from Section 4 of `arXiv:2508.17570v1`. All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_17570.natDegree_sub_eval_zero`,
  `Papers.arxiv_2508_17570.rootMultiplicity_zero_pos`,
  `Papers.arxiv_2508_17570.existsUnique_eq_X_pow_rootMultiplicity_mul`: decomposition
  $f(X) - f(0) = X^m h(X)$ with $h(0) \ne 0$.
- `Papers.arxiv_2508_17570.not_polyEval_matrix_injective_of_two_le_rootMultiplicity`,
  `Papers.arxiv_2508_17570.not_polyEval_matrix_injective_of_irred_factorization_le`,
  `Papers.arxiv_2508_17570.polyEval_matrix_ne_eval_zero_of_lt_irred_factorization`,
  `Papers.arxiv_2508_17570.matrix_criterion`: criterion for non-injectivity and nonzero kernel
  avoidance of $\mathrm{eva}_{f, \mathrm{M}_n(F)}$ in terms of $m$ and the minimum irreducible
  factor degree $d$ of $h$.
- `Papers.arxiv_2508_17570.not_polyEval_matrix_injective_of_isAlgClosed`,
  `Papers.arxiv_2508_17570.not_polyEval_matrix_injective_of_isRealClosed`,
  `Papers.arxiv_2508_17570.eval_X_cube_injective_of_isRealClosed`,
  `Papers.arxiv_2508_17570.polyEval_matrix_one_X_cube_injective_of_isRealClosed`:
  non-injectivity over algebraically closed and real closed fields, together with the $n = 1$
  sharpness witness $X^3$ on $F$ and $\mathrm{M}_1(F)$.
- `Papers.arxiv_2508_17570.not_polyEval_matrix_subalgebra_injective_of_isRealClosed`,
  `Papers.arxiv_2508_17570.not_polyEval_matrix_subalgebra_injective_of_isAlgClosed`,
  `Papers.arxiv_2508_17570.not_polyEval_matrix_subalgebra_injective_of_isAlgClosed_charZero`,
  `Papers.arxiv_2508_17570.quadraticToMatrixTwo`,
  `Papers.arxiv_2508_17570.quadraticToMatrixTwo_noncentral`,
  `Papers.arxiv_2508_17570.not_polyEval_matrix_noncentral_subalgebra_witness`,
  `Papers.arxiv_2508_17570.not_nonUnitalPolyEval_matrix_subalgebra_injective_of_isRealClosed`,
  `Papers.arxiv_2508_17570.not_nonUnitalPolyEval_matrix_subalgebra_injective_of_isAlgClosed`,
  `Papers.arxiv_2508_17570.counterexample_ss_n_eq_one_char_two`,
  `Papers.arxiv_2508_17570.not_ss_n_eq_one_pos_char`: non-injectivity on
  $\mathrm{M}_n(\mathcal{A})$ for possibly non-central subfield embeddings
  $\iota : K \to_F \mathcal{A}$ with $K$ real closed or algebraically closed, explicit
  non-central $\mathrm{M}_2(F)$ witness, and the positive-characteristic $n = 1$
  counterexample and refutation.
- `Papers.arxiv_2508_17570.embedFinSuppMatrix`, `Papers.arxiv_2508_17570.embedStep`,
  `Papers.arxiv_2508_17570.exists_embedFinSuppMatrix`,
  `Papers.arxiv_2508_17570.not_exists_one_finSuppMatrix`,
  `Papers.arxiv_2508_17570.not_nonUnitalPolyEval_finSuppMatrix_injective`: ascending chain
  embeddings $\mathrm{M}_n(R) \hookrightarrow \mathrm{M}_\infty(R)$ into
  `Matrix.FinSuppMatrix ℕ R`, absence of a multiplicative identity in $\mathrm{M}_\infty(R)$,
  and non-injectivity of $\mathrm{eva}_{f, \mathrm{M}_\infty(F)}$.
- `Papers.arxiv_2508_17570.matrixToVec`, `Papers.arxiv_2508_17570.vecToMatrix`,
  `Papers.arxiv_2508_17570.not_exists_ringHom_matrix_field`,
  `Papers.arxiv_2508_17570.matrixToVec_not_mul_preserving`,
  `Papers.arxiv_2508_17570.associatedMap`,
  `Papers.arxiv_2508_17570.natDegree_eq_one_of_associatedMap_injective_of_ge`,
  `Papers.arxiv_2508_17570.eventually_natDegree_eq_one_of_associatedMap_injective`,
  `Papers.arxiv_2508_17570.natDegree_eq_one_of_associatedMap_injective_of_isAlgClosed`,
  `Papers.arxiv_2508_17570.natDegree_eq_one_of_associatedMap_injective_of_isRealClosed`:
  row-major vectorization, non-multiplicativity of $\varphi$, and linearity of injective
  associated maps $\overline{f}$.

## Source correspondence

- Section 4, `\label{matrix}` (lines 285–327): `natDegree_sub_eval_zero`,
  `rootMultiplicity_zero_pos`, `existsUnique_eq_X_pow_rootMultiplicity_mul`,
  `not_polyEval_matrix_injective_of_eq_X_pow_mul`,
  `not_polyEval_matrix_injective_of_two_le_rootMultiplicity`, `exists_irred_factorization`,
  `not_polyEval_matrix_injective_of_dvd_irred_natDegree_le`,
  `not_polyEval_matrix_injective_of_irred_factorization_le`,
  `polyEval_matrix_ne_eval_zero_of_forall_irred_dvd_lt`,
  `polyEval_matrix_ne_eval_zero_of_lt_irred_factorization`,
  `not_polyEval_matrix_injective_of_natDegree_le`, `matrix_criterion`.
- Section 4, prose on algebraically closed fields (line 374) and `\label{real closed}`
  (lines 380–385): `not_polyEval_matrix_injective_of_isAlgClosed`,
  `not_polyEval_matrix_injective_of_isAlgClosed_charZero`,
  `not_polyEval_matrix_injective_of_isRealClosed` (via
  `Polynomial.natDegree_le_two_of_irreducible`), `eval_X_cube_injective_of_isRealClosed`,
  `polyEval_matrix_one_X_cube_injective_of_isRealClosed`.
- Section 4, `\label{ss}` (lines 389–395):
  `not_polyEval_matrix_subalgebra_injective_of_isRealClosed`,
  `not_polyEval_matrix_subalgebra_injective_of_isAlgClosed`,
  `not_polyEval_matrix_subalgebra_injective_of_isAlgClosed_charZero`,
  `quadraticToMatrixTwo`, `quadraticToMatrixTwo_noncentral`,
  `not_polyEval_matrix_noncentral_subalgebra_witness`,
  `not_nonUnitalPolyEval_matrix_subalgebra_injective_of_isRealClosed`,
  `not_nonUnitalPolyEval_matrix_subalgebra_injective_of_isAlgClosed`,
  `not_nonUnitalPolyEval_matrix_subalgebra_injective_of_isAlgClosed_charZero`,
  `counterexample_ss_n_eq_one_char_two`, `not_ss_n_eq_one_pos_char`.
- Section 4, `\label{finitary1}` (lines 399–417): `Matrix.FinSuppMatrix`, `embedFinSuppMatrix`,
  `embedFinSuppMatrix_entry`, `embedFinSuppMatrix_injective`, `embedStep`,
  `embedFinSuppMatrix_embedStep`, `exists_embedFinSuppMatrix`, `not_exists_one_finSuppMatrix`,
  `not_nonUnitalPolyEval_finSuppMatrix_injective`.
- Section 4, lines 431–432 and `\label{Ax}` (lines 427–451): `matrixToVec`, `vecToMatrix`,
  `not_exists_ringHom_matrix_field`, `matrixToVec_not_mul_preserving`, `associatedMap`,
  `associatedMap_injective_iff`, `natDegree_eq_one_of_associatedMap_injective_of_ge`,
  `eventually_natDegree_eq_one_of_associatedMap_injective`,
  `natDegree_eq_one_of_associatedMap_injective_of_isAlgClosed`,
  `natDegree_eq_one_of_associatedMap_injective_of_isRealClosed`.

## Formalization notes

- In `arXiv:2508.17570v1`, the prose discussion at line 374 and `\label{ss}` (lines 389–395) state
  that for an algebraically closed field $F$ (or intermediate field $K \subseteq \mathcal{A}$) and
  $\deg f > 1$, $\mathrm{eva}_{f, \mathrm{M}_n(\mathcal{A})}$ fails to be injective for all
  $n \ge 1$. In positive characteristic $p > 0$, this fails at $n = 1$ because Frobenius powers
  such as $f(X) = X^2$ over $\overline{\mathbb{F}_2}$ induce bijective evaluation maps on
  $\mathrm{M}_1(\overline{\mathbb{F}_2})$ (`counterexample_ss_n_eq_one_char_two`,
  `not_ss_n_eq_one_pos_char`). For $n \ge 2$, non-injectivity holds unconditionally in arbitrary
  characteristic via `\label{matrix}`, and in characteristic zero it holds for all $n \ge 1$.
- Note also that in the proof of `\label{matrix}`(ii)(b) (line 320), applying Bézout's identity to
  $(m_A, h)$ rather than $(m_A, g)$ avoids the linear factor $X \mid g(X) = X h(X)$ while proving
  the stated conclusion verbatim.
-/

public section

namespace Papers.arxiv_2508_17570

private lemma matrix_nontrivial {F : Type*} [Semiring F] [Nontrivial F] {n : ℕ}
    (hn : 1 ≤ n) : Nontrivial (Matrix (Fin n) (Fin n) F) := by
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h00 : (1 : Matrix (Fin n) (Fin n) F) i0 i0 = (0 : Matrix (Fin n) (Fin n) F) i0 i0 :=
    congrArg (fun M ↦ M i0 i0) h
  simp only [Matrix.one_apply_eq, Matrix.zero_apply] at h00
  exact one_ne_zero h00

/-! ### Decomposition at zero and general matrix criteria -/

/-- Subtracting the constant term $f(0)$ preserves `natDegree`. -/
theorem natDegree_sub_eval_zero {F : Type*} [Ring F] (f : Polynomial F) :
    (f - Polynomial.C (f.eval 0)).natDegree = f.natDegree :=
  Polynomial.natDegree_sub_C

/-- For any nonconstant polynomial $f \in F[X]$, $0$ is a root of $f - f(0)$ of multiplicity at
least $1$. -/
theorem rootMultiplicity_zero_pos {F : Type*} [Field F] {f : Polynomial F}
    (hf : 1 ≤ f.natDegree) :
    1 ≤ Polynomial.rootMultiplicity 0 (f - Polynomial.C (f.eval 0)) := by
  have hg0 : f - Polynomial.C (f.eval 0) ≠ 0 := by
    apply Polynomial.ne_zero_of_natDegree_gt (n := 0); rw [natDegree_sub_eval_zero]; omega
  exact (Polynomial.rootMultiplicity_pos hg0).mpr (by simp [Polynomial.IsRoot])

/-- Every nonconstant polynomial $f \in F[X]$ admits a unique polynomial $h \in F[X]$ such that
$f(X) - f(0) = X^m h(X)$ and $h(0) \ne 0$, where $m$ is the root multiplicity of $0$ in
$f - f(0)$. -/
theorem existsUnique_eq_X_pow_rootMultiplicity_mul {F : Type*} [Field F] {f : Polynomial F}
    (hf : 1 ≤ f.natDegree) :
    ∃! h : Polynomial F,
      f - Polynomial.C (f.eval 0) =
        Polynomial.X ^ Polynomial.rootMultiplicity 0 (f - Polynomial.C (f.eval 0)) * h ∧
      h.eval 0 ≠ 0 := by
  set g := f - Polynomial.C (f.eval 0)
  set m := Polynomial.rootMultiplicity 0 g
  have hg0 : g ≠ 0 := by
    apply Polynomial.ne_zero_of_natDegree_gt (n := 0)
    rw [show g.natDegree = f.natDegree from Polynomial.natDegree_sub_C]; omega
  obtain ⟨h, hgh, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg0 0
  simp only [map_zero, sub_zero] at hgh hndvd
  have hh0 : h.eval 0 ≠ 0 := fun hr ↦ hndvd (by simpa using Polynomial.dvd_iff_isRoot.mpr hr)
  refine ⟨h, ⟨hgh, hh0⟩, fun h' ⟨hgh', _⟩ ↦ ?_⟩
  exact mul_left_cancel₀ (pow_ne_zero m Polynomial.X_ne_zero) (hgh'.symm.trans hgh)

/-- If $f(X) - f(0) = X^m h(X)$ with $m \ge 2$, then $\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not
injective for every $n \ge 2$. -/
theorem not_polyEval_matrix_injective_of_eq_X_pow_mul {F : Type*} [Field F]
    {f h : Polynomial F} {m n : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hfac : f - Polynomial.C (f.eval 0) = Polynomial.X ^ m * h) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  intro hinj
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let N : Matrix (Fin n) (Fin n) F := Matrix.single i0 i1 1
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    have h01 : N i0 i1 = (0 : Matrix (Fin n) (Fin n) F) i0 i1 := congrArg (fun M ↦ M i0 i1) h0
    simp only [N, Matrix.single_apply_same, Matrix.zero_apply] at h01
    exact one_ne_zero h01
  have hN_sq : N ^ 2 = 0 := by
    ext r c
    simp only [sq, Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [N, Matrix.single, Matrix.of_apply]
    split_ifs with h1 h2
    · exfalso
      have heq : (0 : ℕ) = 1 := congrArg Fin.val (h2.1.trans h1.2.symm)
      omega
    all_goals simp
  have hN_pow : N ^ m = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; rw [pow_add, hN_sq, zero_mul]
  have hsub_N : polyEval (f - Polynomial.C (f.eval 0)) N = 0 := by
    rw [hfac, polyEval_mul, polyEval_pow, polyEval_X, hN_pow, zero_mul]
  have hsub_0 : polyEval (f - Polynomial.C (f.eval 0)) (0 : Matrix (Fin n) (Fin n) F) = 0 := by
    rw [hfac, polyEval_mul, polyEval_pow, polyEval_X, zero_pow (by omega), zero_mul]
  rw [polyEval_sub, sub_eq_zero] at hsub_N hsub_0
  have heq : polyEval f N = polyEval f (0 : Matrix (Fin n) (Fin n) F) := by
    rw [hsub_N, hsub_0, polyEval_C, polyEval_C]
  exact hN_ne (hinj heq)

/-- If $\deg f > 1$, $n \ge 2$, and $0$ has root multiplicity at least $2$ in $f - f(0)$, then
$\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not injective. -/
theorem not_polyEval_matrix_injective_of_two_le_rootMultiplicity {F : Type*} [Field F]
    {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 2 ≤ n)
    (hm : 2 ≤ Polynomial.rootMultiplicity 0 (f - Polynomial.C (f.eval 0))) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  obtain ⟨h, ⟨hfac, _⟩, _⟩ := existsUnique_eq_X_pow_rootMultiplicity_mul (Nat.le_of_lt hf)
  exact not_polyEval_matrix_injective_of_eq_X_pow_mul hn hm hfac

/-- Multiplication matrix of $\overline{X}$ on $F[X]/(q)$ with respect to the power basis, cast to
$\mathrm{M}_d(F)$ where $d = \deg q$. -/
private noncomputable def companionMatrixOfIrred {F : Type*} [Field F] {q : Polynomial F}
    (hq : Irreducible q) {d : ℕ} (hd : q.natDegree = d) : Matrix (Fin d) (Fin d) F :=
  let pb := AdjoinRoot.powerBasis hq.ne_zero
  let b : Module.Basis (Fin d) F (AdjoinRoot q) :=
    pb.basis.reindex (finCongr ((AdjoinRoot.powerBasis_dim hq.ne_zero).trans hd))
  Algebra.leftMulMatrix b (AdjoinRoot.root q)

private lemma companionMatrixOfIrred_ne_zero {F : Type*} [Field F] {q : Polynomial F}
    (hq : Irreducible q) (hq0 : q.eval 0 ≠ 0) {d : ℕ} (hd : q.natDegree = d) :
    companionMatrixOfIrred hq hd ≠ 0 := by
  intro hzero
  let pb := AdjoinRoot.powerBasis hq.ne_zero
  let b : Module.Basis (Fin d) F (AdjoinRoot q) :=
    pb.basis.reindex (finCongr ((AdjoinRoot.powerBasis_dim hq.ne_zero).trans hd))
  have hroot : AdjoinRoot.root q = 0 :=
    Algebra.leftMulMatrix_injective b (by simpa [companionMatrixOfIrred, pb, b] using hzero)
  have hdvd : q ∣ Polynomial.X := AdjoinRoot.mk_eq_zero.mp hroot
  obtain ⟨u, hu⟩ := hdvd
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hu; exact Polynomial.X_ne_zero hu
  have hdeg : 1 = q.natDegree + u.natDegree := by
    simpa [Polynomial.natDegree_mul hq.ne_zero hu_ne] using congrArg Polynomial.natDegree hu
  have hq_pos : 0 < q.natDegree := hq.natDegree_pos
  have hu_eq : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hu0 : u.eval 0 ≠ 0 := fun h0 ↦ hu_ne (by
    have hc0 : u.coeff 0 = 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero] at h0
    rw [hu_eq, hc0, map_zero])
  have hev : (0 : F) = q.eval 0 * u.eval 0 := by simpa using congrArg (Polynomial.eval 0) hu
  exact hq0 ((mul_eq_zero.mp hev.symm).resolve_right hu0)

private lemma aeval_companionMatrixOfIrred {F : Type*} [Field F] {q : Polynomial F}
    (hq : Irreducible q) {d : ℕ} (hd : q.natDegree = d) :
    Polynomial.aeval (companionMatrixOfIrred hq hd) q = 0 := by
  let pb := AdjoinRoot.powerBasis hq.ne_zero
  let b : Module.Basis (Fin d) F (AdjoinRoot q) :=
    pb.basis.reindex (finCongr ((AdjoinRoot.powerBasis_dim hq.ne_zero).trans hd))
  rw [← polyEval_def]
  change polyEval q (Algebra.leftMulMatrix b (AdjoinRoot.root q)) = 0
  rw [← polyEval_algHom (Algebra.leftMulMatrix b), polyEval_def, AdjoinRoot.aeval_eq,
    AdjoinRoot.mk_self, map_zero]

/-- Upper-left block embedding $\mathrm{M}_d(R) \to \mathrm{M}_n(R)$ padding with zeros. -/
private def embedTopLeftHom {R : Type*} [CommRing R] {d n : ℕ} (hdn : d ≤ n) :
    Matrix (Fin d) (Fin d) R →ₙₐ[R] Matrix (Fin n) (Fin n) R where
  toFun C := Matrix.of fun i j ↦
    if hi : i.val < d then if hj : j.val < d then C ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0 else 0
  map_smul' c C := by ext i j; simp only [Matrix.smul_apply, Matrix.of_apply]; split_ifs <;> simp
  map_zero' := by ext i j; simp
  map_add' A B := by ext i j; simp only [Matrix.add_apply, Matrix.of_apply]; split_ifs <;> simp
  map_mul' A B := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply]
    by_cases hi : i.val < d
    · by_cases hj : j.val < d
      · simp only [hi, hj, ↓reduceDIte]
        let emb : Fin d ↪ Fin n := ⟨Fin.castLE hdn, Fin.castLE_injective hdn⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.map emb Finset.univ))]
        · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun k _ ↦ by simp [emb]
        · intro k _ hk_not_mem
          have hk : ¬ k.val < d := fun hlt ↦ hk_not_mem (Finset.mem_map.mpr
            ⟨⟨k.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
          simp [hk]
      · simp [hi, hj]
    · simp [hi]

private lemma embedTopLeftHom_injective {R : Type*} [CommRing R] {d n : ℕ} (hdn : d ≤ n) :
    Function.Injective (embedTopLeftHom (R := R) hdn) := by
  intro A B hAB; ext u v
  have h := congrArg (fun M ↦ M (Fin.castLE hdn u) (Fin.castLE hdn v)) hAB
  simpa [embedTopLeftHom, u.isLt, v.isLt] using h

/-- If $f(X) - f(0) = X h(X)$ with $h(0) \ne 0$ and $h$ admits an irreducible factor $q$ of degree
at most $n$, then $\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not injective. -/
theorem not_polyEval_matrix_injective_of_dvd_irred_natDegree_le {F : Type*} [Field F]
    {f h q : Polynomial F} {n : ℕ} (hg : f - Polynomial.C (f.eval 0) = Polynomial.X * h)
    (hh0 : h.eval 0 ≠ 0) (hq : Irreducible q) (hdvd : q ∣ h) (hqn : q.natDegree ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  intro hinj
  obtain ⟨k, rfl⟩ := hdvd
  have hq0 : q.eval 0 ≠ 0 := fun h0 ↦ hh0 (by simp [h0])
  let C := companionMatrixOfIrred hq rfl
  let φ := embedTopLeftHom (R := F) hqn
  let C' := φ C
  have hC'_ne : C' ≠ 0 := fun h0 ↦ companionMatrixOfIrred_ne_zero hq hq0 rfl
    (embedTopLeftHom_injective hqn (by simpa [C', φ] using h0))
  set g := f - Polynomial.C (f.eval 0)
  have hg_coeff0 : g.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero]; simp [g]
  have hgC : polyEval g C = 0 := by
    rw [hg, polyEval_mul, polyEval_mul, polyEval_def q C, aeval_companionMatrixOfIrred hq rfl,
      zero_mul, mul_zero]
  have hgC' : polyEval g C' = 0 := by
    rw [← nonUnitalPolyEval_eq_polyEval hg_coeff0 C', ← nonUnitalPolyEval_nonUnitalAlgHom φ g C,
      nonUnitalPolyEval_eq_polyEval hg_coeff0 C, hgC, map_zero]
  have hg0 : polyEval g (0 : Matrix (Fin n) (Fin n) F) = 0 := by
    rw [hg, polyEval_mul, polyEval_X, zero_mul]
  have hf_eq : polyEval f C' = polyEval f (0 : Matrix (Fin n) (Fin n) F) := by
    have h1 : polyEval f C' - polyEval (Polynomial.C (f.eval 0)) C' = 0 := by
      simpa [g, polyEval_sub] using hgC'
    have h2 : polyEval f (0 : Matrix (Fin n) (Fin n) F) -
        polyEval (Polynomial.C (f.eval 0)) (0 : Matrix (Fin n) (Fin n) F) = 0 := by
      simpa [g, polyEval_sub] using hg0
    rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2, polyEval_C, polyEval_C]
  exact hC'_ne (hinj hf_eq)

/-- Every polynomial $h \in F[X]$ of degree at least $1$ factors into a nonempty product of positive
powers of irreducible polynomials in $F[X]$. -/
theorem exists_irred_factorization {F : Type*} [Field F] {h : Polynomial F}
    (hh : 1 ≤ h.natDegree) :
    ∃ (r : ℕ) (_ : 0 < r) (q : Fin r → Polynomial F) (e : Fin r → ℕ),
      (∀ i, 0 < e i) ∧ (∀ i, Irreducible (q i)) ∧ h = ∏ i : Fin r, q i ^ e i := by
  classical
  have hh0 : h ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hnu : ¬ IsUnit h := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hh0
  set L := (UniqueFactorizationMonoid.normalizedFactors h).toList
  have hL_prod : L.prod * (u : Polynomial F) = h := by simpa [L, Multiset.prod_toList] using hu
  have hL_irred : ∀ p ∈ L, Irreducible p := fun p hp ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toList.mp hp)
  cases hL_eq : L with
  | nil =>
    rw [hL_eq, List.prod_nil, one_mul] at hL_prod
    exact False.elim (hnu (hL_prod ▸ u.isUnit))
  | cons p₀ ps =>
    let L' : List (Polynomial F) := (p₀ * (u : Polynomial F)) :: ps
    refine ⟨L'.length, by simp [L'], fun i ↦ L'.get i, fun _ ↦ 1, fun _ ↦ Nat.zero_lt_one, ?_, ?_⟩
    · intro i
      change Irreducible (L'.get i)
      have hmem : L'.get i ∈ L' := List.get_mem L' i
      simp only [L', List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · change Irreducible ((p₀ * (u : Polynomial F) :: ps).get i)
        rw [hhead]
        exact (Associated.irreducible_iff ⟨u, rfl⟩).mp (hL_irred p₀ (by simp [hL_eq]))
      · exact hL_irred (L'.get i) (by rw [hL_eq]; exact List.mem_cons_of_mem p₀ htail)
    · simp only [pow_one]
      calc
        h = (p₀ :: ps).prod * (u : Polynomial F) := by rw [← hL_eq, hL_prod]
        _ = (p₀ * (u : Polynomial F)) * ps.prod := by simp [List.prod_cons]; ring
        _ = L'.prod := by simp [L', List.prod_cons]
        _ = ∏ i : Fin L'.length, L'.get i := by simp

/-- If $f(X) - f(0) = X h(X)$ with $h(0) \ne 0$, $h = \prod_{i=1}^r q_i^{e_i}$ is an irreducible
factorization with minimum factor degree $d$, and $d \le n$, then
$\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not injective. -/
theorem not_polyEval_matrix_injective_of_irred_factorization_le {F : Type*} [Field F]
    {f h : Polynomial F} {n r d : ℕ} (hg : f - Polynomial.C (f.eval 0) = Polynomial.X * h)
    (hh0 : h.eval 0 ≠ 0) (hr : 0 < r) (q : Fin r → Polynomial F) (e : Fin r → ℕ)
    (he : ∀ i, 0 < e i) (hq : ∀ i, Irreducible (q i)) (hfac : h = ∏ i : Fin r, q i ^ e i)
    (hd : d = Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ (q i).natDegree))
    (hdn : d ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_inf' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i : Fin r ↦ (q i).natDegree)
  have hdvd_pow : q i₀ ∣ q i₀ ^ e i₀ := dvd_pow_self (q i₀) (Nat.ne_of_gt (he i₀))
  have hdvd_h : q i₀ ∣ h := by
    rw [hfac]
    exact dvd_trans hdvd_pow (Finset.dvd_prod_of_mem (fun i ↦ q i ^ e i) (Finset.mem_univ i₀))
  exact not_polyEval_matrix_injective_of_dvd_irred_natDegree_le hg hh0 (hq i₀) hdvd_h
    (by omega)

private lemma ne_eval_zero_of_isCoprime_minpoly {F : Type*} [Field F] {f h : Polynomial F}
    {n : ℕ} (hg : f - Polynomial.C (f.eval 0) = Polynomial.X * h)
    {A : Matrix (Fin n) (Fin n) F} (hA : A ≠ 0) (hcop : IsCoprime (minpoly F A) h) :
    polyEval f A ≠ polyEval f 0 := by
  intro heq
  have hg0 : polyEval (f - Polynomial.C (f.eval 0)) (0 : Matrix (Fin n) (Fin n) F) = 0 := by
    rw [hg, polyEval_mul, polyEval_X, zero_mul]
  have hgA : Polynomial.aeval A (Polynomial.X * h) = 0 := by
    rw [← polyEval_def, ← hg, polyEval_sub, heq]
    rw [polyEval_sub] at hg0
    simpa [polyEval_C] using hg0
  obtain ⟨U, V, hUV⟩ := hcop
  have hX : (Polynomial.X * U) * minpoly F A + V * (Polynomial.X * h) = Polynomial.X := by
    linear_combination Polynomial.X * hUV
  have hA0 : A = 0 := by
    calc
      A = Polynomial.aeval A (Polynomial.X : Polynomial F) := by simp
      _ = Polynomial.aeval A ((Polynomial.X * U) * minpoly F A + V * (Polynomial.X * h)) := by
        rw [hX]
      _ = 0 := by simp [minpoly.aeval, hgA]
  exact hA hA0

/-- If $f(X) - f(0) = X h(X)$ and every irreducible divisor of $h$ has degree strictly greater than
$n$, then $\mathrm{eva}_{f, \mathrm{M}_n(F)}(A) \ne \mathrm{eva}_{f, \mathrm{M}_n(F)}(0)$ for every
nonzero $A \in \mathrm{M}_n(F)$. -/
theorem polyEval_matrix_ne_eval_zero_of_forall_irred_dvd_lt {F : Type*} [Field F]
    {f h : Polynomial F} {n : ℕ} (hg : f - Polynomial.C (f.eval 0) = Polynomial.X * h)
    (hdeg : ∀ q : Polynomial F, Irreducible q → q ∣ h → n < q.natDegree)
    {A : Matrix (Fin n) (Fin n) F} (hA : A ≠ 0) :
    polyEval f A ≠ polyEval f 0 := by
  have hmA_ne : minpoly F A ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  have hmA_deg : (minpoly F A).natDegree ≤ n := by
    calc
      (minpoly F A).natDegree ≤ A.charpoly.natDegree :=
        Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
          (Matrix.charpoly_monic A).ne_zero
      _ = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hcop : IsCoprime (minpoly F A) h := by
    refine EuclideanDomain.isCoprime_of_dvd (not_and.mpr fun hm0 _ ↦ hmA_ne hm0)
      fun q hqnu hq0 hqm hqh ↦ ?_
    obtain ⟨p, hp, hpdvd⟩ := WfDvdMonoid.exists_irreducible_factor (mem_nonunits_iff.mp hqnu) hq0
    have hp_le : p.natDegree ≤ n :=
      le_trans (Polynomial.natDegree_le_of_dvd (dvd_trans hpdvd hqm) hmA_ne) hmA_deg
    have hp_gt : n < p.natDegree := hdeg p hp (dvd_trans hpdvd hqh)
    omega
  exact ne_eval_zero_of_isCoprime_minpoly hg hA hcop

/-- If $f(X) - f(0) = X h(X)$, $h = \prod_{i=1}^r q_i^{e_i}$ is an irreducible factorization with
minimum factor degree $d$, and $n < d$, then
$\mathrm{eva}_{f, \mathrm{M}_n(F)}(A) \ne \mathrm{eva}_{f, \mathrm{M}_n(F)}(0)$ for every nonzero
$A \in \mathrm{M}_n(F)$. -/
theorem polyEval_matrix_ne_eval_zero_of_lt_irred_factorization {F : Type*} [Field F]
    {f h : Polynomial F} {n r d : ℕ} (hg : f - Polynomial.C (f.eval 0) = Polynomial.X * h)
    (hr : 0 < r) (q : Fin r → Polynomial F) (e : Fin r → ℕ) (hq : ∀ i, Irreducible (q i))
    (hfac : h = ∏ i : Fin r, q i ^ e i)
    (hd : d = Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i ↦ (q i).natDegree))
    (hnd : n < d) {A : Matrix (Fin n) (Fin n) F} (hA : A ≠ 0) :
    polyEval f A ≠ polyEval f 0 := by
  have hmA_ne : minpoly F A ≠ 0 := minpoly.ne_zero (Matrix.isIntegral A)
  have hmA_deg : (minpoly F A).natDegree ≤ n := by
    calc
      (minpoly F A).natDegree ≤ A.charpoly.natDegree :=
        Polynomial.natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly A)
          (Matrix.charpoly_monic A).ne_zero
      _ = n := by simp [Matrix.charpoly_natDegree_eq_dim]
  have hcop : IsCoprime (minpoly F A) h := by
    rw [hfac]
    refine IsCoprime.prod_right fun i _ ↦ IsCoprime.pow_right ?_
    refine ((hq i).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hle : (q i).natDegree ≤ n :=
      le_trans (Polynomial.natDegree_le_of_dvd hdvd hmA_ne) hmA_deg
    have hdi : d ≤ (q i).natDegree := by
      rw [hd]
      exact Finset.inf'_le (fun j ↦ (q j).natDegree) (Finset.mem_univ i)
    omega
  exact ne_eval_zero_of_isCoprime_minpoly hg hA hcop

private lemma not_polyEval_matrix_injective_of_irred_deg_bound {F : Type*} [Field F]
    {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 2 ≤ n)
    (hbound : ∀ q : Polynomial F, Irreducible q → q.natDegree ≤ f.natDegree - 1 → q.natDegree ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  set m := Polynomial.rootMultiplicity 0 (f - Polynomial.C (f.eval 0))
  by_cases hm2 : 2 ≤ m
  · exact not_polyEval_matrix_injective_of_two_le_rootMultiplicity hf hn hm2
  · have hm1 : m = 1 := by
      have hpos := rootMultiplicity_zero_pos (Nat.le_of_lt hf)
      omega
    obtain ⟨h, ⟨hfac, hh0⟩, _⟩ :=
      existsUnique_eq_X_pow_rootMultiplicity_mul (Nat.le_of_lt hf)
    have hg : f - Polynomial.C (f.eval 0) = Polynomial.X * h := by
      simpa [m, hm1] using hfac
    have hh_ne : h ≠ 0 := fun h0 ↦ hh0 (by simp [h0])
    have hh_deg : h.natDegree = f.natDegree - 1 := by
      have hnd := congrArg Polynomial.natDegree hg
      rw [natDegree_sub_eval_zero, Polynomial.natDegree_mul Polynomial.X_ne_zero hh_ne,
        Polynomial.natDegree_X] at hnd
      omega
    have hh_nu : ¬ IsUnit h := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨q, hq, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hh_nu hh_ne
    have hq_le : q.natDegree ≤ f.natDegree - 1 := by
      rw [← hh_deg]
      exact Polynomial.natDegree_le_of_dvd hdvd hh_ne
    exact not_polyEval_matrix_injective_of_dvd_irred_natDegree_le hg hh0 hq hdvd
      (hbound q hq hq_le)

/-- Whenever $\deg f > 1$, $n \ge 2$, and $\deg f \le n$, the evaluation map
$\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not injective. -/
theorem not_polyEval_matrix_injective_of_natDegree_le {F : Type*} [Field F]
    {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 2 ≤ n) (hfn : f.natDegree ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) :=
  not_polyEval_matrix_injective_of_irred_deg_bound hf hn fun _ _ hq ↦ by omega

/-- Criterion for injectivity failure and nonzero kernel avoidance of
$\mathrm{eva}_{f, \mathrm{M}_n(F)}$ when $\deg f > 1$ and $n \ge 2$: writing
$f(X) - f(0) = X^m h(X)$ with $h(0) \ne 0$, one has $m \ge 1$; if $m \ge 2$, then
$\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not injective; if $m = 1$ and
$h = \prod_{i=1}^r q_i^{e_i}$ is an irreducible factorization with minimum factor degree $d$,
then $\mathrm{eva}_{f, \mathrm{M}_n(F)}$ fails to be injective when $d \le n$ and satisfies
$\mathrm{eva}_{f, \mathrm{M}_n(F)}(A) \ne \mathrm{eva}_{f, \mathrm{M}_n(F)}(0)$ for all
$A \ne 0$ when $n < d$. -/
theorem matrix_criterion {F : Type*} [Field F] {f : Polynomial F} (hf : 1 < f.natDegree)
    {n : ℕ} (hn : 2 ≤ n) :
    let m := Polynomial.rootMultiplicity 0 (f - Polynomial.C (f.eval 0))
    1 ≤ m ∧
      (2 ≤ m →
        ¬ Function.Injective
          (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F)) ∧
      (m = 1 →
        ∃ (h : Polynomial F) (r : ℕ) (hr : 0 < r)
          (q : Fin r → Polynomial F) (e : Fin r → ℕ),
          f - Polynomial.C (f.eval 0) = Polynomial.X * h ∧
            h.eval 0 ≠ 0 ∧
            (∀ i, 0 < e i) ∧
            (∀ i, Irreducible (q i)) ∧
            h = ∏ i : Fin r, q i ^ e i ∧
            let d := Finset.inf' Finset.univ ⟨⟨0, hr⟩, Finset.mem_univ _⟩
              (fun i ↦ (q i).natDegree)
            (d ≤ n →
              ¬ Function.Injective
                (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F)) ∧
            (n < d →
              ∀ A : Matrix (Fin n) (Fin n) F, A ≠ 0 → polyEval f A ≠ polyEval f 0)) := by
  dsimp only
  refine ⟨rootMultiplicity_zero_pos (Nat.le_of_lt hf),
    not_polyEval_matrix_injective_of_two_le_rootMultiplicity hf hn, fun hm1 ↦ ?_⟩
  obtain ⟨h, ⟨hfac, hh0⟩, _⟩ := existsUnique_eq_X_pow_rootMultiplicity_mul (Nat.le_of_lt hf)
  have hg : f - Polynomial.C (f.eval 0) = Polynomial.X * h := by simpa [hm1] using hfac
  have hh_ne : h ≠ 0 := fun h0 ↦ hh0 (by simp [h0])
  have hh_deg : 1 ≤ h.natDegree := by
    have hnd := congrArg Polynomial.natDegree hg
    rw [natDegree_sub_eval_zero, Polynomial.natDegree_mul Polynomial.X_ne_zero hh_ne,
      Polynomial.natDegree_X] at hnd
    omega
  obtain ⟨r, hr, q, e, he, hq, hprod⟩ := exists_irred_factorization hh_deg
  refine ⟨h, r, hr, q, e, hg, hh0, he, hq, hprod, ?_, ?_⟩
  · exact fun hdn ↦
      not_polyEval_matrix_injective_of_irred_factorization_le hg hh0 hr q e he hq hprod rfl hdn
  · exact fun hnd _ hA ↦
      polyEval_matrix_ne_eval_zero_of_lt_irred_factorization hg hr q e hq hprod rfl hnd hA

/-! ### Algebraically closed and real closed base fields -/

/-- Over any algebraically closed field $F$ (in arbitrary characteristic), for every polynomial
$f \in F[X]$ with $\deg f > 1$ and every $n \ge 2$, $\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not
injective. -/
theorem not_polyEval_matrix_injective_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 2 ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) :=
  not_polyEval_matrix_injective_of_irred_deg_bound hf hn fun q hq _ ↦ by
    have hdeg1 : q.natDegree = 1 :=
      Polynomial.natDegree_eq_of_degree_eq_some (IsAlgClosed.degree_eq_one_of_irreducible F hq)
    omega

private lemma not_eval_injective_of_isAlgClosed_charZero {F : Type*} [Field F] [IsAlgClosed F]
    [CharZero F] {f : Polynomial F} (hf : 1 < f.natDegree) :
    ¬ Function.Injective (fun x : F ↦ f.eval x) := by
  classical
  intro hinj
  set k := f.natDegree
  have hdf_ne : Polynomial.derivative f ≠ 0 := by
    intro hdf0
    have hc := congrArg (fun p : Polynomial F ↦ p.coeff (k - 1)) hdf0
    simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hk1 : k - 1 + 1 = k := by omega
    have hk_cast : ((k - 1 : ℕ) : F) + 1 = (k : F) := by exact_mod_cast hk1
    rw [hk1, hk_cast] at hc
    have hlead : f.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega))
    exact mul_ne_zero hlead (Nat.cast_ne_zero.mpr (by omega)) hc
  have hex_a : ∃ a : F, (Polynomial.derivative f).eval a ≠ 0 := by
    by_contra! hall
    let S : Finset F :=
      (Finset.range ((Polynomial.derivative f).natDegree + 1)).image (Nat.cast : ℕ → F)
    have hcard : S.card = (Polynomial.derivative f).natDegree + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : S.val ⊆ (Polynomial.derivative f).roots := by
      intro x hx
      rw [Polynomial.mem_roots hdf_ne]
      exact hall x
    have hle : S.card ≤ (Polynomial.derivative f).roots.card :=
      Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hsub)
    have hroots := Polynomial.card_roots' (Polynomial.derivative f)
    omega
  obtain ⟨a, ha⟩ := hex_a
  set p := f - Polynomial.C (f.eval a)
  have hp_root : p.IsRoot a := by simp [p, Polynomial.IsRoot]
  obtain ⟨q, hpq⟩ := Polynomial.dvd_iff_isRoot.mpr hp_root
  have hqa : q.eval a ≠ 0 := by
    have hder : Polynomial.derivative p = Polynomial.derivative f := by simp [p]
    rw [hpq, Polynomial.derivative_mul] at hder
    have hev := congrArg (Polynomial.eval a) hder
    simpa [Polynomial.eval_add, Polynomial.eval_mul] using hev.trans_ne ha
  have hq_ne : q ≠ 0 := fun h0 ↦ hqa (by simp [h0])
  have hq_deg : q.degree ≠ 0 := by
    have hp_nd : p.natDegree = f.natDegree := Polynomial.natDegree_sub_C
    have hlin_ne : (Polynomial.X - Polynomial.C a : Polynomial F) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero a
    rw [hpq, Polynomial.natDegree_mul hlin_ne hq_ne, Polynomial.natDegree_X_sub_C] at hp_nd
    exact ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root q hq_deg
  have hba : b ≠ a := fun h ↦ hqa (h ▸ hb)
  have hpb : p.eval b = 0 := by
    rw [hpq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hb, mul_zero]
  have hfb : f.eval b = f.eval a := sub_eq_zero.mp (by simpa [p] using hpb)
  exact hba (hinj hfb)

/-- Over an algebraically closed field $F$ of characteristic zero, for every polynomial $f \in F[X]$
with $\deg f > 1$ and every $n \ge 1$, $\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not injective. -/
theorem not_polyEval_matrix_injective_of_isAlgClosed_charZero {F : Type*} [Field F]
    [IsAlgClosed F] [CharZero F] {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 1 ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  intro hinj
  have _ : Nontrivial (Matrix (Fin n) (Fin n) F) := matrix_nontrivial hn
  exact not_eval_injective_of_isAlgClosed_charZero hf (eval_injective_of_polyEval_injective hinj)

/-- Over any real closed field $F$, for every polynomial $f \in F[X]$ with $\deg f > 1$ and every
$n \ge 2$, $\mathrm{eva}_{f, \mathrm{M}_n(F)}$ is not injective. -/
theorem not_polyEval_matrix_injective_of_isRealClosed {F : Type*} [Field F] [IsRealClosed F]
    {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 2 ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) :=
  not_polyEval_matrix_injective_of_irred_deg_bound hf hn fun q hq _ ↦
    le_trans (Polynomial.natDegree_le_two_of_irreducible q hq) hn

/-- Over any real closed field $F$, the cubic $X^3 \in F[X]$ has degree $3$ and induces an injective
evaluation map on $F$ (showing sharpness of the hypothesis $n \ge 2$). -/
theorem eval_X_cube_injective_of_isRealClosed (F : Type*) [Field F] [IsRealClosed F] :
    (Polynomial.X ^ 3 : Polynomial F).natDegree = 3 ∧
      Function.Injective (polyEval (Polynomial.X ^ 3 : Polynomial F) : F → F) := by
  refine ⟨Polynomial.natDegree_X_pow 3, fun x y hxy ↦ ?_⟩
  simp only [polyEval_pow, polyEval_X] at hxy
  by_contra hne
  have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by linear_combination hxy
  have hquad : x ^ 2 + x * y + y ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hy0 : y ≠ 0 := fun hy ↦ hne (by
    have hx2 : x * x = 0 := by simpa [hy, sq] using hquad
    simpa [hy] using mul_self_eq_zero.mp hx2)
  set t : F := x / y
  have ht : t ^ 2 + t + 1 = 0 := by
    have hyt : t * y = x := div_mul_cancel₀ x hy0
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy0
    have hprod : (t ^ 2 + t + 1) * y ^ 2 = 0 := by
      calc
        (t ^ 2 + t + 1) * y ^ 2 = (t * y) ^ 2 + (t * y) * y + y ^ 2 := by ring
        _ = x ^ 2 + x * y + y ^ 2 := by rw [hyt]
        _ = 0 := hquad
    exact (mul_eq_zero.mp hprod).resolve_right hy2
  have hneg1 : (2 * t + 1) * (2 * t + 1) + (1 * 1 + (1 * 1 + 0)) = (-1 : F) := by
    linear_combination 4 * ht
  have hsum : IsSumSq (-1 : F) := by
    rw [← hneg1]
    exact IsSumSq.sq_add (2 * t + 1) (IsSumSq.sq_add 1 (IsSumSq.sq_add 1 IsSumSq.zero))
  exact IsSemireal.not_isSumSq_neg_one F hsum

/-- Over any real closed field $F$, the cubic $X^3 \in F[X]$ induces an injective evaluation map
on $\mathrm{M}_1(F)$ (showing sharpness of $n \ge 2$ on $1 \times 1$ matrices). -/
theorem polyEval_matrix_one_X_cube_injective_of_isRealClosed (F : Type*) [Field F]
    [IsRealClosed F] :
    Function.Injective
      (polyEval (Polynomial.X ^ 3 : Polynomial F) :
        Matrix (Fin 1) (Fin 1) F → Matrix (Fin 1) (Fin 1) F) := by
  intro M N hMN
  have hdiag : ∀ X : Matrix (Fin 1) (Fin 1) F,
      X = algebraMap F (Matrix (Fin 1) (Fin 1) F) (X 0 0) := by
    intro X
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp [Matrix.algebraMap_eq_diagonal]
  rw [hdiag M, hdiag N, polyEval_algebraMap, polyEval_algebraMap] at hMN
  have h00 : polyEval (Polynomial.X ^ 3 : Polynomial F) (M 0 0) =
      polyEval (Polynomial.X ^ 3 : Polynomial F) (N 0 0) := by
    simpa [Matrix.algebraMap_eq_diagonal] using congrArg (fun X ↦ X 0 0) hMN
  have hscalar : M 0 0 = N 0 0 := (eval_X_cube_injective_of_isRealClosed F).2 h00
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  exact hscalar

/-! ### Matrix algebras over unital and non-unital superalgebras -/

private def mapMatrixAlgHom {F K A : Type*} [Field F] [Field K] [Algebra F K] [Ring A]
    [Algebra F A] (ι : K →ₐ[F] A) (n : ℕ) :
    Matrix (Fin n) (Fin n) K →ₐ[F] Matrix (Fin n) (Fin n) A where
  toFun M := M.map ι
  map_one' := by ext i j; simp [Matrix.one_apply]
  map_mul' _ _ := Matrix.map_mul
  map_zero' := by ext i j; simp
  map_add' _ _ := by ext i j; simp
  commutes' c := by
    ext i j
    simp only [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.map_apply]
    split_ifs
    · exact ι.commutes c
    · exact map_zero ι

private lemma not_polyEval_matrix_subalgebra_injective_aux {F K A : Type*} [Field F] [Field K]
    [Algebra F K] [Ring A] [Nontrivial A] [Algebra F A] (ι : K →ₐ[F] A)
    {f : Polynomial F} {n : ℕ}
    (hK : ¬ Function.Injective
      (polyEval (f.map (algebraMap F K)) : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K)) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A) := by
  intro hinj; apply hK
  have htower : IsScalarTower F K (Matrix (Fin n) (Fin n) K) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by ext i j; simp [Algebra.algebraMap_eq_smul_one]
  intro M N hMN
  have hMN_F : polyEval f M = polyEval f N := by
    simpa [polyEval_def, Polynomial.aeval_map_algebraMap] using hMN
  let φ := mapMatrixAlgHom ι n
  have hφ_eq : polyEval f (φ M) = polyEval f (φ N) := by
    rw [← polyEval_algHom, ← polyEval_algHom, hMN_F]
  have hφ_MN : φ M = φ N := hinj hφ_eq
  ext i j; exact RingHom.injective ι.toRingHom (congrArg (fun X ↦ X i j) hφ_MN)

/-- For an $F$-algebra embedding $\iota : K \to_F A$ with $A$ nontrivial unital and $K$ real
closed, if $\deg f > 1$ and $n \ge 2$, then $\mathrm{eva}_{f, \mathrm{M}_n(A)}$ is not
injective. -/
theorem not_polyEval_matrix_subalgebra_injective_of_isRealClosed {F K A : Type*} [Field F]
    [Field K] [IsRealClosed K] [Algebra F K] [Ring A] [Nontrivial A] [Algebra F A]
    (ι : K →ₐ[F] A) {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 2 ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A) := by
  refine not_polyEval_matrix_subalgebra_injective_aux ι
    (not_polyEval_matrix_injective_of_isRealClosed ?_ hn)
  rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective]

/-- For an $F$-algebra embedding $\iota : K \to_F A$ with $A$ nontrivial unital and $K$
algebraically closed (in arbitrary characteristic), if $\deg f > 1$ and $n \ge 2$, then
$\mathrm{eva}_{f, \mathrm{M}_n(A)}$ is not injective. -/
theorem not_polyEval_matrix_subalgebra_injective_of_isAlgClosed {F K A : Type*} [Field F]
    [Field K] [IsAlgClosed K] [Algebra F K] [Ring A] [Nontrivial A] [Algebra F A]
    (ι : K →ₐ[F] A) {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 2 ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A) := by
  refine not_polyEval_matrix_subalgebra_injective_aux ι
    (not_polyEval_matrix_injective_of_isAlgClosed ?_ hn)
  rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective]

/-- For an $F$-algebra embedding $\iota : K \to_F A$ with $A$ nontrivial unital, $K$
algebraically closed, and $\mathrm{char}(F) = 0$, if $\deg f > 1$ and $n \ge 1$, then
$\mathrm{eva}_{f, \mathrm{M}_n(A)}$ is not injective. -/
theorem not_polyEval_matrix_subalgebra_injective_of_isAlgClosed_charZero {F K A : Type*} [Field F]
    [CharZero F] [Field K] [IsAlgClosed K] [Algebra F K] [Ring A] [Nontrivial A] [Algebra F A]
    (ι : K →ₐ[F] A) {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 1 ≤ n) :
    ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A) := by
  have _ : CharZero K :=
    ⟨fun a b hab ↦ Nat.cast_injective ((algebraMap F K).injective (by simpa using hab))⟩
  refine not_polyEval_matrix_subalgebra_injective_aux ι
    (not_polyEval_matrix_injective_of_isAlgClosed_charZero ?_ hn)
  rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective]

/-- Canonical non-central $F$-algebra embedding of `QuadraticAlgebra F (-1) 0` into
$\mathrm{M}_2(F)$, sending $\langle a, b \rangle \mapsto \begin{pmatrix} a & -b \\ b & a
\end{pmatrix}$. -/
def quadraticToMatrixTwo (F : Type*) [CommRing F] :
    QuadraticAlgebra F (-1) 0 →ₐ[F] Matrix (Fin 2) (Fin 2) F where
  toFun z := Matrix.of ![![z.re, -z.im], ![z.im, z.re]]
  map_one' := by
    ext i j
    simp only [Matrix.of_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_zero' := by
    ext i j
    simp only [Matrix.of_apply, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply, QuadraticAlgebra.re_add,
      QuadraticAlgebra.im_add]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  commutes' c := by
    ext i j
    simp only [Matrix.algebraMap_eq_diagonal, Matrix.of_apply, QuadraticAlgebra.algebraMap_eq,
      QuadraticAlgebra.re_C, QuadraticAlgebra.im_C]
    fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
lemma quadraticToMatrixTwo_apply (F : Type*) [CommRing F] (z : QuadraticAlgebra F (-1) 0) :
    quadraticToMatrixTwo F z = Matrix.of ![![z.re, -z.im], ![z.im, z.re]] := by
  rfl

/-- The embedding `quadraticToMatrixTwo F` of `QuadraticAlgebra F (-1) 0` into $\mathrm{M}_2(F)$
is genuinely non-central: the image of $\langle 0, 1 \rangle$ fails to commute with
$\mathrm{diag}(1, -1)$. -/
theorem quadraticToMatrixTwo_noncentral (F : Type*) [Field F] [IsRealClosed F] :
    ∃ M : Matrix (Fin 2) (Fin 2) F,
      quadraticToMatrixTwo F ⟨0, 1⟩ * M ≠ M * quadraticToMatrixTwo F ⟨0, 1⟩ := by
  refine ⟨Matrix.diagonal ![1, -1], fun hcomm ↦ ?_⟩
  have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F ↦ X 0 1) hcomm
  rw [quadraticToMatrixTwo_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two] at h01
  simp only [Matrix.of_apply, Matrix.diagonal_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
    Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    zero_ne_one, ↓reduceIte, mul_zero, Matrix.cons_val_one, mul_neg, mul_one, neg_neg,
    zero_add, add_zero] at h01
  have h2 : (2 : F) = 0 := by linear_combination h01
  exact two_ne_zero h2

/-- Intended-domain witness with a genuinely non-central algebraically closed intermediate
$F$-field: for any real closed field $F$, any polynomial $f \in F[X]$ with $\deg f > 1$, and any
$n \ge 1$, $\mathrm{eva}_{f, \mathrm{M}_n(\mathrm{M}_2(F))}$ is not injective via
`quadraticToMatrixTwo F`. -/
theorem not_polyEval_matrix_noncentral_subalgebra_witness {F : Type*} [Field F] [IsRealClosed F]
    {f : Polynomial F} {n : ℕ} (hf : 1 < f.natDegree) (hn : 1 ≤ n) :
    ¬ Function.Injective
      (polyEval f :
        Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) F) →
          Matrix (Fin n) (Fin n) (Matrix (Fin 2) (Fin 2) F)) := by
  have : IsAlgClosed (QuadraticAlgebra F (-1) 0) :=
    TauCeti.RealClosure.isAlgClosed_quadraticAlgebra
  exact not_polyEval_matrix_subalgebra_injective_of_isAlgClosed_charZero
    (quadraticToMatrixTwo F) hf hn

private def mapMatrixNonUnitalAlgHom {F K A : Type*} [Field F] [Field K] [Algebra F K]
    [NonUnitalRing A] [Module F A] (ι : K →ₙₐ[F] A) (n : ℕ) :
    Matrix (Fin n) (Fin n) K →ₙₐ[F] Matrix (Fin n) (Fin n) A where
  toFun M := M.map ι
  map_smul' c M := by ext i j; exact map_smul ι c (M i j)
  map_zero' := by ext i j; exact map_zero ι
  map_add' M N := by ext i j; exact map_add ι (M i j) (N i j)
  map_mul' _ _ := Matrix.map_mul

private lemma not_nonUnitalPolyEval_matrix_subalgebra_injective_aux {F K A : Type*} [Field F]
    [Field K] [Algebra F K] [NonUnitalRing A] [Module F A] (ι : K →ₙₐ[F] A)
    (hι : Function.Injective ι) {f : Polynomial F} {n : ℕ} (hf0 : f.coeff 0 = 0)
    (hK : ¬ Function.Injective
      (polyEval (f.map (algebraMap F K)) : Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K)) :
    ¬ Function.Injective
      (nonUnitalPolyEval f : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A) := by
  intro hinj; apply hK
  have htower : IsScalarTower F K (Matrix (Fin n) (Fin n) K) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ by ext i j; simp [Algebra.algebraMap_eq_smul_one]
  intro M N hMN
  have hMN_F : nonUnitalPolyEval f M = nonUnitalPolyEval f N := by
    rw [nonUnitalPolyEval_eq_polyEval hf0, nonUnitalPolyEval_eq_polyEval hf0]
    simpa [polyEval_def, Polynomial.aeval_map_algebraMap] using hMN
  let φ := mapMatrixNonUnitalAlgHom ι n
  have hφ_eq : nonUnitalPolyEval f (φ M) = nonUnitalPolyEval f (φ N) := by
    rw [← nonUnitalPolyEval_nonUnitalAlgHom, ← nonUnitalPolyEval_nonUnitalAlgHom, hMN_F]
  have hφ_MN : φ M = φ N := hinj hφ_eq
  ext i j; exact hι (congrArg (fun X ↦ X i j) hφ_MN)

/-- For a non-unital associative $F$-algebra $A$ containing an embedded real closed $F$-field $K$,
if $\deg f > 1$, $f(0) = 0$, and $n \ge 2$, then $\mathrm{eva}_{f, \mathrm{M}_n(A)}$ is not
injective. -/
theorem not_nonUnitalPolyEval_matrix_subalgebra_injective_of_isRealClosed {F K A : Type*}
    [Field F] [Field K] [IsRealClosed K] [Algebra F K] [NonUnitalRing A] [Module F A]
    (ι : K →ₙₐ[F] A) (hι : Function.Injective ι) {f : Polynomial F} {n : ℕ}
    (hf : 1 < f.natDegree) (hf0 : f.coeff 0 = 0) (hn : 2 ≤ n) :
    ¬ Function.Injective
      (nonUnitalPolyEval f : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A) := by
  refine not_nonUnitalPolyEval_matrix_subalgebra_injective_aux ι hι hf0
    (not_polyEval_matrix_injective_of_isRealClosed ?_ hn)
  rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective]

/-- For a non-unital associative $F$-algebra $A$ containing an embedded algebraically closed
$F$-field $K$ (in arbitrary characteristic), if $\deg f > 1$, $f(0) = 0$, and $n \ge 2$, then
$\mathrm{eva}_{f, \mathrm{M}_n(A)}$ is not injective. -/
theorem not_nonUnitalPolyEval_matrix_subalgebra_injective_of_isAlgClosed {F K A : Type*}
    [Field F] [Field K] [IsAlgClosed K] [Algebra F K] [NonUnitalRing A] [Module F A]
    (ι : K →ₙₐ[F] A) (hι : Function.Injective ι) {f : Polynomial F} {n : ℕ}
    (hf : 1 < f.natDegree) (hf0 : f.coeff 0 = 0) (hn : 2 ≤ n) :
    ¬ Function.Injective
      (nonUnitalPolyEval f : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A) := by
  refine not_nonUnitalPolyEval_matrix_subalgebra_injective_aux ι hι hf0
    (not_polyEval_matrix_injective_of_isAlgClosed ?_ hn)
  rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective]

/-- For a non-unital associative $F$-algebra $A$ over $\mathrm{char}(F) = 0$ containing an embedded
algebraically closed $F$-field $K$, if $\deg f > 1$, $f(0) = 0$, and $n \ge 1$, then
$\mathrm{eva}_{f, \mathrm{M}_n(A)}$ is not injective. -/
theorem not_nonUnitalPolyEval_matrix_subalgebra_injective_of_isAlgClosed_charZero {F K A : Type*}
    [Field F] [CharZero F] [Field K] [IsAlgClosed K] [Algebra F K] [NonUnitalRing A] [Module F A]
    (ι : K →ₙₐ[F] A) (hι : Function.Injective ι) {f : Polynomial F} {n : ℕ}
    (hf : 1 < f.natDegree) (hf0 : f.coeff 0 = 0) (hn : 1 ≤ n) :
    ¬ Function.Injective
      (nonUnitalPolyEval f : Matrix (Fin n) (Fin n) A → Matrix (Fin n) (Fin n) A) := by
  have _ : CharZero K :=
    ⟨fun a b hab ↦ Nat.cast_injective ((algebraMap F K).injective (by simpa using hab))⟩
  refine not_nonUnitalPolyEval_matrix_subalgebra_injective_aux ι hι hf0
    (not_polyEval_matrix_injective_of_isAlgClosed_charZero ?_ hn)
  rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective]

/-- Positive-characteristic counterexample at $n = 1$: over the algebraically closed field
$A = \overline{\mathbb{F}_2}$, $f(X) = X^2$ has degree $2 > 1$ and zero constant term, yet
$\mathrm{eva}_{f, \mathrm{M}_1(A)}$ is injective for both unital and non-unital evaluation. -/
theorem counterexample_ss_n_eq_one_char_two :
    let A := AlgebraicClosure (ZMod 2)
    let f : Polynomial A := Polynomial.X ^ 2
    IsAlgClosed A ∧ 1 < f.natDegree ∧ f.coeff 0 = 0 ∧
      Function.Injective (polyEval f : Matrix (Fin 1) (Fin 1) A → Matrix (Fin 1) (Fin 1) A) ∧
      Function.Injective
        (nonUnitalPolyEval f : Matrix (Fin 1) (Fin 1) A → Matrix (Fin 1) (Fin 1) A) := by
  dsimp only
  have hf0 : (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure (ZMod 2))).coeff 0 = 0 := by simp
  have hinj : Function.Injective
      (polyEval (Polynomial.X ^ 2 : Polynomial (AlgebraicClosure (ZMod 2))) :
        Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 2)) →
          Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 2))) := by
    intro M N hMN
    rw [polyEval_def, polyEval_def] at hMN
    simp only [sq] at hMN
    have h00 : M 0 0 * M 0 0 = N 0 0 * N 0 0 := by
      simpa [Matrix.mul_apply] using congrArg (fun X ↦ X 0 0) hMN
    have htwo : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
      calc
        (2 : AlgebraicClosure (ZMod 2)) =
            algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 :=
          (map_ofNat (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))) 2).symm
        _ = algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) 0 := rfl
        _ = 0 := map_zero _
    have hsq : (M 0 0 - N 0 0) * (M 0 0 - N 0 0) = 0 := by
      linear_combination h00 + (N 0 0 * N 0 0 - M 0 0 * N 0 0) * htwo
    have heq : M 0 0 = N 0 0 := sub_eq_zero.mp (mul_self_eq_zero.mp hsq)
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; exact heq
  refine ⟨inferInstance, by rw [Polynomial.natDegree_X_pow]; omega, hf0, hinj, fun M N hMN ↦ ?_⟩
  rw [nonUnitalPolyEval_eq_polyEval hf0, nonUnitalPolyEval_eq_polyEval hf0] at hMN
  exact hinj hMN

/-- Refutation of the unrestricted $n \ge 1$ claim in positive characteristic: the universal
statement that $\mathrm{eva}_{f, \mathrm{M}_n(A)}$ fails to be injective for every $F$-algebra
embedding $\iota : K \to_F A$ with $K$ algebraically closed, $\deg f > 1$, and $n \ge 1$ is
false. -/
theorem not_ss_n_eq_one_pos_char :
    ¬ ∀ (F K A : Type) [Field F] [Field K] [IsAlgClosed K] [Algebra F K] [Ring A] [Algebra F A],
      (K →ₐ[F] A) → ∀ (f : Polynomial F) (n : ℕ),
        1 < f.natDegree → 1 ≤ n →
          ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) A →
            Matrix (Fin n) (Fin n) A) := by
  intro h
  let K := AlgebraicClosure (ZMod 2)
  have hK : ¬ Function.Injective
      (polyEval (Polynomial.X ^ 2 : Polynomial K) :
        Matrix (Fin 1) (Fin 1) K → Matrix (Fin 1) (Fin 1) K) :=
    h K K K (AlgHom.id K K) (Polynomial.X ^ 2) 1 (by rw [Polynomial.natDegree_X_pow]; omega) le_rfl
  exact hK counterexample_ss_n_eq_one_char_two.2.2.2.1

/-! ### The finitary matrix algebra $\mathrm{M}_\infty(F)$ (`Matrix.FinSuppMatrix ℕ F`) -/

section FinSuppMatrix

section

variable {R : Type*} [CommRing R]

/-- Canonical non-unital $R$-algebra embedding
$\mathrm{M}_n(R) \hookrightarrow \mathrm{M}_\infty(R)$ into `Matrix.FinSuppMatrix ℕ R`, placing an
$n \times n$ matrix in the upper-left corner and padding with zeros. -/
noncomputable def embedFinSuppMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) R →ₙₐ[R] Matrix.FinSuppMatrix ℕ R where
  toFun A := ∑ i : Fin n, ∑ j : Fin n, Matrix.FinSuppMatrix.single i.val j.val (A i j)
  map_smul' c A := by
    simp only [MonoidHom.id_apply, Matrix.smul_apply, Matrix.FinSuppMatrix.single_smul,
      Finset.smul_sum]
  map_zero' := by simp
  map_add' A B := by
    simp only [Matrix.add_apply, Matrix.FinSuppMatrix.single_add, Finset.sum_add_distrib]
  map_mul' A B := by
    have hsingle_sum : ∀ (r c : ℕ) (s : Finset (Fin n)) (g : Fin n → R),
        Matrix.FinSuppMatrix.single r c (∑ k ∈ s, g k) =
          ∑ k ∈ s, Matrix.FinSuppMatrix.single r c (g k) := by
      intro r c s g
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, Matrix.FinSuppMatrix.single_add, ih]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
      Matrix.FinSuppMatrix.single_mul_single, Fin.val_inj, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hsingle_sum]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => enter [2, x]; rw [Finset.sum_comm]

@[simp, grind =] lemma embedFinSuppMatrix_entry (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (i j : ℕ) :
    (embedFinSuppMatrix n A).entry i j =
      if hi : i < n then if hj : j < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 := by
  classical
  change (∑ a : Fin n, ∑ b : Fin n, Matrix.FinSuppMatrix.single a.val b.val (A a b)).entry i j = _
  simp only [Matrix.FinSuppMatrix.entry_sum, Matrix.FinSuppMatrix.entry_single]
  by_cases hi : i < n
  · by_cases hj : j < n
    · have hx : ∀ x : Fin n, (x.val = i) ↔ x = ⟨i, hi⟩ :=
        fun x ↦ (Fin.ext_iff (a := x) (b := ⟨i, hi⟩)).symm
      have hy : ∀ y : Fin n, (y.val = j) ↔ y = ⟨j, hj⟩ :=
        fun y ↦ (Fin.ext_iff (a := y) (b := ⟨j, hj⟩)).symm
      simp [hi, hj, hx, hy, ite_and]
    · simp only [hi, hj, ↓reduceDIte]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (h.2 ▸ b.isLt) hj
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (h.1 ▸ a.isLt) hi

/-- The corner embedding $\mathrm{M}_n(R) \hookrightarrow \mathrm{M}_\infty(R)$ is injective. -/
theorem embedFinSuppMatrix_injective (n : ℕ) :
    Function.Injective (embedFinSuppMatrix (R := R) n) := by
  intro A B hAB; ext i j
  simpa [i.isLt, j.isLt] using congrArg (fun M ↦ M.entry i.val j.val) hAB

/-- Step embedding $\mathrm{M}_n(R) \hookrightarrow \mathrm{M}_{n+1}(R)$ appending a zero row and
column. -/
def embedStep (n : ℕ) : Matrix (Fin n) (Fin n) R →ₙₐ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  embedTopLeftHom (Nat.le_succ n)

@[simp, grind =] lemma embedFinSuppMatrix_embedStep (n : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    embedFinSuppMatrix (n + 1) (embedStep n A) = embedFinSuppMatrix n A := by
  ext i j
  simp only [embedFinSuppMatrix_entry, embedStep, embedTopLeftHom, NonUnitalAlgHom.coe_mk,
    Matrix.of_apply]
  by_cases hi : i < n
  · have hi' : i < n + 1 := Nat.lt_succ_of_lt hi
    by_cases hj : j < n
    · have hj' : j < n + 1 := Nat.lt_succ_of_lt hj
      simp [hi, hi', hj, hj']
    · by_cases hj' : j < n + 1 <;> simp [hi, hi', hj, hj']
  · by_cases hi' : i < n + 1 <;> simp [hi, hi']

/-- Ascending union property $\mathrm{M}_\infty(R) = \bigcup_{n \ge 1} \mathrm{M}_n(R)$: every
finitary matrix in `Matrix.FinSuppMatrix ℕ R` lies in the image of `embedFinSuppMatrix n` for
some $n \ge 1$. -/
theorem exists_embedFinSuppMatrix (M : Matrix.FinSuppMatrix ℕ R) :
    ∃ n ≥ 1, ∃ A : Matrix (Fin n) (Fin n) R, embedFinSuppMatrix n A = M := by
  classical
  let n : ℕ := (M.toFinsupp.support.image fun p ↦ max p.1 p.2).sup id + 1
  have hzero : ∀ i j, ¬ (i < n ∧ j < n) → M.entry i j = 0 := by
    intro i j hnot
    by_contra hne
    have hmem : max i j ∈ M.toFinsupp.support.image fun p ↦ max p.1 p.2 :=
      Finset.mem_image.mpr ⟨(i, j), Finsupp.mem_support_iff.mpr hne, rfl⟩
    have hle : max i j ≤ (M.toFinsupp.support.image fun p ↦ max p.1 p.2).sup id :=
      Finset.le_sup (f := id) hmem
    have hi : i < n := Nat.lt_succ_of_le (le_trans (le_max_left i j) hle)
    have hj : j < n := Nat.lt_succ_of_le (le_trans (le_max_right i j) hle)
    exact hnot ⟨hi, hj⟩
  refine ⟨n, Nat.succ_le_succ (Nat.zero_le _), Matrix.of fun i j ↦ M.entry i.val j.val, ?_⟩
  ext i j
  simp only [embedFinSuppMatrix_entry, Matrix.of_apply]
  by_cases hi : i < n
  · by_cases hj : j < n
    · simp [hi, hj]
    · simp [hi, hj, hzero i j (by simp [hj])]
  · simp [hi, hzero i j (by simp [hi])]

end

/-- The finitary matrix algebra $\mathrm{M}_\infty(R)$ (`Matrix.FinSuppMatrix ℕ R`) over any
nontrivial semiring $R$ has no two-sided multiplicative identity. -/
theorem not_exists_one_finSuppMatrix (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ ∃ I : Matrix.FinSuppMatrix ℕ R, ∀ A : Matrix.FinSuppMatrix ℕ R, I * A = A ∧ A * I = A := by
  rintro ⟨I, hI⟩
  have hmem : ∀ k : ℕ, k ∈ I.colSupport := by
    intro k
    have heq := congrArg (fun M : Matrix.FinSuppMatrix ℕ R ↦ M.entry k k)
      (hI (Matrix.FinSuppMatrix.single k k (1 : R))).1
    rw [Matrix.FinSuppMatrix.entry_mul, Matrix.FinSuppMatrix.entry_single_same] at heq
    by_contra hk
    have hsum0 : ∑ j ∈ I.colSupport, I.entry k j *
        (Matrix.FinSuppMatrix.single k k (1 : R)).entry j k = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      rw [Matrix.FinSuppMatrix.entry_single_of_ne (fun hp ↦ hjk (Prod.mk.inj hp).1.symm) (1 : R),
        mul_zero]
    rw [hsum0] at heq
    exact zero_ne_one heq
  have hsub : Finset.range (I.colSupport.card + 1) ⊆ I.colSupport := fun k _ ↦ hmem k
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  omega

end FinSuppMatrix

/-- Over any field $F$, for every polynomial $f \in F[X]$ with $\deg f > 1$ and $f(0) = 0$, the
evaluation map $\mathrm{eva}_{f, \mathrm{M}_\infty(F)}$ on the finitary matrix algebra
`Matrix.FinSuppMatrix ℕ F` is not injective. -/
theorem not_nonUnitalPolyEval_finSuppMatrix_injective {F : Type*} [Field F] {f : Polynomial F}
    (hf : 1 < f.natDegree) (hf0 : f.coeff 0 = 0) :
    ¬ Function.Injective
      (nonUnitalPolyEval f : Matrix.FinSuppMatrix ℕ F → Matrix.FinSuppMatrix ℕ F) := by
  intro hinj
  let n : ℕ := max 2 f.natDegree
  have hn : 2 ≤ n := le_max_left 2 f.natDegree
  have hfn : f.natDegree ≤ n := le_max_right 2 f.natDegree
  have hinj_n :
      Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
    intro A B hAB
    apply embedFinSuppMatrix_injective n
    apply hinj
    rw [← nonUnitalPolyEval_nonUnitalAlgHom, ← nonUnitalPolyEval_nonUnitalAlgHom,
      nonUnitalPolyEval_eq_polyEval hf0, nonUnitalPolyEval_eq_polyEval hf0, hAB]
  exact not_polyEval_matrix_injective_of_natDegree_le hf hn hfn hinj_n

/-! ### Vectorization $\varphi, \theta$ and the associated map $\overline{f}$ -/

/-- Row-major index bound $i n + j < n^2$ for $i, j \in \{0, \dots, n - 1\}$. -/
lemma rowMajor_lt {n : ℕ} (i j : Fin n) : i.val * n + j.val < n ^ 2 := by
  calc
    i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt (i.val * n)
    _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
    _ ≤ n * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    _ = n ^ 2 := (sq n).symm

private lemma pos_of_fin_sq {n : ℕ} (k : Fin (n ^ 2)) : 0 < n :=
  Nat.pos_of_ne_zero fun hn0 ↦ by
    subst hn0
    exact Fin.elim0 k

/-- Row-major linear isomorphism $\varphi : \mathrm{M}_n(F) \simeq_F F^{n^2}$ flattening an
$n \times n$ matrix row-by-row. -/
def matrixToVec (F : Type*) [Semiring F] (n : ℕ) :
    Matrix (Fin n) (Fin n) F ≃ₗ[F] (Fin (n ^ 2) → F) where
  toFun A k := A ⟨k.val / n, Nat.div_lt_of_lt_mul (by simpa [sq] using k.isLt)⟩
    ⟨k.val % n, Nat.mod_lt k.val (pos_of_fin_sq k)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := Matrix.of fun i j ↦ v ⟨i.val * n + j.val, rowMajor_lt i j⟩
  left_inv A := by
    ext i j
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    have hdiv : (i.val * n + j.val) / n = i.val := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * n + j.val) % n = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp only [Matrix.of_apply]
    congr
  right_inv v := by
    ext k
    have hn : 0 < n := pos_of_fin_sq k
    simp only [Matrix.of_apply]
    congr 1
    ext
    dsimp only
    rw [mul_comm, Nat.div_add_mod]

/-- Inverse row-major linear isomorphism $\theta = \varphi^{-1} : F^{n^2} \simeq_F \mathrm{M}_n(F)$
arranging a vector of length $n^2$ into an $n \times n$ matrix with $(i, j)$ entry $a_{i n + j}$. -/
def vecToMatrix (F : Type*) [Semiring F] (n : ℕ) :
    (Fin (n ^ 2) → F) ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
  (matrixToVec F n).symm

@[simp, grind =]
lemma vecToMatrix_apply (F : Type*) [Semiring F] (n : ℕ) (a : Fin (n ^ 2) → F) (i j : Fin n) :
    vecToMatrix F n a i j = a ⟨i.val * n + j.val, rowMajor_lt i j⟩ := by
  rfl

@[simp, grind =]
lemma vecToMatrix_symm_eq_matrixToVec (F : Type*) [Semiring F] (n : ℕ) :
    (vecToMatrix F n).symm = matrixToVec F n := by
  rfl

/-- For any field $F$ and $n \ge 2$, there is no unital ring homomorphism
$\mathrm{M}_n(F) \to F$, because every nilpotent matrix unit $E_{i, j}$ ($i \ne j$) maps to $0$
and hence $1 = \sum_{i} E_{i, i}$ maps to $0$. -/
theorem not_exists_ringHom_matrix_field {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty (Matrix (Fin n) (Fin n) F →+* F) := by
  refine ⟨fun φ ↦ ?_⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01_ne : i0 ≠ i1 := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hdiag : ∀ i : Fin n, φ (Matrix.single i i (1 : F)) = 0 := by
    intro i
    have hstep : ∀ j : Fin n, i ≠ j → φ (Matrix.single i i (1 : F)) = 0 := by
      intro j hij
      have hsq : Matrix.single i j (1 : F) * Matrix.single i j (1 : F) = 0 :=
        Matrix.single_mul_single_of_ne (1 : F) i j i hij.symm 1
      have hφ_nil : φ (Matrix.single i j (1 : F)) = 0 := by
        apply mul_self_eq_zero.mp
        rw [← map_mul, hsq, map_zero]
      have hfac : Matrix.single i j (1 : F) * Matrix.single j i (1 : F) =
          Matrix.single i i (1 : F) := by
        rw [Matrix.single_mul_single_same, mul_one]
      rw [← hfac, map_mul, hφ_nil, zero_mul]
    by_cases hi0 : i = i0
    · exact hstep i1 (hi0 ▸ h01_ne)
    · exact hstep i0 hi0
  have h1 : (1 : Matrix (Fin n) (Fin n) F) = ∑ i : Fin n, Matrix.single i i (1 : F) := by
    ext r c
    simp only [Matrix.one_apply, Matrix.sum_apply, Matrix.single_apply]
    by_cases hrc : r = c
    · subst hrc
      simp [eq_comm]
    · simp [hrc, Finset.sum_eq_zero]
  have h0 : (1 : F) = 0 := by
    calc
      (1 : F) = φ 1 := (map_one φ).symm
      _ = φ (∑ i : Fin n, Matrix.single i i (1 : F)) := by rw [h1]
      _ = ∑ i : Fin n, φ (Matrix.single i i (1 : F)) := map_sum φ _ _
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ hdiag i
  exact one_ne_zero h0

/-- For any field $F$ and $n \ge 2$, the row-major flattening map
$\varphi : \mathrm{M}_n(F) \to F^{n^2}$ is not multiplicative. -/
theorem matrixToVec_not_mul_preserving {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) F,
      matrixToVec F n (A * B) ≠ matrixToVec F n A * matrixToVec F n B := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01_ne : i0 ≠ i1 := fun h ↦ by
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  refine ⟨Matrix.single i0 i1 (1 : F), Matrix.single i1 i0 (1 : F), fun hmul ↦ ?_⟩
  let k0 : Fin (n ^ 2) := ⟨0, by nlinarith⟩
  have hk0 := congrArg (fun v : Fin (n ^ 2) → F ↦ v k0) hmul
  have hAB : Matrix.single i0 i1 (1 : F) * Matrix.single i1 i0 (1 : F) =
      Matrix.single i0 i0 (1 : F) := by
    rw [Matrix.single_mul_single_same, mul_one]
  have hk0_div : (⟨k0.val / n, Nat.div_lt_of_lt_mul (by simpa [sq] using k0.isLt)⟩ : Fin n) =
      i0 := Fin.ext (Nat.zero_div n)
  have hk0_mod : (⟨k0.val % n, Nat.mod_lt k0.val (pos_of_fin_sq k0)⟩ : Fin n) = i0 :=
    Fin.ext (Nat.zero_mod n)
  have hL : matrixToVec F n (Matrix.single i0 i1 (1 : F) * Matrix.single i1 i0 (1 : F)) k0 =
      (1 : F) := by
    rw [hAB]
    change Matrix.single i0 i0 (1 : F)
      ⟨k0.val / n, Nat.div_lt_of_lt_mul (by simpa [sq] using k0.isLt)⟩
      ⟨k0.val % n, Nat.mod_lt k0.val (pos_of_fin_sq k0)⟩ = 1
    rw [hk0_div, hk0_mod, Matrix.single_apply_same]
  have hR : (matrixToVec F n (Matrix.single i0 i1 (1 : F)) *
      matrixToVec F n (Matrix.single i1 i0 (1 : F))) k0 = (0 : F) := by
    change Matrix.single i0 i1 (1 : F)
        ⟨k0.val / n, Nat.div_lt_of_lt_mul (by simpa [sq] using k0.isLt)⟩
        ⟨k0.val % n, Nat.mod_lt k0.val (pos_of_fin_sq k0)⟩ *
      matrixToVec F n (Matrix.single i1 i0 (1 : F)) k0 = 0
    have h0 : Matrix.single i0 i1 (1 : F) i0 i0 = 0 := by
      rw [Matrix.single_apply]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.2 h01_ne.symm
    rw [hk0_div, hk0_mod, h0, zero_mul]
  rw [hL, hR] at hk0
  exact one_ne_zero hk0

/-- The polynomial map $\overline{f} = \varphi \circ \mathrm{eva}_{f, \mathrm{M}_n(F)} \circ \theta
: F^{n^2} \to F^{n^2}$ associated with $f \in F[X]$. -/
noncomputable def associatedMap {F : Type*} [CommSemiring F] (f : Polynomial F) (n : ℕ) :
    (Fin (n ^ 2) → F) → (Fin (n ^ 2) → F) :=
  fun v ↦ matrixToVec F n (polyEval f (vecToMatrix F n v))

lemma associatedMap_def {F : Type*} [CommSemiring F] (f : Polynomial F) (n : ℕ) :
    associatedMap f n = fun v ↦ matrixToVec F n (polyEval f (vecToMatrix F n v)) := by
  rfl

@[simp, grind =]
lemma associatedMap_apply {F : Type*} [CommSemiring F] (f : Polynomial F) (n : ℕ)
    (v : Fin (n ^ 2) → F) :
    associatedMap f n v = matrixToVec F n (polyEval f (vecToMatrix F n v)) := by
  rfl

/-- Injectivity of $\overline{f} : F^{n^2} \to F^{n^2}$ is equivalent to injectivity of
$\mathrm{eva}_{f, \mathrm{M}_n(F)}$. -/
@[simp, grind =]
theorem associatedMap_injective_iff {F : Type*} [CommSemiring F] (f : Polynomial F) (n : ℕ) :
    Function.Injective (associatedMap f n) ↔
      Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun hinj A B hAB ↦ ?_, fun hinj u v huv ↦ ?_⟩
  · apply (matrixToVec F n).injective
    apply hinj
    rw [associatedMap_apply, associatedMap_apply]
    have hA : vecToMatrix F n (matrixToVec F n A) = A := (matrixToVec F n).symm_apply_apply A
    have hB : vecToMatrix F n (matrixToVec F n B) = B := (matrixToVec F n).symm_apply_apply B
    rw [hA, hB, hAB]
  · apply (vecToMatrix F n).injective
    exact hinj ((matrixToVec F n).injective huv)

private lemma natDegree_eq_one_of_associatedMap_injective_aux {F : Type*} [Field F]
    {f : Polynomial F} {n : ℕ} (hn : 2 ≤ n)
    (hnot : 1 < f.natDegree →
      ¬ Function.Injective (polyEval f : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F))
    (hinj : Function.Injective (associatedMap f n)) : f.natDegree = 1 := by
  have hmat := (associatedMap_injective_iff f n).mp hinj
  have _ : Nontrivial (Matrix (Fin n) (Fin n) F) := matrix_nontrivial (by omega)
  have hpos : 0 < f.natDegree := natDegree_pos_of_polyEval_injective hmat
  by_contra hne1
  exact hnot (by omega) hmat

/-- Over any field $F$, if $n \ge 2$, $\deg f \le n$, and the associated map
$\overline{f} : F^{n^2} \to F^{n^2}$ is injective, then $\deg f = 1$. -/
theorem natDegree_eq_one_of_associatedMap_injective_of_ge {F : Type*} [Field F]
    {f : Polynomial F} {n : ℕ} (hn : 2 ≤ n) (hfn : f.natDegree ≤ n)
    (hinj : Function.Injective (associatedMap f n)) : f.natDegree = 1 :=
  natDegree_eq_one_of_associatedMap_injective_aux hn
    (fun hf ↦ not_polyEval_matrix_injective_of_natDegree_le hf hn hfn) hinj

/-- Over any field $F$ and for any polynomial $f \in F[X]$, there exists $N_0 \ge 2$ such that
for every $n \ge N_0$, injectivity of $\overline{f} : F^{n^2} \to F^{n^2}$ forces $\deg f = 1$. -/
theorem eventually_natDegree_eq_one_of_associatedMap_injective {F : Type*} [Field F]
    (f : Polynomial F) :
    ∃ N₀ ≥ 2, ∀ n ≥ N₀, Function.Injective (associatedMap f n) → f.natDegree = 1 :=
  ⟨max 2 f.natDegree, le_max_left 2 f.natDegree, fun _ hn hinj ↦
    natDegree_eq_one_of_associatedMap_injective_of_ge
      (le_trans (le_max_left 2 f.natDegree) hn)
      (le_trans (le_max_right 2 f.natDegree) hn) hinj⟩

/-- Over any algebraically closed field $F$ (in arbitrary characteristic), if $n \ge 2$ and
$\overline{f} : F^{n^2} \to F^{n^2}$ is injective, then $\deg f = 1$. -/
theorem natDegree_eq_one_of_associatedMap_injective_of_isAlgClosed {F : Type*} [Field F]
    [IsAlgClosed F] {f : Polynomial F} {n : ℕ} (hn : 2 ≤ n)
    (hinj : Function.Injective (associatedMap f n)) : f.natDegree = 1 :=
  natDegree_eq_one_of_associatedMap_injective_aux hn
    (fun hf ↦ not_polyEval_matrix_injective_of_isAlgClosed hf hn) hinj

/-- Over any real closed field $F$, if $n \ge 2$ and $\overline{f} : F^{n^2} \to F^{n^2}$ is
injective, then $\deg f = 1$. -/
theorem natDegree_eq_one_of_associatedMap_injective_of_isRealClosed {F : Type*} [Field F]
    [IsRealClosed F] {f : Polynomial F} {n : ℕ} (hn : 2 ≤ n)
    (hinj : Function.Injective (associatedMap f n)) : f.natDegree = 1 :=
  natDegree_eq_one_of_associatedMap_injective_aux hn
    (fun hf ↦ not_polyEval_matrix_injective_of_isRealClosed hf hn) hinj

end Papers.arxiv_2508_17570

end
