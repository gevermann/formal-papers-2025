module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Leonardo De Novellis,
   "Identifying Kronecker product factorizations", arXiv:2510.25292,
   https://arxiv.org/abs/2510.25292, DOI: https://doi.org/10.1016/j.laa.2026.07.016. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25292.AlgorithmAndCombining
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Constructive Factor Recovery, Decomposition Multigraph, and Worked Examples

Formalizes the constructive factor-recovery procedure (`Article.tex:801-813`), the directed
decomposition multigraph `DecompVertex`/`DecompArrow` (`\label{se: decomposition_graph}`,
`Article.tex:815-865`), and the concrete worked examples from
`Article.tex` (`arXiv:2510.25292`) under standard Lean axioms.

## Main declarations

* **Factor recovery (`Article.tex:801-813`)**: `recoverRightFactor`, `recoverRightFactor_eq`,
  `recoverLeftFactor`, `recoverLeftFactor_eq`, `recoverBranchFactors`,
  `recoverBranchFactors_isFactorization`, and `not_hasPairFactorization_of_rectangle`.
* **Decomposition multigraph (`Article.tex:815-831`)**: `DecompVertex`, `DecompGraph`,
  `DecompArrow`, `instQuiverDecompVertex`, `arrowWeight`, `branchPath`,
  `decompGraph_branch_length_and_product`, `IsIsolatedVertex`, `decompGraph_isolated_vertex_iff`,
  `primeFactorizationEquivBranch`, `decompGraph_branches_card_eq_primeFactorizations`,
  `erratum_zero_matrix_decompGraph`.
* **Worked examples (`Article.tex:255-348, 623-645, 719-800, 833-865`)**: `exMaxMat12`,
  `exNonMaxMat12`, `exMaxMat24Branches`, `exSixBySixMaximal`, and `exMat36`.

## Source correspondence & errata

Formalizes `Article.tex` (`arXiv:2510.25292`), L255–348,
L623–645, and L719–865. `Article.tex:827-828` omits `A ≠ 0` (witnessed by
`erratum_zero_matrix_decompGraph`); `decompGraph_isolated_iff_prime_pair` and
`decompGraph_branches_card_eq_primeFactorizations` prove the repaired claims under `A ≠ 0`.
-/

public section

namespace Papers.arxiv_2510_25292

open Matrix PaperLib.Matrix

section FactorRecovery

private theorem bool_mul_eq_one_iff' {a b : BoolSemifield} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases BoolSemifield.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl <;> decide

theorem exists_eq_one_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hA : A ≠ 0) : ∃ p : Fin n × Fin n, A p.1 p.2 = 1 := by
  by_contra h; push Not at h
  exact hA (Matrix.ext fun i j ↦ BoolSemifield.ne_one_iff_eq_zero.mp (h (i, j)))

private theorem divNat_finProdFinEquiv' {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))

private theorem modNat_finProdFinEquiv' {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

private theorem leftIndices_dvd_and_pair' {n x : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hx : x ∈ leftIndices A) :
    x ∣ n ∧ 1 < x ∧ x < n ∧ HasPairFactorization A x (n / x) := by
  rcases mem_leftIndices_iff.mp hx with ⟨r, hr⟩
  rcases mem_factorPairs_iff.mp hr with ⟨hcp, hfac⟩
  rcases mem_compatiblePairs_iff.mp hcp with ⟨hmul, h1, h2⟩
  exact ⟨⟨r, hmul.symm⟩, h1, hmul ▸ lt_mul_of_one_lt_right (by omega) h2,
    (show n / x = r by rw [← hmul]; exact Nat.mul_div_right r (by omega)) ▸ hfac⟩

/-- Four-entry rectangle obstruction for `HasPairFactorization A n₁ n₂`: if `A r₁ c₁ = 1` and
`A r₂ c₂ = 1`, then the cross entry at row `(r₁ / n₂) * n₂ + r₂ % n₂` and column
`(c₁ / n₂) * n₂ + c₂ % n₂` must also equal `1`. -/
theorem not_hasPairFactorization_of_rectangle {n n₁ n₂ : ℕ} (hn : n₁ * n₂ = n)
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (r₁ c₁ r₂ c₂ r_c c_c : Fin n)
    (hrc : (r_c : ℕ) = (r₁ : ℕ) / n₂ * n₂ + (r₂ : ℕ) % n₂)
    (hcc : (c_c : ℕ) = (c₁ : ℕ) / n₂ * n₂ + (c₂ : ℕ) % n₂)
    (h1 : A r₁ c₁ = 1) (h2 : A r₂ c₂ = 1) (h0 : A r_c c_c = 0) :
    ¬ HasPairFactorization A n₁ n₂ := by
  rw [hasPairFactorization_def]; rintro ⟨h', A₁, A₂, hA⟩
  rw [Subsingleton.elim h' hn] at hA; rw [hA] at h1 h2 h0
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerReindex_apply] at h1 h2 h0
  have ha1 := (bool_mul_eq_one_iff'.mp h1).1
  have hb2 := (bool_mul_eq_one_iff'.mp h2).2
  have hrc_eq : ((finCongr hn).symm r_c) =
      finProdFinEquiv (((finCongr hn).symm r₁).divNat, ((finCongr hn).symm r₂).modNat) := by
    apply Fin.ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat]
    change (r_c : ℕ) = (r₂ : ℕ) % n₂ + n₂ * ((r₁ : ℕ) / n₂); rw [hrc, Nat.mul_comm, Nat.add_comm]
  have hcc_eq : ((finCongr hn).symm c_c) =
      finProdFinEquiv (((finCongr hn).symm c₁).divNat, ((finCongr hn).symm c₂).modNat) := by
    apply Fin.ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat]
    change (c_c : ℕ) = (c₂ : ℕ) % n₂ + n₂ * ((c₁ : ℕ) / n₂); rw [hcc, Nat.mul_comm, Nat.add_comm]
  rw [hrc_eq, hcc_eq, divNat_finProdFinEquiv', divNat_finProdFinEquiv',
    modNat_finProdFinEquiv', modNat_finProdFinEquiv'] at h0
  change _ * _ = 0 at h0; rw [ha1, hb2, mul_one] at h0; exact one_ne_zero h0

/-- Recover the right Kronecker factor of size `n₂ × n₂` by slicing the `(i₀, j₀)` block of
size `n₂ × n₂` from `A` (`Article.tex:808-813`). -/
def recoverRightFactor {n n₁ n₂ : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (h : n₁ * n₂ = n) (i₀ j₀ : Fin n₁) : Matrix (Fin n₂) (Fin n₂) α :=
  Matrix.of fun i₂ j₂ ↦
    A (finCongr h (finProdFinEquiv (i₀, i₂))) (finCongr h (finProdFinEquiv (j₀, j₂)))

theorem recoverRightFactor_def {n n₁ n₂ : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (h : n₁ * n₂ = n) (i₀ j₀ : Fin n₁) :
    recoverRightFactor A h i₀ j₀ =
      Matrix.of fun i₂ j₂ ↦
        A (finCongr h (finProdFinEquiv (i₀, i₂))) (finCongr h (finProdFinEquiv (j₀, j₂))) := by
  rfl

@[simp, grind =]
theorem recoverRightFactor_apply {n n₁ n₂ : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (h : n₁ * n₂ = n) (i₀ j₀ : Fin n₁) (i₂ j₂ : Fin n₂) :
    recoverRightFactor A h i₀ j₀ i₂ j₂ =
      A (finCongr h (finProdFinEquiv (i₀, i₂))) (finCongr h (finProdFinEquiv (j₀, j₂))) := by
  rfl

/-- Correctness of `recoverRightFactor`: if `A = A₁ ⊗ A₂` (up to `finCongr h`) and
`A₁ i₀ j₀ = 1`, slicing block `(i₀, j₀)` recovers `A₂` (`Article.tex:810-812`). -/
theorem recoverRightFactor_eq {n n₁ n₂ : ℕ} {α : Type*} [MulOneClass α]
    {A : Matrix (Fin n) (Fin n) α} {h : n₁ * n₂ = n}
    {A₁ : Matrix (Fin n₁) (Fin n₁) α} {A₂ : Matrix (Fin n₂) (Fin n₂) α}
    (eqA : A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂))
    {i₀ j₀ : Fin n₁} (h1 : A₁ i₀ j₀ = 1) : recoverRightFactor A h i₀ j₀ = A₂ := by
  ext i₂ j₂
  rw [recoverRightFactor_apply, eqA, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerReindex_apply_finProdFinEquiv, h1,
    one_mul]

/-- Recover the left Kronecker factor of size `n₁ × n₁` by slicing entry `(i₀, j₀)` from every
`n₂ × n₂` block of `A` (`Article.tex:810-813`). -/
def recoverLeftFactor {n n₁ n₂ : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (h : n₁ * n₂ = n) (i₀ j₀ : Fin n₂) : Matrix (Fin n₁) (Fin n₁) α :=
  Matrix.of fun i₁ j₁ ↦
    A (finCongr h (finProdFinEquiv (i₁, i₀))) (finCongr h (finProdFinEquiv (j₁, j₀)))

theorem recoverLeftFactor_def {n n₁ n₂ : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (h : n₁ * n₂ = n) (i₀ j₀ : Fin n₂) :
    recoverLeftFactor A h i₀ j₀ =
      Matrix.of fun i₁ j₁ ↦
        A (finCongr h (finProdFinEquiv (i₁, i₀))) (finCongr h (finProdFinEquiv (j₁, j₀))) := by
  rfl

@[simp, grind =]
theorem recoverLeftFactor_apply {n n₁ n₂ : ℕ} {α : Type*} (A : Matrix (Fin n) (Fin n) α)
    (h : n₁ * n₂ = n) (i₀ j₀ : Fin n₂) (i₁ j₁ : Fin n₁) :
    recoverLeftFactor A h i₀ j₀ i₁ j₁ =
      A (finCongr h (finProdFinEquiv (i₁, i₀))) (finCongr h (finProdFinEquiv (j₁, j₀))) := by
  rfl

/-- Correctness of `recoverLeftFactor`: if `A = A₁ ⊗ A₂` (up to `finCongr h`) and
`A₂ i₀ j₀ = 1`, slicing entry `(i₀, j₀)` across every `n₂ × n₂` block recovers `A₁`
(`Article.tex:811-813`). -/
theorem recoverLeftFactor_eq {n n₁ n₂ : ℕ} {α : Type*} [MulOneClass α]
    {A : Matrix (Fin n) (Fin n) α} {h : n₁ * n₂ = n}
    {A₁ : Matrix (Fin n₁) (Fin n₁) α} {A₂ : Matrix (Fin n₂) (Fin n₂) α}
    (eqA : A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex A₁ A₂))
    {i₀ j₀ : Fin n₂} (h2 : A₂ i₀ j₀ = 1) : recoverLeftFactor A h i₀ j₀ = A₁ := by
  ext i₁ j₁
  rw [recoverLeftFactor_apply, eqA, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerReindex_apply_finProdFinEquiv, h2,
    mul_one]

/-- Constructive left factor extracted from `A` at divisor `d ∣ n` via `recoverLeftFactor`
using nonzero entry `(I₀, J₀)` of `A`. -/
def recoverLeftAt {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) (I₀ J₀ : Fin n)
    (d : ℕ) : Matrix (Fin d) (Fin d) BoolSemifield :=
  if hd : d ∣ n then
    let h : d * (n / d) = n := Nat.mul_div_cancel' hd
    recoverLeftFactor A h ((finCongr h).symm I₀).modNat ((finCongr h).symm J₀).modNat
  else 0

/-- Constructive right factor extracted from `A` at divisor `d ∣ n` via `recoverRightFactor`
using nonzero entry `(I₀, J₀)` of `A`. -/
def recoverRightAt {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) (I₀ J₀ : Fin n)
    (d : ℕ) : Matrix (Fin (n / d)) (Fin (n / d)) BoolSemifield :=
  if hd : d ∣ n then
    let h : d * (n / d) = n := Nat.mul_div_cancel' hd
    recoverRightFactor A h ((finCongr h).symm I₀).divNat ((finCongr h).symm J₀).divNat
  else 0

/-- Inductive tail recovery of factors `P₁, ..., P_q, R` along the remaining left indices of a
branch starting after `prev`, using `recoverRightFactor` on consecutive left factors
(`Article.tex:804-812`). -/
def recoverBranchTail {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield) (I₀ J₀ : Fin n)
    (prev : ℕ) : List ℕ → List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)
  | [] => [⟨n / prev, recoverRightAt A I₀ J₀ prev⟩]
  | nxt :: rest =>
      let P : Matrix (Fin (nxt / prev)) (Fin (nxt / prev)) BoolSemifield :=
        if hpn : prev ∣ nxt then
          if hpd : prev ∣ n then
            let h_step : prev * (nxt / prev) = nxt := Nat.mul_div_cancel' hpn
            let h_prev : prev * (n / prev) = n := Nat.mul_div_cancel' hpd
            recoverRightFactor (recoverLeftAt A I₀ J₀ nxt) h_step
              ((finCongr h_prev).symm I₀).divNat ((finCongr h_prev).symm J₀).divNat
          else 0
        else 0
      ⟨nxt / prev, P⟩ :: recoverBranchTail A I₀ J₀ nxt rest

@[simp]
theorem recoverBranchTail_nil {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (I₀ J₀ : Fin n) (prev : ℕ) :
    recoverBranchTail A I₀ J₀ prev [] = [⟨n / prev, recoverRightAt A I₀ J₀ prev⟩] := by rfl

@[simp]
theorem recoverBranchTail_cons {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (I₀ J₀ : Fin n) (prev nxt : ℕ) (rest : List ℕ) :
    recoverBranchTail A I₀ J₀ prev (nxt :: rest) =
      ⟨nxt / prev,
        if hpn : prev ∣ nxt then
          if hpd : prev ∣ n then
            let h_step : prev * (nxt / prev) = nxt := Nat.mul_div_cancel' hpn
            let h_prev : prev * (n / prev) = n := Nat.mul_div_cancel' hpd
            recoverRightFactor (recoverLeftAt A I₀ J₀ nxt) h_step
              ((finCongr h_prev).symm I₀).divNat ((finCongr h_prev).symm J₀).divNat
          else 0
        else 0⟩ :: recoverBranchTail A I₀ J₀ nxt rest := by rfl

/-- Constructive recovery of the prime factor matrices `(L, P₁, ..., P_q, R)` along a branch `b`
of a nonzero matrix `A` (`Article.tex:802-813`). -/
noncomputable def recoverBranchFactors {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (hA : A ≠ 0) : List ℕ → List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield)
  | [] => []
  | l₀ :: rest =>
      let p : Fin n × Fin n := Classical.choose (exists_eq_one_entry hA)
      ⟨l₀, recoverLeftAt A p.1 p.2 l₀⟩ :: recoverBranchTail A p.1 p.2 l₀ rest

@[simp]
theorem recoverBranchFactors_nil {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (hA : A ≠ 0) : recoverBranchFactors A hA [] = [] := by rfl

theorem recoverBranchFactors_cons {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (hA : A ≠ 0) (l₀ : ℕ) (rest : List ℕ) :
    recoverBranchFactors A hA (l₀ :: rest) =
      let p : Fin n × Fin n := Classical.choose (exists_eq_one_entry hA)
      ⟨l₀, recoverLeftAt A p.1 p.2 l₀⟩ :: recoverBranchTail A p.1 p.2 l₀ rest := by rfl

private theorem reindex_kronecker_right' {α : Type*} [Mul α] {m k₁ k₂ n : ℕ}
    (hk : k₁ = k₂) (hm : m * k₂ = n) (hm' : m * k₁ = n)
    (B : Matrix (Fin m) (Fin m) α) (R : Matrix (Fin k₁) (Fin k₁) α) :
    Matrix.reindex (finCongr hm) (finCongr hm)
        (kroneckerReindex B (Matrix.reindex (finCongr hk) (finCongr hk) R)) =
      Matrix.reindex (finCongr hm') (finCongr hm') (kroneckerReindex B R) := by
  subst hk; rw [reindex_finCongr_rfl]

private theorem recover_pair_at_eq {n d : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    {I₀ J₀ : Fin n} (hIJ : A I₀ J₀ = 1) (hd : d ∈ leftIndices A) :
    let hdvd := (leftIndices_dvd_and_pair' hd).1
    let h : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    A = Matrix.reindex (finCongr h) (finCongr h)
      (kroneckerReindex (recoverLeftAt A I₀ J₀ d) (recoverRightAt A I₀ J₀ d)) ∧
      recoverLeftAt A I₀ J₀ d ((finCongr h).symm I₀).divNat
        ((finCongr h).symm J₀).divNat = 1 ∧
      recoverRightAt A I₀ J₀ d ((finCongr h).symm I₀).modNat
        ((finCongr h).symm J₀).modNat = 1 := by
  intro hdvd h
  obtain ⟨_, _, _, hpair⟩ := leftIndices_dvd_and_pair' hd
  rcases (hasPairFactorization_def A d (n / d)).mp hpair with ⟨h', A₁, A₂, eqA⟩
  rw [Subsingleton.elim h' h] at eqA
  have hentry := congrArg (fun M : Matrix (Fin n) (Fin n) BoolSemifield ↦ M I₀ J₀) eqA
  rw [hIJ, Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerReindex_apply] at hentry
  obtain ⟨h1, h2⟩ := bool_mul_eq_one_iff'.mp hentry.symm
  have hL : recoverLeftAt A I₀ J₀ d = A₁ := by
    simp only [recoverLeftAt, hdvd, ↓reduceDIte]; exact recoverLeftFactor_eq eqA h2
  have hR : recoverRightAt A I₀ J₀ d = A₂ := by
    simp only [recoverRightAt, hdvd, ↓reduceDIte]; exact recoverRightFactor_eq eqA h1
  rw [hL, hR]; exact ⟨eqA, h1, h2⟩

private theorem recover_step_split {n c x : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hA : A ≠ 0) {I₀ J₀ : Fin n} (hIJ : A I₀ J₀ = 1)
    (hc : c ∈ leftIndices A) (hx : x ∈ leftIndices A) (hcx : c ∣ x) :
    let hc_dvd := (leftIndices_dvd_and_pair' hc).1
    let hx_dvd := (leftIndices_dvd_and_pair' hx).1
    let hc_mul : c * (n / c) = n := Nat.mul_div_cancel' hc_dvd
    let hx_mul : x * (n / x) = n := Nat.mul_div_cancel' hx_dvd
    let hstep : c * (x / c) = x := Nat.mul_div_cancel' hcx
    let htail : (x / c) * (n / x) = n / c := by
      have hc0 : 0 < c := by have := (leftIndices_dvd_and_pair' hc).2.1; omega
      exact Nat.mul_left_cancel hc0 (by rw [← mul_assoc, hstep, hx_mul, hc_mul])
    let P := recoverRightFactor (recoverLeftAt A I₀ J₀ x) hstep
      ((finCongr hc_mul).symm I₀).divNat ((finCongr hc_mul).symm J₀).divNat
    recoverLeftAt A I₀ J₀ x =
      Matrix.reindex (finCongr hstep) (finCongr hstep)
        (kroneckerReindex (recoverLeftAt A I₀ J₀ c) P) ∧
      recoverRightAt A I₀ J₀ c =
        Matrix.reindex (finCongr htail) (finCongr htail)
          (kroneckerReindex P (recoverRightAt A I₀ J₀ x)) := by
  intro hc_dvd hx_dvd hc_mul hx_mul hstep htail P
  obtain ⟨eqAc, hLc1, _⟩ := recover_pair_at_eq hIJ hc
  obtain ⟨eqAx, _, hRx1⟩ := recover_pair_at_eq hIJ hx
  have hidx (a : Fin c) (b : Fin (x / c)) (d : Fin (n / x)) :
      (finCongr hc_mul).symm (finCongr hx_mul
        (finProdFinEquiv (finCongr hstep (finProdFinEquiv (a, b)), d))) =
        finProdFinEquiv (a, finCongr htail (finProdFinEquiv (b, d))) := by
    apply Fin.ext; dsimp [finProdFinEquiv]; have : x / c * (n / x) = n / c := htail; nlinarith
  have hL : recoverLeftAt A I₀ J₀ x =
      Matrix.reindex (finCongr hstep) (finCongr hstep)
        (kroneckerReindex (recoverLeftAt A I₀ J₀ c) P) := by
    apply Matrix.ext; intro r c'
    rcases finProdFinEquiv.surjective ((finCongr hstep).symm r) with ⟨⟨i₁, i₂⟩, hi⟩
    rcases finProdFinEquiv.surjective ((finCongr hstep).symm c') with ⟨⟨j₁, j₂⟩, hj⟩
    have hr : r = finCongr hstep (finProdFinEquiv (i₁, i₂)) :=
      (finCongr hstep).symm.injective (by simpa using hi.symm)
    have hc'' : c' = finCongr hstep (finProdFinEquiv (j₁, j₂)) :=
      (finCongr hstep).symm.injective (by simpa using hj.symm)
    dsimp only [P]
    rw [hr, hc'', Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, kroneckerReindex_apply_finProdFinEquiv, recoverRightFactor_apply]
    have hpt1 := congrArg (fun M : Matrix (Fin n) (Fin n) BoolSemifield ↦
      M (finCongr hx_mul (finProdFinEquiv (finCongr hstep (finProdFinEquiv (i₁, i₂)),
          ((finCongr hx_mul).symm I₀).modNat)))
        (finCongr hx_mul (finProdFinEquiv (finCongr hstep (finProdFinEquiv (j₁, j₂)),
          ((finCongr hx_mul).symm J₀).modNat))))
      (eqAx.symm.trans eqAc)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hidx,
      kroneckerReindex_apply_finProdFinEquiv] at hpt1
    rw [hRx1, mul_one] at hpt1
    have hpt2 := congrArg (fun M : Matrix (Fin n) (Fin n) BoolSemifield ↦
      M (finCongr hx_mul (finProdFinEquiv (finCongr hstep (finProdFinEquiv
          (((finCongr hc_mul).symm I₀).divNat, i₂)), ((finCongr hx_mul).symm I₀).modNat)))
        (finCongr hx_mul (finProdFinEquiv (finCongr hstep (finProdFinEquiv
          (((finCongr hc_mul).symm J₀).divNat, j₂)), ((finCongr hx_mul).symm J₀).modNat))))
      (eqAx.symm.trans eqAc)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hidx,
      kroneckerReindex_apply_finProdFinEquiv] at hpt2
    rw [hRx1, hLc1, mul_one, one_mul] at hpt2; exact hpt2 ▸ hpt1
  have eqAx' : A = Matrix.reindex (finCongr hc_mul) (finCongr hc_mul)
      (kroneckerReindex (recoverLeftAt A I₀ J₀ c)
        (Matrix.reindex (finCongr htail) (finCongr htail)
          (kroneckerReindex P (recoverRightAt A I₀ J₀ x)))) := by
    ext i j
    rcases finProdFinEquiv.surjective ((finCongr hc_mul).symm i) with ⟨⟨i₁, i₂₃⟩, hi⟩
    rcases finProdFinEquiv.surjective ((finCongr htail).symm i₂₃) with ⟨⟨i₂, i₃⟩, hi23⟩
    rcases finProdFinEquiv.surjective ((finCongr hc_mul).symm j) with ⟨⟨j₁, j₂₃⟩, hj⟩
    rcases finProdFinEquiv.surjective ((finCongr htail).symm j₂₃) with ⟨⟨j₂, j₃⟩, hj23⟩
    have hi23' : i₂₃ = finCongr htail (finProdFinEquiv (i₂, i₃)) :=
      (finCongr htail).symm.injective (by simpa using hi23.symm)
    have hj23' : j₂₃ = finCongr htail (finProdFinEquiv (j₂, j₃)) :=
      (finCongr htail).symm.injective (by simpa using hj23.symm)
    have hi' : i = finCongr hc_mul
        (finProdFinEquiv (i₁, finCongr htail (finProdFinEquiv (i₂, i₃)))) :=
      (finCongr hc_mul).symm.injective (by rw [Equiv.symm_apply_apply, ← hi, ← hi23'])
    have hj' : j = finCongr hc_mul
        (finProdFinEquiv (j₁, finCongr htail (finProdFinEquiv (j₂, j₃)))) :=
      (finCongr hc_mul).symm.injective (by rw [Equiv.symm_apply_apply, ← hj, ← hj23'])
    have hix : i = finCongr hx_mul
        (finProdFinEquiv (finCongr hstep (finProdFinEquiv (i₁, i₂)), i₃)) :=
      (finCongr hc_mul).symm.injective (by rw [hidx, hi', Equiv.symm_apply_apply])
    have hjx : j = finCongr hx_mul
        (finProdFinEquiv (finCongr hstep (finProdFinEquiv (j₁, j₂)), j₃)) :=
      (finCongr hc_mul).symm.injective (by rw [hidx, hj', Equiv.symm_apply_apply])
    conv_lhs => rw [hix, eqAx]
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    have hjx' : (finCongr hx_mul).symm j =
        finProdFinEquiv (finCongr hstep (finProdFinEquiv (j₁, j₂)), j₃) := by
      rw [hjx, Equiv.symm_apply_apply]
    rw [hjx', kroneckerReindex_apply_finProdFinEquiv, hL]
    conv_rhs => rw [hi', hj']
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      kroneckerReindex_apply_finProdFinEquiv, mul_assoc]
  exact ⟨hL, (hasPairFactorization_unique hc_mul hA eqAc eqAx').2⟩

private theorem recoverBranchTail_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) BoolSemifield}
    (hA : A ≠ 0) {I₀ J₀ : Fin n} (hIJ : A I₀ J₀ = 1)
    {cur : ℕ} {b : List ℕ} (hbs : IsBranchSuffix (leftIndices A) cur b) :
    (recoverBranchTail A I₀ J₀ cur b.tail).map Sigma.fst = sizesStep n cur b.tail ∧
      IsFactorization (recoverRightAt A I₀ J₀ cur) (recoverBranchTail A I₀ J₀ cur b.tail) := by
  induction hbs with
  | @single cur hcur _ =>
    simp only [List.tail_cons, recoverBranchTail_nil, List.map_singleton, sizesStep_nil, true_and]
    rw [isFactorization_def]
    exact ⟨Nat.mul_one (n / cur), (kronProd_singleton (recoverRightAt A I₀ J₀ cur)).symm⟩
  | @cons cur x bs hcur hx hbs' ih =>
    have hbe : bs = x :: bs.tail := by cases hbs' <;> rfl
    have hxm := mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1
    have hxL : x ∈ leftIndices A := hxm.1
    have hcx : cur ∣ x := hxm.2.1
    have hc_dvd : cur ∣ n := (leftIndices_dvd_and_pair' hcur).1
    obtain ⟨ih_map, ih_fac⟩ := ih
    rw [List.tail_cons, hbe, recoverBranchTail_cons, sizesStep_cons, List.map_cons]
    simp only [hcx, hc_dvd, ↓reduceDIte]
    refine ⟨congrArg ((x / cur) :: ·) ih_map, ?_⟩
    obtain ⟨_, hR_eq⟩ := recover_step_split hA hIJ hcur hxL hcx
    rw [hbe, List.tail_cons] at ih_fac
    rcases (isFactorization_def _ _).mp ih_fac with ⟨hdim_tail, eqTail⟩
    rw [isFactorization_def]
    have hdim : kronDim (⟨x / cur, recoverRightFactor (recoverLeftAt A I₀ J₀ x)
        (Nat.mul_div_cancel' hcx) ((finCongr (Nat.mul_div_cancel' hc_dvd)).symm I₀).divNat
        ((finCongr (Nat.mul_div_cancel' hc_dvd)).symm J₀).divNat⟩ ::
        recoverBranchTail A I₀ J₀ x bs.tail) = n / cur := by
      have hc0 : 0 < cur := by have := (leftIndices_dvd_and_pair' hcur).2.1; omega
      change (x / cur) * kronDim (recoverBranchTail A I₀ J₀ x bs.tail) = n / cur; rw [hdim_tail]
      exact Nat.mul_left_cancel hc0 (by
        rw [← mul_assoc, Nat.mul_div_cancel' hcx,
          Nat.mul_div_cancel' (leftIndices_dvd_and_pair' hxL).1, Nat.mul_div_cancel' hc_dvd])
    refine ⟨hdim, hR_eq.trans ?_⟩
    rw [eqTail, kronProd_cons]; exact reindex_kronecker_right' hdim_tail _ hdim _ (kronProd _)

/-- Correctness of `recoverBranchFactors` (`Article.tex:802-813`, `cor: primality_2`): for any
nonzero `A` and `b ∈ branchesOf (leftIndices A)`, the recovered factor list has dimensions
`sizesOfBranch n b`, multiplies to `A`, and is a prime factorization of `A`. -/
theorem recoverBranchFactors_isFactorization {n : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ≠ 0) {b : List ℕ}
    (hb : b ∈ branchesOf (leftIndices A)) :
    (recoverBranchFactors A hA b).map Sigma.fst = sizesOfBranch n b ∧
      IsFactorization A (recoverBranchFactors A hA b) ∧
      IsPrimeFactorization A (recoverBranchFactors A hA b) := by
  obtain ⟨l₀, _, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
  have hl₀L : l₀ ∈ leftIndices A := (mem_minimalByDvd_iff.mp ‹_›).1
  have hbe : b = l₀ :: b.tail := by cases hbs <;> rfl
  let p := Classical.choose (exists_eq_one_entry hA)
  have hp : A p.1 p.2 = 1 := Classical.choose_spec (exists_eq_one_entry hA)
  obtain ⟨htail_map, htail_fac⟩ := recoverBranchTail_spec hA hp hbs
  obtain ⟨eqA, _, _⟩ := recover_pair_at_eq hp hl₀L
  have hmap : (recoverBranchFactors A hA b).map Sigma.fst = sizesOfBranch n b := by
    conv_lhs => rw [hbe, recoverBranchFactors_cons]
    conv_rhs => rw [hbe, sizesOfBranch_cons]
    exact congrArg (l₀ :: ·) htail_map
  have hfac : IsFactorization A (recoverBranchFactors A hA b) := by
    conv_rhs => rw [hbe, recoverBranchFactors_cons]
    rw [isFactorization_def]
    rcases (isFactorization_def _ _).mp htail_fac with ⟨hdim_t, eq_t⟩
    have hdim_tot : kronDim (⟨l₀, recoverLeftAt A p.1 p.2 l₀⟩ ::
        recoverBranchTail A p.1 p.2 l₀ b.tail) = n := by
      change l₀ * kronDim (recoverBranchTail A p.1 p.2 l₀ b.tail) = n
      rw [hdim_t]; exact Nat.mul_div_cancel' (leftIndices_dvd_and_pair' hl₀L).1
    refine ⟨hdim_tot, eqA.trans ?_⟩
    rw [eq_t, kronProd_cons]; exact reindex_kronecker_right' hdim_t _ hdim_tot _ (kronProd _)
  exact ⟨hmap, hfac, cor_primality_2 hb hmap hfac⟩

end FactorRecovery

section DecompositionGraph

/-- Vertex of the decomposition graph `G` (`Article.tex:819`), representing a left factor size
`v ∈ L`. -/
@[ext]
structure DecompVertex (L : Finset ℕ) : Type where
  /-- Left factor dimension at this vertex. -/
  val : ℕ
  /-- Membership in the left-index set `L`. -/
  mem : val ∈ L
  deriving DecidableEq

/-- Directed multigraph `DecompGraph L` of factorization branches (`Article.tex:817-822`). -/
abbrev DecompGraph (L : Finset ℕ) : Type := DecompVertex L

/-- Directed arrow in `DecompGraph L` from `u` to `v` (`Article.tex:820`), labeled by a branch
`b ∈ branchesOf L` and step index `idx` with `b[idx] = u.val` and `b[idx + 1] = v.val`. -/
@[ext]
structure DecompArrow (L : Finset ℕ) (u v : DecompVertex L) : Type where
  /-- Branch containing this directed edge. -/
  branch : List ℕ
  /-- Step index along `branch`. -/
  idx : ℕ
  /-- Proof that `branch` is a branch of `L`. -/
  mem_branch : branch ∈ branchesOf L
  /-- Proof that `idx + 1 < branch.length`. -/
  idx_lt : idx + 1 < branch.length
  /-- Source vertex equality `branch[idx] = u.val`. -/
  src_eq : branch[idx]'(Nat.lt_of_succ_lt idx_lt) = u.val
  /-- Target vertex equality `branch[idx + 1] = v.val`. -/
  dst_eq : branch[idx + 1]'idx_lt = v.val
  deriving DecidableEq

/-- `Quiver` instance equipping `DecompVertex L` with the directed multigraph of branch
arrows. -/
instance instQuiverDecompVertex (L : Finset ℕ) : Quiver (DecompVertex L) where
  Hom u v := DecompArrow L u v

/-- Edge weight `p_j^k = v.val / u.val` along a directed arrow `u ⟶ v` (`Article.tex:821`). -/
def arrowWeight {L : Finset ℕ} {u v : DecompVertex L} (_e : u ⟶ v) : ℕ :=
  v.val / u.val

theorem arrowWeight_def {L : Finset ℕ} {u v : DecompVertex L} (e : u ⟶ v) :
    arrowWeight e = v.val / u.val := by rfl

@[simp]
theorem arrowWeight_apply {L : Finset ℕ} {u v : DecompVertex L} (e : u ⟶ v) :
    arrowWeight e = v.val / u.val := by rfl

private theorem isBranchSuffix_mem_L {L : Finset ℕ} {cur : ℕ} {b : List ℕ}
    (hbs : IsBranchSuffix L cur b) : ∀ x ∈ b, x ∈ L := by
  induction hbs with
  | @single cur hcur _ =>
    intro x hx; simp only [List.mem_singleton] at hx; rw [hx]; exact hcur
  | @cons cur y bs hcur _ _ ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl | hmem <;> [exact hcur; exact ih x hmem]

private theorem isBranchSuffix_ne_nil {L : Finset ℕ} {cur : ℕ} {b : List ℕ}
    (hbs : IsBranchSuffix L cur b) : b ≠ [] := by cases hbs <;> simp

private theorem isBranchSuffix_adj_dvd_lt {L : Finset ℕ} {cur : ℕ} {b : List ℕ}
    (hbs : IsBranchSuffix L cur b) :
    ∀ k (hk : k + 1 < b.length), b[k] ∣ b[k + 1] ∧ b[k] < b[k + 1] := by
  induction hbs with
  | single => intro k hk; simp at hk
  | @cons cur y bs hcur hx hbs' ih =>
    have hsm := mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1
    intro k hk
    cases k with
    | zero => cases hbs' <;> exact hsm.2
    | succ k' => exact ih k' (by simpa using hk)

/-- Every element of a branch in `branchesOf L` belongs to `L`. -/
theorem branch_mem_L {L : Finset ℕ} {b : List ℕ} (hb : b ∈ branchesOf L) :
    ∀ x ∈ b, x ∈ L := by
  obtain ⟨_, _, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
  exact isBranchSuffix_mem_L hbs

/-- Every branch in `branchesOf L` is nonempty. -/
theorem branch_ne_nil {L : Finset ℕ} {b : List ℕ} (hb : b ∈ branchesOf L) : b ≠ [] := by
  obtain ⟨_, _, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
  exact isBranchSuffix_ne_nil hbs

private theorem branch_adj_dvd_lt {L : Finset ℕ} {b : List ℕ} (hb : b ∈ branchesOf L) :
    ∀ k (hk : k + 1 < b.length), b[k] ∣ b[k + 1] ∧ b[k] < b[k + 1] := by
  obtain ⟨_, _, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
  exact isBranchSuffix_adj_dvd_lt hbs

private def branchPrefixPath (L : Finset ℕ) (b : List ℕ) (hb : b ∈ branchesOf L)
    (h0 : 0 < b.length) :
    ∀ (k : ℕ) (hk : k < b.length),
      Quiver.Path (⟨b[0], branch_mem_L hb _ (List.getElem_mem h0)⟩ : DecompVertex L)
        ⟨b[k], branch_mem_L hb _ (List.getElem_mem hk)⟩
  | 0, _ => Quiver.Path.nil
  | k + 1, hk =>
      (branchPrefixPath L b hb h0 k (Nat.lt_of_succ_lt hk)).cons ⟨b, k, hb, hk, rfl, rfl⟩

private theorem branchPrefixPath_length {L : Finset ℕ} {b : List ℕ} (hb : b ∈ branchesOf L)
    (h0 : 0 < b.length) (k : ℕ) (hk : k < b.length) :
    (branchPrefixPath L b hb h0 k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [branchPrefixPath, Quiver.Path.length_cons, ih (Nat.lt_of_succ_lt hk)]

private theorem branchPrefixPath_weight {L : Finset ℕ} {b : List ℕ} (hb : b ∈ branchesOf L)
    (h0 : 0 < b.length) (k : ℕ) (hk : k < b.length) :
    b[0] * Quiver.Path.weight (fun {u v : DecompVertex L} (e : u ⟶ v) ↦ arrowWeight e)
      (branchPrefixPath L b hb h0 k hk) = b[k] := by
  induction k with
  | zero =>
    change b[0] * Quiver.Path.weight _ Quiver.Path.nil = b[0]
    rw [Quiver.Path.weight_nil, mul_one]
  | succ k ih =>
    rw [branchPrefixPath, Quiver.Path.weight_cons, ← mul_assoc, ih (Nat.lt_of_succ_lt hk),
      arrowWeight_apply]
    exact Nat.mul_div_cancel' (branch_adj_dvd_lt hb k hk).1

/-- The directed path in `DecompGraph L` corresponding to a branch `b ∈ branchesOf L`,
connecting its root `b[0]` to its terminal vertex `b.getLast`. -/
def branchPath (L : Finset ℕ) (b : List ℕ) (hb : b ∈ branchesOf L) :
    Quiver.Path
      (⟨b[0]'(List.length_pos_iff.mpr (branch_ne_nil hb)),
        branch_mem_L hb _ (List.getElem_mem _)⟩ : DecompVertex L)
      ⟨b.getLast (branch_ne_nil hb),
        branch_mem_L hb _ (List.getLast_mem (branch_ne_nil hb))⟩ :=
  have h0 : 0 < b.length := List.length_pos_iff.mpr (branch_ne_nil hb)
  have hlast : (⟨b[b.length - 1]'(Nat.sub_lt h0 Nat.one_pos),
      branch_mem_L hb _ (List.getElem_mem _)⟩ : DecompVertex L) =
      ⟨b.getLast (branch_ne_nil hb),
        branch_mem_L hb _ (List.getLast_mem (branch_ne_nil hb))⟩ :=
    DecompVertex.ext (List.getLast_eq_getElem (branch_ne_nil hb)).symm
  hlast ▸ branchPrefixPath L b hb h0 (b.length - 1) (Nat.sub_lt h0 Nat.one_pos)

private theorem path_length_eq_rec {V : Type*} [Quiver V] {a b b' : V} (h : b = b')
    (p : Quiver.Path a b) : (h ▸ p).length = p.length := by subst h; rfl

private theorem path_weight_eq_rec {V : Type*} [Quiver V] {R : Type*} [Monoid R]
    (w : ∀ {i j : V}, (i ⟶ j) → R) {a b b' : V} (h : b = b') (p : Quiver.Path a b) :
    Quiver.Path.weight w (h ▸ p) = Quiver.Path.weight w p := by subst h; rfl

private theorem sizesStep_length (n prev : ℕ) (t : List ℕ) :
    (sizesStep n prev t).length = t.length + 1 := by
  induction t generalizing prev with
  | nil => simp [sizesStep_nil]
  | cons x xs ih => simp [sizesStep_cons, ih]

private theorem sizesOfBranch_length_of_ne_nil (n : ℕ) {b : List ℕ} (hne : b ≠ []) :
    (sizesOfBranch n b).length = b.length + 1 := by
  cases b with
  | nil => exact absurd rfl hne
  | cons l₀ rest => simp [sizesOfBranch_cons, sizesStep_length]

private theorem sizesStep_prod {n prev : ℕ} {L : Finset ℕ}
    (hL : ∀ x ∈ L, x ∣ n) {b : List ℕ} (hbs : IsBranchSuffix L prev b) :
    prev * (sizesStep n prev b.tail).prod = n := by
  induction hbs with
  | @single cur hcur _ => simpa [sizesStep_nil] using Nat.mul_div_cancel' (hL cur hcur)
  | @cons cur x bs _ hx hbs' _ =>
    have hbe : bs = x :: bs.tail := by cases hbs' <;> rfl
    have hcx := (mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1).2.1
    rwa [List.tail_cons, hbe, sizesStep_cons, List.prod_cons, ← mul_assoc,
      Nat.mul_div_cancel' hcx]

/-- Branch path length and edge-weight product property (`Article.tex:826, 831`):
for `b ∈ branchesOf (leftIndices A)`, the factorization length is `|b| + 1`, the path `p` in
`DecompGraph (leftIndices A)` has `p.length + 1 = b.length`, and the root size `b[0]`, the
product of edge weights along `p`, and the terminal size `n / b.getLast` multiply to `n`
(matching `(sizesOfBranch n b).prod`). -/
theorem decompGraph_branch_length_and_product {n : ℕ}
    (A : Matrix (Fin n) (Fin n) BoolSemifield) {b : List ℕ}
    (hb : b ∈ branchesOf (leftIndices A)) :
    let hne := branch_ne_nil hb
    let p := branchPath (leftIndices A) b hb
    (sizesOfBranch n b).length = b.length + 1 ∧ p.length + 1 = b.length ∧
      b[0]'(List.length_pos_iff.mpr hne) *
        Quiver.Path.weight (fun {u v : DecompVertex (leftIndices A)} (e : u ⟶ v) ↦
          arrowWeight e) p *
        (n / b.getLast hne) = n ∧
      (sizesOfBranch n b).prod = n := by
  intro hne p
  have h0 : 0 < b.length := List.length_pos_iff.mpr hne
  have hlen : p.length + 1 = b.length := by
    dsimp [p, branchPath]; rw [path_length_eq_rec, branchPrefixPath_length]; omega
  have hwt : b[0] * Quiver.Path.weight
      (fun {u v : DecompVertex (leftIndices A)} (e : u ⟶ v) ↦ arrowWeight e) p *
      (n / b.getLast hne) = n := by
    dsimp [p, branchPath]
    rw [path_weight_eq_rec, branchPrefixPath_weight hb h0 (b.length - 1)
      (Nat.sub_lt h0 Nat.one_pos), ← List.getLast_eq_getElem hne]
    exact Nat.mul_div_cancel'
      (leftIndices_dvd_and_pair' (branch_mem_L hb _ (List.getLast_mem hne))).1
  obtain ⟨l₀, _, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
  have hbe : b = l₀ :: b.tail := by cases hbs <;> rfl
  have hprod : (sizesOfBranch n b).prod = n := by
    conv_lhs => rw [hbe, sizesOfBranch_cons, List.prod_cons]
    exact sizesStep_prod (fun _ hx ↦ (leftIndices_dvd_and_pair' hx).1) hbs
  exact ⟨sizesOfBranch_length_of_ne_nil n hne, hlen, hwt, hprod⟩

/-- A vertex `v` in `DecompGraph L` is isolated if it has neither incoming nor outgoing
arrows (`Article.tex:827`). -/
def IsIsolatedVertex {L : Finset ℕ} (v : DecompVertex L) : Prop :=
  (∀ u : DecompVertex L, IsEmpty (u ⟶ v)) ∧ (∀ w : DecompVertex L, IsEmpty (v ⟶ w))

theorem isIsolatedVertex_def {L : Finset ℕ} (v : DecompVertex L) :
    IsIsolatedVertex v =
      ((∀ u : DecompVertex L, IsEmpty (u ⟶ v)) ∧ (∀ w : DecompVertex L, IsEmpty (v ⟶ w))) := by
  rfl

/-- Isolated vertex characterization (`Article.tex:827`): a vertex `v` is isolated in
`DecompGraph L` iff every branch containing `v.val` is `[v.val]`. -/
theorem decompGraph_isolated_vertex_iff {L : Finset ℕ} (v : DecompVertex L) :
    IsIsolatedVertex v ↔ ∀ b ∈ branchesOf L, v.val ∈ b → b = [v.val] := by
  constructor
  · intro ⟨hin, hout⟩ b hb hv
    obtain ⟨k, hk, hbk⟩ := List.mem_iff_getElem.mp hv
    have hk0 : k = 0 := by
      by_contra hk0; obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      exact (hin ⟨b[k'], branch_mem_L hb _ (List.getElem_mem _)⟩).false ⟨b, k', hb, hk, rfl, hbk⟩
    subst hk0
    have hlen1 : b.length = 1 := by
      by_contra hne1; have hk1 : 0 + 1 < b.length := by omega
      exact (hout ⟨b[1], branch_mem_L hb _ (List.getElem_mem _)⟩).false ⟨b, 0, hb, hk1, hbk, rfl⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen1
    simp only [List.getElem_singleton] at hbk; rw [hbk]
  · intro hall; refine ⟨fun u ↦ ⟨fun e ↦ ?_⟩, fun w ↦ ⟨fun e ↦ ?_⟩⟩
    · have hb := hall e.branch e.mem_branch (e.dst_eq ▸ List.getElem_mem e.idx_lt)
      have hlt := e.idx_lt; rw [hb, List.length_singleton] at hlt; omega
    · have hb := hall e.branch e.mem_branch
        (e.src_eq ▸ List.getElem_mem (Nat.lt_of_succ_lt e.idx_lt))
      have hlt := e.idx_lt; rw [hb, List.length_singleton] at hlt; omega

private theorem exists_dvd_minimalByDvd' {X : Finset ℕ} {x : ℕ} (hx : x ∈ X) :
    ∃ y ∈ minimalByDvd X, y ∣ x := by
  let S := (X.erase 0).filter (· ∣ x)
  by_cases hS : S.Nonempty
  · obtain ⟨⟨hm0, hmX⟩, hmx⟩ := by
      simpa only [S, Finset.mem_filter, Finset.mem_erase] using Finset.min'_mem S hS
    refine ⟨S.min' hS, mem_minimalByDvd_iff.mpr ⟨hmX, fun z hz hzm ↦ le_antisymm
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hzm) (Finset.min'_le S z (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h0 ↦ by subst h0; rw [zero_dvd_iff] at hzm; exact hm0 hzm,
          hz⟩, hzm.trans hmx⟩))⟩, hmx⟩
  · have hmem : ∀ {y}, y ≠ 0 → y ∈ X → y ∣ x → False := fun {y} hy0 hyX hyd ↦
      hS ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hy0, hyX⟩, hyd⟩⟩
    obtain rfl : x = 0 := by by_contra h0; exact hmem h0 hx dvd_rfl
    exact ⟨0, mem_minimalByDvd_iff.mpr ⟨hx, fun z hz _ ↦ by
      by_contra hz0; exact hmem hz0 hz (dvd_zero z)⟩, dvd_rfl⟩

private theorem strictMultiples_card_lt'' {L : Finset ℕ} {cur x : ℕ}
    (hx : x ∈ strictMultiples L cur) :
    (strictMultiples L x).card < (strictMultiples L cur).card := by
  rw [mem_strictMultiples_iff] at hx
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun y hy ↦ ?_).mpr
    ⟨x, by simp [hx.1, hx.2.1, hx.2.2], by simp⟩)
  rw [mem_strictMultiples_iff] at hy ⊢; exact ⟨hy.1, hx.2.1.trans hy.2.1, hx.2.2.trans hy.2.2⟩

private theorem exists_branchSuffix_nonempty {L : Finset ℕ} {cur : ℕ} (hcur : cur ∈ L) :
    ∃ b, IsBranchSuffix L cur b := by
  induction hk : (strictMultiples L cur).card using Nat.strong_induction_on
      generalizing cur with
  | _ k ih =>
    by_cases hempty : strictMultiples L cur = ∅
    · exact ⟨[cur], IsBranchSuffix.single hcur hempty⟩
    · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (mt minimalByDvd_eq_empty_iff.mp hempty)
      have hy_sm := (mem_minimalByDvd_iff.mp hy).1
      obtain ⟨bs, hbs⟩ := ih _ (hk ▸ strictMultiples_card_lt'' hy_sm)
        (mem_strictMultiples_iff.mp hy_sm).1 rfl
      exact ⟨cur :: bs, IsBranchSuffix.cons hcur hy hbs⟩

private theorem exists_branchSuffix_mem {L : Finset ℕ} (hpos : ∀ z ∈ L, 0 < z)
    {cur x : ℕ} (hcur : cur ∈ L) (hx : x ∈ L) (hdvd : cur ∣ x) :
    ∃ b, IsBranchSuffix L cur b ∧ x ∈ b := by
  induction hk : (strictMultiples L cur).card using Nat.strong_induction_on
      generalizing cur with
  | _ k ih =>
    by_cases hEq : cur = x
    · subst hEq; obtain ⟨b, hbs⟩ := exists_branchSuffix_nonempty hcur
      have hbe : b = cur :: b.tail := by cases hbs <;> rfl
      exact ⟨b, hbs, hbe ▸ List.mem_cons_self⟩
    · have hlt : cur < x := lt_of_le_of_ne (Nat.le_of_dvd (hpos x hx) hdvd) hEq
      have hx_sm : x ∈ strictMultiples L cur := mem_strictMultiples_iff.mpr ⟨hx, hdvd, hlt⟩
      obtain ⟨y, hy, hyx⟩ := exists_dvd_minimalByDvd' hx_sm
      have hy_sm := (mem_minimalByDvd_iff.mp hy).1
      obtain ⟨bs, hbs, hxbs⟩ := ih _ (hk ▸ strictMultiples_card_lt'' hy_sm)
        (mem_strictMultiples_iff.mp hy_sm).1 hyx rfl
      exact ⟨cur :: bs, IsBranchSuffix.cons hcur hy hbs, List.mem_cons_of_mem _ hxbs⟩

private theorem exists_branch_mem {L : Finset ℕ} (hpos : ∀ z ∈ L, 0 < z)
    {x : ℕ} (hx : x ∈ L) : ∃ b ∈ branchesOf L, x ∈ b := by
  obtain ⟨l₀, hl₀, hdx⟩ := exists_dvd_minimalByDvd' hx
  obtain ⟨b, hbs, hxb⟩ := exists_branchSuffix_mem hpos (mem_minimalByDvd_iff.mp hl₀).1 hx hdx
  exact ⟨b, mem_branchesOf_iff.mpr ((isBranch_def _ _).mpr ⟨l₀, hl₀, hbs⟩), hxb⟩

private theorem isBranchSuffix_head_dvd_mem {L : Finset ℕ} {cur : ℕ} {b : List ℕ}
    (hbs : IsBranchSuffix L cur b) : ∀ x ∈ b, cur ∣ x ∧ (x = cur ∨ cur < x) := by
  induction hbs with
  | single =>
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ⟨dvd_rfl, Or.inl rfl⟩
  | @cons cur y bs _ hx _ ih =>
    intro x hmem
    rcases List.mem_cons.mp hmem with rfl | hxbs
    · exact ⟨dvd_rfl, Or.inl rfl⟩
    · have hsm := (mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx).1).2
      obtain ⟨hyx, hor⟩ := ih x hxbs
      exact ⟨hsm.1.trans hyx, Or.inr (hor.elim (fun h ↦ h ▸ hsm.2) (fun h ↦ hsm.2.trans h))⟩

/-- When all elements of `L` are positive, a vertex `v` is isolated iff `[v.val] ∈ branchesOf L`.
-/
theorem decompGraph_isolated_iff_mem_singleton_branch {L : Finset ℕ}
    (hpos : ∀ z ∈ L, 0 < z) (v : DecompVertex L) :
    IsIsolatedVertex v ↔ [v.val] ∈ branchesOf L := by
  rw [decompGraph_isolated_vertex_iff]; constructor
  · intro hall; obtain ⟨b, hb, hvb⟩ := exists_branch_mem hpos v.mem; rwa [hall b hb hvb] at hb
  · intro hsing b hb hvb
    obtain ⟨l₀, _, hbs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb)
    obtain ⟨v₀, hv₀_min, hvs⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hsing)
    have hv₀_eq : v₀ = v.val := by cases hvs <;> rfl
    subst hv₀_eq
    have hv_empty : strictMultiples L v.val = ∅ := by
      cases hvs with
      | single _ hempty => exact hempty
      | cons _ _ hbs' => exact absurd rfl (isBranchSuffix_ne_nil hbs')
    obtain ⟨hlv_dvd, _⟩ := isBranchSuffix_head_dvd_mem hbs v.val hvb
    have hlv_eq : l₀ = v.val :=
      (mem_minimalByDvd_iff.mp hv₀_min).2 l₀ (isBranchSuffix_mem_L hbs l₀ (by
        have : b = l₀ :: b.tail := by cases hbs <;> rfl
        rw [this]; simp)) hlv_dvd
    subst hlv_eq
    cases hbs with
    | single => rfl
    | cons _ hy _ => have := (mem_minimalByDvd_iff.mp hy).1; rw [hv_empty] at this; simp at this

/-- For `A ≠ 0`, an isolated vertex `v` in `DecompGraph (leftIndices A)` corresponds
precisely to a prime length-2 factorization of `A` of sizes `(v.val, n / v.val)`
(`Article.tex:827`). -/
theorem decompGraph_isolated_iff_prime_pair {n : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ≠ 0)
    (v : DecompVertex (leftIndices A)) :
    IsIsolatedVertex v ↔
      ∃ (L₁ : Matrix (Fin v.val) (Fin v.val) BoolSemifield)
        (R₁ : Matrix (Fin (n / v.val)) (Fin (n / v.val)) BoolSemifield),
        IsPrimeFactorization A [⟨v.val, L₁⟩, ⟨n / v.val, R₁⟩] := by
  have hpos : ∀ z ∈ leftIndices A, 0 < z := fun z hz ↦ by
    have := (leftIndices_dvd_and_pair' hz).2.1; omega
  rw [decompGraph_isolated_iff_mem_singleton_branch hpos v]; constructor
  · intro hsing; obtain ⟨_, _, hprime⟩ := recoverBranchFactors_isFactorization hA hsing
    rw [recoverBranchFactors_cons] at hprime; dsimp only at hprime
    rw [recoverBranchTail_nil] at hprime; exact ⟨_, _, hprime⟩
  · rintro ⟨L₁, R₁, hp⟩; obtain ⟨b, hb, hmap⟩ := exists_branch_of_isPrimeFactorization hA hp
    have hlen : (sizesOfBranch n b).length = 2 := by rw [← hmap]; simp
    rw [sizesOfBranch_length_of_ne_nil n (branch_ne_nil hb)] at hlen
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (by omega : b.length = 1)
    rw [hx, sizesOfBranch_cons, sizesStep_nil] at hmap
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hmap
    rwa [hx.trans (by rw [← hmap.1])] at hb

private theorem sizesStep_inj_of_isBranchSuffix {n cur : ℕ} {L : Finset ℕ}
    {b₁ b₂ : List ℕ} (h1 : IsBranchSuffix L cur b₁) (h2 : IsBranchSuffix L cur b₂)
    (heq : sizesStep n cur b₁.tail = sizesStep n cur b₂.tail) : b₁ = b₂ := by
  induction h1 generalizing b₂ with
  | @single cur _ _ =>
    cases h2 with
    | single => rfl
    | @cons _ x₂ bs₂ _ _ hbs₂ =>
      have hbe₂ : bs₂ = x₂ :: bs₂.tail := by cases hbs₂ <;> rfl
      rw [List.tail_cons, sizesStep_nil, List.tail_cons, hbe₂, sizesStep_cons] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_cons, List.length_nil] at hlen; rw [sizesStep_length] at hlen; omega
  | @cons cur x₁ bs₁ _ hx₁ hbs₁ ih =>
    have hbe₁ : bs₁ = x₁ :: bs₁.tail := by cases hbs₁ <;> rfl
    have hcx₁ := (mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx₁).1).2.1
    cases h2 with
    | single =>
      rw [List.tail_cons, hbe₁, sizesStep_cons, List.tail_cons, sizesStep_nil] at heq
      have hlen := congrArg List.length heq
      simp only [List.length_cons, List.length_nil] at hlen; rw [sizesStep_length] at hlen; omega
    | @cons _ x₂ bs₂ _ hx₂ hbs₂ =>
      have hbe₂ : bs₂ = x₂ :: bs₂.tail := by cases hbs₂ <;> rfl
      have hcx₂ := (mem_strictMultiples_iff.mp (mem_minimalByDvd_iff.mp hx₂).1).2.1
      rw [List.tail_cons, hbe₁, sizesStep_cons, List.tail_cons, hbe₂, sizesStep_cons,
        List.cons.injEq] at heq
      have hx_eq : x₁ = x₂ := (Nat.mul_div_cancel' hcx₁).symm.trans
        ((congrArg (cur * ·) heq.1).trans (Nat.mul_div_cancel' hcx₂))
      subst hx_eq
      exact congrArg (cur :: ·) (ih hbs₂ (by
        rw [hbe₁, hbe₂, List.tail_cons, List.tail_cons]; exact heq.2))

private theorem sizesOfBranch_injOn_branches {n : ℕ} {L : Finset ℕ}
    {b₁ b₂ : List ℕ} (hb₁ : b₁ ∈ branchesOf L) (hb₂ : b₂ ∈ branchesOf L)
    (heq : sizesOfBranch n b₁ = sizesOfBranch n b₂) : b₁ = b₂ := by
  obtain ⟨l₁, _, hbs₁⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb₁)
  obtain ⟨l₂, _, hbs₂⟩ := (isBranch_def _ _).mp (mem_branchesOf_iff.mp hb₂)
  have h1 : b₁ = l₁ :: b₁.tail := by cases hbs₁ <;> rfl
  have h2 : b₂ = l₂ :: b₂.tail := by cases hbs₂ <;> rfl
  rw [h1, h2, sizesOfBranch_cons, sizesOfBranch_cons, List.cons.injEq] at heq
  obtain ⟨rfl, htail⟩ := heq
  exact sizesStep_inj_of_isBranchSuffix hbs₁ hbs₂ (by
    rw [h1, h2, List.tail_cons, List.tail_cons]; exact htail)

/-- Explicit bijection between prime factorizations of `A ≠ 0` and branches in
`branchesOf (leftIndices A)` (`Article.tex:828`). -/
noncomputable def primeFactorizationEquivBranch {n : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ≠ 0) :
    {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) //
        IsPrimeFactorization A fs} ≃
      {b : List ℕ // b ∈ branchesOf (leftIndices A)} where
  toFun fs :=
    let hex := exists_branch_of_isPrimeFactorization hA fs.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  invFun b := ⟨recoverBranchFactors A hA b.1, (recoverBranchFactors_isFactorization hA b.2).2.2⟩
  left_inv fs := by
    apply Subtype.ext; dsimp only
    let hex := exists_branch_of_isPrimeFactorization hA fs.2
    let b := Classical.choose hex
    have hb : b ∈ branchesOf (leftIndices A) := (Classical.choose_spec hex).1
    have hmap_fs : fs.1.map Sigma.fst = sizesOfBranch n b := (Classical.choose_spec hex).2
    obtain ⟨hmap_rec, hfac_rec, _⟩ := recoverBranchFactors_isFactorization hA hb
    have hpos : ∀ m ∈ sizesOfBranch n b, 0 < m := fun m hm ↦
      Nat.zero_lt_one.trans ((hasFactorization_sizesOfBranch A hb).2.2 m hm)
    exact hasFactorization_unique (sizesOfBranch n b) hpos hA hmap_rec hmap_fs hfac_rec
      ((isPrimeFactorization_def A fs.1).mp fs.2).2.1
  right_inv b := by
    apply Subtype.ext; dsimp only
    let fs := recoverBranchFactors A hA b.1
    let hex := exists_branch_of_isPrimeFactorization hA
      (recoverBranchFactors_isFactorization hA b.2).2.2
    exact sizesOfBranch_injOn_branches (Classical.choose_spec hex).1 b.2
      ((Classical.choose_spec hex).2.symm.trans (recoverBranchFactors_isFactorization hA b.2).1)

/-- Branch count identity (`Article.tex:828`): for any nonzero `A`, the number of prime
factorizations of `A` equals `(branchesOf (leftIndices A)).card`. -/
theorem decompGraph_branches_card_eq_primeFactorizations {n : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hA : A ≠ 0) :
    Nat.card {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) //
        IsPrimeFactorization A fs} =
      (branchesOf (leftIndices A)).card := by
  rw [Nat.card_congr (primeFactorizationEquivBranch hA),
    Nat.subtype_card (branchesOf (leftIndices A)) (fun _ ↦ Iff.rfl)]

end DecompositionGraph

section WorkedExamples

private theorem ite_mul_ite_one_zero (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : BoolSemifield) else 0) * (if q then 1 else 0) =
      if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem pairFactor_eq_of_pred {n n₁ n₂ : ℕ} (hn : n₁ * n₂ = n)
    (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (A₁ : Matrix (Fin n₁) (Fin n₁) BoolSemifield)
    (A₂ : Matrix (Fin n₂) (Fin n₂) BoolSemifield)
    (R C R₁ C₁ R₂ C₂ : ℕ → Prop) [DecidablePred R] [DecidablePred C]
    [DecidablePred R₁] [DecidablePred C₁] [DecidablePred R₂] [DecidablePred C₂]
    (hA : ∀ i j : Fin n, A i j = if R i.1 ∧ C j.1 then 1 else 0)
    (hA₁ : ∀ i j : Fin n₁, A₁ i j = if R₁ i.1 ∧ C₁ j.1 then 1 else 0)
    (hA₂ : ∀ i j : Fin n₂, A₂ i j = if R₂ i.1 ∧ C₂ j.1 then 1 else 0)
    (hR : ∀ k < n, R k ↔ R₁ (k / n₂) ∧ R₂ (k % n₂))
    (hC : ∀ k < n, C k ↔ C₁ (k / n₂) ∧ C₂ (k % n₂)) :
    A = Matrix.reindex (finCongr hn) (finCongr hn) (kroneckerReindex A₁ A₂) := by
  ext i j
  rw [hA i j, Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerReindex_apply,
    hA₁, hA₂, ite_mul_ite_one_zero]
  have hi := hR i.1 i.isLt; have hj := hC j.1 j.isLt
  by_cases h1 : R i.1 ∧ C j.1
  · have h2 : (R₁ ((finCongr hn).symm i).divNat.1 ∧ C₁ ((finCongr hn).symm j).divNat.1) ∧
        (R₂ ((finCongr hn).symm i).modNat.1 ∧ C₂ ((finCongr hn).symm j).modNat.1) := by
      change (R₁ (i.1 / n₂) ∧ C₁ (j.1 / n₂)) ∧ R₂ (i.1 % n₂) ∧ C₂ (j.1 % n₂); tauto
    rw [ite_eq_left_iff.mpr fun hn' ↦ absurd h1 hn',
      ite_eq_left_iff.mpr fun hn' ↦ absurd h2 hn']
  · have h2 : ¬((R₁ ((finCongr hn).symm i).divNat.1 ∧ C₁ ((finCongr hn).symm j).divNat.1) ∧
        (R₂ ((finCongr hn).symm i).modNat.1 ∧ C₂ ((finCongr hn).symm j).modNat.1)) := by
      change ¬((R₁ (i.1 / n₂) ∧ C₁ (j.1 / n₂)) ∧ R₂ (i.1 % n₂) ∧ C₂ (j.1 % n₂)); tauto
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h1,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp h2]

private theorem hasPairFactorization_of_col_pred {n n₁ n₂ : ℕ} (hn : n₁ * n₂ = n)
    (A : Matrix (Fin n) (Fin n) BoolSemifield) (C C₁ C₂ : ℕ → Prop) [DecidablePred C]
    (hA : ∀ i j : Fin n, A i j = if C j.1 then 1 else 0)
    (hC : ∀ k < n, C k ↔ C₁ (k / n₂) ∧ C₂ (k % n₂)) :
    HasPairFactorization A n₁ n₂ := by
  classical
  rw [hasPairFactorization_def]
  exact ⟨hn, Matrix.of fun _ j ↦ if C₁ (j : ℕ) then 1 else 0,
    Matrix.of fun _ j ↦ if C₂ (j : ℕ) then 1 else 0,
    pairFactor_eq_of_pred hn A _ _ (fun _ ↦ True) C (fun _ ↦ True) C₁ (fun _ ↦ True) C₂
      (fun i j ↦ by simp [hA i j]) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ _ ↦ by simp) hC⟩

private theorem isFactorization_two_of_eq {n a b : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield}
    {F₁ : Matrix (Fin a) (Fin a) BoolSemifield}
    {F₂ : Matrix (Fin b) (Fin b) BoolSemifield} (h : a * b = n)
    (eqA : A = Matrix.reindex (finCongr h) (finCongr h) (kroneckerReindex F₁ F₂)) :
    IsFactorization A [⟨a, F₁⟩, ⟨b, F₂⟩] := by
  have hdim : kronDim [⟨a, F₁⟩, ⟨b, F₂⟩] = n := by simpa using h
  refine (isFactorization_def _ _).mpr ⟨hdim, ?_⟩
  conv_lhs => rw [eqA, ← kronProd_singleton F₂,
    reindex_kronecker_right' (Nat.mul_one b) h hdim F₁ (kronProd [⟨b, F₂⟩])]
  conv_rhs => rw [kronProd_cons]
  rfl

private theorem isFactorization_three_of_pred {n a b c : ℕ} (hn : a * (b * c) = n)
    (A : Matrix (Fin n) (Fin n) BoolSemifield) (F₁ : Matrix (Fin a) (Fin a) BoolSemifield)
    (F₂ : Matrix (Fin b) (Fin b) BoolSemifield) (F₃ : Matrix (Fin c) (Fin c) BoolSemifield)
    (R C R₁ C₁ R₂ C₂ R₃ C₃ : ℕ → Prop) [DecidablePred R] [DecidablePred C]
    [DecidablePred R₁] [DecidablePred C₁] [DecidablePred R₂] [DecidablePred C₂]
    [DecidablePred R₃] [DecidablePred C₃]
    (hA : ∀ i j : Fin n, A i j = if R i.1 ∧ C j.1 then 1 else 0)
    (hF₁ : ∀ i j : Fin a, F₁ i j = if R₁ i.1 ∧ C₁ j.1 then 1 else 0)
    (hF₂ : ∀ i j : Fin b, F₂ i j = if R₂ i.1 ∧ C₂ j.1 then 1 else 0)
    (hF₃ : ∀ i j : Fin c, F₃ i j = if R₃ i.1 ∧ C₃ j.1 then 1 else 0)
    (hR : ∀ k < n, R k ↔ R₁ (k / (b * c)) ∧ R₂ ((k % (b * c)) / c) ∧ R₃ ((k % (b * c)) % c))
    (hC : ∀ k < n, C k ↔ C₁ (k / (b * c)) ∧ C₂ ((k % (b * c)) / c) ∧ C₃ ((k % (b * c)) % c)) :
    IsFactorization A [⟨a, F₁⟩, ⟨b, F₂⟩, ⟨c, F₃⟩] := by
  let R₂₃ : ℕ → Prop := fun k ↦ R₂ (k / c) ∧ R₃ (k % c)
  let C₂₃ : ℕ → Prop := fun k ↦ C₂ (k / c) ∧ C₃ (k % c)
  let F₂₃ : Matrix (Fin (b * c)) (Fin (b * c)) BoolSemifield :=
    Matrix.of fun i j ↦ if R₂₃ i.1 ∧ C₂₃ j.1 then 1 else 0
  have eq23 : F₂₃ = kroneckerReindex F₂ F₃ := by
    simpa [reindex_finCongr_rfl] using pairFactor_eq_of_pred rfl F₂₃ F₂ F₃
      R₂₃ C₂₃ R₂ C₂ R₃ C₃ (fun _ _ ↦ rfl) hF₂ hF₃ (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl)
  have eqA := pairFactor_eq_of_pred hn A F₁ F₂₃ R C R₁ C₁ R₂₃ C₂₃ hA hF₁ (fun _ _ ↦ rfl) hR hC
  have hdim23 : kronDim [⟨b, F₂⟩, ⟨c, F₃⟩] = b * c := by simp
  have h23 : Matrix.reindex (finCongr hdim23) (finCongr hdim23)
      (kronProd [⟨b, F₂⟩, ⟨c, F₃⟩]) = F₂₃ := by
    rw [eq23, kronProd_cons]
    conv_rhs => rw [← reindex_finCongr_rfl rfl (kroneckerReindex F₂ F₃), ← kronProd_singleton F₃,
      reindex_kronecker_right' (Nat.mul_one c) rfl hdim23 F₂ (kronProd [⟨c, F₃⟩])]
    rfl
  have hdim : kronDim [⟨a, F₁⟩, ⟨b, F₂⟩, ⟨c, F₃⟩] = n := by simpa using hn
  refine (isFactorization_def _ _).mpr ⟨hdim, ?_⟩
  conv_lhs =>
    rw [eqA, ← h23, reindex_kronecker_right' hdim23 hn hdim F₁ (kronProd [⟨b, F₂⟩, ⟨c, F₃⟩])]
  conv_rhs => rw [kronProd_cons]
  rfl

private theorem leftIndices_eq_of_isMaximal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) BoolSemifield} (hmax : IsMaximalMatrix A) :
    leftIndices A = (compatiblePairs n).image Prod.fst := by
  rw [leftIndices_def, leftIndicesOf_def, factorPairs_def]
  congr 1; ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]
  exact ((isMaximalMatrix_def A).mp hmax).2 p

private theorem factorPairs_eq_filter {n : ℕ} (A : Matrix (Fin n) (Fin n) BoolSemifield)
    (C S : Finset (ℕ × ℕ)) (hcp : compatiblePairs n = C)
    (hsub : S ⊆ C) (hS : ∀ p ∈ S, HasPairFactorization A p.1 p.2)
    (hnot : ∀ p ∈ C, p ∉ S → ¬ HasPairFactorization A p.1 p.2) : factorPairs A = S := by
  classical
  rw [factorPairs_def, hcp]; ext p; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hp, hf⟩ ↦ by_contra fun hn ↦ hnot p hp hn hf, fun hp ↦ ⟨hsub hp, hS p hp⟩⟩

private theorem branchesFrom_nil {L : Finset ℕ} {cur : ℕ}
    (h : minimalByDvd (strictMultiples L cur) = ∅ := by
      rw [minimalByDvd_def, strictMultiples_def]; decide) :
    branchesFrom L cur = {[cur]} := by rw [branchesFrom_eq]; simp [h]

private theorem branchesFrom_one {L : Finset ℕ} {cur x : ℕ} {S : Finset (List ℕ)}
    (hx : branchesFrom L x = S)
    (hmin : minimalByDvd (strictMultiples L cur) = {x} := by
      rw [minimalByDvd_def, strictMultiples_def]; decide) :
    branchesFrom L cur = S.image (cur :: ·) := by
  rw [branchesFrom_eq, hmin]; ext l
  simp only [Finset.singleton_ne_empty, ↓reduceIte, Finset.mem_biUnion, Finset.mem_singleton,
    Finset.mem_map, Finset.mem_image, exists_eq_left, hx]; rfl

private theorem branchesFrom_two {L : Finset ℕ} {cur x y : ℕ} {S₁ S₂ : Finset (List ℕ)}
    (hx : branchesFrom L x = S₁) (hy : branchesFrom L y = S₂)
    (hmin : minimalByDvd (strictMultiples L cur) = {x, y} := by
      rw [minimalByDvd_def, strictMultiples_def]; decide) :
    branchesFrom L cur = S₁.image (cur :: ·) ∪ S₂.image (cur :: ·) := by
  rw [branchesFrom_eq, hmin]; ext l
  simp only [Finset.insert_ne_empty, ↓reduceIte, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_map, Finset.mem_image, Finset.mem_union,
    exists_eq_or_imp, exists_eq_left, hx, hy]; rfl

private theorem branchesOf_two {L : Finset ℕ} {x y : ℕ} {S₁ S₂ : Finset (List ℕ)}
    (hx : branchesFrom L x = S₁) (hy : branchesFrom L y = S₂)
    (hmin : minimalByDvd L = {x, y} := by rw [minimalByDvd_def]; decide) :
    branchesOf L = S₁ ∪ S₂ := by
  simp [branchesOf_def, hmin, hx, hy, Finset.biUnion_insert]

private theorem branchesOf_2346 :
    branchesOf ({2, 3, 4, 6} : Finset ℕ) = {[2, 4], [2, 6], [3, 6]} := by
  let L : Finset ℕ := {2, 3, 4, 6}
  have h6 : branchesFrom L 6 = {[6]} := branchesFrom_nil
  have h4 : branchesFrom L 4 = {[4]} := branchesFrom_nil
  have h3 : branchesFrom L 3 = {[3, 6]} := by rw [branchesFrom_one h6]; decide
  have h2 : branchesFrom L 2 = {[2, 4], [2, 6]} := by rw [branchesFrom_two h4 h6]; decide
  rw [branchesOf_two h2 h3]; decide

/-- Erratum witness for `Article.tex:827-828`: `0₁₂` has a prime length-2 factorization
`0₃ ⊗ exMatrixDiag3` at vertex `3`, yet `3` is not isolated in `DecompGraph (leftIndices 0₁₂)`
(since `[3, 6]` is a branch) and `0₁₂` has strictly more prime factorizations than the `3`
branches in `branchesOf (leftIndices 0₁₂)`. -/
theorem erratum_zero_matrix_decompGraph :
    let A : Matrix (Fin 12) (Fin 12) BoolSemifield := 0
    ∃ (v : DecompVertex (leftIndices A))
      (L₁ : Matrix (Fin v.val) (Fin v.val) BoolSemifield)
      (R₁ : Matrix (Fin (12 / v.val)) (Fin (12 / v.val)) BoolSemifield),
      v.val = 3 ∧ IsPrimeFactorization A [⟨v.val, L₁⟩, ⟨12 / v.val, R₁⟩] ∧
        ¬ IsIsolatedVertex v ∧ (branchesOf (leftIndices A)).card = 3 ∧
        (branchesOf (leftIndices A)).card <
          Nat.card {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) //
            IsPrimeFactorization A fs} := by
  intro A
  have hpair : ∀ p ∈ compatiblePairs 12, HasPairFactorization A p.1 p.2 := fun p hp ↦
    (hasPairFactorization_def A p.1 p.2).mpr ⟨(mem_compatiblePairs_iff.mp hp).1, 0, 0, by simp [A]⟩
  have hmax : IsMaximalMatrix A := (isMaximalMatrix_def A).mpr
    ⟨(isDecomposable_iff_exists_pair A).mpr
      ⟨(2, 6), by rw [mem_compatiblePairs_iff]; decide, hpair (2, 6)
        (by rw [mem_compatiblePairs_iff]; decide)⟩, hpair⟩
  have hL : leftIndices A = {2, 3, 4, 6} := by
    rw [leftIndices_eq_of_isMaximal hmax, compatiblePairs_def]; decide
  have hbr : branchesOf (leftIndices A) = {[2, 4], [2, 6], [3, 6]} := hL ▸ branchesOf_2346
  obtain ⟨hpf0, _, _⟩ := erratum_zero_matrix_branch_incomplete
  have hv_mem : 3 ∈ leftIndices A := by rw [hL]; decide
  have hnot_iso :
      ¬ IsIsolatedVertex (⟨3, hv_mem⟩ : DecompVertex (leftIndices A)) := fun h ↦ by
    have heq := (decompGraph_isolated_vertex_iff _).mp h [3, 6] (hbr ▸ by simp) (by simp)
    simp at heq
  have hmk : ∀ a b c : ℕ, a * (b * c) = 12 → Nat.Prime a → Nat.Prime b → Nat.Prime c →
      IsPrimeFactorization A [⟨a, 0⟩, ⟨b, 0⟩, ⟨c, 0⟩] := fun a b c hmul ha hb hc ↦
    (isPrimeFactorization_def _ _).mpr ⟨by simp, (isFactorization_def _ _).mpr ⟨by simpa using hmul,
      by dsimp [A]; rw [kronProd_cons, kroneckerReindex_zero_left]
         exact Matrix.ext fun _ _ ↦ rfl⟩, fun f hf ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        exacts [⟨ha.one_lt, isPrimeMatrix_of_prime ha _⟩, ⟨hb.one_lt, isPrimeMatrix_of_prime hb _⟩,
          ⟨hc.one_lt, isPrimeMatrix_of_prime hc _⟩]⟩
  let S := {fs : List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) //
    IsPrimeFactorization A fs}
  have hle : ∀ l : List ℕ, (∀ x ∈ l, 1 < x) → l.length ≤ l.prod := fun l hl ↦ by
    induction l with
    | nil => simp
    | cons x xs ih =>
      have h1 : 1 ≤ xs.prod := List.prod_pos fun y hy ↦
        Nat.lt_trans Nat.zero_lt_one (hl y (List.mem_cons_of_mem x hy))
      have := hl x List.mem_cons_self; have := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      rw [List.length_cons, List.prod_cons]; nlinarith
  let enc : S → Σ k : Fin 13, Fin k → (Σ m : Fin 13, Matrix (Fin m) (Fin m) BoolSemifield) :=
    fun ⟨fs, hp⟩ ↦
      have hgt : ∀ f ∈ fs, 1 < f.1 := fun f hf ↦
        ((isPrimeFactorization_def A fs).mp hp).2.2 f hf |>.1
      have hprod : (fs.map Sigma.fst).prod = 12 := by
        rw [← kronDim_eq_prod]
        exact ((isFactorization_def A fs).mp ((isPrimeFactorization_def A fs).mp hp).2.1).1
      have hlt : fs.length < 13 := Nat.lt_succ_of_le <| by
        simpa [hprod] using hle (fs.map Sigma.fst) fun _ hm ↦
          let ⟨f, hf, he⟩ := List.mem_map.mp hm; he ▸ hgt f hf
      ⟨⟨fs.length, hlt⟩, fun i ↦ ⟨⟨fs[i.1].1, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide)
        (hprod ▸ List.dvd_prod (List.mem_map_of_mem (List.getElem_mem i.2))))⟩, fs[i.1].2⟩⟩
  let dec (y : Σ k : Fin 13, Fin k → (Σ m : Fin 13, Matrix (Fin m) (Fin m) BoolSemifield)) :
      List (Σ m : ℕ, Matrix (Fin m) (Fin m) BoolSemifield) :=
    (List.ofFn y.2).map fun p ↦ ⟨p.1.1, p.2⟩
  have : Finite S := Finite.of_injective enc fun ⟨fs₁, hp₁⟩ ⟨fs₂, hp₂⟩ heq ↦ Subtype.ext <| by
    have hinv : ∀ x : S, dec (enc x) = x.1 := fun ⟨fs, _⟩ ↦ by
      simp [enc, dec, List.map_ofFn, Function.comp_def]
    simpa [hinv] using congrArg dec heq
  let f : Fin 4 → S := ![⟨_, hpf0⟩, ⟨_, hmk 2 2 3 (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨_, hmk 2 3 2 (by decide) (by decide) (by decide) (by decide)⟩,
    ⟨_, hmk 3 2 2 (by decide) (by decide) (by decide) (by decide)⟩]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hm := congrArg (fun x : S ↦ x.1.map Sigma.fst) hij
    fin_cases i <;> fin_cases j <;> simp [f] at hm ⊢
  have hle4 := Nat.card_le_card_of_injective f hf_inj; rw [Nat.card_fin] at hle4
  have hcard3 : (branchesOf (leftIndices A)).card = 3 := by rw [hbr]; decide
  dsimp [S] at hle4
  refine ⟨⟨3, hv_mem⟩, (0 : Matrix (Fin 3) (Fin 3) BoolSemifield), ?_, rfl, ?_,
    hnot_iso, hcard3, ?_⟩
  · dsimp; exact exMatrixDiag3
  · dsimp [A]; exact hpf0
  · rw [hcard3]; exact Nat.lt_of_lt_of_le (by decide) hle4

/-! ### Worked Example 1: Maximal `12 × 12` Matrix (`Article.tex:255-309`, `example_1`) -/

/-- Explicit `12 × 12` maximal matrix from `\label{ex: max_mat_12}` (`Article.tex:259-307`),
having `1` in rows `0` and `2` across all columns. -/
def exMaxMat12 : Matrix (Fin 12) (Fin 12) BoolSemifield :=
  Matrix.of fun i _ ↦ if (i : ℕ) = 0 ∨ (i : ℕ) = 2 then 1 else 0

theorem exMaxMat12_def :
    exMaxMat12 = Matrix.of fun i _ : Fin 12 ↦ if (i : ℕ) = 0 ∨ (i : ℕ) = 2 then 1 else 0 := by rfl

@[simp]
theorem exMaxMat12_apply (i j : Fin 12) :
    exMaxMat12 i j = if (i : ℕ) = 0 ∨ (i : ℕ) = 2 then 1 else 0 := by rfl

/-- Explicit prime factorizations `(2, 2, 3)`, `(2, 3, 2)`, and `(3, 2, 2)` of `exMaxMat12`
(`Article.tex:259-308`). -/
theorem exMaxMat12_primeFactorizations :
    let F2Row0 : Matrix (Fin 2) (Fin 2) BoolSemifield :=
      Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 else 0
    let F2All1 : Matrix (Fin 2) (Fin 2) BoolSemifield := Matrix.of fun _ _ ↦ 1
    let F3Row02 : Matrix (Fin 3) (Fin 3) BoolSemifield :=
      Matrix.of fun i _ ↦ if (i : ℕ) = 0 ∨ (i : ℕ) = 2 then 1 else 0
    let F3Row01 : Matrix (Fin 3) (Fin 3) BoolSemifield :=
      Matrix.of fun i _ ↦ if (i : ℕ) = 0 ∨ (i : ℕ) = 1 then 1 else 0
    let F3Row0 : Matrix (Fin 3) (Fin 3) BoolSemifield :=
      Matrix.of fun i _ ↦ if (i : ℕ) = 0 then 1 else 0
    IsPrimeFactorization exMaxMat12 [⟨2, F2Row0⟩, ⟨2, F2Row0⟩, ⟨3, F3Row02⟩] ∧
      IsPrimeFactorization exMaxMat12 [⟨2, F2Row0⟩, ⟨3, F3Row01⟩, ⟨2, F2Row0⟩] ∧
      IsPrimeFactorization exMaxMat12 [⟨3, F3Row0⟩, ⟨2, F2All1⟩, ⟨2, F2Row0⟩] := by
  intro F2Row0 F2All1 F3Row02 F3Row01 F3Row0
  let R12 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 2; let Eq0 : ℕ → Prop := fun k ↦ k = 0
  let T : ℕ → Prop := fun _ ↦ True; let R02 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 2
  let R01 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 1
  have hA : ∀ i j : Fin 12, exMaxMat12 i j = if R12 i.1 ∧ T j.1 then 1 else 0 :=
    fun _ _ ↦ by simp [exMaxMat12_apply, R12, T]
  have hfac1 := isFactorization_three_of_pred (by decide : 2 * (2 * 3) = 12) exMaxMat12
    F2Row0 F2Row0 F3Row02 R12 T Eq0 T Eq0 T R02 T hA (fun _ _ ↦ by simp [F2Row0, Eq0, T])
    (fun _ _ ↦ by simp [F2Row0, Eq0, T]) (fun _ _ ↦ by simp [F3Row02, R02, T])
    (fun k hk ↦ by dsimp [R12, Eq0, R02]; omega) (fun _ _ ↦ by simp [T])
  have hfac2 := isFactorization_three_of_pred (by decide : 2 * (3 * 2) = 12) exMaxMat12
    F2Row0 F3Row01 F2Row0 R12 T Eq0 T R01 T Eq0 T hA (fun _ _ ↦ by simp [F2Row0, Eq0, T])
    (fun _ _ ↦ by simp [F3Row01, R01, T]) (fun _ _ ↦ by simp [F2Row0, Eq0, T])
    (fun k hk ↦ by dsimp [R12, Eq0, R01]; omega) (fun _ _ ↦ by simp [T])
  have hfac3 := isFactorization_three_of_pred (by decide : 3 * (2 * 2) = 12) exMaxMat12
    F3Row0 F2All1 F2Row0 R12 T Eq0 T T T Eq0 T hA (fun _ _ ↦ by simp [F3Row0, Eq0, T])
    (fun _ _ ↦ by simp [F2All1, T]) (fun _ _ ↦ by simp [F2Row0, Eq0, T])
    (fun k hk ↦ by dsimp [R12, Eq0, T]; simp only [true_and]; omega) (fun _ _ ↦ by simp [T])
  rw [isPrimeFactorization_def, isPrimeFactorization_def, isPrimeFactorization_def]
  refine ⟨⟨by decide, hfac1, ?_⟩, ⟨by decide, hfac2, ?_⟩, ⟨by decide, hfac3, ?_⟩⟩ <;>
    · rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> exact ⟨by decide, isPrimeMatrix_of_prime (by decide) _⟩

/-- `exMaxMat12` is maximal (`Article.tex:259-308`, `718`). -/
theorem exMaxMat12_isMaximal : IsMaximalMatrix exMaxMat12 := by
  obtain ⟨hp223, hp232, hp322⟩ := exMaxMat12_primeFactorizations
  have h26_43 := (twoFact_to_threeFact exMaxMat12).mpr
    ((hasFactorization_def _ _).mpr ⟨_, rfl, ((isPrimeFactorization_def _ _).mp hp223).2.1⟩)
  have h26_62 := (twoFact_to_threeFact exMaxMat12).mpr
    ((hasFactorization_def _ _).mpr ⟨_, rfl, ((isPrimeFactorization_def _ _).mp hp232).2.1⟩)
  have h34_62 := (twoFact_to_threeFact exMaxMat12).mpr
    ((hasFactorization_def _ _).mpr ⟨_, rfl, ((isPrimeFactorization_def _ _).mp hp322).2.1⟩)
  have hcp : compatiblePairs 12 = {(2, 6), (3, 4), (4, 3), (6, 2)} := by
    rw [compatiblePairs_def]; decide
  rw [isMaximalMatrix_def]
  refine ⟨(isDecomposable_iff_exists_pair _).mpr ⟨(2, 6), by rw [hcp]; simp, h26_43.1⟩, ?_⟩
  intro p hp; rw [hcp] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl; exacts [h26_43.1, h34_62.1, h26_43.2, h26_62.2]

/-- Left-index set, branches, factor sizes, and explicit decomposition-graph arrows for
`exMaxMat12` (`Article.tex:838`, `example_1-1.png`). -/
theorem exMaxMat12_graph_summary :
    leftIndices exMaxMat12 = {2, 3, 4, 6} ∧
      branchesOf (leftIndices exMaxMat12) = {[2, 4], [2, 6], [3, 6]} ∧
      sizesOfBranch 12 [2, 4] = [2, 2, 3] ∧ sizesOfBranch 12 [2, 6] = [2, 3, 2] ∧
      sizesOfBranch 12 [3, 6] = [3, 2, 2] ∧
      ∃ (e36 : DecompArrow {2, 3, 4, 6} ⟨3, by decide⟩ ⟨6, by decide⟩)
        (e26 : DecompArrow {2, 3, 4, 6} ⟨2, by decide⟩ ⟨6, by decide⟩)
        (e24 : DecompArrow {2, 3, 4, 6} ⟨2, by decide⟩ ⟨4, by decide⟩),
        arrowWeight e36 = 2 ∧ arrowWeight e26 = 3 ∧ arrowWeight e24 = 2 := by
  have hL : leftIndices exMaxMat12 = {2, 3, 4, 6} := by
    rw [leftIndices_eq_of_isMaximal exMaxMat12_isMaximal, compatiblePairs_def]; decide
  have hbr : branchesOf ({2, 3, 4, 6} : Finset ℕ) = {[2, 4], [2, 6], [3, 6]} := branchesOf_2346
  refine ⟨hL, hL ▸ hbr, by simp [sizesOfBranch_cons, sizesStep_cons, sizesStep_nil],
    by simp [sizesOfBranch_cons, sizesStep_cons, sizesStep_nil],
    by simp [sizesOfBranch_cons, sizesStep_cons, sizesStep_nil],
    ⟨[3, 6], 0, hbr ▸ by simp, by simp, rfl, rfl⟩, ⟨[2, 6], 0, hbr ▸ by simp, by simp, rfl, rfl⟩,
    ⟨[2, 4], 0, hbr ▸ by simp, by simp, rfl, rfl⟩, by simp, by simp, by simp⟩

/-! ### Worked Example 2: Non-Maximal `12 × 12` Matrix (`Article.tex:313-348, 623-645`) -/

/-- Explicit `12 × 12` non-maximal matrix from `\label{ex: non_max_mat_12}`
(`Article.tex:317-346`), having `1` at `(0, 0)` and `(3, 0)` and `0` elsewhere. -/
def exNonMaxMat12 : Matrix (Fin 12) (Fin 12) BoolSemifield :=
  Matrix.of fun i j ↦ if ((i : ℕ) = 0 ∨ (i : ℕ) = 3) ∧ (j : ℕ) = 0 then 1 else 0

theorem exNonMaxMat12_def :
    exNonMaxMat12 = Matrix.of fun i j : Fin 12 ↦
      if ((i : ℕ) = 0 ∨ (i : ℕ) = 3) ∧ (j : ℕ) = 0 then 1 else 0 := by rfl

@[simp]
theorem exNonMaxMat12_apply (i j : Fin 12) :
    exNonMaxMat12 i j = if ((i : ℕ) = 0 ∨ (i : ℕ) = 3) ∧ (j : ℕ) = 0 then 1 else 0 := by rfl

/-- Prime factorizations `(3, 4)` and `(2, 2, 3)` of `exNonMaxMat12` (`Article.tex:317-348`). -/
theorem exNonMaxMat12_primeFactorizations :
    let L3 : Matrix (Fin 3) (Fin 3) BoolSemifield :=
      Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0
    let R4 : Matrix (Fin 4) (Fin 4) BoolSemifield :=
      Matrix.of fun i j ↦ if ((i : ℕ) = 0 ∨ (i : ℕ) = 3) ∧ (j : ℕ) = 0 then 1 else 0
    let F2a : Matrix (Fin 2) (Fin 2) BoolSemifield :=
      Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 else 0
    let F2b : Matrix (Fin 2) (Fin 2) BoolSemifield :=
      Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0
    IsPrimeFactorization exNonMaxMat12 [⟨3, L3⟩, ⟨4, R4⟩] ∧
      IsPrimeFactorization exNonMaxMat12 [⟨2, F2a⟩, ⟨2, F2b⟩, ⟨3, L3⟩] := by
  intro L3 R4 F2a F2b
  let R03 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 3
  let Eq0 : ℕ → Prop := fun k ↦ k = 0; let T : ℕ → Prop := fun _ ↦ True
  have hR4_prime : IsPrimeMatrix R4 := by
    rw [isPrimeMatrix_def, isDecomposable_iff_exists_pair]; rintro ⟨p, hp, hpair⟩
    have hcp4 : compatiblePairs 4 = {(2, 2)} := by rw [compatiblePairs_def]; decide
    rw [hcp4, Finset.mem_singleton] at hp; rw [hp] at hpair
    exact not_hasPairFactorization_of_rectangle (by decide : 2 * 2 = 4) (0 : Fin 4) (0 : Fin 4)
      (3 : Fin 4) (0 : Fin 4) (1 : Fin 4) (0 : Fin 4) (by decide) (by decide) (by decide)
      (by decide) (by decide) hpair
  have hfac34 : IsFactorization exNonMaxMat12 [⟨3, L3⟩, ⟨4, R4⟩] :=
    isFactorization_two_of_eq (by decide : 3 * 4 = 12)
      (pairFactor_eq_of_pred (by decide : 3 * 4 = 12) exNonMaxMat12 L3 R4 R03 Eq0 Eq0 Eq0 R03 Eq0
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun k hk ↦ by dsimp [R03, Eq0]; omega) (fun k hk ↦ by dsimp [Eq0]; omega))
  have hfac223 : IsFactorization exNonMaxMat12 [⟨2, F2a⟩, ⟨2, F2b⟩, ⟨3, L3⟩] :=
    isFactorization_three_of_pred (by decide : 2 * (2 * 3) = 12) exNonMaxMat12
      F2a F2b L3 R03 Eq0 Eq0 Eq0 T Eq0 Eq0 Eq0 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ by simp [F2b, T, Eq0]) (fun _ _ ↦ rfl)
      (fun k hk ↦ by dsimp [R03, Eq0, T]; simp only [true_and]; omega)
      (fun k hk ↦ by dsimp [Eq0]; omega)
  rw [isPrimeFactorization_def, isPrimeFactorization_def]
  refine ⟨⟨by decide, hfac34, ?_⟩, ⟨by decide, hfac223, ?_⟩⟩
  · rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    exacts [⟨by decide, isPrimeMatrix_of_prime (by decide) _⟩, ⟨by decide, hR4_prime⟩]
  · rintro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact ⟨by decide, isPrimeMatrix_of_prime (by decide) _⟩

/-- `exNonMaxMat12` does not admit a `(6, 2)` factorization (four-entry rectangle obstruction)
and hence is not maximal (`Article.tex:626`). -/
theorem exNonMaxMat12_not_isMaximal :
    ¬ HasPairFactorization exNonMaxMat12 6 2 ∧ ¬ IsMaximalMatrix exNonMaxMat12 := by
  have h62 : ¬ HasPairFactorization exNonMaxMat12 6 2 :=
    not_hasPairFactorization_of_rectangle (by decide : 6 * 2 = 12)
      (0 : Fin 12) (0 : Fin 12) (3 : Fin 12) (0 : Fin 12) (1 : Fin 12) (0 : Fin 12)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h62, fun hmax ↦ h62 (((isMaximalMatrix_def _).mp hmax).2 (6, 2) ?_)⟩
  rw [mem_compatiblePairs_iff]; decide

/-- Left-index set `{2, 3, 4}`, branches `{[2, 4], [3]}`, arrow `2 → 4` of weight `2`, and
isolated vertex `3` for `exNonMaxMat12` (`Article.tex:626-645`, `example_2-1.png`). -/
theorem exNonMaxMat12_graph_summary :
    leftIndices exNonMaxMat12 = {2, 3, 4} ∧
      branchesOf (leftIndices exNonMaxMat12) = {[2, 4], [3]} ∧
      (∃ e24 : DecompArrow {2, 3, 4} ⟨2, by decide⟩ ⟨4, by decide⟩, arrowWeight e24 = 2) ∧
      IsIsolatedVertex (⟨3, by decide⟩ : DecompVertex {2, 3, 4}) := by
  obtain ⟨hp34, hp223⟩ := exNonMaxMat12_primeFactorizations
  have h26_43 := (twoFact_to_threeFact exNonMaxMat12).mpr
    ((hasFactorization_def _ _).mpr ⟨_, rfl, ((isPrimeFactorization_def _ _).mp hp223).2.1⟩)
  have h34 : HasPairFactorization exNonMaxMat12 3 4 :=
    hasPairFactorization_of_cons ((isPrimeFactorization_def _ _).mp hp34).2.1
  have hcp : compatiblePairs 12 = {(2, 6), (3, 4), (4, 3), (6, 2)} := by
    rw [compatiblePairs_def]; decide
  have hfp : factorPairs exNonMaxMat12 = {(2, 6), (3, 4), (4, 3)} :=
    factorPairs_eq_filter exNonMaxMat12 _ _ hcp (by decide)
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> [exact h26_43.1; exact h34; exact h26_43.2])
      (fun p hp hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hn
        rcases hp with rfl | rfl | rfl | rfl <;> simp_all [exNonMaxMat12_not_isMaximal.1])
  have hL : leftIndices exNonMaxMat12 = {2, 3, 4} := by
    rw [leftIndices_def, hfp, leftIndicesOf_def]; decide
  let L : Finset ℕ := {2, 3, 4}
  have h4 : branchesFrom L 4 = {[4]} := branchesFrom_nil
  have h3 : branchesFrom L 3 = {[3]} := branchesFrom_nil
  have h2 : branchesFrom L 2 = {[2, 4]} := by rw [branchesFrom_one h4]; decide
  have hbr : branchesOf L = {[2, 4], [3]} := by rw [branchesOf_two h2 h3]; decide
  refine ⟨hL, hL ▸ hbr, ⟨⟨[2, 4], 0, hbr ▸ by simp, by simp, rfl, rfl⟩, by simp⟩, ?_⟩
  rw [decompGraph_isolated_vertex_iff]
  intro b hb hmem; rw [hbr] at hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> [simp at hmem; rfl]

/-! ### Worked Example 3: Maximal `24 × 24` Branches (`Article.tex:719-767`, `example_3-1.png`) -/

/-- Branch enumeration, factor-size tuples, and parallel multigraph arrows for `n = 24` maximal
matrices (`\label{ex: max_mat_24}`, `Article.tex:719-767`, `example_3-1.png`), instantiated at
`1 : Matrix (Fin 24) (Fin 24) BoolSemifield`. -/
theorem exMaxMat24Branches :
    let I24 : Matrix (Fin 24) (Fin 24) BoolSemifield := 1
    let L : Finset ℕ := {2, 3, 4, 6, 8, 12}
    leftIndices I24 = L ∧
      branchesOf L = {[2, 4, 8], [2, 4, 12], [2, 6, 12], [3, 6, 12]} ∧
      (branchesOf L).card = 4 ∧ sizesOfBranch 24 [2, 4, 8] = [2, 2, 2, 3] ∧
      sizesOfBranch 24 [2, 4, 12] = [2, 2, 3, 2] ∧ sizesOfBranch 24 [2, 6, 12] = [2, 3, 2, 2] ∧
      sizesOfBranch 24 [3, 6, 12] = [3, 2, 2, 2] ∧
      (∃ e1 e2 : DecompArrow L ⟨2, by decide⟩ ⟨4, by decide⟩,
        e1 ≠ e2 ∧ arrowWeight e1 = 2 ∧ arrowWeight e2 = 2) ∧
      (∃ f1 f2 : DecompArrow L ⟨6, by decide⟩ ⟨12, by decide⟩,
        f1 ≠ f2 ∧ arrowWeight f1 = 2 ∧ arrowWeight f2 = 2) := by
  intro I24 L
  have hmax : IsMaximalMatrix I24 :=
    identity_isMaximalMatrix ⟨(2, 12), by rw [mem_compatiblePairs_iff]; decide⟩
  have hL : leftIndices I24 = L := by
    rw [leftIndices_eq_of_isMaximal hmax, compatiblePairs_def]; decide
  have h12 : branchesFrom L 12 = {[12]} := branchesFrom_nil
  have h8 : branchesFrom L 8 = {[8]} := branchesFrom_nil
  have h6 : branchesFrom L 6 = {[6, 12]} := by rw [branchesFrom_one h12]; decide
  have h4 : branchesFrom L 4 = {[4, 8], [4, 12]} := by rw [branchesFrom_two h8 h12]; decide
  have h3 : branchesFrom L 3 = {[3, 6, 12]} := by rw [branchesFrom_one h6]; decide
  have h2 : branchesFrom L 2 = {[2, 4, 8], [2, 4, 12], [2, 6, 12]} := by
    rw [branchesFrom_two h4 h6]; decide
  have hbr : branchesOf L = {[2, 4, 8], [2, 4, 12], [2, 6, 12], [3, 6, 12]} := by
    rw [branchesOf_two h2 h3]; decide
  refine ⟨hL, hbr, by rw [hbr]; decide, by simp [sizesOfBranch_cons, sizesStep_cons, sizesStep_nil],
    by simp [sizesOfBranch_cons, sizesStep_cons, sizesStep_nil],
    by simp [sizesOfBranch_cons, sizesStep_cons, sizesStep_nil],
    by simp [sizesOfBranch_cons, sizesStep_cons, sizesStep_nil],
    ⟨⟨[2, 4, 8], 0, hbr ▸ by simp, by simp, rfl, rfl⟩,
      ⟨[2, 4, 12], 0, hbr ▸ by simp, by simp, rfl, rfl⟩,
      fun h ↦ by have := congrArg DecompArrow.branch h; simp at this, by simp, by simp⟩,
    ⟨⟨[2, 6, 12], 1, hbr ▸ by simp, by simp, rfl, rfl⟩,
      ⟨[3, 6, 12], 1, hbr ▸ by simp, by simp, rfl, rfl⟩,
      fun h ↦ by have := congrArg DecompArrow.branch h; simp at this, by simp, by simp⟩⟩

/-! ### Worked Example 4: Kronecker Square of a Maximal `6 × 6` Matrix (`Article.tex:771-800`) -/

/-- Maximal `6 × 6` matrix from `\label{ex: mat_36}` (`Article.tex:773-798`), having `1` in
columns `0` and `2` across all rows. -/
def exSixBySixMaximal : Matrix (Fin 6) (Fin 6) BoolSemifield :=
  Matrix.of fun _ j ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = 2 then 1 else 0

theorem exSixBySixMaximal_def :
    exSixBySixMaximal =
      Matrix.of fun _ j : Fin 6 ↦ if (j : ℕ) = 0 ∨ (j : ℕ) = 2 then 1 else 0 := by rfl

@[simp]
theorem exSixBySixMaximal_apply (i j : Fin 6) :
    exSixBySixMaximal i j = if (j : ℕ) = 0 ∨ (j : ℕ) = 2 then 1 else 0 := by rfl

/-- `exSixBySixMaximal` admits both `(2, 3)` and `(3, 2)` factorizations (`Article.tex:774-798`)
and is therefore maximal. -/
theorem exSixBySixMaximal_isMaximal : IsMaximalMatrix exSixBySixMaximal := by
  let C6 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 2; let Eq0 : ℕ → Prop := fun k ↦ k = 0
  let C01 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 1
  have h23 := hasPairFactorization_of_col_pred (by decide : 2 * 3 = 6) exSixBySixMaximal
    C6 Eq0 C6 (fun _ _ ↦ rfl) (fun k hk ↦ by dsimp [C6, Eq0]; omega)
  have h32 := hasPairFactorization_of_col_pred (by decide : 3 * 2 = 6) exSixBySixMaximal
    C6 C01 Eq0 (fun _ _ ↦ rfl) (fun k hk ↦ by dsimp [C6, C01, Eq0]; omega)
  have hcp : compatiblePairs 6 = {(2, 3), (3, 2)} := by rw [compatiblePairs_def]; decide
  rw [isMaximalMatrix_def]
  refine ⟨(isDecomposable_iff_exists_pair _).mpr ⟨(2, 3), by rw [hcp]; simp, h23⟩, ?_⟩
  intro p hp; rw [hcp] at hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> [exact h23; exact h32]

/-- `36 × 36` Kronecker square `exSixBySixMaximal ⊗ exSixBySixMaximal` (`\label{ex: mat_36}`,
`Article.tex:799`). -/
def exMat36 : Matrix (Fin 36) (Fin 36) BoolSemifield :=
  kroneckerReindex exSixBySixMaximal exSixBySixMaximal

theorem exMat36_def :
    exMat36 = kroneckerReindex exSixBySixMaximal exSixBySixMaximal := by rfl

@[simp]
theorem exMat36_apply (i j : Fin 36) :
    exMat36 i j =
      if (j : ℕ) = 0 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 12 ∨ (j : ℕ) = 14 then 1 else 0 := by
  rw [exMat36_def, kroneckerReindex_apply, exSixBySixMaximal_apply, exSixBySixMaximal_apply,
    ite_mul_ite_one_zero]
  dsimp [Fin.divNat, Fin.modNat]; have hj := j.isLt
  have hiff : (((j : ℕ) / 6 = 0 ∨ (j : ℕ) / 6 = 2) ∧ ((j : ℕ) % 6 = 0 ∨ (j : ℕ) % 6 = 2)) ↔
      ((j : ℕ) = 0 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 12 ∨ (j : ℕ) = 14) := by omega
  simp only [hiff]

/-- Non-maximality and missing `(2, 2, 3, 3)` factorization of `exMat36` (`Article.tex:799-800`):
`4 ∉ leftIndices exMat36` by the rectangle obstruction `(0, 0), (0, 12)` vs `(0, 3)`, refuting
`HasFactorization exMat36 [2, 2, 3, 3]` and `IsMaximalMatrix exMat36`. -/
theorem exMat36_not_maximal :
    ¬ HasPairFactorization exMat36 4 9 ∧ 4 ∉ leftIndices exMat36 ∧
      ¬ HasFactorization exMat36 [2, 2, 3, 3] ∧ ¬ IsMaximalMatrix exMat36 := by
  have h49 : ¬ HasPairFactorization exMat36 4 9 :=
    not_hasPairFactorization_of_rectangle (by decide : 4 * 9 = 36)
      (0 : Fin 36) (0 : Fin 36) (0 : Fin 36) (12 : Fin 36) (0 : Fin 36) (3 : Fin 36)
      (by decide) (by decide) (by simp) (by simp) (by simp)
  have h4not : 4 ∉ leftIndices exMat36 := by
    rw [mem_leftIndices_iff]; rintro ⟨r, hr⟩
    obtain ⟨hcp, hpair⟩ := mem_factorPairs_iff.mp hr
    have hr9 : r = 9 := Nat.mul_left_cancel (by decide : 0 < 4) (mem_compatiblePairs_iff.mp hcp).1
    exact h49 (hr9 ▸ hpair)
  have h2233 : ¬ HasFactorization exMat36 [2, 2, 3, 3] := fun hfac ↦
    h49 ((cor_fact2 (l := 2) (r := 3) (ps := [2, 3]) exMat36).mpr hfac 1)
  exact ⟨h49, h4not, h2233, fun hmax ↦
    h49 (((isMaximalMatrix_def _).mp hmax).2 (4, 9) (by rw [mem_compatiblePairs_iff]; decide))⟩

/-- Branch structure of `exMat36` (`Article.tex:799-800`, `example_4-1.png`):
`leftIndices exMat36 = {2, 3, 6, 9, 12, 18}`, giving `5` branches against the maximal multinomial
bound `Nat.multinomial 36.primeFactors (fun p ↦ 36.factorization p) = 6`. -/
theorem exMat36_branches_and_count :
    leftIndices exMat36 = {2, 3, 6, 9, 12, 18} ∧
      branchesOf (leftIndices exMat36) =
        {[2, 6, 12], [2, 6, 18], [3, 6, 12], [3, 6, 18], [3, 9, 18]} ∧
      (branchesOf (leftIndices exMat36)).card = 5 ∧
      Nat.multinomial (36 : ℕ).primeFactors (fun p ↦ (36 : ℕ).factorization p) = 6 ∧
      (branchesOf (leftIndices exMat36)).card <
        Nat.multinomial (36 : ℕ).primeFactors (fun p ↦ (36 : ℕ).factorization p) := by
  let C36 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 2 ∨ k = 12 ∨ k = 14
  let Eq0 : ℕ → Prop := fun k ↦ k = 0; let C02 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 2
  let C03 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 3; let C01 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 1
  let C0167 : ℕ → Prop := fun k ↦ k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7
  have hA : ∀ i j : Fin 36, exMat36 i j = if C36 j.1 then 1 else 0 :=
    fun i j ↦ by simp [exMat36_apply, C36]
  have mkp := fun (a b : ℕ) (hm : a * b = 36) (C₁ C₂ : ℕ → Prop)
      [DecidablePred C₁] [DecidablePred C₂]
      (hC : ∀ k < 36, C36 k ↔ C₁ (k / b) ∧ C₂ (k % b)) ↦
    hasPairFactorization_of_col_pred hm exMat36 C36 C₁ C₂ hA hC
  have h2_18 := mkp 2 18 (by decide) Eq0 C36 fun k hk ↦ by dsimp [C36, Eq0]; omega
  have h3_12 := mkp 3 12 (by decide) C01 C02 fun k hk ↦ by dsimp [C36, C01, C02]; omega
  have h6_6 := mkp 6 6 (by decide) C02 C02 fun k hk ↦ by dsimp [C36, C02]; omega
  have h9_4 := mkp 9 4 (by decide) C03 C02 fun k hk ↦ by dsimp [C36, C03, C02]; omega
  have h12_3 := mkp 12 3 (by decide) (fun k ↦ k = 0 ∨ k = 4) C02 fun k hk ↦ by
    dsimp [C36, C02]; omega
  have h18_2 := mkp 18 2 (by decide) C0167 Eq0 fun k hk ↦ by dsimp [C36, C0167, Eq0]; omega
  have hcp : compatiblePairs 36 =
      {(2, 18), (3, 12), (4, 9), (6, 6), (9, 4), (12, 3), (18, 2)} := by
    rw [compatiblePairs_def]; decide
  have hfp : factorPairs exMat36 = {(2, 18), (3, 12), (6, 6), (9, 4), (12, 3), (18, 2)} :=
    factorPairs_eq_filter exMat36 _ _ hcp (by decide)
      (fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          [exact h2_18; exact h3_12; exact h6_6; exact h9_4; exact h12_3; exact h18_2])
      (fun p hp hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hn
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all [exMat36_not_maximal.1])
  have hL : leftIndices exMat36 = {2, 3, 6, 9, 12, 18} := by
    rw [leftIndices_def, hfp, leftIndicesOf_def]; decide
  let L : Finset ℕ := {2, 3, 6, 9, 12, 18}
  have h18 : branchesFrom L 18 = {[18]} := branchesFrom_nil
  have h12 : branchesFrom L 12 = {[12]} := branchesFrom_nil
  have h9 : branchesFrom L 9 = {[9, 18]} := by rw [branchesFrom_one h18]; decide
  have h6 : branchesFrom L 6 = {[6, 12], [6, 18]} := by rw [branchesFrom_two h12 h18]; decide
  have h3 : branchesFrom L 3 = {[3, 6, 12], [3, 6, 18], [3, 9, 18]} := by
    rw [branchesFrom_two h6 h9]; decide
  have h2 : branchesFrom L 2 = {[2, 6, 12], [2, 6, 18]} := by rw [branchesFrom_one h6]; decide
  have hbr : branchesOf L = {[2, 6, 12], [2, 6, 18], [3, 6, 12], [3, 6, 18], [3, 9, 18]} := by
    rw [branchesOf_two h2 h3]; decide
  have h36 : (36 : ℕ) = 2 ^ 2 * 3 ^ 2 := by norm_num
  have hpf36 : (36 : ℕ).primeFactors = {2, 3} := by
    rw [h36, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_pow 2 (by norm_num), Nat.primeFactors_pow 3 (by norm_num),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]; rfl
  have hfac2 : (36 : ℕ).factorization 2 = 2 ∧ (36 : ℕ).factorization 3 = 2 := by
    rw [h36, Nat.factorization_mul (by norm_num) (by norm_num), Nat.factorization_pow 2 2,
      Nat.factorization_pow 3 2, Nat.Prime.factorization (by decide),
      Nat.Prime.factorization (by decide)]; simp
  have hmult : Nat.multinomial (36 : ℕ).primeFactors (fun p ↦ (36 : ℕ).factorization p) = 6 := by
    rw [hpf36, Nat.binomial_eq_choose (by decide : (2 : ℕ) ≠ 3), hfac2.1, hfac2.2]; decide
  exact ⟨hL, hL ▸ hbr, by rw [hL, hbr]; decide, hmult, by rw [hL, hbr, hmult]; decide⟩

end WorkedExamples

end Papers.arxiv_2510_25292
