module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Priestley, Petros Wallden, "A
   Practically Scalable Approach to the Closest Vector Problem for Sieving via QAOA with Fixed
   Angles", arXiv:2503.08403, https://arxiv.org/abs/2503.08403, DOI:
   https://doi.org/10.1088/2058-9565/ae4cc6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08403.Lattices
public import Papers.arxiv_2503_08403.Sieving

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reducing Sieving to a Closest Vector Problem on the Prime Lattice

This module formalizes Section 3 (`main.tex:294-344`) of Priestley and Wallden
(`arXiv:2503.08403`), following Schnorr's prime-lattice reduction:

* Prime lattice basis `B_{n,c} ∈ ℝ^{(n+1) × n}` (`primeLatticeMatrix`, `main.tex:299-310`) with
  diagonal weights `f(i) = ⌈σ(i)/2⌉` and logarithmic bottom row `scale * ln p_j` (instantiated
  with `scale = N^c` in `main.tex:307` and `scale = 10^c` in `main.tex:343`).
* Target vector `t = (0, ..., 0, scale * ln N)ᵀ` (`primeTarget`, `main.tex:312-318`), including
  the proof that `t ∉ Span(B_{n,c})` for `N > 1` and `scale ≠ 0`, while orthogonal projection
  invariance (`isCVPSolution_iff_starProjection`) preserves exact CVP minimizers.
* Exact objective decomposition (`norm_sq_primeLattice_sub_target`), lattice discreteness and
  lower bound `λ_1 ≥ 1`, and permutation count bound `≤ n!`.
* Section 3.1 (`main.tex:320-335`, Eq. 9): extraction of coprime `p_n`-smooth integers `(u, v)`
  from integer lattice coordinates `e ∈ ℤ^n`, exact logarithmic identity
  `|ln(u / (v N))| = ε`, exact residual identity `u - v N = v N (e^δ - 1)`, upper bound
  `|u - v N| ≤ v N (e^ε - 1)`, and reduction to `IsSmoothRelationPair`.
-/

public section

namespace Papers.arxiv_2503_08403

open ZLattice

/-! ### Section 3: Prime lattice `B_{n,c}` and target vector `t` -/

/-- The `i`-th unpermuted diagonal weight `⌈(i + 1) / 2⌉` (`main.tex:310`), zero-indexed. -/
def primeDiagWeight {n : ℕ} (i : Fin n) : ℝ :=
  (((i.val + 2) / 2 : ℕ) : ℝ)

/-- `primeDiagWeight i` equals the ceiling `⌈(i + 1) / 2⌉` (`main.tex:310`). -/
theorem primeDiagWeight_eq_ceil {n : ℕ} (i : Fin n) :
    primeDiagWeight i = (⌈((i.val + 1 : ℝ) / 2)⌉ : ℝ) := by
  set k : ℕ := i.val
  set q : ℕ := (k + 2) / 2
  have hceil : ⌈(((k : ℝ) + 1) / 2)⌉ = (q : ℤ) := by
    rw [Int.ceil_eq_iff]
    have h1 : q * 2 ≤ k + 2 := Nat.div_mul_le_self (k + 2) 2
    have h2 : k + 1 ≤ q * 2 := by omega
    have h1' : (q : ℝ) * 2 ≤ (k : ℝ) + 2 := by exact_mod_cast h1
    have h2' : (k : ℝ) + 1 ≤ (q : ℝ) * 2 := by exact_mod_cast h2
    constructor <;> push_cast <;> linarith
  rw [primeDiagWeight, show (((i.val + 2) / 2 : ℕ) : ℝ) = (q : ℝ) from rfl, hceil]
  push_cast
  rfl

/-- Every prime-lattice diagonal weight is at least `1`. -/
theorem one_le_primeDiagWeight {n : ℕ} (i : Fin n) : 1 ≤ primeDiagWeight i := by
  rw [primeDiagWeight]
  have h : 1 ≤ (i.val + 2) / 2 := by omega
  exact_mod_cast h

/-- Every prime-lattice diagonal weight is positive. -/
theorem primeDiagWeight_pos {n : ℕ} (i : Fin n) : 0 < primeDiagWeight i :=
  lt_of_lt_of_le one_pos (one_le_primeDiagWeight i)

/-- The prime-lattice basis matrix `B_{n,c} ∈ ℝ^{(n+1) × n}` (`main.tex:301-310`) parameterized
by a permutation `σ ∈ S_n` of `{⌈1/2⌉, ..., ⌈n/2⌉}` and a precision scale `scale`
(`N^c` in `main.tex:307`, or `10^c` in `main.tex:343`). -/
noncomputable def primeLatticeMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) (scale : ℝ) :
    Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun r j =>
    Fin.lastCases (scale * Real.log (nthPrime j.val))
      (fun i : Fin n => if i = j then primeDiagWeight (σ i) else 0) r

@[simp]
theorem primeLatticeMatrix_castSucc (n : ℕ) (σ : Equiv.Perm (Fin n)) (scale : ℝ)
    (i j : Fin n) :
    primeLatticeMatrix n σ scale i.castSucc j =
      if i = j then primeDiagWeight (σ i) else 0 := by
  simp [primeLatticeMatrix]

@[simp]
theorem primeLatticeMatrix_last (n : ℕ) (σ : Equiv.Perm (Fin n)) (scale : ℝ) (j : Fin n) :
    primeLatticeMatrix n σ scale (Fin.last n) j = scale * Real.log (nthPrime j.val) := by
  simp [primeLatticeMatrix]

/-- The prime lattice `L(B_{n,c}) ⊆ ℝ^{n+1}` (`main.tex:299`). -/
noncomputable def primeLattice (n : ℕ) (σ : Equiv.Perm (Fin n)) (scale : ℝ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (n + 1))) :=
  latticeOfMatrix (primeLatticeMatrix n σ scale)

/-- The CVP target vector `t = (0, ..., 0, scale * ln N)ᵀ ∈ ℝ^{n+1}` (`main.tex:312-318`). -/
noncomputable def primeTarget (n : ℕ) (scale : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (scale * Real.log N) (fun _ : Fin n => (0 : ℝ)))

@[simp]
theorem primeTarget_castSucc (n : ℕ) (scale : ℝ) (N : ℕ) (i : Fin n) :
    (primeTarget n scale N).ofLp i.castSucc = 0 := by
  simp [primeTarget]

@[simp]
theorem primeTarget_last (n : ℕ) (scale : ℝ) (N : ℕ) :
    (primeTarget n scale N).ofLp (Fin.last n) = scale * Real.log N := by
  simp [primeTarget]

/-- The columns of the prime-lattice matrix `B_{n,c}` are linearly independent in `ℝ^{n+1}` for
every `n`, permutation `σ`, and scale `scale`. -/
theorem linearIndependent_cols_primeLatticeMatrix (n : ℕ) (σ : Equiv.Perm (Fin n)) (scale : ℝ) :
    LinearIndependent ℝ (matrixCols (primeLatticeMatrix n σ scale)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hj := congrFun (congrArg WithLp.ofLp hg) j.castSucc
  have hsum :
      (∑ k : Fin n, g k • matrixCols (primeLatticeMatrix n σ scale) k).ofLp j.castSucc =
        g j * primeDiagWeight (σ j) := by
    simp [Finset.sum_ite_eq]
  rw [hsum, WithLp.ofLp_zero, Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_right (primeDiagWeight_pos (σ j)).ne'

/-- The prime lattice `L(B_{n,c})` is a discrete rank-`n` Euclidean lattice in `ℝ^{n+1}`. -/
theorem discreteTopology_primeLattice (n : ℕ) (σ : Equiv.Perm (Fin n)) (scale : ℝ) :
    DiscreteTopology (primeLattice n σ scale) :=
  discreteTopology_latticeOfMatrix _ (linearIndependent_cols_primeLatticeMatrix n σ scale)

/-- Every nonzero vector in the prime lattice `L(B_{n,c})` has Euclidean norm at least `1`;
hence `λ_1(L(B_{n,c})) ≥ 1` for `n ≥ 1`. -/
theorem one_le_minimum_primeLattice {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) (scale : ℝ) :
    1 ≤ ZLattice.minimum (primeLattice n σ scale) := by
  have h0_mem : matrixCols (primeLatticeMatrix n σ scale) ⟨0, hn⟩ ∈ primeLattice n σ scale := by
    rw [primeLattice, mem_latticeOfMatrix_iff]
    refine ⟨Pi.single ⟨0, hn⟩ 1, ?_⟩
    simp
  have h0_ne : matrixCols (primeLatticeMatrix n σ scale) ⟨0, hn⟩ ≠ 0 :=
    (linearIndependent_cols_primeLatticeMatrix n σ scale).ne_zero ⟨0, hn⟩
  have hL : primeLattice n σ scale ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨_, h0_mem, h0_ne⟩
  rw [ZLattice.le_minimum_iff hL]
  intro v hv hv0
  rw [primeLattice, mem_latticeOfMatrix_iff] at hv
  rcases hv with ⟨e, rfl⟩
  have hex : ∃ j : Fin n, e j ≠ 0 := by
    by_contra hno
    push Not at hno
    apply hv0
    simp [hno]
  obtain ⟨j, hj⟩ := hex
  have hcoord :
      (∑ k : Fin n, e k • matrixCols (primeLatticeMatrix n σ scale) k).ofLp j.castSucc =
        (e j : ℝ) * primeDiagWeight (σ j) := by
    rw [sum_zsmul_matrixCols_ofLp]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have he1 : (1 : ℝ) ≤ |(e j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have hf1 : 1 ≤ primeDiagWeight (σ j) := one_le_primeDiagWeight (σ j)
  calc
    (1 : ℝ) ≤ |(e j : ℝ)| * primeDiagWeight (σ j) := by nlinarith
    _ = |(e j : ℝ) * primeDiagWeight (σ j)| := by
        rw [abs_mul, abs_of_pos (primeDiagWeight_pos (σ j))]
    _ = ‖(∑ k : Fin n, e k • matrixCols (primeLatticeMatrix n σ scale) k).ofLp j.castSucc‖ := by
        rw [hcoord, Real.norm_eq_abs]
    _ ≤ ‖∑ k : Fin n, e k • matrixCols (primeLatticeMatrix n σ scale) k‖ :=
        PiLp.norm_apply_le _ j.castSucc

/-- Formalization note witness (`main.tex:207, 312-318`): for every `N > 1` and `scale ≠ 0`,
the prime-lattice target vector `t = (0, ..., 0, scale * ln N)ᵀ` does **not** lie in
`Span(B_{n,c})` (unlike the standing phrase `t ∈ Span(B)` in Definition 2.8); by
`isCVPSolution_iff_starProjection`, the CVP for `t` still coincides with the CVP for its
orthogonal projection onto `Span(B_{n,c})`. -/
theorem primeTarget_not_mem_span (n : ℕ) (σ : Equiv.Perm (Fin n)) {scale : ℝ} (hscale : scale ≠ 0)
    {N : ℕ} (hN : 1 < N) :
    primeTarget n scale N ∉
      Submodule.span ℝ (Set.range (matrixCols (primeLatticeMatrix n σ scale))) := by
  intro hmem
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hmem
  rcases hmem with ⟨x, hx⟩
  have hx0 : ∀ j : Fin n, x j = 0 := by
    intro j
    have hj := congrFun (congrArg WithLp.ofLp hx) j.castSucc
    have hsum :
        (∑ k : Fin n, x k • matrixCols (primeLatticeMatrix n σ scale) k).ofLp j.castSucc =
          x j * primeDiagWeight (σ j) := by
      simp [Finset.sum_ite_eq]
    rw [hsum, primeTarget_castSucc] at hj
    exact (mul_eq_zero.mp hj).resolve_right (primeDiagWeight_pos (σ j)).ne'
  have hlast := congrFun (congrArg WithLp.ofLp hx) (Fin.last n)
  simp only [hx0, zero_smul, Finset.sum_const_zero, WithLp.ofLp_zero, Pi.zero_apply,
    primeTarget_last] at hlast
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  exact mul_ne_zero hscale hlog.ne' hlast.symm

/-- Exact squared-distance decomposition on the prime lattice: for integer coordinates
`e : Fin n → ℤ`, `‖B_{n,c} e - t‖²` splits into the weighted norm of `e` plus
`scale² * (∑_j e_j ln p_j - ln N)²`. -/
theorem norm_sq_primeLattice_sub_target (n : ℕ) (σ : Equiv.Perm (Fin n)) (scale : ℝ) (N : ℕ)
    (e : Fin n → ℤ) :
    ‖(∑ j : Fin n, e j • matrixCols (primeLatticeMatrix n σ scale) j) -
        primeTarget n scale N‖ ^ 2 =
      (∑ j : Fin n, primeDiagWeight (σ j) ^ 2 * (e j : ℝ) ^ 2) +
        scale ^ 2 * (∑ j : Fin n, (e j : ℝ) * Real.log (nthPrime j.val) - Real.log N) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hcoord :
        (∑ j : Fin n, e j • matrixCols (primeLatticeMatrix n σ scale) j).ofLp i.castSucc =
          (e i : ℝ) * primeDiagWeight (σ i) := by
      rw [sum_zsmul_matrixCols_ofLp]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, hcoord, primeTarget_castSucc, sub_zero,
      Real.norm_eq_abs, sq_abs]
    ring
  · have hlast :
        (∑ j : Fin n, e j • matrixCols (primeLatticeMatrix n σ scale) j).ofLp (Fin.last n) =
          scale * ∑ j : Fin n, (e j : ℝ) * Real.log (nthPrime j.val) := by
      rw [sum_zsmul_matrixCols_ofLp, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, primeLatticeMatrix_last]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [WithLp.ofLp_sub, Pi.sub_apply, hlast, primeTarget_last, Real.norm_eq_abs, sq_abs]
    ring

/-- The number of distinct diagonal weight profiles `f = primeDiagWeight ∘ σ` arising from
permutations `σ ∈ S_n` is at most `n!` (`main.tex:310`). -/
theorem card_primeDiagProfiles_le (n : ℕ) :
    (Finset.univ.image
        (fun σ : Equiv.Perm (Fin n) => fun i : Fin n => primeDiagWeight (σ i))).card ≤
      Nat.factorial n := by
  calc
    (Finset.univ.image
        (fun σ : Equiv.Perm (Fin n) => fun i : Fin n => primeDiagWeight (σ i))).card
      ≤ (Finset.univ : Finset (Equiv.Perm (Fin n))).card := Finset.card_image_le
    _ = Nat.factorial n := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-! ### Section 3.1: Suitability of approximation and sr-pair extraction -/

/-- The positive-exponent smooth integer `u = ∏_{e_j ≥ 0} p_j^{e_j}` (`main.tex:329`). -/
noncomputable def posSmoothProd {n : ℕ} (e : Fin n → ℤ) : ℕ :=
  ∏ j : Fin n, if 0 ≤ e j then nthPrime j.val ^ (e j).toNat else 1

/-- The negative-exponent smooth integer `v = ∏_{e_j < 0} p_j^{-e_j}` (`main.tex:329`, with
the negative-exponent index condition `e_j < 0`). -/
noncomputable def negSmoothProd {n : ℕ} (e : Fin n → ℤ) : ℕ :=
  ∏ j : Fin n, if e j < 0 then nthPrime j.val ^ (-e j).toNat else 1

/-- The logarithmic approximation error `ε = |∑_{j=1}^n e_j ln p_j - ln N|`
(`eq:form-of-solution-to-CVP`, `main.tex:326`). -/
noncomputable def logApproxErr {n : ℕ} (e : Fin n → ℤ) (N : ℕ) : ℝ :=
  |∑ j : Fin n, (e j : ℝ) * Real.log (nthPrime j.val) - Real.log N|

/-- `posSmoothProd e` is `p_n`-smooth. -/
theorem posSmoothProd_isSmoothNat {n : ℕ} (e : Fin n → ℤ) :
    IsSmoothNat n (posSmoothProd e) := by
  refine isSmoothNat_of_eq_prod (fun j => if 0 ≤ e j then (e j).toNat else 0) ?_
  rw [posSmoothProd]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- `negSmoothProd e` is `p_n`-smooth. -/
theorem negSmoothProd_isSmoothNat {n : ℕ} (e : Fin n → ℤ) :
    IsSmoothNat n (negSmoothProd e) := by
  refine isSmoothNat_of_eq_prod (fun j => if e j < 0 then (-e j).toNat else 0) ?_
  rw [negSmoothProd]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- `posSmoothProd e` is positive. -/
theorem posSmoothProd_pos {n : ℕ} (e : Fin n → ℤ) : 0 < posSmoothProd e :=
  pos_of_isSmoothNat (posSmoothProd_isSmoothNat e)

/-- `negSmoothProd e` is positive. -/
theorem negSmoothProd_pos {n : ℕ} (e : Fin n → ℤ) : 0 < negSmoothProd e :=
  pos_of_isSmoothNat (negSmoothProd_isSmoothNat e)

/-- `posSmoothProd e` and `negSmoothProd e` are coprime (their prime supports are disjoint). -/
theorem coprime_posSmoothProd_negSmoothProd {n : ℕ} (e : Fin n → ℤ) :
    Nat.Coprime (posSmoothProd e) (negSmoothProd e) := by
  rw [posSmoothProd, negSmoothProd]
  refine Nat.coprime_prod_left_iff.mpr fun j _ => Nat.coprime_prod_right_iff.mpr fun k _ => ?_
  by_cases hjk : j = k
  · subst hjk
    by_cases h0 : 0 ≤ e j
    · have hnot : ¬ e j < 0 := not_lt.mpr h0
      simp [h0, hnot]
    · simp [h0]
  · split_ifs
    · refine (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ ?_))
      exact ((prime_nthPrime j.val).coprime_iff_not_dvd).mpr fun hdvd =>
        hjk (Fin.ext (strictMono_nthPrime.injective
          ((Nat.prime_dvd_prime_iff_eq (prime_nthPrime j.val) (prime_nthPrime k.val)).mp hdvd)))
    · exact Nat.coprime_one_right _
    · exact Nat.coprime_one_left _
    · exact Nat.coprime_one_left _

/-- Exact logarithmic identity for `(posSmoothProd e, negSmoothProd e)`:
`ln(u / (v * N)) = ∑_j e_j ln p_j - ln N` for every `N > 0`. -/
theorem log_posSmoothProd_div_negSmoothProd {n : ℕ} (e : Fin n → ℤ) {N : ℕ} (hN : 0 < N) :
    Real.log ((posSmoothProd e : ℝ) / ((negSmoothProd e : ℝ) * (N : ℝ))) =
      ∑ j : Fin n, (e j : ℝ) * Real.log (nthPrime j.val) - Real.log N := by
  have hu_pos : (0 : ℝ) < (posSmoothProd e : ℝ) := by exact_mod_cast posSmoothProd_pos e
  have hv_pos : (0 : ℝ) < (negSmoothProd e : ℝ) := by exact_mod_cast negSmoothProd_pos e
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [Real.log_div hu_pos.ne' (mul_pos hv_pos hN_pos).ne', Real.log_mul hv_pos.ne' hN_pos.ne']
  have hlog_u : Real.log (posSmoothProd e : ℝ) =
      ∑ j : Fin n, (if 0 ≤ e j then (e j : ℝ) * Real.log (nthPrime j.val) else 0) := by
    have hcast : (posSmoothProd e : ℝ) =
        ∏ j : Fin n, (if 0 ≤ e j then (nthPrime j.val : ℝ) ^ (e j).toNat else 1) := by
      rw [posSmoothProd]; push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h0
      · rw [Real.log_pow]
        have htoNat : ((e j).toNat : ℝ) = (e j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
        rw [htoNat]
      · simp
    · intro j _
      split_ifs
      · exact pow_ne_zero _ (by exact_mod_cast nthPrime_ne_zero j.val)
      · exact one_ne_zero
  have hlog_v : Real.log (negSmoothProd e : ℝ) =
      ∑ j : Fin n, (if e j < 0 then (-e j : ℝ) * Real.log (nthPrime j.val) else 0) := by
    have hcast : (negSmoothProd e : ℝ) =
        ∏ j : Fin n, (if e j < 0 then (nthPrime j.val : ℝ) ^ (-e j).toNat else 1) := by
      rw [negSmoothProd]; push_cast
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h0
      · rw [Real.log_pow]
        have htoNat : ((-e j).toNat : ℝ) = (-e j : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -e j)
        rw [htoNat]
      · simp
    · intro j _
      split_ifs
      · exact pow_ne_zero _ (by exact_mod_cast nthPrime_ne_zero j.val)
      · exact one_ne_zero
  rw [hlog_u, hlog_v]
  have hsub_sum :
      (∑ j : Fin n, if 0 ≤ e j then (e j : ℝ) * Real.log (nthPrime j.val) else 0) -
        (∑ j : Fin n, if e j < 0 then (-e j : ℝ) * Real.log (nthPrime j.val) else 0) =
        ∑ j : Fin n, (e j : ℝ) * Real.log (nthPrime j.val) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : 0 ≤ e j
    · have hnot : ¬ e j < 0 := not_lt.mpr h0
      simp [h0, hnot]
    · have hlt : e j < 0 := lt_of_not_ge h0
      simp [h0, hlt]
  linarith

/-- Section 3.1 (`main.tex:329`): `|ln(u / (v * N))| = ε`. -/
theorem abs_log_div_eq_logApproxErr {n : ℕ} (e : Fin n → ℤ) {N : ℕ} (hN : 0 < N) :
    |Real.log ((posSmoothProd e : ℝ) / ((negSmoothProd e : ℝ) * (N : ℝ)))| =
      logApproxErr e N := by
  rw [log_posSmoothProd_div_negSmoothProd e hN, logApproxErr]

/-- Section 3.1 (`main.tex:329`): exact residual identity
`u - v * N = v * N * (exp δ - 1)` where `δ = ∑_j e_j ln p_j - ln N`. -/
theorem sub_mul_eq_exp_sub_one {n : ℕ} (e : Fin n → ℤ) {N : ℕ} (hN : 0 < N) :
    (posSmoothProd e : ℝ) - (negSmoothProd e : ℝ) * (N : ℝ) =
      (negSmoothProd e : ℝ) * (N : ℝ) *
        (Real.exp (∑ j : Fin n, (e j : ℝ) * Real.log (nthPrime j.val) - Real.log N) - 1) := by
  have hu_pos : (0 : ℝ) < (posSmoothProd e : ℝ) := by exact_mod_cast posSmoothProd_pos e
  have hv_pos : (0 : ℝ) < (negSmoothProd e : ℝ) := by exact_mod_cast negSmoothProd_pos e
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < (negSmoothProd e : ℝ) * (N : ℝ) := mul_pos hv_pos hN_pos
  rw [← log_posSmoothProd_div_negSmoothProd e hN, Real.exp_log (div_pos hu_pos hden)]
  field_simp [hden.ne']

/-- Section 3.1 (`main.tex:329`): magnitude bound `|u - v * N| ≤ v * N * (exp ε - 1)`. -/
theorem abs_sub_mul_le_exp_logApproxErr {n : ℕ} (e : Fin n → ℤ) {N : ℕ} (hN : 0 < N) :
    |(posSmoothProd e : ℝ) - (negSmoothProd e : ℝ) * (N : ℝ)| ≤
      (negSmoothProd e : ℝ) * (N : ℝ) * (Real.exp (logApproxErr e N) - 1) := by
  set δ : ℝ := ∑ j : Fin n, (e j : ℝ) * Real.log (nthPrime j.val) - Real.log N
  have hvN : 0 ≤ (negSmoothProd e : ℝ) * (N : ℝ) := by positivity
  rw [sub_mul_eq_exp_sub_one e hN, abs_mul, abs_of_nonneg hvN, logApproxErr]
  refine mul_le_mul_of_nonneg_left ?_ hvN
  rcases le_or_gt 0 δ with hδ | hδ
  · rw [abs_of_nonneg hδ, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ))]
  · rw [abs_of_neg hδ, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hδ.le))]
    have hexp_le : Real.exp δ ≤ 1 := Real.exp_le_one_iff.mpr hδ.le
    have hexp_pos : 0 < Real.exp δ := Real.exp_pos δ
    have hmul : Real.exp δ * Real.exp (-δ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : 1 ≤ Real.exp (-δ) := Real.one_le_exp (by linarith)
    nlinarith

/-- A short prime-lattice residual bounds the logarithmic error: `ε ≤ ‖B_{n,c} e - t‖ / scale`. -/
theorem logApproxErr_le_div_scale (n : ℕ) (σ : Equiv.Perm (Fin n)) {scale : ℝ} (hscale : 0 < scale)
    (N : ℕ) (e : Fin n → ℤ) :
    logApproxErr e N ≤
      ‖(∑ j : Fin n, e j • matrixCols (primeLatticeMatrix n σ scale) j) -
        primeTarget n scale N‖ / scale := by
  rw [le_div_iff₀ hscale]
  have hsq := norm_sq_primeLattice_sub_target n σ scale N e
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, primeDiagWeight (σ j) ^ 2 * (e j : ℝ) ^ 2 :=
    Finset.sum_nonneg fun j _ => by positivity
  have hbound : (logApproxErr e N * scale) ^ 2 ≤
      ‖(∑ j : Fin n, e j • matrixCols (primeLatticeMatrix n σ scale) j) -
        primeTarget n scale N‖ ^ 2 := by
    rw [hsq, mul_pow, logApproxErr, sq_abs]
    nlinarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hbound

/-- Section 3.1 (`main.tex:329`): whenever `u - v * N` is `p_n`-smooth, `(u, v)` extracted from
prime-lattice coordinates `e : Fin n → ℤ` is a `p_n`-smooth relation pair (`Definition 2.3`). -/
theorem isSmoothRelationPair_of_primeLattice_coeff {n N : ℕ} (e : Fin n → ℤ)
    (hsub : IsSmoothInt n ((posSmoothProd e : ℤ) - (negSmoothProd e : ℤ) * (N : ℤ))) :
    IsSmoothRelationPair n N (posSmoothProd e) (negSmoothProd e) :=
  isSmoothRelationPair_of_smooth (posSmoothProd_isSmoothNat e) (negSmoothProd_isSmoothNat e) hsub

/-! ### Non-degenerate witnesses and Section 3.1 sign note -/

/-- Non-degenerate witness for Section 3: for `n = 2`, `N = 35`, `σ = 1`, `e = (5, 0)`,
`(posSmoothProd e, negSmoothProd e) = (32, 1)` forms a `p_2`-smooth relation pair for `35`,
and satisfies `log |u / (v N)| < 0 < logApproxErr e N` (documenting the missing outer absolute
value in `main.tex:329`). -/
theorem primeLattice_nonvacuity_and_sign_note_35 :
    let e : Fin 2 → ℤ := ![5, 0]
    posSmoothProd e = 32 ∧ negSmoothProd e = 1 ∧
      IsSmoothRelationPair 2 35 (posSmoothProd e) (negSmoothProd e) ∧
      Real.log |(posSmoothProd e : ℝ) / ((negSmoothProd e : ℝ) * 35)| ≠ logApproxErr e 35 := by
  intro e
  have hu : posSmoothProd e = 32 := by
    simp [posSmoothProd, Fin.prod_univ_two, e]
  have hv : negSmoothProd e = 1 := by
    simp [negSmoothProd, Fin.prod_univ_two, e]
  refine ⟨hu, hv, ?_, ?_⟩
  · rw [hu, hv]
    exact sieving_nonvacuity_witness_35.1
  · rw [← abs_log_div_eq_logApproxErr e (by omega : 0 < 35), hu, hv]
    push_cast
    have hpos : (0 : ℝ) < (32 : ℝ) / ((1 : ℝ) * 35) := by norm_num
    have hlt1 : (32 : ℝ) / ((1 : ℝ) * 35) < 1 := by norm_num
    have hlog_neg : Real.log ((32 : ℝ) / ((1 : ℝ) * 35)) < 0 := Real.log_neg hpos hlt1
    rw [abs_of_pos hpos, abs_of_neg hlog_neg]
    linarith

end Papers.arxiv_2503_08403
