module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jonathan Chapman and Akshat Mudgal, "Counting 2 x 2 integer matrices with a given determinant",
   arXiv:2509.20259, https://arxiv.org/abs/2509.20259. Original paper copyright (c) 2026
   Jonathan Chapman and Akshat Mudgal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2509_20259.Basic

import Papers.arxiv_2509_20259.Auxiliary
import Papers.arxiv_2509_20259.Preliminary
import Papers.arxiv_2509_20259.MainTheorem
import Papers.arxiv_2509_20259.TotientAsymptotics

/-!
# Counting $2 \times 2$ Integer Matrices with a Given Determinant: Error Term Lower Bound

This module formalizes Theorem 1.2 of Chapman and Mudgal
(`arXiv:2509.20259`), establishing that for any $\delta \in (0, 1]$, any sufficiently large
$N \in \mathbb{N}$ (depending on $\delta$), and every $h \in \mathbb{N}$ in the range
$N^{1 + \delta} \le h \le 2 N^2$, the error term $E_{\ell^\infty}(h, N)$ satisfies
$E_{\ell^\infty}(h, N) \le -c h$ and hence $|E_{\ell^\infty}(h, N)| \gg h$ under standard Lean
axioms.

## Main declarations

* `exists_detCountError_le_neg`:
  signed lower bound $E_{\ell^\infty}(h, N) \le -c h$ for $N^{1 + \delta} \le h \le 2 N^2$ and
  sufficiently large $N$ depending on $\delta \in (0, 1]$.
* `exists_le_abs_detCountError`:
  Theorem 1.2, proving $|E_{\ell^\infty}(h, N)| \ge c h$ in the regime
  $N^{1 + \delta} \le h \le 2 N^2$ for sufficiently large $N$ depending on $\delta \in (0, 1]$.

## Source correspondence

* `Paper_1.tex` (`arXiv:2509.20259`):
  - Statement of Theorem 1.2 (`\label{prop1.5}`, `Paper_1.tex`, lines 227--230).
  - Proof of Theorem 1.2 (`Paper_1.tex`, lines 410--429).
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Reduced Line-Count Sum and Pointwise Excess Bounds -/

/-- The reduced coprime line-count sum
$8 \sum_{d \mid h,\, d \le N} \sum_{1 \le v < u \le N / d,\, (u, v) = 1} r_{u,v}(h / d)$. -/
private noncomputable def reducedDetCount (h N : ℕ) : ℝ :=
  8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
        (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)

/-- Non-negativity of $\tilde{r}_{u,v}(h / d) - r_{u,v}(h / d)$ for valid divisors $d \mid h$
and $1 \le v < u$. -/
private lemma approxLineCount_sub_restrictedLineCount_nonneg {h N d u v : ℕ}
    (hh : 1 ≤ h) (hd : d ∈ h.divisors.filter (fun d ↦ d ≤ N))
    (hv : 1 ≤ v) (hvu : v < u) :
    (0 : ℝ) ≤ (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) -
      (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hh
  have hhd_pos : (1 : ℤ) ≤ ((h / d : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hh hd.1.1) hd_pos
  have hle : (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) ≤
      (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast restrictedLineCount_le_approxLineCount (N := N) hv hvu hhd_pos
  linarith

/-- Pointwise excess lower bound $\tilde{r}_{u,v}(h) - r_{u,v}(h) \ge N / u$ when $1 \le v < u$,
$\gcd(u, v) = 1$, $50 u \le N$, and $2 N u < h$. -/
private lemma approxLineCount_sub_restrictedLineCount_ge_div {N h u v : ℕ}
    (hv : 1 ≤ v) (hvu : v < u) (hcop : u.Coprime v)
    (huN : 50 * u ≤ N) (huh : 2 * N * u < h) :
    (N : ℝ) / (u : ℝ) ≤
      (approxLineCount N u v (h : ℤ) : ℝ) - (restrictedLineCount N u v (h : ℤ) : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hv.trans hvu.le
  have hgt : (N : ℤ) * ((u : ℤ) + (v : ℤ)) < (h : ℤ) := by
    have h1 : (N : ℤ) * ((u : ℤ) + (v : ℤ)) < (N : ℤ) * (2 * (u : ℤ)) := by
      have hvu_z : (v : ℤ) < (u : ℤ) := by exact_mod_cast hvu
      have hN_nonneg : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
      nlinarith
    have h2 : (N : ℤ) * (2 * (u : ℤ)) < (h : ℤ) := by
      have h2' : ((2 * N * u : ℕ) : ℤ) < (h : ℤ) := by exact_mod_cast huh
      push_cast at h2'
      linarith
    linarith
  have hr_zero : restrictedLineCount N u v (h : ℤ) = 0 :=
    restrictedLineCount_eq_zero_of_gt (N := N) hv hvu hgt
  have happ_abs := abs_approxLineCount_sub_le (N := N) hv hvu hcop (h : ℤ)
  rw [abs_le] at happ_abs
  have hfive_le : (5 : ℝ) ≤ (N : ℝ) / (u : ℝ) := by
    rw [le_div_iff₀ hu_pos]
    exact_mod_cast (by omega : 5 * u ≤ N)
  have htwo_div : 2 * (N : ℝ) / (u : ℝ) = (N : ℝ) / (u : ℝ) + (N : ℝ) / (u : ℝ) := by ring
  rw [hr_zero, Nat.cast_zero, sub_zero]
  linarith [happ_abs.1]

/-- For $u \ge 2$, the number of $v \in [1, u)$ coprime to $u$ equals $\varphi(u)$. -/
private lemma card_Ico_coprime_eq_totient {u : ℕ} (hu : 2 ≤ u) :
    ((Finset.Ico 1 u).filter (fun v ↦ u.Coprime v)).card = u.totient := by
  rw [Nat.totient_eq_card_coprime u]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  refine ⟨fun ⟨⟨_, hvu⟩, hcop⟩ ↦ ⟨hvu, hcop⟩, fun ⟨hvu, hcop⟩ ↦ ?_⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hcop
    omega
  exact ⟨⟨by omega, hvu⟩, hcop⟩

/-- Single-$u$ excess lower bound
$\sum_{1 \le v < u,\, (u, v) = 1} (\tilde{r}_{u,v}(h) - r_{u,v}(h)) \ge N \varphi(u) / u$
when $2 \le u$, $50 u \le N$, and $2 N u < h$. -/
private lemma sum_approx_sub_restricted_ge_totient_div {N h u : ℕ}
    (hu : 2 ≤ u) (huN : 50 * u ≤ N) (huh : 2 * N * u < h) :
    (N : ℝ) * ((u.totient : ℝ) / (u : ℝ)) ≤
      ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
        ((approxLineCount N u v (h : ℤ) : ℝ) - (restrictedLineCount N u v (h : ℤ) : ℝ)) := by
  calc (N : ℝ) * ((u.totient : ℝ) / (u : ℝ))
      = (((Finset.Ico 1 u).filter (fun v ↦ u.Coprime v)).card : ℝ) * ((N : ℝ) / (u : ℝ)) := by
          rw [card_Ico_coprime_eq_totient hu]
          ring
    _ = ∑ _v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v), ((N : ℝ) / (u : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
          ((approxLineCount N u v (h : ℤ) : ℝ) - (restrictedLineCount N u v (h : ℤ) : ℝ)) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_Ico] at hv
          exact approxLineCount_sub_restrictedLineCount_ge_div hv.1.1 hv.1.2 hv.2 huN huh

/-- Restricting the excess $\tilde{T}(h, N) - R(h, N)$ to $d = 1$ and $2 \le u \le h / (100 N)$. -/
private lemma approxDetCount_sub_reduced_ge_sum_totient {N h : ℕ}
    (hN : 1 ≤ N) (hh : 1 ≤ h) (hhN : h ≤ 2 * N ^ 2) :
    8 * (N : ℝ) *
        (∑ u ∈ Finset.Icc 2 ⌊(h : ℝ) / (100 * (N : ℝ))⌋₊,
          (u.totient : ℝ) / (u : ℝ)) ≤
      (approxDetCount h N : ℝ) - reducedDetCount h N := by
  set M := ⌊(h : ℝ) / (100 * (N : ℝ))⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hexpand :
      (approxDetCount h N : ℝ) - reducedDetCount h N =
        8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
          ∑ u ∈ Finset.Icc 1 (N / d),
            ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
              ((approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) -
                (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) := by
    rw [approxDetCount_def, reducedDetCount]
    push_cast
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (fun x : ℝ ↦ 8 * x) (Finset.sum_congr rfl fun d _ ↦ ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  have hone_mem : 1 ∈ h.divisors.filter (fun d ↦ d ≤ N) :=
    Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), hN⟩
  have hd1_le := Finset.single_le_sum
    (f := fun d ↦ ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
        ((approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) -
          (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)))
    (fun d hd ↦ Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ by
      simp only [Finset.mem_filter, Finset.mem_Ico] at hv
      exact approxLineCount_sub_restrictedLineCount_nonneg hh hd hv.1.1 hv.1.2)
    hone_mem
  simp only [Nat.div_one] at hd1_le
  have hu_bounds :
      ∀ u ∈ Finset.Icc 2 M, 50 * u ≤ N ∧ 2 * N * u < h := by
    intro u hu
    simp only [Finset.mem_Icc] at hu
    have hu_le_div : (u : ℝ) ≤ (h : ℝ) / (100 * (N : ℝ)) :=
      (by exact_mod_cast hu.2 : (u : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le (by positivity))
    have h100 : (100 : ℝ) * (N : ℝ) * (u : ℝ) ≤ (h : ℝ) := by
      rw [le_div_iff₀ (by positivity)] at hu_le_div
      linarith
    have hhN_r : (h : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hhN
    have h50_r : 50 * (u : ℝ) ≤ (N : ℝ) := by
      have hmul : 50 * (u : ℝ) * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
      exact le_of_mul_le_mul_right hmul hN_pos
    have h2Nu_r : 2 * (N : ℝ) * (u : ℝ) < (h : ℝ) := by linarith
    exact ⟨by exact_mod_cast h50_r, by exact_mod_cast h2Nu_r⟩
  have hsub : Finset.Icc 2 M ⊆ Finset.Icc 1 N := by
    intro u hu
    have huN := (hu_bounds u hu).1
    simp only [Finset.mem_Icc] at hu ⊢
    omega
  have hsum_u :
      (N : ℝ) * ∑ u ∈ Finset.Icc 2 M, (u.totient : ℝ) / (u : ℝ) ≤
        ∑ u ∈ Finset.Icc 1 N,
          ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
            ((approxLineCount N u v (h : ℤ) : ℝ) -
              (restrictedLineCount N u v (h : ℤ) : ℝ)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u hu ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦
        Finset.sum_nonneg fun v hv ↦ ?_)
    · simp only [Finset.mem_Icc] at hu
      rcases hu_bounds u (Finset.mem_Icc.mpr hu) with ⟨huN, huh⟩
      exact sum_approx_sub_restricted_ge_totient_div hu.1 huN huh
    · simp only [Finset.mem_filter, Finset.mem_Ico] at hv
      simpa only [Nat.div_one] using
        approxLineCount_sub_restrictedLineCount_nonneg hh hone_mem hv.1.1 hv.1.2
  have hstep1 :
      8 * (N : ℝ) * ∑ u ∈ Finset.Icc 2 M, (u.totient : ℝ) / (u : ℝ) ≤
        8 * ∑ u ∈ Finset.Icc 1 N,
          ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
            ((approxLineCount N u v (h : ℤ) : ℝ) -
              (restrictedLineCount N u v (h : ℤ) : ℝ)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsum_u (by positivity)
  have hstep2 :
      8 * ∑ u ∈ Finset.Icc 1 N,
          ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
            ((approxLineCount N u v (h : ℤ) : ℝ) -
              (restrictedLineCount N u v (h : ℤ) : ℝ)) ≤
        8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
          ∑ u ∈ Finset.Icc 1 (N / d),
            ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
              ((approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) -
                (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hd1_le (by positivity)
  exact hstep1.trans (hstep2.trans hexpand.symm.le)

/-! ### Asymptotic Lower Bound for the Truncated Totient Sum -/

/-- For all sufficiently large $M \in \mathbb{N}$,
$\sum_{2 \le u \le M} \varphi(u) / u \ge (3 / \pi^2) M$. -/
private lemma exists_nat_sum_Icc_two_totient_div_ge :
    ∃ M₀ : ℕ, 4 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
      (3 / Real.pi ^ 2) * (M : ℝ) ≤ ∑ u ∈ Finset.Icc 2 M, (u.totient : ℝ) / (u : ℝ) := by
  rcases exists_abs_sum_totient_div_sub_le with ⟨C, hC, htot⟩
  set K : ℝ := (Real.pi ^ 2 / 3) * (2 * Real.sqrt 2 * C + 1) + 1
  refine ⟨max 4 ⌈K ^ 2⌉₊, le_max_left 4 _, fun M hM ↦ ?_⟩
  have hM4 : 4 ≤ M := (le_max_left 4 _).trans hM
  have hM_r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith [show (0 : ℝ) ≤ (Real.pi ^ 2 / 3) *
    (2 * Real.sqrt 2 * C + 1) by positivity [Real.pi_pos]]
  have hK_pos : 0 < K := by linarith
  have hK_sq_le : K ^ 2 ≤ (M : ℝ) :=
    (Nat.le_ceil (K ^ 2)).trans (by exact_mod_cast (le_max_right 4 _).trans hM)
  have hK_le_sqrt : K ≤ Real.sqrt (M : ℝ) := by
    calc K = Real.sqrt (K ^ 2) := (Real.sqrt_sq hK_pos.le).symm
      _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hK_sq_le
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := hK_ge1.trans hK_le_sqrt
  have hlog_le : Real.log ((M : ℝ) + 2) ≤ 2 * Real.sqrt 2 * Real.sqrt (M : ℝ) := by
    have h1 : Real.log ((M : ℝ) + 2) ≤ ((M : ℝ) + 2) ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) :=
      Real.log_le_rpow_div (by linarith) (by norm_num)
    have h2 : ((M : ℝ) + 2) ^ ((1 : ℝ) / 2) = Real.sqrt ((M : ℝ) + 2) :=
      (Real.sqrt_eq_rpow ((M : ℝ) + 2)).symm
    have h3 : Real.sqrt ((M : ℝ) + 2) ≤ Real.sqrt 2 * Real.sqrt (M : ℝ) := by
      calc Real.sqrt ((M : ℝ) + 2)
          ≤ Real.sqrt (2 * (M : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 2 * Real.sqrt (M : ℝ) := Real.sqrt_mul (by norm_num) (M : ℝ)
    linarith
  have herr_le : C * Real.log ((M : ℝ) + 2) + 1 ≤ (3 / Real.pi ^ 2) * (M : ℝ) := by
    have hpi2 : 0 < Real.pi ^ 2 := by positivity [Real.pi_pos]
    have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt (by linarith)
    have hlin : (2 * Real.sqrt 2 * C + 1) ≤ (3 / Real.pi ^ 2) * Real.sqrt (M : ℝ) := by
      have hK_sub : (Real.pi ^ 2 / 3) * (2 * Real.sqrt 2 * C + 1) ≤ Real.sqrt (M : ℝ) := by
        dsimp [K] at hK_le_sqrt; linarith
      have hmul := mul_le_mul_of_nonneg_left hK_sub (by positivity : (0 : ℝ) ≤ 3 / Real.pi ^ 2)
      have hcancel : (3 / Real.pi ^ 2) * ((Real.pi ^ 2 / 3) * (2 * Real.sqrt 2 * C + 1)) =
          2 * Real.sqrt 2 * C + 1 := by field_simp [hpi2.ne']
      linarith
    calc C * Real.log ((M : ℝ) + 2) + 1
        ≤ C * (2 * Real.sqrt 2 * Real.sqrt (M : ℝ)) + 1 := by gcongr
      _ ≤ (2 * Real.sqrt 2 * C + 1) * Real.sqrt (M : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
      _ ≤ ((3 / Real.pi ^ 2) * Real.sqrt (M : ℝ)) * Real.sqrt (M : ℝ) :=
          mul_le_mul_of_nonneg_right hlin (Real.sqrt_nonneg _)
      _ = (3 / Real.pi ^ 2) * (M : ℝ) := by rw [mul_assoc, hsq]
  have hsplit :
      (∑ u ∈ Finset.Icc 1 M, (u.totient : ℝ) / (u : ℝ)) =
        1 + ∑ u ∈ Finset.Icc 2 M, (u.totient : ℝ) / (u : ℝ) := by
    have hset : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
    simp
  have habs := htot M (by omega)
  rw [abs_le, hsplit] at habs
  have h6 : (6 / Real.pi ^ 2) * (M : ℝ) = 2 * ((3 / Real.pi ^ 2) * (M : ℝ)) := by ring
  linarith [habs.1]

/-! ### Theorem 1.2: Error Term Lower Bound -/

/-- **Theorem 1.2** (signed form, `Paper_1.tex`, lines 227--230, 410--429):
there exists an absolute constant $c > 0$ such that for every $\delta \in (0, 1]$, there exists
$N_0 \ge 1$ such that for all $N \ge N_0$ and every $h \in \mathbb{N}$ satisfying
$N^{1 + \delta} \le h \le 2 N^2$, $E_{\ell^\infty}(h, N) \le -c h$. -/
theorem exists_detCountError_le_neg :
    ∃ c > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ h : ℕ, (N : ℝ) ^ (1 + δ) ≤ (h : ℝ) → h ≤ 2 * N ^ 2 →
          detCountError h N ≤ -(c * (h : ℝ)) := by
  refine ⟨9 / (100 * Real.pi ^ 2), by positivity [Real.pi_pos], fun δ hδ0 hδ1 ↦ ?_⟩
  rcases exists_nat_sum_Icc_two_totient_div_ge with ⟨M₀, hM₀4, hsum_M₀⟩
  rcases exists_abs_matrixDetCount_sub_reduced_le (half_pos hδ0) with ⟨C₁, hC₁, hred⟩
  rcases exists_abs_approxDetCount_sub_mainTerm_le (half_pos hδ0) with ⟨C₂, hC₂, hmain⟩
  set B : ℝ := max (100 * (M₀ : ℝ)) ((100 * Real.pi ^ 2 * (C₁ + C₂)) / 9) + 1
  refine ⟨max 2 ⌈B ^ (2 / δ)⌉₊, le_trans (by omega) (le_max_left 2 _), fun N hN h hh_lo hh_hi ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hB_pos : 0 < B := by positivity [Real.pi_pos]
  have hN_rpow_half : B ≤ (N : ℝ) ^ (δ / 2) := by
    have h1 : B ^ (2 / δ) ≤ (N : ℝ) :=
      (Nat.le_ceil (B ^ (2 / δ))).trans (by exact_mod_cast (le_max_right 2 _).trans hN)
    have h2 : (B ^ (2 / δ)) ^ (δ / 2) ≤ (N : ℝ) ^ (δ / 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    have h3 : (B ^ (2 / δ)) ^ (δ / 2) = B := by
      rw [← Real.rpow_mul hB_pos.le]
      have hexp : (2 / δ) * (δ / 2) = (1 : ℝ) := by field_simp [hδ0.ne']
      rw [hexp, Real.rpow_one]
    linarith
  have hN_rpow_full : B ≤ (N : ℝ) ^ δ :=
    hN_rpow_half.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
  have hh_ge_rpow : (N : ℝ) * (N : ℝ) ^ δ ≤ (h : ℝ) := by
    have hsplit : (N : ℝ) ^ (1 + δ) = (N : ℝ) * (N : ℝ) ^ δ := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    linarith
  have hh1 : 1 ≤ h := by
    have h1 : (1 : ℝ) ≤ (h : ℝ) := by
      have hNδ1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN_ge1 hδ0.le
      nlinarith
    exact_mod_cast h1
  have hh_le_sq : (N : ℝ) ^ (1 + δ) ≤ (N : ℝ) ^ 2 := by
    have hle1 : (N : ℝ) ^ δ ≤ (N : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN_ge1 hδ1
    have hsplit : (N : ℝ) ^ (1 + δ) = (N : ℝ) * (N : ℝ) ^ δ := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    nlinarith
  have hdiv_ge : (M₀ : ℝ) ≤ (h : ℝ) / (100 * (N : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hB1 : 100 * (M₀ : ℝ) ≤ B := by
      dsimp [B]
      linarith [le_max_left (100 * (M₀ : ℝ)) ((100 * Real.pi ^ 2 * (C₁ + C₂)) / 9)]
    nlinarith
  set M := ⌊(h : ℝ) / (100 * (N : ℝ))⌋₊
  have hM0_le_M : M₀ ≤ M := Nat.le_floor hdiv_ge
  have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₀4.trans hM0_le_M
  have hM_gt : (3 / 4) * ((h : ℝ) / (100 * (N : ℝ))) ≤ (M : ℝ) := by
    have hsub := Nat.sub_one_lt_floor ((h : ℝ) / (100 * (N : ℝ)))
    change (h : ℝ) / (100 * (N : ℝ)) - 1 < (M : ℝ) at hsub
    linarith
  have hexcess :
      (18 / (100 * Real.pi ^ 2)) * (h : ℝ) ≤
        (approxDetCount h N : ℝ) - reducedDetCount h N := by
    have h1 := approxDetCount_sub_reduced_ge_sum_totient hN1 hh1 hh_hi
    have h2 := hsum_M₀ M hM0_le_M
    have hpi2 : 0 < Real.pi ^ 2 := by positivity [Real.pi_pos]
    have hmul :
        (18 / (100 * Real.pi ^ 2)) * (h : ℝ) ≤
          8 * (N : ℝ) * ((3 / Real.pi ^ 2) * (M : ℝ)) := by
      have h3 : (3 / Real.pi ^ 2) * ((3 / 4) * ((h : ℝ) / (100 * (N : ℝ)))) ≤
          (3 / Real.pi ^ 2) * (M : ℝ) :=
        mul_le_mul_of_nonneg_left hM_gt (by positivity)
      have h4 : 8 * (N : ℝ) * ((3 / Real.pi ^ 2) * ((3 / 4) * ((h : ℝ) / (100 * (N : ℝ))))) =
          (18 / (100 * Real.pi ^ 2)) * (h : ℝ) := by
        field_simp [hN_pos.ne', hpi2.ne']; ring
      nlinarith
    have h5 : 8 * (N : ℝ) * ((3 / Real.pi ^ 2) * (M : ℝ)) ≤
        8 * (N : ℝ) * ∑ u ∈ Finset.Icc 2 M, (u.totient : ℝ) / (u : ℝ) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    exact hmul.trans (h5.trans h1)
  have herr_upper :
      (C₁ + C₂) * (N : ℝ) ^ (1 + δ / 2) ≤ (9 / (100 * Real.pi ^ 2)) * (h : ℝ) := by
    have hB2 : (100 * Real.pi ^ 2 * (C₁ + C₂)) / 9 ≤ B := by
      dsimp [B]
      linarith [le_max_right (100 * (M₀ : ℝ)) ((100 * Real.pi ^ 2 * (C₁ + C₂)) / 9)]
    have hpi2 : 0 < Real.pi ^ 2 := by positivity [Real.pi_pos]
    have hC_le : C₁ + C₂ ≤ (9 / (100 * Real.pi ^ 2)) * (N : ℝ) ^ (δ / 2) := by
      have hB2' : 100 * Real.pi ^ 2 * (C₁ + C₂) ≤ 9 * (N : ℝ) ^ (δ / 2) := by
        rw [div_le_iff₀ (by norm_num)] at hB2
        linarith
      have hmul :=
        mul_le_mul_of_nonneg_left hB2' (by positivity : (0 : ℝ) ≤ 1 / (100 * Real.pi ^ 2))
      have hl : (1 / (100 * Real.pi ^ 2)) * (100 * Real.pi ^ 2 * (C₁ + C₂)) = C₁ + C₂ := by
        field_simp [hpi2.ne']
      have hr : (1 / (100 * Real.pi ^ 2)) * (9 * (N : ℝ) ^ (δ / 2)) =
          (9 / (100 * Real.pi ^ 2)) * (N : ℝ) ^ (δ / 2) := by ring
      linarith
    have hpow_eq : (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (1 + δ / 2) = (N : ℝ) ^ (1 + δ) := by
      rw [← Real.rpow_add hN_pos]
      ring_nf
    calc (C₁ + C₂) * (N : ℝ) ^ (1 + δ / 2)
        ≤ ((9 / (100 * Real.pi ^ 2)) * (N : ℝ) ^ (δ / 2)) * (N : ℝ) ^ (1 + δ / 2) :=
          mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = (9 / (100 * Real.pi ^ 2)) * ((N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (1 + δ / 2)) := by ring
      _ = (9 / (100 * Real.pi ^ 2)) * (N : ℝ) ^ (1 + δ) := by rw [hpow_eq]
      _ ≤ (9 / (100 * Real.pi ^ 2)) * (h : ℝ) :=
          mul_le_mul_of_nonneg_left (hh_lo.trans' (by linarith [hh_le_sq])) (by positivity)
  have h1 : (matrixDetCount (h : ℤ) N : ℝ) - reducedDetCount h N ≤
      C₁ * (N : ℝ) ^ (1 + δ / 2) := (abs_le.mp (hred h N hh1 hh_hi)).2
  have h2 := (abs_le.mp (hmain h N hh1 hh_hi)).2
  have hdecomp :
      detCountError h N =
        ((matrixDetCount (h : ℤ) N : ℝ) - reducedDetCount h N) -
          ((approxDetCount h N : ℝ) - reducedDetCount h N) +
          ((approxDetCount h N : ℝ) - detCountMainTerm h N) := by
    rw [detCountError_def]
    ring
  have hnine :
      (18 / (100 * Real.pi ^ 2)) * (h : ℝ) =
        2 * ((9 / (100 * Real.pi ^ 2)) * (h : ℝ)) := by ring
  linarith

/-- **Theorem 1.2** (`\label{prop1.5}`, `Paper_1.tex`, lines 227--230, 410--429):
there exists an absolute constant $c > 0$ such that for every $\delta \in (0, 1]$, there exists
$N_0 \ge 1$ such that for all $N \ge N_0$ and every $h \in \mathbb{N}$ satisfying
$N^{1 + \delta} \le h \le 2 N^2$, $c h \le |E_{\ell^\infty}(h, N)|$. -/
theorem exists_le_abs_detCountError :
    ∃ c > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        ∀ h : ℕ, (N : ℝ) ^ (1 + δ) ≤ (h : ℝ) → h ≤ 2 * N ^ 2 →
          c * (h : ℝ) ≤ |detCountError h N| := by
  rcases exists_detCountError_le_neg with ⟨c, hc, hbound⟩
  refine ⟨c, hc, fun δ hδ0 hδ1 ↦ ?_⟩
  rcases hbound δ hδ0 hδ1 with ⟨N₀, hN₀, hN_bound⟩
  refine ⟨N₀, hN₀, fun N hN h hh_lo hh_hi ↦ ?_⟩
  have hneg := hN_bound N hN h hh_lo hh_hi
  exact (le_neg.mp hneg).trans (neg_le_abs _)

end Papers.arxiv_2509_20259
