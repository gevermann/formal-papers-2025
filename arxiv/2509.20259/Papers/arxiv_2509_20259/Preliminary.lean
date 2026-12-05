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
public import Papers.arxiv_2509_20259.MatrixReduction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Counting $2 \times 2$ Integer Matrices with a Given Determinant: Preliminary Manoeuvres

This module formalizes the congruence approximation and regime bounds in Section 3 of Chapman and
Mudgal (`arXiv:2509.20259`, `\eqref{eqn3.2}` and Lemma 3.1), bounding
$|T(h, N) - \tilde{T}(h, N)| \ll_\varepsilon N^\varepsilon (h + N)$ for $1 \le h \le 2 N^2$.

## Main declarations

* `approxLineCount`, `approxLineCount_def`:
  the congruence count $\tilde{r}_{u,v}(n) = \sum_{y \in [-N, N]} \mathbf{1}_{u \mid v y + n}$.
* `restrictedLineCount_eq_card_y`, `restrictedLineCount_le_approxLineCount`,
  `restrictedLineCount_eq_approxLineCount_of_lt`, `restrictedLineCount_eq_zero_of_gt`,
  `abs_approxLineCount_sub_le`, `approxLineCount_sub_restrictedLineCount_le_card_Ioc`,
  `abs_card_Ioc_approxLine_sub_le`, `approxLineCount_sub_restrictedLineCount_le`,
  `approxLineCount_sub_restrictedLineCount_eq_of_mem_Icc`:
  exact interval characterization of $r_{u,v}(n)$ and the regime identities and estimates for
  $1 \le n < N(u - v)$, $N(u - v) \le n \le N(u + v)$, and $n > N(u + v)$.
* `approxDetCount`, `approxDetCount_def`, `exists_abs_matrixDetCount_sub_approxDetCount_le`:
  the approximate count $\tilde{T}(h, N)$ and Lemma 3.1,
  $|T(h, N) - \tilde{T}(h, N)| \ll_\varepsilon N^\varepsilon (h + N)$.

## Source correspondence

* `Paper_1.tex` (`arXiv:2509.20259`), Section 3:
  - Line counts $r_{u,v}(n)$, $\tilde{r}_{u,v}(n)$ and regime bounds (`Paper_1.tex`,
    lines 330--339, `\eqref{eqn3.2}`).
  - Approximate count $\tilde{T}(h, N)$ and Lemma 3.1 (`Paper_1.tex`, lines 341--368).
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Congruence Line Counts -/

/-- The congruence line count
$\tilde{r}_{u,v}(n) = \sum_{y \in [-N, N]} \mathbf{1}_{u \mid vy + n}$. -/
def approxLineCount (N u v : ℕ) (n : ℤ) : ℕ :=
  ((Finset.Icc (-N : ℤ) N).filter (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card

/-- Definitional unfolding of `approxLineCount`. -/
lemma approxLineCount_def (N u v : ℕ) (n : ℤ) :
    approxLineCount N u v n =
      ((Finset.Icc (-N : ℤ) N).filter (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card :=
  rfl

/-- Congruence characterization of $\tilde{r}_{u,v}(n)$ via $(v \bmod u)^{-1}$. -/
theorem approxLineCount_eq_card_zmod {N u v : ℕ} (hu : 1 ≤ u) (hcop : u.Coprime v) (n : ℤ) :
    approxLineCount N u v n =
      ((Finset.Icc (-N : ℤ) N).filter
        (fun y : ℤ ↦ (y : ZMod u) = -(n : ZMod u) * (v : ZMod u)⁻¹)).card := by
  have : NeZero u := ⟨by omega⟩
  have hv : IsUnit (v : ZMod u) := (ZMod.isUnit_iff_coprime v u).mpr hcop.symm
  rw [approxLineCount_def]; congr 1; ext y
  simp only [Finset.mem_filter, and_congr_right_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; refine fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← one_mul (y : ZMod u), ← ZMod.inv_mul_of_unit _ hv, mul_assoc,
      eq_neg_of_add_eq_zero_left h, mul_comm]
  · rw [h, mul_comm, mul_assoc, ZMod.inv_mul_of_unit _ hv, mul_one, neg_add_cancel]

/-! ### Interval Characterization and Regime Bounds -/

/-- Exact projection of $r_{u,v}(n)$ onto $y \in [-N, N]$ when $1 \le v < u$ and $1 \le n$. -/
theorem restrictedLineCount_eq_card_y {N u v : ℕ} (hv : 1 ≤ v) (hvu : v < u) {n : ℤ}
    (hn : 1 ≤ n) :
    restrictedLineCount N u v n =
      ((Finset.Icc (-N : ℤ) N).filter
        (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n ∧ (v : ℤ) * y ≤ (N : ℤ) * (u : ℤ) - n)).card := by
  rw [restrictedLineCount_def]
  have hu : (1 : ℤ) ≤ u := by exact_mod_cast hv.trans hvu.le
  have hu_ne : (u : ℤ) ≠ 0 := by omega
  have hv0 : (0 : ℤ) ≤ v := by exact_mod_cast Nat.zero_le v
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1.2, ⟨p.1, by linarith [hp.2]⟩, by nlinarith [hp.1.1.2, hp.2]⟩
  · intro p₁ hp₁ p₂ hp₂ hy
    simp only [Finset.mem_filter] at hp₁ hp₂
    rw [hy] at hp₁
    exact Prod.ext (mul_left_cancel₀ hu_ne (by linarith [hp₁.2, hp₂.2])) hy
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy
    rcases hy.2.1 with ⟨x, hx⟩
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hxu : (u : ℤ) * x ≤ (u : ℤ) * (N : ℤ) := by linarith [hy.2.2]
    have hxl : (u : ℤ) * (-(N : ℤ)) ≤ (u : ℤ) * x := by
      have hvu' : (v : ℤ) + 1 ≤ (u : ℤ) := by exact_mod_cast hvu
      nlinarith [hy.1.1, Nat.cast_nonneg (α := ℤ) N]
    exact ⟨⟨⟨by nlinarith, by nlinarith⟩, hy.1⟩, by linarith⟩

/-- Upper bound $r_{u,v}(n) \le \tilde{r}_{u,v}(n)$ for $1 \le v < u$ and $1 \le n$. -/
theorem restrictedLineCount_le_approxLineCount {N u v : ℕ} (hv : 1 ≤ v) (hvu : v < u) {n : ℤ}
    (hn : 1 ≤ n) :
    restrictedLineCount N u v n ≤ approxLineCount N u v n := by
  rw [restrictedLineCount_eq_card_y hv hvu hn, approxLineCount_def]
  refine Finset.card_le_card fun y hy ↦ ?_
  simp only [Finset.mem_filter] at hy ⊢
  exact ⟨hy.1, hy.2.1⟩

/-- Equality $r_{u,v}(n) = \tilde{r}_{u,v}(n)$ in the small-$n$ regime $1 \le n < N(u - v)$. -/
theorem restrictedLineCount_eq_approxLineCount_of_lt {N u v : ℕ} (hv : 1 ≤ v) (hvu : v < u)
    {n : ℤ} (hn1 : 1 ≤ n) (hn2 : n < (N : ℤ) * ((u : ℤ) - (v : ℤ))) :
    restrictedLineCount N u v n = approxLineCount N u v n := by
  rw [restrictedLineCount_eq_card_y hv hvu hn1, approxLineCount_def]
  congr 1; ext y
  simp only [Finset.mem_filter, Finset.mem_Icc, and_congr_right_iff]
  intro hy
  have hv0 : (0 : ℤ) ≤ v := by exact_mod_cast Nat.zero_le v
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by nlinarith [hy.2]⟩⟩

/-- Vanishing $r_{u,v}(n) = 0$ in the large-$n$ regime $n > N(u + v)$. -/
theorem restrictedLineCount_eq_zero_of_gt {N u v : ℕ} (hv : 1 ≤ v) (hvu : v < u) {n : ℤ}
    (hn : (N : ℤ) * ((u : ℤ) + (v : ℤ)) < n) :
    restrictedLineCount N u v n = 0 := by
  rw [restrictedLineCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hmul
  simp only [Finset.mem_product, Finset.mem_Icc] at hp
  have hu : (1 : ℤ) ≤ u := by exact_mod_cast hv.trans hvu.le
  have hv' : (1 : ℤ) ≤ v := by exact_mod_cast hv
  nlinarith [hp.1.2, hp.2.1]

/-- For coprime $u, v$ with $1 \le u$, $u \mid vy + n$ is equivalent to $u \mid y - r$ for a unique
residue $0 \le r < u$. -/
private lemma exists_residue_mod_eq_iff {u v : ℕ} (hu : 1 ≤ u) (hcop : u.Coprime v) (n : ℤ) :
    ∃ r : ℤ, 0 ≤ r ∧ r < (u : ℤ) ∧ ∀ y : ℤ, ((u : ℤ) ∣ (v : ℤ) * y + n) ↔ ((u : ℤ) ∣ y - r) := by
  have : NeZero u := ⟨by omega⟩
  have hv_unit : IsUnit (v : ZMod u) := (ZMod.isUnit_iff_coprime v u).mpr hcop.symm
  let z0 : ZMod u := -(n : ZMod u) * (v : ZMod u)⁻¹
  refine ⟨(z0.val : ℤ), Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt z0), fun y ↦ ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub, ZMod.natCast_zmod_val,
    sub_eq_zero]
  constructor
  · intro h
    have h1 : (v : ZMod u) * (y : ZMod u) = -(n : ZMod u) := eq_neg_of_add_eq_zero_left h
    calc (y : ZMod u) = (v : ZMod u)⁻¹ * ((v : ZMod u) * (y : ZMod u)) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hv_unit, one_mul]
      _ = z0 := by rw [h1, mul_comm]
  · intro h; rw [h]
    calc (v : ZMod u) * (-(n : ZMod u) * (v : ZMod u)⁻¹) + (n : ZMod u)
        = -(((v : ZMod u) * (v : ZMod u)⁻¹) * (n : ZMod u)) + (n : ZMod u) := by ring
      _ = 0 := by rw [ZMod.mul_inv_of_unit _ hv_unit, one_mul, neg_add_cancel]

/-- Exact interval bijection for counting integers $y \in [a, b]$ with $u \mid y - r$. -/
private lemma card_Icc_dvd_sub_eq {u : ℕ} (hu : 1 ≤ u) (r a b : ℤ) :
    ((Finset.Icc a b).filter (fun y ↦ (u : ℤ) ∣ y - r)).card =
      (Finset.Icc (-((r - a) / (u : ℤ))) ((b - r) / (u : ℤ))).card := by
  have hu0 : (0 : ℤ) < u := by exact_mod_cast hu
  refine Finset.card_bij (fun y _ ↦ (y - r) / (u : ℤ)) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy ⊢
    rcases hy.2 with ⟨k, hk⟩
    have hdiv : (y - r) / (u : ℤ) = k := by rw [hk]; exact Int.mul_ediv_cancel_left k (by omega)
    rw [hdiv, neg_le, Int.le_ediv_iff_mul_le hu0, Int.le_ediv_iff_mul_le hu0]
    exact ⟨by nlinarith [hy.1.1], by nlinarith [hy.1.2]⟩
  · intro y₁ hy₁ y₂ hy₂ h
    simp only [Finset.mem_filter] at hy₁ hy₂
    have h1 := Int.mul_ediv_cancel' hy₁.2; have h2 := Int.mul_ediv_cancel' hy₂.2
    rw [h] at h1; linarith
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨r + (u : ℤ) * k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      have hk1 := neg_le.mp hk.1; rw [Int.le_ediv_iff_mul_le hu0] at hk1
      have hk2 := hk.2; rw [Int.le_ediv_iff_mul_le hu0] at hk2
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨k, by ring⟩⟩
    · have hsub : r + (u : ℤ) * k - r = (u : ℤ) * k := by ring
      rw [hsub]; exact Int.mul_ediv_cancel_left k (by omega)

/-- Linear upper and lower bounds for counting solutions to $u \mid vy + n$ in $[a, b]$. -/
private lemma card_Icc_dvd_linear_bounds {u v : ℕ} (hu : 1 ≤ u) (hcop : u.Coprime v)
    (n a b : ℤ) (hab : a ≤ b) :
    ((b - a : ℝ) / (u : ℝ)) - 1 ≤
        (((Finset.Icc a b).filter (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card : ℝ) ∧
      (((Finset.Icc a b).filter (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card : ℝ) ≤
        ((b - a : ℝ) / (u : ℝ)) + 1 := by
  rcases exists_residue_mod_eq_iff hu hcop n with ⟨r, _, _, hr⟩
  have hcongr :
      ((Finset.Icc a b).filter (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card =
        (Finset.Icc (-((r - a) / (u : ℤ))) ((b - r) / (u : ℤ))).card := by
    rw [← card_Icc_dvd_sub_eq hu r a b]; congr 1; exact Finset.filter_congr fun y _ ↦ hr y
  rw [hcongr, Int.card_Icc]
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have hu0 : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  set q₁ : ℤ := (r - a) / (u : ℤ)
  set q₂ : ℤ := (b - r) / (u : ℤ)
  have hq₁_le : (u : ℤ) * q₁ ≤ r - a := Int.mul_ediv_self_le (by omega)
  have hq₁_gt : r - a < (u : ℤ) * q₁ + (u : ℤ) := by
    have := Int.mul_ediv_add_emod (r - a) (u : ℤ); have := Int.emod_lt_of_pos (r - a) hu0; linarith
  have hq₂_le : (u : ℤ) * q₂ ≤ b - r := Int.mul_ediv_self_le (by omega)
  have hq₂_gt : b - r < (u : ℤ) * q₂ + (u : ℤ) := by
    have := Int.mul_ediv_add_emod (b - r) (u : ℤ); have := Int.emod_lt_of_pos (b - r) hu0; linarith
  have hreal_lo : (b - a : ℝ) - (u : ℝ) ≤ (u : ℝ) * ((q₂ + 1 - -q₁ : ℤ) : ℝ) := by
    exact_mod_cast (by linarith : (b - a : ℤ) - (u : ℤ) ≤ (u : ℤ) * (q₂ + 1 - -q₁))
  have hreal_hi : (u : ℝ) * ((q₂ + 1 - -q₁ : ℤ) : ℝ) ≤ (b - a : ℝ) + (u : ℝ) := by
    exact_mod_cast (by linarith : (u : ℤ) * (q₂ + 1 - -q₁) ≤ (b - a : ℤ) + (u : ℤ))
  have hab_real : (0 : ℝ) ≤ (b - a : ℝ) / (u : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (b - a : ℝ) := by exact_mod_cast sub_nonneg.mpr hab
    positivity
  constructor
  · have h1 : ((q₂ + 1 - -q₁ : ℤ) : ℝ) ≤ ((q₂ + 1 - -q₁).toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat (q₂ + 1 - -q₁)
    have h2 : (b - a : ℝ) / (u : ℝ) - 1 ≤ ((q₂ + 1 - -q₁ : ℤ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hu_pos]; linarith
    linarith
  · have htoNat : ((q₂ + 1 - -q₁).toNat : ℝ) = max ((q₂ + 1 - -q₁ : ℤ) : ℝ) 0 := by
      exact_mod_cast Int.ofNat_toNat (q₂ + 1 - -q₁)
    rw [htoNat]
    refine max_le ?_ hab_real
    rw [← sub_le_iff_le_add, le_div_iff₀ hu_pos]
    nlinarith

/-- Uniform estimate $|\tilde{r}_{u,v}(n) - 2N/u| \le 5$ for coprime $1 \le v < u$. -/
theorem abs_approxLineCount_sub_le {N u v : ℕ} (hv : 1 ≤ v) (hvu : v < u) (hcop : u.Coprime v)
    (n : ℤ) :
    |(approxLineCount N u v n : ℝ) - 2 * (N : ℝ) / (u : ℝ)| ≤ 5 := by
  rcases card_Icc_dvd_linear_bounds (hv.trans hvu.le) hcop n (-N : ℤ) (N : ℤ) (by omega) with
    ⟨hlo, hhi⟩
  rw [← approxLineCount_def] at hlo hhi
  have hdiff : ((N : ℤ) : ℝ) - ((-N : ℤ) : ℝ) = 2 * (N : ℝ) := by simp; ring
  rw [hdiff] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

/-- Partition identity `(s.filter p).card + (s.filter (¬ p ·)).card = s.card`. -/
private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : p x <;> simp [hx]

/-- Excess $\tilde{r}_{u,v}(n) - r_{u,v}(n)$ as the cardinality of solutions $y \in [-N, N]$
with $u \mid vy + n$ and $vy > Nu - n$. -/
private lemma approxLineCount_sub_restrictedLineCount_eq_card_filter {N u v : ℕ} (hv : 1 ≤ v)
    (hvu : v < u) {n : ℤ} (hn : 1 ≤ n) :
    approxLineCount N u v n - restrictedLineCount N u v n =
      ((Finset.Icc (-N : ℤ) N).filter
        (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n ∧ (N : ℤ) * (u : ℤ) - n < (v : ℤ) * y)).card := by
  rw [approxLineCount_def, restrictedLineCount_eq_card_y hv hvu hn]
  set S := (Finset.Icc (-N : ℤ) N).filter (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)
  have hpart :=
    card_filter_add_card_filter_not S (fun y ↦ (v : ℤ) * y ≤ (N : ℤ) * (u : ℤ) - n)
  dsimp only [S] at hpart
  rw [Finset.filter_filter] at hpart
  rw [← hpart, add_tsub_cancel_left]
  congr 1; ext y; simp only [Finset.mem_filter, not_le, and_assoc]

/-- Upper bound
$\tilde{r}_{u,v}(n) - r_{u,v}(n) \le \sum_{(Nu - n)/v < y \le N} \mathbf{1}_{u \mid vy + n}$
for $1 \le v < u$ and $1 \le n$. -/
theorem approxLineCount_sub_restrictedLineCount_le_card_Ioc {N u v : ℕ} (hv : 1 ≤ v)
    (hvu : v < u) {n : ℤ} (hn : 1 ≤ n) :
    (approxLineCount N u v n : ℤ) - (restrictedLineCount N u v n : ℤ) ≤
      (((Finset.Ioc (((N : ℤ) * (u : ℤ) - n) / (v : ℤ)) (N : ℤ)).filter
        (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card : ℤ) := by
  have hv0 : (0 : ℤ) < (v : ℤ) := by exact_mod_cast hv
  rw [(Nat.cast_sub (restrictedLineCount_le_approxLineCount (N := N) hv hvu hn)).symm,
    approxLineCount_sub_restrictedLineCount_eq_card_filter (N := N) hv hvu hn]
  refine Int.ofNat_le.mpr (Finset.card_le_card fun y hy ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hy ⊢
  exact ⟨⟨by rw [← not_le, Int.le_ediv_iff_mul_le hv0, mul_comm y]; exact not_le.mpr hy.2.2,
    hy.1.2⟩, hy.2.1⟩

/-- Quantitative estimate for the congruence count in $((Nu - n)/v, N]$ appearing in
`\eqref{eqn3.2}` (`Paper_1.tex`, line 337). -/
theorem abs_card_Ioc_approxLine_sub_le {N u v : ℕ} (hv : 1 ≤ v) (hvu : v < u)
    (hcop : u.Coprime v) (n : ℤ) :
    |(((Finset.Ioc (((N : ℤ) * (u : ℤ) - n) / (v : ℤ)) (N : ℤ)).filter
        (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card : ℝ) -
      if (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ n then
        ((n : ℝ) - (N : ℝ) * ((u : ℝ) - (v : ℝ))) / ((u : ℝ) * (v : ℝ))
      else 0| ≤
      if (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ n then 2 else 0 := by
  have hv0 : (0 : ℤ) < (v : ℤ) := by exact_mod_cast hv
  split_ifs with hreg
  · set q : ℤ := ((N : ℤ) * (u : ℤ) - n) / (v : ℤ)
    set a' : ℤ := q + 1
    have hIoc : Finset.Ioc q (N : ℤ) = Finset.Icc a' (N : ℤ) := by
      ext y; simp only [a', Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [hIoc]
    by_cases ha' : a' ≤ (N : ℤ)
    · have hu : 1 ≤ u := hv.trans hvu.le
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
      have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
      have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      have huv_pos : (0 : ℝ) < (u : ℝ) * (v : ℝ) := mul_pos hu_pos hv_pos
      rcases card_Icc_dvd_linear_bounds hu hcop n a' (N : ℤ) ha' with ⟨hlo, hhi⟩
      push_cast at hlo hhi
      have hq_le : (v : ℤ) * q ≤ (N : ℤ) * (u : ℤ) - n := Int.mul_ediv_self_le (by omega)
      have hq_lt : (N : ℤ) * (u : ℤ) - n < (v : ℤ) * q + (v : ℤ) := by
        have := Int.mul_ediv_add_emod ((N : ℤ) * (u : ℤ) - n) (v : ℤ)
        have := Int.emod_lt_of_pos ((N : ℤ) * (u : ℤ) - n) hv0
        linarith
      have ha'_mul : (v : ℤ) * a' = (v : ℤ) * q + (v : ℤ) := by dsimp [a']; ring
      have ha'_le : (v : ℝ) * (a' : ℝ) ≤ (N : ℝ) * (u : ℝ) - (n : ℝ) + (v : ℝ) := by
        exact_mod_cast (by linarith : (v : ℤ) * a' ≤ (N : ℤ) * (u : ℤ) - n + (v : ℤ))
      have ha'_gt : (N : ℝ) * (u : ℝ) - (n : ℝ) < (v : ℝ) * (a' : ℝ) := by
        exact_mod_cast (by linarith : (N : ℤ) * (u : ℤ) - n < (v : ℤ) * a')
      have h1 : ((N : ℝ) - (a' : ℝ)) * (v : ℝ) =
          (N : ℝ) * (v : ℝ) - (v : ℝ) * (a' : ℝ) := by ring
      have h2 : (n : ℝ) - (N : ℝ) * ((u : ℝ) - (v : ℝ)) =
          (N : ℝ) * (v : ℝ) - ((N : ℝ) * (u : ℝ) - (n : ℝ)) := by ring
      have huv_le : (v : ℝ) ≤ (u : ℝ) * (v : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hu1 hv_pos.le; linarith
      have hcancel := mul_div_mul_right ((N : ℝ) - (a' : ℝ)) (u : ℝ) hv_pos.ne'
      have hupper := div_lt_div_of_pos_right
        (by linarith : ((N : ℝ) - (a' : ℝ)) * (v : ℝ) < (n : ℝ) - (N : ℝ) * ((u : ℝ) - (v : ℝ)))
        huv_pos
      have hlower := div_le_div_of_nonneg_right
        (by linarith : (n : ℝ) - (N : ℝ) * ((u : ℝ) - (v : ℝ)) - (u : ℝ) * (v : ℝ) ≤
          ((N : ℝ) - (a' : ℝ)) * (v : ℝ)) huv_pos.le
      rw [sub_div, div_self huv_pos.ne', hcancel] at hlower
      rw [hcancel] at hupper
      rw [abs_le]; constructor <;> linarith
    · push Not at ha'
      rw [Finset.Icc_eq_empty_of_lt ha', Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
      have hNq : (N : ℤ) ≤ q := by dsimp [a'] at ha'; omega
      have hmul := (Int.le_ediv_iff_mul_le hv0).mp hNq
      have hn_le : n ≤ (N : ℤ) * ((u : ℤ) - (v : ℤ)) := by rw [mul_sub]; linarith
      have hn_eq : (n : ℝ) = (N : ℝ) * ((u : ℝ) - (v : ℝ)) := by
        exact_mod_cast le_antisymm hn_le hreg
      rw [hn_eq, sub_self, zero_div]
      norm_num
  · push Not at hreg
    have hN_le : (N : ℤ) ≤ ((N : ℤ) * (u : ℤ) - n) / (v : ℤ) :=
      (Int.le_ediv_iff_mul_le hv0).mpr (by rw [mul_sub] at hreg; linarith)
    rw [Finset.Ioc_eq_empty_of_le hN_le, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    norm_num

/-- Upper bound for $\tilde{r}_{u,v}(n) - r_{u,v}(n)$ in \eqref{eqn3.2}. -/
theorem approxLineCount_sub_restrictedLineCount_le {N u v : ℕ} (hv : 1 ≤ v) (hvu : v < u)
    (hcop : u.Coprime v) {n : ℤ} (hn : 1 ≤ n) :
    (approxLineCount N u v n : ℝ) - (restrictedLineCount N u v n : ℝ) ≤
      if (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ n then
        ((n : ℝ) - (N : ℝ) * ((u : ℝ) - (v : ℝ))) / ((u : ℝ) * (v : ℝ)) + 2
      else 0 := by
  have habs := abs_card_Ioc_approxLine_sub_le (N := N) hv hvu hcop n
  split_ifs at habs ⊢ with hreg
  · have hcard :
        (approxLineCount N u v n : ℝ) - (restrictedLineCount N u v n : ℝ) ≤
          (((Finset.Ioc (((N : ℤ) * (u : ℤ) - n) / (v : ℤ)) (N : ℤ)).filter
            (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card : ℝ) := by
      exact_mod_cast approxLineCount_sub_restrictedLineCount_le_card_Ioc (N := N) hv hvu hn
    rw [abs_le] at habs
    linarith [habs.2]
  · push Not at hreg
    rw [restrictedLineCount_eq_approxLineCount_of_lt hv hvu hn hreg, sub_self]

/-- Exact middle-regime identity
$\tilde{r}_{u,v}(n) - r_{u,v}(n) = \sum_{(Nu - n)/v < y \le N} \mathbf{1}_{u \mid vy + n}$
for $N(u - v) \le n \le N(u + v)$ (`Paper_1.tex`, line 339). -/
theorem approxLineCount_sub_restrictedLineCount_eq_of_mem_Icc {N u v : ℕ} (hv : 1 ≤ v)
    (hvu : v < u) {n : ℤ} (hlo : (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ n)
    (hhi : n ≤ (N : ℤ) * ((u : ℤ) + (v : ℤ))) :
    (approxLineCount N u v n : ℤ) - (restrictedLineCount N u v n : ℤ) =
      (((Finset.Ioc (((N : ℤ) * (u : ℤ) - n) / (v : ℤ)) (N : ℤ)).filter
        (fun y ↦ (u : ℤ) ∣ (v : ℤ) * y + n)).card : ℤ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hn0 : n = 0 := by
      simp only [Nat.cast_zero, zero_mul] at hlo hhi
      omega
    subst hn0
    simp [approxLineCount_def, restrictedLineCount_def, Finset.filter_singleton]
  · have hv0 : (0 : ℤ) < (v : ℤ) := by exact_mod_cast hv
    have hn : 1 ≤ n := by
      have hN1 : (1 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
      have huv1 : (1 : ℤ) ≤ (u : ℤ) - (v : ℤ) := by
        have : (v : ℤ) + 1 ≤ (u : ℤ) := by exact_mod_cast hvu
        omega
      nlinarith
    have hle := restrictedLineCount_le_approxLineCount (N := N) hv hvu hn
    rw [(Nat.cast_sub hle).symm,
      approxLineCount_sub_restrictedLineCount_eq_card_filter (N := N) hv hvu hn]
    congr 2
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    have hdiv_lt :
        (N : ℤ) * (u : ℤ) - n < (v : ℤ) * y ↔ ((N : ℤ) * (u : ℤ) - n) / (v : ℤ) < y := by
      rw [← not_le, ← not_le, mul_comm (v : ℤ) y, Int.le_ediv_iff_mul_le hv0]
    have hlow : -(N : ℤ) ≤ ((N : ℤ) * (u : ℤ) - n) / (v : ℤ) := by
      rw [Int.le_ediv_iff_mul_le hv0]
      nlinarith
    rw [hdiv_lt]
    constructor
    · rintro ⟨⟨_, hyN⟩, hdvd, hgt⟩
      exact ⟨⟨hgt, hyN⟩, hdvd⟩
    · rintro ⟨⟨hgt, hyN⟩, hdvd⟩
      exact ⟨⟨by linarith, hyN⟩, hdvd, hgt⟩

/-! ### Approximate Count $\tilde{T}(h, N)$ and Lemma 3.1 -/

/-- The approximate determinant count
$\tilde{T}(h, N) = 8 \sum_{d \mid h,\, d \le N}
\sum_{1 \le v < u \le N/d,\, (u,v) = 1} \tilde{r}_{u,v}(h/d)$. -/
def approxDetCount (h N : ℕ) : ℕ :=
  8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
    ∑ u ∈ Finset.Icc 1 (N / d),
      ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
        approxLineCount N u v ((h / d : ℕ) : ℤ)

/-- Definitional unfolding of `approxDetCount`. -/
lemma approxDetCount_def (h N : ℕ) :
    approxDetCount h N =
      8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
            approxLineCount N u v ((h / d : ℕ) : ℤ) :=
  rfl

/-- Divisor bound $\tau(h) \ll_\varepsilon N^\varepsilon$ for $1 \le h \le 2N^2$. -/
private lemma exists_pos_divisors_card_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 → (h.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε := by
  rcases TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε) with ⟨C₀, hC₀, hbound⟩
  refine ⟨C₀ * (2 : ℝ) ^ (ε / 2), by positivity, fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hrpow : (h : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by
    calc (h : ℝ) ^ (ε / 2)
        ≤ (2 * (N : ℝ) ^ 2) ^ (ε / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg h) (by exact_mod_cast hhN) (le_of_lt (half_pos hε))
      _ = (2 : ℝ) ^ (ε / 2) * ((N : ℝ) ^ 2) ^ (ε / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (ε / 2) * ((N : ℝ) ^ (2 : ℝ)) ^ (ε / 2) := by norm_cast
      _ = (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ((2 : ℝ) * (ε / 2)) := by
          rw [← Real.rpow_mul (le_of_lt hN_pos)]
      _ = (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by ring_nf
  calc (h.divisors.card : ℝ) ≤ C₀ * (h : ℝ) ^ (ε / 2) := hbound h
    _ ≤ C₀ * ((2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hrpow (le_of_lt hC₀)
    _ = C₀ * (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by ring

/-- Logarithmic bound $(1 + \log N)^2 \ll_\varepsilon N^\varepsilon$ for $N \ge 1$. -/
private lemma exists_pos_one_add_log_sq_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → (1 + Real.log (N : ℝ)) ^ 2 ≤ C * (N : ℝ) ^ ε := by
  refine ⟨(1 + 2 / ε) ^ 2, by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlog_le : Real.log (N : ℝ) ≤ (2 / ε) * (N : ℝ) ^ (ε / 2) := by
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hN0 (half_pos hε)
      _ = (2 / ε) * (N : ℝ) ^ (ε / 2) := by ring
  have hone_le : (1 : ℝ) ≤ (N : ℝ) ^ (ε / 2) := Real.one_le_rpow hN1 (le_of_lt (half_pos hε))
  have hsum_le : 1 + Real.log (N : ℝ) ≤ (1 + 2 / ε) * (N : ℝ) ^ (ε / 2) := by linarith
  calc (1 + Real.log (N : ℝ)) ^ 2
      ≤ ((1 + 2 / ε) * (N : ℝ) ^ (ε / 2)) ^ 2 := by nlinarith
    _ = (1 + 2 / ε) ^ 2 * ((N : ℝ) ^ (ε / 2)) ^ 2 := by ring
    _ = (1 + 2 / ε) ^ 2 * (N : ℝ) ^ ε := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (ε / 2)) 2, ← Real.rpow_mul hN0]; norm_num

/-- Harmonic-divisor sum bound for the first error term in Lemma 3.1. -/
private lemma sum_regime_inv_prod_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            ((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ))) ≤
        C * (N : ℝ) ^ ε * (h : ℝ) := by
  rcases exists_pos_divisors_card_le (half_pos hε) with ⟨C₂, hC₂, hdiv_half⟩
  rcases exists_pos_one_add_log_sq_le (half_pos hε) with ⟨C₃, hC₃, hlog_sq⟩
  refine ⟨C₂ * C₃, by positivity, fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hharm : (∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
    have hle := harmonic_le_one_add_log N
    have heq : (harmonic N : ℝ) = ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
      · intro _ _ _ _ heq; omega
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
        exact ⟨k - 1, by omega, by omega⟩
      · intro _ _; rfl
    linarith
  have hharm_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hinner_d :
      ∀ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        (∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            ((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ))) ≤
          (h : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
    intro d _
    have hhd_le : ((h / d : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.div_le_self h d
    calc (∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            ((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ)))
        ≤ ∑ u ∈ Finset.Icc 1 N, ∑ v ∈ Finset.Icc 1 N, (h : ℝ) * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self N d))
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)).trans ?_
          refine Finset.sum_le_sum fun u hu ↦ ?_
          simp only [Finset.mem_Icc] at hu
          calc ∑ v ∈ (Finset.Ico 1 u).filter
                (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
                ((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ))
              ≤ ∑ v ∈ Finset.Icc 1 N, ((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_iff.mpr fun v hv ↦ by
                    simp only [Finset.mem_filter, Finset.mem_Ico] at hv
                    simp only [Finset.mem_Icc]; omega)
                  (fun _ _ _ ↦ by positivity)
            _ ≤ ∑ v ∈ Finset.Icc 1 N, (h : ℝ) * ((u : ℝ)⁻¹ * (v : ℝ)⁻¹) := by
                refine Finset.sum_le_sum fun v _ ↦ ?_
                rw [div_eq_mul_inv, mul_inv]
                exact mul_le_mul_of_nonneg_right hhd_le (by positivity)
      _ = (h : ℝ) * ((∑ u ∈ Finset.Icc 1 N, (u : ℝ)⁻¹) * (∑ v ∈ Finset.Icc 1 N, (v : ℝ)⁻¹)) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]; rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (h : ℝ) * (1 + Real.log (N : ℝ)) ^ 2 := by
          have hsq : (∑ u ∈ Finset.Icc 1 N, (u : ℝ)⁻¹) * (∑ v ∈ Finset.Icc 1 N, (v : ℝ)⁻¹) ≤
              (1 + Real.log (N : ℝ)) ^ 2 := by
            rw [sq]; exact mul_le_mul hharm hharm hharm_nonneg (by positivity)
          exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg h)
  have hd_card := hdiv_half h N hh hhN
  have hlog := hlog_sq N hN
  have hNrpow : (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2) = (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hN_pos]; ring_nf
  calc (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            ((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ)))
      ≤ (h.divisors.card : ℝ) * ((h : ℝ) * (1 + Real.log (N : ℝ)) ^ 2) := by
        refine (Finset.sum_le_sum hinner_d).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    _ ≤ (C₂ * (N : ℝ) ^ (ε / 2)) * ((h : ℝ) * (C₃ * (N : ℝ) ^ (ε / 2))) :=
        mul_le_mul hd_card (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg h))
          (by positivity) (by positivity)
    _ = C₂ * C₃ * ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) * (h : ℝ) := by ring
    _ = C₂ * C₃ * (N : ℝ) ^ ε * (h : ℝ) := by rw [hNrpow]

/-- Active pair count bound for the constant error term in Lemma 3.1. -/
private lemma sum_regime_two_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ _v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            (2 : ℝ)) ≤
        C * (N : ℝ) ^ ε * (h : ℝ) := by
  rcases exists_pos_divisors_card_le hε with ⟨C₄, hC₄, hdiv_full⟩
  refine ⟨2 * C₄, by positivity, fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hinner_d :
      ∀ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        (∑ u ∈ Finset.Icc 1 (N / d),
          ∑ _v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            (2 : ℝ)) ≤
          2 * (h : ℝ) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hh
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hinner_u :
        ∀ u ∈ Finset.Icc 1 (N / d),
          (∑ _v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            (2 : ℝ)) ≤
            2 * (((h / d) / N : ℕ) : ℝ) := by
      intro u hu
      simp only [Finset.mem_Icc] at hu
      have hu1 : 1 ≤ u := hu.1
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsub :
          (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)) ⊆
            Finset.Icc (u - (h / d) / N) (u - 1) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_Ico] at hv
        have hnat : N * (u - v) ≤ h / d := by
          have hZ' : ((N * (u - v) : ℕ) : ℤ) ≤ ((h / d : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub hv.1.2.le]; exact hv.2.2
          exact Int.ofNat_le.mp hZ'
        have hdiv : u - v ≤ (h / d) / N := (Nat.le_div_iff_mul_le hN).mpr (by linarith)
        simp only [Finset.mem_Icc]; omega
      have hcard_le :
          ((Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ))).card ≤
            (h / d) / N := by
        have h1 : (u - 1) + 1 = u := Nat.sub_add_cancel hu1
        obtain ⟨k, hk⟩ : ∃ k, k = (h / d) / N := ⟨_, rfl⟩
        rw [← hk] at hsub ⊢
        calc _ ≤ (Finset.Icc (u - k) (u - 1)).card := Finset.card_le_card hsub
          _ = (u - 1) + 1 - (u - k) := Nat.card_Icc _ _
          _ = u - (u - k) := by rw [h1]
          _ ≤ k := by omega
      exact_mod_cast hcard_le
    have hcard_u : (Finset.Icc 1 (N / d)).card = N / d := by
      rw [Nat.card_Icc]; exact Nat.add_sub_cancel_right (N / d) 1
    calc (∑ u ∈ Finset.Icc 1 (N / d),
          ∑ _v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            (2 : ℝ))
        ≤ ((N / d : ℕ) : ℝ) * (2 * (((h / d) / N : ℕ) : ℝ)) := by
          refine (Finset.sum_le_sum hinner_u).trans ?_
          rw [Finset.sum_const, hcard_u, nsmul_eq_mul]
      _ ≤ ((N : ℝ) / (d : ℝ)) * (2 * ((h : ℝ) / ((d : ℝ) * (N : ℝ)))) := by
          have hNd : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
          have hhdN : (((h / d) / N : ℕ) : ℝ) ≤ (h : ℝ) / ((d : ℝ) * (N : ℝ)) := by
            calc (((h / d) / N : ℕ) : ℝ) ≤ ((h / d : ℕ) : ℝ) / (N : ℝ) := Nat.cast_div_le
              _ ≤ ((h : ℝ) / (d : ℝ)) / (N : ℝ) :=
                  div_le_div_of_nonneg_right Nat.cast_div_le (le_of_lt hN_pos)
              _ = (h : ℝ) / ((d : ℝ) * (N : ℝ)) := div_div _ _ _
          exact mul_le_mul hNd (mul_le_mul_of_nonneg_left hhdN (by positivity))
            (by positivity) (by positivity)
      _ = 2 * ((h : ℝ) / (d : ℝ) ^ 2) := by field_simp
      _ ≤ 2 * (h : ℝ) := by
          have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
          have : (h : ℝ) / (d : ℝ) ^ 2 ≤ (h : ℝ) := div_le_self (Nat.cast_nonneg h) hd2
          linarith
  have hd_card := hdiv_full h N hh hhN
  calc (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d),
          ∑ _v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            (2 : ℝ))
      ≤ (h.divisors.card : ℝ) * (2 * (h : ℝ)) := by
        refine (Finset.sum_le_sum hinner_d).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    _ ≤ (C₄ * (N : ℝ) ^ ε) * (2 * (h : ℝ)) :=
        mul_le_mul_of_nonneg_right hd_card (by positivity)
    _ = 2 * C₄ * (N : ℝ) ^ ε * (h : ℝ) := by ring

/-- Lemma 3.1: $|T(h, N) - \tilde{T}(h, N)| \ll_\varepsilon N^\varepsilon (h + N)$ for
$1 \le h \le 2N^2$. -/
theorem exists_abs_matrixDetCount_sub_approxDetCount_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      |(matrixDetCount (h : ℤ) N : ℝ) - (approxDetCount h N : ℝ)| ≤
        C * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := by
  rcases exists_abs_matrixDetCount_sub_reduced_le hε with ⟨C₁, hC₁, hred⟩
  rcases sum_regime_inv_prod_le hε with ⟨C₂, hC₂, hsumA⟩
  rcases sum_regime_two_le hε with ⟨C₃, hC₃, hsumC⟩
  refine ⟨C₁ + 8 * C₂ + 8 * C₃, by positivity, fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set R : ℝ :=
    8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
      ∑ u ∈ Finset.Icc 1 (N / d),
        ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
          (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)
  have hge : R ≤ (approxDetCount h N : ℝ) := by
    simp only [R, approxDetCount_def, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun u _ ↦
        Finset.sum_le_sum fun v hv ↦ ?_) (by positivity)
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico] at hd hv
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hh
    have hhd_pos : (1 : ℤ) ≤ ((h / d : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hh hd.1.1) hd_pos
    exact_mod_cast restrictedLineCount_le_approxLineCount (N := N) hv.1.1 hv.1.2 hhd_pos
  have htri :
      |(matrixDetCount (h : ℤ) N : ℝ) - (approxDetCount h N : ℝ)| ≤
        |(matrixDetCount (h : ℤ) N : ℝ) - R| + ((approxDetCount h N : ℝ) - R) := by
    have habs : |(approxDetCount h N : ℝ) - R| = (approxDetCount h N : ℝ) - R :=
      abs_of_nonneg (sub_nonneg.mpr hge)
    calc |(matrixDetCount (h : ℤ) N : ℝ) - (approxDetCount h N : ℝ)|
        = |((matrixDetCount (h : ℤ) N : ℝ) - R) - ((approxDetCount h N : ℝ) - R)| := by ring_nf
      _ ≤ |(matrixDetCount (h : ℤ) N : ℝ) - R| + |(approxDetCount h N : ℝ) - R| := abs_sub _ _
      _ = |(matrixDetCount (h : ℤ) N : ℝ) - R| + ((approxDetCount h N : ℝ) - R) := by rw [habs]
  have hpart1 :
      |(matrixDetCount (h : ℤ) N : ℝ) - R| ≤ C₁ * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := by
    have h1 : |(matrixDetCount (h : ℤ) N : ℝ) - R| ≤ C₁ * (N : ℝ) ^ (1 + ε) := hred h N hh hhN
    have hNrpow : (N : ℝ) ^ (1 + ε) = (N : ℝ) ^ ε * (N : ℝ) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one, mul_comm]
    rw [hNrpow, ← mul_assoc] at h1
    have hN_le : (N : ℝ) ≤ (h : ℝ) + (N : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg h)
    calc |(matrixDetCount (h : ℤ) N : ℝ) - R|
        ≤ C₁ * (N : ℝ) ^ ε * (N : ℝ) := h1
      _ ≤ C₁ * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := mul_le_mul_of_nonneg_left hN_le (by positivity)
  have hdiff_sum :
      (approxDetCount h N : ℝ) - R ≤
        8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
          ∑ u ∈ Finset.Icc 1 (N / d),
            ∑ v ∈ (Finset.Ico 1 u).filter
              (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
              (((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ)) + 2) := by
    simp only [approxDetCount_def, R, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, ← mul_sub,
      ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun u _ ↦ ?_)
      (by positivity)
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hh
    have hhd_pos : (1 : ℤ) ≤ ((h / d : ℕ) : ℤ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hh hd.1.1) hd_pos
    calc (∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
          ((approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) -
            (restrictedLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)))
        ≤ ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
            (if (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ) then
              (((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ)) + 2)
            else 0) := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_Ico] at hv
          have h1 := approxLineCount_sub_restrictedLineCount_le
            (N := N) hv.1.1 hv.1.2 hv.2 hhd_pos
          split_ifs at h1 ⊢ with hreg
          · have hsub_nn : (0 : ℝ) ≤ (u : ℝ) - (v : ℝ) :=
              sub_nonneg.mpr (by exact_mod_cast hv.1.2.le)
            have hdiv_nn : (0 : ℝ) ≤ (N : ℝ) * ((u : ℝ) - (v : ℝ)) / ((u : ℝ) * (v : ℝ)) := by
              positivity
            rw [Int.cast_natCast (h / d), sub_div] at h1
            linarith
          · exact h1
      _ = ∑ v ∈ (Finset.Ico 1 u).filter
            (fun v ↦ u.Coprime v ∧ (N : ℤ) * ((u : ℤ) - (v : ℤ)) ≤ ((h / d : ℕ) : ℤ)),
            (((h / d : ℕ) : ℝ) / ((u : ℝ) * (v : ℝ)) + 2) := by
          rw [← Finset.sum_filter, Finset.filter_filter]
  have hpart2 :
      (approxDetCount h N : ℝ) - R ≤
        (8 * C₂ + 8 * C₃) * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := by
    have hA := hsumA h N hh hhN
    have hC := hsumC h N hh hhN
    simp only [Finset.sum_add_distrib] at hdiff_sum
    have hh_le : (h : ℝ) ≤ (h : ℝ) + (N : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg N)
    calc (approxDetCount h N : ℝ) - R
        ≤ 8 * (C₂ * (N : ℝ) ^ ε * (h : ℝ) + C₃ * (N : ℝ) ^ ε * (h : ℝ)) := by linarith
      _ = (8 * C₂ + 8 * C₃) * (N : ℝ) ^ ε * (h : ℝ) := by ring
      _ ≤ (8 * C₂ + 8 * C₃) * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hh_le (by positivity)
  calc |(matrixDetCount (h : ℤ) N : ℝ) - (approxDetCount h N : ℝ)|
      ≤ |(matrixDetCount (h : ℤ) N : ℝ) - R| + ((approxDetCount h N : ℝ) - R) := htri
    _ ≤ C₁ * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) +
          (8 * C₂ + 8 * C₃) * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) :=
        add_le_add hpart1 hpart2
    _ = (C₁ + 8 * C₂ + 8 * C₃) * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := by ring

end Papers.arxiv_2509_20259
