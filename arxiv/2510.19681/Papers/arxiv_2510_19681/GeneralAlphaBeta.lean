module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Hou, Xizhi Liu, Yixiao Zhang, "On
   a refinement of the Ahlswede--Katona Theorem", arXiv:2510.19681,
   https://arxiv.org/abs/2510.19681. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19681.GeneralAlphaBetaDecomposition
public import Papers.arxiv_2510_19681.SplitCaseOne

import Papers.arxiv_2510_19681.Appendix
import Papers.arxiv_2510_19681.LowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1.5: Asymptotic Cherry Density for Minimum Degree $n / 5$

Exact determination of the asymptotic cherry ($S_2$) density $I(S_2, \rho, \alpha, 1/5)$ for
$\rho \in [17/25, 7/10]$ and $\alpha \in [1/3, 2/5]$, together with the clique-prefix threshold
lower bounds (`omegaThreshold_alpha_beta_lb`, `omegaThreshold_clean_alpha_beta_lb`) and the
Case 2 ($n \le 2\omega_1$) first Zagreb index upper bound, formalized under standard Lean axioms
(`arXiv:2510.19681`).

## Main declarations

* `omegaThreshold_alpha_beta_lb`: lower bound $\lfloor n / 5 \rfloor \le \omega(G)$ for
  degree-ordered extremal graphs in $\Phi(n, m, \ell, k)$ with $n \ge 8$.
* `omegaThreshold_clean_alpha_beta_lb`: clean shifted split lower bound
  $(43 / 100) n < \omega(G)$, giving $\ell + \lfloor n / 50 \rfloor \le \omega(G)$ and
  $k + \lfloor n / 5 \rfloor \le \omega(G)$ for $n \ge 200$.
* `firstZagrebIndex_le_alpha_beta_case2`: Case 2 ($n \le 2\omega_1$) extremal first Zagreb index
  upper bound $\phi(n, m, \ell, k) \le
  \bigl(\alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2}\bigr) n^3 + 50000 n^2$.
* `asymptoticCherryDensity_eq_of_one_fifth`: Theorem 1.5, showing
  $I(S_2, \rho, \alpha, 1/5) = \max\{2\rho - 1 + (1 - \rho)^{3/2},
  \alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2}\}$ on $\rho \in [17/25, 7/10]$ and
  $\alpha \in [1/3, 2/5]$.

## Source correspondence

Corresponds to Section 1.1 (`Star_main_revision.tex`, lines
263--270) and Section 5 (lines 1050--1502, using Appendix Lemmas `\label{Lem:calculation_2}`,
and `\label{Lem:calculation_5}`) (`arXiv:2510.19681`).

## Formalization Notes

None in Theorem 1.5 and Section 5 of `arXiv:2510.19681`.
-/

public section

open Finset

namespace Papers.arxiv_2510_19681

/-! ### 1. Clique-Prefix Threshold Lower Bounds -/

private lemma two_mul_choose_two_eq_mul_pred (d : ℕ) : 2 * d.choose 2 = d * (d - 1) := by
  induction d with
  | zero => simp
  | succ r ih =>
    have hstep : (r + 1).choose 2 = r.choose 2 + r := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ r 1
    rw [hstep, mul_add, ih]
    rcases r with _ | t <;> simp
    ring

private lemma two_mul_cast_choose_two_eq (d : ℕ) :
    2 * (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
  rcases d with _ | r
  · simp
  · simpa [Nat.cast_mul, Nat.cast_add] using
      congrArg (Nat.cast (R := ℝ)) (two_mul_choose_two_eq_mul_pred (r + 1))

/-- Clique-prefix threshold lower bound before clean split reduction: for $\rho \in [17/25,
7/10]$, $\alpha \in [1/3, 2/5]$, and
$n \ge 8$, every degree-ordered extremal graph
$G \in \Phi(n, \lfloor \rho \binom{n}{2} \rfloor, \lfloor \alpha n \rfloor,$
$\lfloor n / 5 \rfloor)$ satisfies $\lfloor n / 5 \rfloor \le \omega(G)$. -/
theorem omegaThreshold_alpha_beta_lb {n : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hn : 8 ≤ n)
    {G : SimpleGraph (Fin n)}
    (hG_ext :
      G ∈ extremalGraphFamily n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
        ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊)
    (hG_ord :
      IsOrderedConstrained n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
        ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊ G) :
    ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊ ≤ omegaThreshold n ⌊α * (n : ℝ)⌋₊ G := by
  classical
  rcases hρ with ⟨hρ₁, _hρ₂⟩
  rcases hα with ⟨_hα₁, hα₂⟩
  set m := ⌊ρ * (n.choose 2 : ℝ)⌋₊
  set l := ⌊α * (n : ℝ)⌋₊
  set k := ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊
  set ω := omegaThreshold n l G
  by_contra hlt
  push Not at hlt
  have hω_le_k : ω + 1 ≤ k := hlt
  have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hl_leR : (l : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_leR : (k : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hl : l ≤ n := Nat.floor_le_of_le (by nlinarith only [hα₂, hnR])
  have hω_le : ω ≤ n - l := omegaThreshold_le n l G
  have hI_ind : G.IsIndepSet {u : Fin n | n - l ≤ u.1} :=
    ((isOrderedConstrained_def n m l k G).mp hG_ord).2.1
  have hcard := card_edgeFinset_add_choose_two_le hl hω_le
    (isIndepSet_Ico_omegaThreshold hl hG_ext hG_ord) hI_ind
  have hm_eq : #G.edgeFinset = m := (isOrderedConstrained_iff_degree.mp hG_ord).1
  rw [hm_eq] at hcard
  have h2 : 2 * ((m + l.choose 2 + (n - l - ω).choose 2 : ℕ) : ℝ) ≤
      2 * (n.choose 2 : ℝ) := by
    exact_mod_cast (by omega : 2 * (m + l.choose 2 + (n - l - ω).choose 2) ≤ 2 * n.choose 2)
  push_cast at h2
  rw [mul_add, mul_add, two_mul_cast_choose_two_eq, two_mul_cast_choose_two_eq,
    two_mul_cast_choose_two_eq] at h2
  have hcast_u : ((n - l - ω : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) - (ω : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hl]
  rw [hcast_u] at h2
  set u : ℝ := (n : ℝ) - (l : ℝ) - (ω : ℝ)
  set u₀ : ℝ := (4 / 5 : ℝ) * (n : ℝ) - (l : ℝ) + 1
  have hω_ubR : (ω : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) - 1 := by
    have h1 : (ω : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hω_le_k
    linarith only [h1, hk_leR]
  have hu_ge : u₀ ≤ u := by dsimp [u, u₀]; linarith only [hω_ubR]
  have hu₀_ge : 1 ≤ u₀ := by dsimp [u₀]; nlinarith only [hl_leR, hα₂, hnR]
  have hu_quad : u₀ * (u₀ - 1) ≤ u * (u - 1) := by
    have hdiff : u * (u - 1) - u₀ * (u₀ - 1) = (u - u₀) * (u + u₀ - 1) := by ring
    have hpos : 0 ≤ (u - u₀) * (u + u₀ - 1) :=
      mul_nonneg (by linarith only [hu_ge]) (by linarith only [hu_ge, hu₀_ge])
    linarith only [hdiff, hpos]
  have hid : (l : ℝ) * ((l : ℝ) - 1) + u₀ * (u₀ - 1) =
      2 * ((l : ℝ) - (2 / 5 : ℝ) * (n : ℝ) - 1 / 2) ^ 2 + (8 / 25 : ℝ) * (n : ℝ) ^ 2 - 1 / 2 := by
    dsimp [u₀]; ring
  have hquad_lb : (8 / 25 : ℝ) * (n : ℝ) ^ 2 - 1 / 2 ≤ (l : ℝ) * ((l : ℝ) - 1) + u * (u - 1) := by
    have hsq : 0 ≤ ((l : ℝ) - (2 / 5 : ℝ) * (n : ℝ) - 1 / 2) ^ 2 := sq_nonneg _
    linarith only [hu_quad, hid, hsq]
  have hm_abs := abs_two_mul_floor_choose_two_sub_le (ρ := ρ) (by linarith only [hρ₁]) n
  have hm_lb : (17 / 25 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) - 2 ≤ 2 * (m : ℝ) := by
    have h1 := (abs_le.mp hm_abs).1
    have h2' : (17 / 25 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) ≤ ρ * ((n : ℝ) * ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hρ₁ (by nlinarith only [hnR])
    linarith only [h1, h2']
  nlinarith only [h2, hquad_lb, hm_lb, hnR]

/-- Clean shifted-split clique-prefix lower bound: for $\rho \in [17/25, 7/10]$,
$\alpha \in [1/3, 2/5]$, and $n \ge 200$, every graph satisfying
`IsCleanShiftedSplit n m l k G` has $43 n < 100 \omega(G)$, hence
$\ell + \lfloor n / 50 \rfloor \le \omega(G)$ and $k + \lfloor n / 5 \rfloor \le \omega(G)$. -/
theorem omegaThreshold_clean_alpha_beta_lb {n : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hn : 200 ≤ n)
    {G : SimpleGraph (Fin n)}
    (hG_clean :
      IsCleanShiftedSplit n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
        ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊ G) :
    ⌊α * (n : ℝ)⌋₊ + n / 50 ≤ omegaThreshold n ⌊α * (n : ℝ)⌋₊ G ∧
      ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊ + n / 5 ≤ omegaThreshold n ⌊α * (n : ℝ)⌋₊ G ∧
      43 * n < 100 * omegaThreshold n ⌊α * (n : ℝ)⌋₊ G := by
  classical
  rcases hρ with ⟨hρ₁, _hρ₂⟩
  rcases hα with ⟨_hα₁, hα₂⟩
  set m := ⌊ρ * (n.choose 2 : ℝ)⌋₊
  set l := ⌊α * (n : ℝ)⌋₊
  set k := ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊
  set ω := omegaThreshold n l G
  have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hl_leR : (l : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have hk_leR : (k : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
  have hω_le : ω ≤ n - l := omegaThreshold_le n l G
  have hω_n : ω ≤ n := hω_le.trans (Nat.sub_le n l)
  have hmG : #G.edgeFinset = m :=
    (isOrderedConstrained_iff_degree.mp hG_clean.isOrderedConstrained).1
  have hsplit := card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight hω_n
    hG_clean.isClique_prefix hG_clean.isIndepSet_suffix
  have hbip_le := card_edgeFinset_le_mul (isBipartiteWith_splitCrossBipartiteRight ω hω_n G)
  have h2m_nat : 2 * m ≤ 2 * ω.choose 2 + 2 * (ω * (n - ω)) := by omega
  have h2mR : 2 * (m : ℝ) ≤ 2 * (ω : ℝ) * (n : ℝ) - (ω : ℝ) ^ 2 := by
    have hcast : 2 * (m : ℝ) ≤
        2 * (ω.choose 2 : ℝ) + 2 * ((ω : ℝ) * ((n - ω : ℕ) : ℝ)) := by
      exact_mod_cast h2m_nat
    rw [two_mul_cast_choose_two_eq, Nat.cast_sub hω_n] at hcast
    linarith only [hcast, Nat.cast_nonneg (α := ℝ) ω]
  have hm_abs := abs_two_mul_floor_choose_two_sub_le (ρ := ρ) (by linarith only [hρ₁]) n
  have hm_lb : (17 / 25 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) - 2 ≤ 2 * (m : ℝ) := by
    have h1 := (abs_le.mp hm_abs).1
    have h2' : (17 / 25 : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) ≤ ρ * ((n : ℝ) * ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hρ₁ (by nlinarith only [hnR])
    linarith only [h1, h2']
  have hdiff_sq : ((n : ℝ) - (ω : ℝ)) ^ 2 ≤
      (8 / 25 : ℝ) * (n : ℝ) ^ 2 + (17 / 25 : ℝ) * (n : ℝ) + 2 := by
    have hid : ((n : ℝ) - (ω : ℝ)) ^ 2 = (n : ℝ) ^ 2 - (2 * (ω : ℝ) * (n : ℝ) - (ω : ℝ) ^ 2) := by
      ring
    linarith only [hid, h2mR, hm_lb]
  have hgap : (8 / 25 : ℝ) * (n : ℝ) ^ 2 + (17 / 25 : ℝ) * (n : ℝ) + 2 <
      ((57 / 100 : ℝ) * (n : ℝ)) ^ 2 := by nlinarith only [hnR]
  have hlt_sq : ((n : ℝ) - (ω : ℝ)) ^ 2 < ((57 / 100 : ℝ) * (n : ℝ)) ^ 2 :=
    lt_of_le_of_lt hdiff_sq hgap
  have hsub_lt : (n : ℝ) - (ω : ℝ) < (57 / 100 : ℝ) * (n : ℝ) := by
    by_contra hge
    push Not at hge
    have hpos : 0 ≤ (57 / 100 : ℝ) * (n : ℝ) := by positivity
    nlinarith only [hlt_sq, hge, hpos]
  have hω_gtR : (43 / 100 : ℝ) * (n : ℝ) < (ω : ℝ) := by linarith only [hsub_lt]
  have h43 : 43 * n < 100 * ω := by
    exact_mod_cast (by linarith only [hω_gtR] : (43 : ℝ) * (n : ℝ) < (100 : ℝ) * (ω : ℝ))
  have hd50 : ((n / 50 : ℕ) : ℝ) ≤ (n : ℝ) / 50 :=
    (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self n 50)
  have hd5 : ((n / 5 : ℕ) : ℝ) ≤ (n : ℝ) / 5 :=
    (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self n 5)
  have hl_ω : l + n / 50 ≤ ω := by
    have hltR : ((l + n / 50 : ℕ) : ℝ) < (ω : ℝ) := by
      push_cast; nlinarith only [hω_gtR, hl_leR, hα₂, hd50]
    exact ((Nat.cast_lt (α := ℝ)).mp hltR).le
  have hk_ω : k + n / 5 ≤ ω := by
    have hltR : ((k + n / 5 : ℕ) : ℝ) < (ω : ℝ) := by
      push_cast; nlinarith only [hω_gtR, hk_leR, hd5]
    exact ((Nat.cast_lt (α := ℝ)).mp hltR).le
  exact ⟨hl_ω, hk_ω, h43⟩

/-! ### 2. Algebraic Helpers for Case 2 -/

private lemma abs_two_mul_floor_sub_sq_le {n : ℕ} {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10)) (hn : 200 ≤ n) :
    |2 * (⌊ρ * (n.choose 2 : ℝ)⌋₊ : ℝ) - ρ * (n : ℝ) ^ 2| ≤ (n : ℝ) + 2 := by
  have hm_abs := abs_two_mul_floor_choose_two_sub_le (ρ := ρ) (by linarith only [hρ.1]) n
  have h1 := (abs_le.mp hm_abs).1
  have h2 := (abs_le.mp hm_abs).2
  have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [abs_le]
  constructor <;> nlinarith only [h1, h2, hρ.1, hρ.2, hnR]

private lemma zagreb_appendixF2_poly_le {n : ℝ} (hn : 0 < n) {α A A' L L' W : ℝ}
    (hA0 : 0 ≤ A) (hAA' : A ≤ A') (hL0 : 0 ≤ L) (hLL' : L ≤ L') (hW0 : 0 ≤ W)
    (_hA'_eq : A' = n * (((A' / n - 1 / 5) + 1 / 5))) (hL'_eq : L' = n * α) :
    W ^ 3 + 2 * W * A * L + A * L ^ 2 + L * A ^ 2 ≤
      n ^ 3 * appendixF2 α (A' / n - 1 / 5) (W / n) := by
  have hL'0 : 0 ≤ L' := by linarith only [hL0, hLL']
  have hA'0 : 0 ≤ A' := by linarith only [hA0, hAA']
  have hmono : W ^ 3 + 2 * W * A * L + A * L ^ 2 + L * A ^ 2 ≤
      W ^ 3 + 2 * W * A' * L' + A' * L' ^ 2 + L' * A' ^ 2 := by
    have hdiff : (W ^ 3 + 2 * W * A' * L' + A' * L' ^ 2 + L' * A' ^ 2) -
        (W ^ 3 + 2 * W * A * L + A * L ^ 2 + L * A ^ 2) =
        (L' - L) * (2 * W * A + A * (L' + L) + A ^ 2) +
          (A' - A) * (2 * W * L' + L' ^ 2 + L' * (A' + A)) := by ring
    have ht1a : 0 ≤ 2 * W * A + A * (L' + L) + A ^ 2 := by
      have p1 : 0 ≤ 2 * W * A := mul_nonneg (mul_nonneg (by norm_num) hW0) hA0
      have p2 : 0 ≤ A * (L' + L) := mul_nonneg hA0 (by linarith only [hL0, hL'0])
      have p3 : 0 ≤ A ^ 2 := sq_nonneg A
      linarith only [p1, p2, p3]
    have ht1 : 0 ≤ (L' - L) * (2 * W * A + A * (L' + L) + A ^ 2) :=
      mul_nonneg (by linarith only [hLL']) ht1a
    have ht2a : 0 ≤ 2 * W * L' + L' ^ 2 + L' * (A' + A) := by
      have p1 : 0 ≤ 2 * W * L' := mul_nonneg (mul_nonneg (by norm_num) hW0) hL'0
      have p2 : 0 ≤ L' ^ 2 := sq_nonneg L'
      have p3 : 0 ≤ L' * (A' + A) := mul_nonneg hL'0 (by linarith only [hA0, hA'0])
      linarith only [p1, p2, p3]
    have ht2 : 0 ≤ (A' - A) * (2 * W * L' + L' ^ 2 + L' * (A' + A)) :=
      mul_nonneg (by linarith only [hAA']) ht2a
    linarith only [hdiff, ht1, ht2]
  have hid : n ^ 3 * appendixF2 α (A' / n - 1 / 5) (W / n) =
      W ^ 3 + 2 * W * A' * L' + A' * L' ^ 2 + L' * A' ^ 2 := by
    rw [appendixF2_def, hL'_eq]
    field_simp [hn.ne']
    ring
  linarith only [hmono, hid]

private lemma zagreb_appendixF3_poly_le {n : ℝ} (hn : 0 < n) {α K K' L L' P W : ℝ}
    (hK0 : 0 ≤ K) (hKK' : K ≤ K') (hP0 : 0 ≤ P) (hPL : P ≤ L) (hLL' : L ≤ L') (hW0 : 0 ≤ W)
    (hK'_eq : K' = (1 / 5 : ℝ) * n) (hL'_eq : L' = α * n) :
    W ^ 3 + 2 * W * (K * L + P * (W - K)) + K * L ^ 2 + L * K ^ 2 +
        2 * K * P * (W - K) + P * (W - K) ^ 2 + (W - K) * P ^ 2 ≤
      n ^ 3 * appendixF3 α (P / n) (W / n) := by
  have hid1 : W ^ 3 + 2 * W * (K * L + P * (W - K)) + K * L ^ 2 + L * K ^ 2 +
      2 * K * P * (W - K) + P * (W - K) ^ 2 + (W - K) * P ^ 2 =
      K * (W + L) ^ 2 + (W - K) * (W + P) ^ 2 + P * W ^ 2 + (L - P) * K ^ 2 := by ring
  have hL0 : 0 ≤ L := by linarith only [hP0, hPL]
  have hL'0 : 0 ≤ L' := by linarith only [hL0, hLL']
  have hK'0 : 0 ≤ K' := by linarith only [hK0, hKK']
  have hmono : K * (W + L) ^ 2 + (W - K) * (W + P) ^ 2 + P * W ^ 2 + (L - P) * K ^ 2 ≤
      K' * (W + L') ^ 2 + (W - K') * (W + P) ^ 2 + P * W ^ 2 + (L' - P) * K' ^ 2 := by
    have hdiff : (K' * (W + L') ^ 2 + (W - K') * (W + P) ^ 2 + P * W ^ 2 + (L' - P) * K' ^ 2) -
        (K * (W + L) ^ 2 + (W - K) * (W + P) ^ 2 + P * W ^ 2 + (L - P) * K ^ 2) =
        (L' - L) * (K * (2 * W + L' + L) + K ^ 2) +
          (K' - K) * (L' - P) * (2 * W + L' + P + K' + K) := by ring
    have ht1 : 0 ≤ (L' - L) * (K * (2 * W + L' + L) + K ^ 2) :=
      mul_nonneg (by linarith only [hLL'])
        (add_nonneg (mul_nonneg hK0 (by linarith only [hW0, hL'0, hL0])) (sq_nonneg K))
    have ht2 : 0 ≤ (K' - K) * (L' - P) * (2 * W + L' + P + K' + K) :=
      mul_nonneg (mul_nonneg (by linarith only [hKK']) (by linarith only [hPL, hLL']))
        (by linarith only [hW0, hL'0, hP0, hK'0, hK0])
    linarith only [hdiff, ht1, ht2]
  have hid2 : n ^ 3 * appendixF3 α (P / n) (W / n) =
      K' * (W + L') ^ 2 + (W - K') * (W + P) ^ 2 + P * W ^ 2 + (L' - P) * K' ^ 2 := by
    rw [appendixF3_def, hK'_eq, hL'_eq]
    field_simp [hn.ne']
    ring
  linarith only [hid1, hmono, hid2]

private lemma inv_add_self_le_max_endpoints {C z z_lo z_hi : ℝ}
    (hC : 0 ≤ C) (hz_lo : 0 < z_lo) (hlo : z_lo ≤ z) (hhi : z ≤ z_hi) :
    C / z + z ≤ max (C / z_lo + z_lo) (C / z_hi + z_hi) := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with h_eq | h_lt
  · have hz_eq : z = z_lo := by linarith only [hlo, hhi, h_eq]
    rw [hz_eq]
    exact le_max_left _ _
  · set a : ℝ := z - z_lo
    set b : ℝ := z_hi - z
    have ha0 : 0 ≤ a := by dsimp [a]; linarith only [hlo]
    have hb0 : 0 ≤ b := by dsimp [b]; linarith only [hhi]
    have hab_pos : 0 < a + b := by dsimp [a, b]; linarith only [h_lt]
    have hz_pos : 0 < z := lt_of_lt_of_le hz_lo hlo
    have hz_hi_pos : 0 < z_hi := lt_of_lt_of_le hz_pos hhi
    have hdiff_ne : z_hi - z_lo ≠ 0 := by linarith only [h_lt]
    have hab_eq : a + b = z_hi - z_lo := by dsimp [a, b]; ring
    have h_diff : (b / (a + b)) * (C / z_lo + z_lo) + (a / (a + b)) * (C / z_hi + z_hi) -
        (C / z + z) = C * a * b / (z_lo * z_hi * z) := by
      rw [hab_eq]
      dsimp [a, b]
      field_simp [hdiff_ne, hz_lo.ne', hz_hi_pos.ne', hz_pos.ne']
      ring
    have hrhs_nonneg : 0 ≤ C * a * b / (z_lo * z_hi * z) := by positivity
    have hconvex : C / z + z ≤
        (b / (a + b)) * (C / z_lo + z_lo) + (a / (a + b)) * (C / z_hi + z_hi) := by
      linarith only [h_diff, hrhs_nonneg]
    set M := max (C / z_lo + z_lo) (C / z_hi + z_hi)
    have h1 : (b / (a + b)) * (C / z_lo + z_lo) ≤ (b / (a + b)) * M :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : (a / (a + b)) * (C / z_hi + z_hi) ≤ (a / (a + b)) * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have hsum : (b / (a + b)) * M + (a / (a + b)) * M = M := by
      field_simp [hab_pos.ne']; ring
    linarith only [hconvex, h1, h2, hsum]

private lemma floor_mul_bounds {n c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hc : c = ⌊γ * (n : ℝ)⌋₊) :
    (c : ℝ) ≤ γ * (n : ℝ) ∧ γ * (n : ℝ) < (c : ℝ) + 1 := by
  rw [hc]
  exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private lemma real_n_ge_200_props {n : ℕ} (hn : 200 ≤ n) :
    (200 : ℝ) ≤ (n : ℝ) ∧ (0 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≠ 0 := by
  have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  exact ⟨hnR, hn_pos, hn_pos.ne'⟩

private lemma zagreb_le_of_appendixF2_rect {n m l k : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hn : 200 ≤ n) (hm_eq_n : m = ⌊ρ * (n.choose 2 : ℝ)⌋₊)
    (hl_eq_n : l = ⌊α * (n : ℝ)⌋₊) (hk_eq_n : k = ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊)
    {ω₂ : ℕ} (hω₂_n : ω₂ ≤ n) (hk_le_ω₂ : k ≤ ω₂)
    {Z A : ℝ} (hA_lo : (k : ℝ) ≤ A) (hA_hi : A ≤ (ω₂ : ℝ))
    (hZ_ub : Z ≤ (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * A * (l : ℝ) + A * (l : ℝ) ^ 2 +
        (l : ℝ) * A ^ 2 + 30 * (n : ℝ) ^ 2)
    (hm_err : |2 * (m : ℝ) - ((ω₂ : ℝ) ^ 2 + 2 * A * (l : ℝ))| ≤ 10 * (n : ℝ)) :
    Z ≤ (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) * (n : ℝ) ^ 3 + 5000 * (n : ℝ) ^ 2 := by
  obtain ⟨hnR, hn_pos, hn_ne⟩ := real_n_ge_200_props hn
  have ⟨hρ₁, hρ₂⟩ := hρ
  have ⟨hα₁, hα₂⟩ := hα
  obtain ⟨hl_leR, hl_ltR⟩ := floor_mul_bounds (by linarith only [hα₁]) hl_eq_n
  obtain ⟨hk_leR, hk_ltR⟩ := floor_mul_bounds (by norm_num) hk_eq_n
  set A' : ℝ := max A ((1 / 5 : ℝ) * (n : ℝ))
  have hA_le_A' : A ≤ A' := le_max_left _ _
  have hA'_ge : (1 / 5 : ℝ) * (n : ℝ) ≤ A' := le_max_right _ _
  have hA'_ub : A' ≤ (ω₂ : ℝ) + 1 := by
    refine max_le (by linarith only [hA_hi]) ?_
    have hk_ωR : (k : ℝ) ≤ (ω₂ : ℝ) := by exact_mod_cast hk_le_ω₂
    linarith only [hk_ltR, hk_ωR]
  have hA'_diff : A' - A ≤ 1 := by
    rcases le_total A ((1 / 5 : ℝ) * (n : ℝ)) with hle | hge
    · have hEq : A' = (1 / 5 : ℝ) * (n : ℝ) := max_eq_right hle
      linarith only [hEq, hk_ltR, hA_lo]
    · have hEq : A' = A := max_eq_left hge
      linarith only [hEq]
  have hA'_le_n1 : A' ≤ (n : ℝ) + 1 := by
    have hω₂R : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
    linarith only [hA'_ub, hω₂R]
  have hA'_le_12n : A' ≤ (6 / 5 : ℝ) * (n : ℝ) := by linarith only [hA'_le_n1, hnR]
  set x : ℝ := A' / (n : ℝ) - 1 / 5
  set y : ℝ := (ω₂ : ℝ) / (n : ℝ)
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]; have : 1 / 5 ≤ A' / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith only [hA'_ge])
    linarith only [this]
  have hx_le_one : x ≤ 1 := by
    dsimp [x]
    have : A' / (n : ℝ) ≤ 6 / 5 := (div_le_iff₀ hn_pos).mpr hA'_le_12n
    linarith only [this]
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_nonneg, hx_le_one⟩
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hω₂_n)⟩
  have hx_ub : x ≤ y - 1 / 5 + 25 / (n : ℝ) := by
    have h1 : A' / (n : ℝ) ≤ (ω₂ : ℝ) / (n : ℝ) + 1 / (n : ℝ) := by
      rw [← add_div, div_le_div_iff_of_pos_right hn_pos]; exact hA'_ub
    dsimp [x, y]
    have h2 : 1 / (n : ℝ) ≤ 25 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith only [h1, h2]
  have h2m_sub := abs_two_mul_floor_sub_sq_le ⟨hρ₁, hρ₂⟩ hn
  rw [← hm_eq_n] at h2m_sub
  have hxy_err : |y ^ 2 / 2 + α * x + α / 5 - ρ / 2| ≤ 25 / (n : ℝ) := by
    have hdiff_mul : 2 * (n : ℝ) ^ 2 * (y ^ 2 / 2 + α * x + α / 5 - ρ / 2) =
        ((ω₂ : ℝ) ^ 2 + 2 * A * (l : ℝ) - 2 * (m : ℝ)) +
          (2 * (m : ℝ) - ρ * (n : ℝ) ^ 2) + 2 * A * (α * (n : ℝ) - (l : ℝ)) +
          2 * α * (n : ℝ) * (A' - A) := by
      dsimp [x, y]; field_simp [hn_ne]; ring
    have hA_nonneg : 0 ≤ A := le_trans (Nat.cast_nonneg k) hA_lo
    have hA_le_n : A ≤ (n : ℝ) := by
      have hω₂R : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
      linarith only [hA_hi, hω₂R]
    have ht3_lo : 0 ≤ 2 * A * (α * (n : ℝ) - (l : ℝ)) :=
      mul_nonneg (by positivity) (by linarith only [hl_leR])
    have ht3_hi : 2 * A * (α * (n : ℝ) - (l : ℝ)) ≤ 2 * (n : ℝ) := by
      have : α * (n : ℝ) - (l : ℝ) ≤ 1 := by linarith only [hl_ltR]
      nlinarith only [hA_nonneg, hA_le_n, this]
    have ht4_lo : 0 ≤ 2 * α * (n : ℝ) * (A' - A) :=
      mul_nonneg (mul_nonneg (by linarith only [hα₁]) hn_pos.le) (by linarith only [hA_le_A'])
    have ht4_hi : 2 * α * (n : ℝ) * (A' - A) ≤ 2 * (n : ℝ) := by
      have h2αn : 2 * α * (n : ℝ) ≤ (n : ℝ) := by nlinarith only [hα₂, hn_pos]
      have hsub0 : 0 ≤ A' - A := by linarith only [hA_le_A']
      have hsub1 : A' - A ≤ 1 := hA'_diff
      nlinarith only [h2αn, hsub0, hsub1, hn_pos]
    have h1 := (abs_le.mp hm_err).1
    have h2 := (abs_le.mp hm_err).2
    have h3 := (abs_le.mp h2m_sub).1
    have h4 := (abs_le.mp h2m_sub).2
    have htot : |2 * (n : ℝ) ^ 2 * (y ^ 2 / 2 + α * x + α / 5 - ρ / 2)| ≤ 50 * (n : ℝ) := by
      rw [hdiff_mul, abs_le]
      constructor <;> linarith only [h1, h2, h3, h4, ht3_lo, ht3_hi, ht4_lo, ht4_hi, hnR]
    rw [abs_mul, abs_of_nonneg (by positivity)] at htot
    rw [le_div_iff₀ hn_pos]
    have hdiv : (n : ℝ) * |y ^ 2 / 2 + α * x + α / 5 - ρ / 2| ≤ 25 := by
      nlinarith only [htot, hn_pos]
    linarith only [hdiv]
  have hd_mem : ρ / 2 ∈ Set.Icc (17 / 50 : ℝ) (7 / 20) :=
    ⟨by linarith only [hρ₁], by linarith only [hρ₂]⟩
  have hF2 := appendixF2_le_add_error hd_mem ⟨hα₁, hα₂⟩ (by positivity : (0 : ℝ) ≤ 25 / (n : ℝ))
    hx_mem hx_ub hy_mem hxy_err
  rw [show 2 * (ρ / 2) = ρ by ring] at hF2
  have hpoly := zagreb_appendixF2_poly_le hn_pos (le_trans (Nat.cast_nonneg k) hA_lo) hA_le_A'
    (Nat.cast_nonneg l) hl_leR (Nat.cast_nonneg ω₂)
    (by field_simp [hn_ne]; ring) (by ring)
  have hmul_F2 := mul_le_mul_of_nonneg_left hF2 (by positivity : 0 ≤ (n : ℝ) ^ 3)
  have herr_mul : (n : ℝ) ^ 3 * (110 * (25 / (n : ℝ))) = 2750 * (n : ℝ) ^ 2 := by
    field_simp [hn_ne]; ring
  rw [mul_add, herr_mul] at hmul_F2
  nlinarith only [hZ_ub, hpoly, hmul_F2, hnR, sq_nonneg (n : ℝ)]

private lemma subcase212_appendixF3_bound {n m l k ω₂ i₀ : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10)) (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hn : 200 ≤ n) (hm_eq_n : m = ⌊ρ * (n.choose 2 : ℝ)⌋₊)
    (hl_eq_n : l = ⌊α * (n : ℝ)⌋₊) (hk_eq_n : k = ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG_clean : IsCleanShiftedSplit n m l k G) (hG_ω : omegaThreshold n l G = ω₂)
    (hω₂_le : ω₂ ≤ n - l) (hkω : k ≤ ω₂) (hl_sub : l < ω₂ - k)
    {B_star : SimpleGraph (Fin ω₂ ⊕ Fin (n - ω₂))} [DecidableRel B_star.Adj]
    (hFerr : IsFerrersRightExtremal ω₂ (n - ω₂) l k (m - ω₂.choose 2) B_star)
    (hB_star_Z : B_star.firstZagrebIndex =
      (splitCrossBipartiteRight ω₂ (hω₂_le.trans (Nat.sub_le n l)) G).firstZagrebIndex)
    (hki₀ : k ≤ i₀) (hi₀ : i₀ ≤ ω₂) (hH₁ : ∀ (i : Fin ω₂) (j : Fin (n - ω₂)),
      i.1 < i₀ → j.1 < l → B_star.Adj (.inl i) (.inr j))
    (hH₄ : ∀ (i : Fin ω₂) (j : Fin (n - ω₂)),
      i₀ ≤ i.1 → l ≤ j.1 → ¬ B_star.Adj (.inl i) (.inr j))
    (hm₂_le : #(topRightBlock i₀ l hi₀ (by omega : l ≤ n - ω₂) B_star).edgeFinset ≤ i₀ - 1)
    (hsl_le : n - ω₂ - l ≤ i₀) :
    G.firstZagrebIndex ≤
      (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) * (n : ℝ) ^ 3 + 20000 * (n : ℝ) ^ 2 := by
  classical
  obtain ⟨hnR, hn_pos, hn_ne⟩ := real_n_ge_200_props hn
  have ⟨hρ₁, hρ₂⟩ := hρ
  have ⟨hα₁, hα₂⟩ := hα
  have hω₂_n : ω₂ ≤ n := hω₂_le.trans (Nat.sub_le n l)
  obtain ⟨hl_leR, hl_ltR⟩ := floor_mul_bounds (by linarith only [hα₁]) hl_eq_n
  obtain ⟨hk_leR, hk_ltR⟩ := floor_mul_bounds (by norm_num) hk_eq_n
  have hk_pos : 1 ≤ k := by
    have : (1 : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by linarith only [hnR]
    exact Nat.succ_le_of_lt
      (by exact_mod_cast (by linarith only [hk_ltR, this] : (0 : ℝ) < (k : ℝ)))
  have hlnω : l ≤ n - ω₂ := by omega
  have hω₂_pos : 0 < ω₂ := by omega
  have hmG : #G.edgeFinset = m :=
    (isOrderedConstrained_iff_degree.mp hG_clean.isOrderedConstrained).1
  have hclq : G.IsClique {x : Fin n | x.1 < ω₂} := by
    simpa [hG_ω] using hG_clean.isClique_prefix
  have hind : G.IsIndepSet {x : Fin n | ω₂ ≤ x.1} := by
    simpa [hG_ω] using hG_clean.isIndepSet_suffix
  have hchoose_le : ω₂.choose 2 ≤ m := by
    have hsp := card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight hω₂_n hclq hind
    omega
  have hZ_split : G.firstZagrebIndex ≤
      (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * ((m - ω₂.choose 2 : ℕ) : ℝ) + B_star.firstZagrebIndex := by
    rw [firstZagrebIndex_eq_splitCrossBipartiteRight hω₂_n hclq hind, hB_star_Z, hmG,
      Nat.cast_sub hchoose_le]
    have hsub : ((ω₂ - 1 : ℕ) : ℝ) = (ω₂ : ℝ) - 1 := by
      rw [Nat.cast_sub hω₂_pos, Nat.cast_one]
    have h1R : (1 : ℝ) ≤ (ω₂ : ℝ) := by exact_mod_cast hω₂_pos
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) - (ω₂.choose 2 : ℝ) := by
      rw [← Nat.cast_sub hchoose_le]; exact Nat.cast_nonneg _
    rw [hsub]
    nlinarith only [h1R, hm_nonneg]
  obtain ⟨B_hat, instB_hat, hbip_hat, hm_hat, hZ_hat, _, _, _, _, _, hcase_le, hcase_ge⟩ :=
    exists_normalized_subcase212_bipartite hk_pos hki₀ hi₀ hlnω hsl_le
      hFerr.isBipartiteWith hFerr.card_edgeFinset hH₁ hH₄ hm₂_le
  have hB₂_Z_le : B_star.firstZagrebIndex ≤ B_hat.firstZagrebIndex := hZ_hat
  let m_B := m - ω₂.choose 2
  have hB₂_card : #B_hat.edgeFinset = m_B := hm_hat
  have hlt_kl : l < ω₂ - k := hl_sub
  have hZ_F3_from_p : ∀ (p q : ℕ) (hp_le : p ≤ l) (hq_lt : q ≤ 2 * n)
      (hmB_eq : m_B = k * l + p * (ω₂ - k) + q)
      (hZ_B_ub : B_hat.firstZagrebIndex ≤
        (k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 +
        2 * (k : ℝ) * (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) +
        (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2 +
        14 * (n : ℝ) ^ 2),
      G.firstZagrebIndex ≤
        (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) * (n : ℝ) ^ 3 + 20000 * (n : ℝ) ^ 2 := by
    intro p q hp_le hq_lt hmB_eq hZ_B_ub
    have hmBR : ((m - ω₂.choose 2 : ℕ) : ℝ) =
        (k : ℝ) * (l : ℝ) + (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) + (q : ℝ) := by
      have h1 : (m_B : ℝ) = ((k * l + p * (ω₂ - k) + q : ℕ) : ℝ) := by exact_mod_cast hmB_eq
      push_cast [Nat.cast_sub hkω] at h1
      exact h1
    have hqR : (q : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hq_lt
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hω₂R : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
    have hZ_num : G.firstZagrebIndex ≤
        ((ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * ((k : ℝ) * (l : ℝ) + (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ))) +
          (k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 +
          2 * (k : ℝ) * (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) +
          (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2) +
          18 * (n : ℝ) ^ 2 := by
      have h2wq : 2 * (ω₂ : ℝ) * (q : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
        nlinarith only [hω₂R, hqR, hq0, Nat.cast_nonneg (α := ℝ) ω₂]
      have h_exp : 2 * (ω₂ : ℝ) * ((k : ℝ) * (l : ℝ) + (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) + (q : ℝ)) =
          2 * (ω₂ : ℝ) * ((k : ℝ) * (l : ℝ) + (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ))) +
            2 * (ω₂ : ℝ) * (q : ℝ) := by ring
      have hZ_step : G.firstZagrebIndex ≤ (ω₂ : ℝ) ^ 3 +
          2 * (ω₂ : ℝ) * ((k : ℝ) * (l : ℝ) + (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) + (q : ℝ)) +
          B_hat.firstZagrebIndex := by
        rw [← hmBR]
        linarith only [hZ_split, hB₂_Z_le]
      rw [h_exp] at hZ_step
      have h_alg : ((ω₂ : ℝ) ^ 3 +
            2 * (ω₂ : ℝ) * ((k : ℝ) * (l : ℝ) + (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ))) +
            2 * (ω₂ : ℝ) * (q : ℝ)) +
          ((k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 +
            2 * (k : ℝ) * (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) +
            (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2 +
            14 * (n : ℝ) ^ 2) =
          ((ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * ((k : ℝ) * (l : ℝ) + (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ))) +
            (k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 +
            2 * (k : ℝ) * (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) +
            (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2) +
            14 * (n : ℝ) ^ 2 + 2 * (ω₂ : ℝ) * (q : ℝ) := by ring
      linarith only [hZ_step, hZ_B_ub, h2wq, h_alg]
    have hx_mem : (p : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hn_pos).mpr ?_⟩
      exact_mod_cast (hp_le.trans (by omega : l ≤ n))
    have hx_ub : (p : ℝ) / (n : ℝ) ≤ α + 30 / (n : ℝ) := by
      have hpR : (p : ℝ) ≤ (l : ℝ) := by exact_mod_cast hp_le
      have h1 : (p : ℝ) / (n : ℝ) ≤ α := (div_le_iff₀ hn_pos).mpr (hpR.trans hl_leR)
      have h2 : (0 : ℝ) ≤ 30 / (n : ℝ) := by positivity
      linarith only [h1, h2]
    have hy_mem : (ω₂ : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hω₂_n)⟩
    have h2m_sub := abs_two_mul_floor_sub_sq_le ⟨hρ₁, hρ₂⟩ hn
    rw [← hm_eq_n] at h2m_sub
    have hxy_err : |((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 + ((p : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) +
        α / 5 - ((p : ℝ) / (n : ℝ)) / 5 - ρ / 2| ≤ 30 / (n : ℝ) := by
      have h2m_eq : 2 * (m : ℝ) = (ω₂ : ℝ) ^ 2 - (ω₂ : ℝ) + 2 * (k : ℝ) * (l : ℝ) +
          2 * (p : ℝ) * (ω₂ : ℝ) - 2 * (p : ℝ) * (k : ℝ) + 2 * (q : ℝ) := by
        have h2c : 2 * (ω₂.choose 2 : ℝ) = (ω₂ : ℝ) ^ 2 - (ω₂ : ℝ) := by
          rw [two_mul_cast_choose_two_eq]; ring
        have hmR : (m : ℝ) = (ω₂.choose 2 : ℝ) + ((m - ω₂.choose 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hchoose_le).symm
        linarith only [hmR, h2c, hmBR]
      have hdiff_mul : 2 * (n : ℝ) ^ 2 * (((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((p : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α / 5 - ((p : ℝ) / (n : ℝ)) / 5 -
          ρ / 2) =
          (ω₂ : ℝ) - 2 * (q : ℝ) + 2 * (k : ℝ) * (α * (n : ℝ) - (l : ℝ)) +
            2 * (α * (n : ℝ) - (p : ℝ)) * ((1 / 5 : ℝ) * (n : ℝ) - (k : ℝ)) +
            (2 * (m : ℝ) - ρ * (n : ℝ) ^ 2) := by
        rw [h2m_eq]; field_simp [hn_ne]; ring
      have hpR : (p : ℝ) ≤ (l : ℝ) := by exact_mod_cast hp_le
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hkω.trans hω₂_n)
      have ht1_lo : -(4 * (n : ℝ)) ≤ (ω₂ : ℝ) - 2 * (q : ℝ) := by
        linarith only [Nat.cast_nonneg (α := ℝ) ω₂, hqR]
      have ht1_hi : (ω₂ : ℝ) - 2 * (q : ℝ) ≤ (n : ℝ) := by linarith only [hω₂R, hq0]
      have ht2_lo : 0 ≤ 2 * (k : ℝ) * (α * (n : ℝ) - (l : ℝ)) :=
        mul_nonneg (by positivity) (by linarith only [hl_leR])
      have ht2_hi : 2 * (k : ℝ) * (α * (n : ℝ) - (l : ℝ)) ≤ 2 * (n : ℝ) := by
        have : α * (n : ℝ) - (l : ℝ) ≤ 1 := by linarith only [hl_ltR]
        nlinarith only [hk_nonneg, hk_le_n, this]
      have ht3_lo : 0 ≤ 2 * (α * (n : ℝ) - (p : ℝ)) * ((1 / 5 : ℝ) * (n : ℝ) - (k : ℝ)) :=
        mul_nonneg (by linarith only [hpR, hl_leR]) (by linarith only [hk_leR])
      have ht3_hi : 2 * (α * (n : ℝ) - (p : ℝ)) * ((1 / 5 : ℝ) * (n : ℝ) - (k : ℝ)) ≤
          2 * (n : ℝ) := by
        have h1 : α * (n : ℝ) - (p : ℝ) ≤ (n : ℝ) := by
          nlinarith only [Nat.cast_nonneg (α := ℝ) p, hα₂, hn_pos]
        have h2 : (1 / 5 : ℝ) * (n : ℝ) - (k : ℝ) ≤ 1 := by linarith only [hk_ltR]
        nlinarith only [h1, h2, Nat.cast_nonneg (α := ℝ) p, hpR, hl_leR, hk_leR]
      have h1 := (abs_le.mp h2m_sub).1
      have h2 := (abs_le.mp h2m_sub).2
      have htot : |2 * (n : ℝ) ^ 2 * (((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((p : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α / 5 - ((p : ℝ) / (n : ℝ)) / 5 -
          ρ / 2)| ≤ 60 * (n : ℝ) := by
        rw [hdiff_mul, abs_le]
        constructor <;>
          linarith only [ht1_lo, ht1_hi, ht2_lo, ht2_hi, ht3_lo, ht3_hi, h1, h2, hnR]
      rw [abs_mul, abs_of_nonneg (by positivity)] at htot
      rw [le_div_iff₀ hn_pos]
      have hdiv : (n : ℝ) * |((ω₂ : ℝ) / (n : ℝ)) ^ 2 / 2 +
          ((p : ℝ) / (n : ℝ)) * ((ω₂ : ℝ) / (n : ℝ)) + α / 5 - ((p : ℝ) / (n : ℝ)) / 5 -
          ρ / 2| ≤ 30 := by
        nlinarith only [htot, hn_pos]
      linarith only [hdiv]
    have hd_mem : ρ / 2 ∈ Set.Icc (17 / 50 : ℝ) (7 / 20) :=
      ⟨by linarith only [hρ₁], by linarith only [hρ₂]⟩
    have hF3 := appendixF3_le_add_error hd_mem ⟨hα₁, hα₂⟩ (by positivity : (0 : ℝ) ≤ 30 / (n : ℝ))
      hx_mem hx_ub hy_mem hxy_err
    rw [show 2 * (ρ / 2) = ρ by ring] at hF3
    have hpoly := zagreb_appendixF3_poly_le hn_pos (Nat.cast_nonneg k) hk_leR
      (Nat.cast_nonneg p) (by exact_mod_cast hp_le) hl_leR (Nat.cast_nonneg ω₂) rfl rfl
    have hmul_F3 := mul_le_mul_of_nonneg_left hF3 (by positivity : 0 ≤ (n : ℝ) ^ 3)
    have herr_mul : (n : ℝ) ^ 3 * (130 * (30 / (n : ℝ))) = 3900 * (n : ℝ) ^ 2 := by
      field_simp [hn_ne]; ring
    rw [mul_add, herr_mul] at hmul_F3
    nlinarith only [hZ_num, hpoly, hmul_F3, hnR, sq_nonneg (n : ℝ)]
  set m₂ := #(topRightBlock i₀ l hi₀ hlnω B_star).edgeFinset
  by_cases hm₂k : m₂ ≤ k
  · obtain ⟨hH₁', hH₄', hm₂'⟩ := hcase_le hm₂k
    have hkω_n : k ≤ ω₂ := hkω
    let H₂' := topRightBlock k l hkω_n hlnω B_hat
    let H₃' := bottomLeftBlock k l hkω_n hlnω B_hat
    have hsplit := card_edgeFinset_and_zagreb_of_rectSplit hkω_n hlnω hbip_hat hH₁' hH₄'
    have hbip₂' := isBipartiteWith_topRightBlock (hi := hkω_n) (hj := hlnω) hbip_hat
    have hbip₃' := isBipartiteWith_bottomLeftBlock (hi := hkω_n) (hj := hlnω) hbip_hat
    have hZ₂' : H₂'.firstZagrebIndex ≤ (n : ℝ) ^ 2 := by
      have h1 := firstZagrebIndex_bipartite_le_add_mul_edges hbip₂'
      have hlen : (k : ℝ) + ((n - ω₂ - l : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : k + (n - ω₂ - l) ≤ n := by omega
        exact_mod_cast this
      have hm₂R : (#H₂'.edgeFinset : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (hm₂'.le.trans (hm₂k.trans (hkω.trans hω₂_n)))
      nlinarith only [h1, hlen, hm₂R, Nat.cast_nonneg (α := ℝ) #H₂'.edgeFinset]
    have hm₃'_ub : #H₃'.edgeFinset ≤ (ω₂ - k) * l := card_edgeFinset_le_mul hbip₃'
    have hZ₃'_qs : H₃'.firstZagrebIndex ≤
        (bipartiteQuasiStar (ω₂ - k) l #H₃'.edgeFinset).firstZagrebIndex :=
      firstZagrebIndex_le_bipartiteQuasiStar hbip₃' hlt_kl.le rfl
    have hZ₃'_ub := hZ₃'_qs.trans (firstZagrebIndex_bipartiteQuasiStar_le hm₃'_ub)
    set p := #H₃'.edgeFinset / (ω₂ - k)
    set q := #H₃'.edgeFinset % (ω₂ - k)
    have hωk_pos : 0 < ω₂ - k := by omega
    have hp_le : p ≤ l := Nat.div_le_of_le_mul hm₃'_ub
    have hq_lt : q < ω₂ - k := Nat.mod_lt _ hωk_pos
    have hm₃'_decomp : #H₃'.edgeFinset = p * (ω₂ - k) + q := by
      have hdm := Nat.div_add_mod #H₃'.edgeFinset (ω₂ - k)
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    have hmB_eq : m_B = k * l + p * (ω₂ - k) + (m₂ + q) := by
      have h1 : m_B = k * l + #H₂'.edgeFinset + #H₃'.edgeFinset := hB₂_card ▸ hsplit.1
      rw [h1, hm₂', hm₃'_decomp]
      ring
    have hq_tot_le : m₂ + q ≤ 2 * n := by omega
    have hZ_B_ub : B_hat.firstZagrebIndex ≤
        (k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 +
        2 * (k : ℝ) * (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) +
        (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2 +
        14 * (n : ℝ) ^ 2 := by
      have hcast3 : (#H₃'.edgeFinset : ℝ) = (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) + (q : ℝ) := by
        have h1 : (#H₃'.edgeFinset : ℝ) = ((p * (ω₂ - k) + q : ℕ) : ℝ) := by
          exact_mod_cast hm₃'_decomp
        push_cast [Nat.cast_sub hkω] at h1
        exact h1
      have hcastZ3 : H₃'.firstZagrebIndex ≤
          (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2 +
            ((ω₂ : ℝ) - (k : ℝ)) ^ 2 +
            ((ω₂ : ℝ) - (k : ℝ)) * (2 * (p : ℝ) + 1) := by
        rwa [Nat.cast_sub hkω] at hZ₃'_ub
      have hm₂R : (#H₂'.edgeFinset : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (hm₂'.le.trans (hm₂k.trans (hkω.trans hω₂_n)))
      have hlR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : l ≤ n)
      have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hkω.trans hω₂_n)
      have hqR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hq_lt.le.trans (by omega : ω₂ - k ≤ n))
      have hωkR : (ω₂ : ℝ) - (k : ℝ) ≤ (n : ℝ) := by
        rw [← Nat.cast_sub hkω]; exact_mod_cast (by omega : ω₂ - k ≤ n)
      have hpR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hp_le.trans (by omega : l ≤ n))
      have hωk0 : 0 ≤ (ω₂ : ℝ) - (k : ℝ) := by rw [← Nat.cast_sub hkω]; exact Nat.cast_nonneg _
      have herr_B : 2 * (l : ℝ) * (#H₂'.edgeFinset : ℝ) + 2 * (k : ℝ) * (q : ℝ) +
          ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (2 * (p : ℝ) + 1) +
          H₂'.firstZagrebIndex ≤ 14 * (n : ℝ) ^ 2 := by
        nlinarith only [hZ₂', hm₂R, hlR, hkR, hqR, hωkR, hpR, hωk0, hnR,
          Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) k,
          Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) q,
          Nat.cast_nonneg (α := ℝ) #H₂'.edgeFinset]
      have hB_eq : B_hat.firstZagrebIndex =
          (k : ℝ) * (l : ℝ) ^ 2 + 2 * (l : ℝ) * (#H₂'.edgeFinset : ℝ) + (l : ℝ) * (k : ℝ) ^ 2 +
          2 * (k : ℝ) * (#H₃'.edgeFinset : ℝ) + H₂'.firstZagrebIndex + H₃'.firstZagrebIndex :=
        hsplit.2
      rw [hB_eq, hcast3]
      linarith only [hcastZ3, herr_B]
    exact hZ_F3_from_p p (m₂ + q) hp_le hq_tot_le hmB_eq hZ_B_ub
  · push Not at hm₂k
    obtain ⟨hl1, hH₁', hH₄', hm₂', hm₃_lt⟩ := hcase_ge hm₂k.le
    have hkω_n : k ≤ ω₂ := hkω
    let H₂' := topRightBlock k (l + 1) hkω_n hl1 B_hat
    let H₃' := bottomLeftBlock k (l + 1) hkω_n hl1 B_hat
    have hsplit := card_edgeFinset_and_zagreb_of_rectSplit hkω_n hl1 hbip_hat hH₁' hH₄'
    have hbip₃' := isBipartiteWith_bottomLeftBlock (hi := hkω_n) (hj := hl1) hbip_hat
    have hZ₂' : H₂'.firstZagrebIndex = 0 := by
      have hbot : H₂' = ⊥ := by
        rw [← SimpleGraph.edgeFinset_eq_empty]
        exact Finset.card_eq_zero.mp hm₂'
      exact (firstZagrebIndex_congr_eq hbot).trans SimpleGraph.firstZagrebIndex_bot
    have hlt_kl1 : l + 1 ≤ ω₂ - k := by omega
    have hm₃'_ub : #H₃'.edgeFinset ≤ (ω₂ - k) * (l + 1) := hm₃_lt.le
    have hZ₃'_qs : H₃'.firstZagrebIndex ≤
        (bipartiteQuasiStar (ω₂ - k) (l + 1) #H₃'.edgeFinset).firstZagrebIndex :=
      firstZagrebIndex_le_bipartiteQuasiStar hbip₃' hlt_kl1 rfl
    have hZ₃'_ub := hZ₃'_qs.trans (firstZagrebIndex_bipartiteQuasiStar_le hm₃'_ub)
    set p := #H₃'.edgeFinset / (ω₂ - k)
    set q := #H₃'.edgeFinset % (ω₂ - k)
    have hωk_pos : 0 < ω₂ - k := by omega
    have hp_le : p ≤ l := by
      have hlt_div : p < l + 1 :=
        (Nat.div_lt_iff_lt_mul hωk_pos).mpr (by rw [mul_comm]; exact hm₃_lt)
      omega
    have hq_lt : q < ω₂ - k := Nat.mod_lt _ hωk_pos
    have hm₃'_decomp : #H₃'.edgeFinset = p * (ω₂ - k) + q := by
      have hdm := Nat.div_add_mod #H₃'.edgeFinset (ω₂ - k)
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    have hmB_eq : m_B = k * l + p * (ω₂ - k) + (k + q) := by
      have h1 : m_B = k * (l + 1) + #H₂'.edgeFinset + #H₃'.edgeFinset := hB₂_card ▸ hsplit.1
      rw [h1, hm₂', hm₃'_decomp]
      ring
    have hq_tot_le : k + q ≤ 2 * n := by omega
    have hZ_B_ub : B_hat.firstZagrebIndex ≤
        (k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 +
        2 * (k : ℝ) * (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) +
        (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2 +
        14 * (n : ℝ) ^ 2 := by
      have hcast3 : (#H₃'.edgeFinset : ℝ) = (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) + (q : ℝ) := by
        have h1 : (#H₃'.edgeFinset : ℝ) = ((p * (ω₂ - k) + q : ℕ) : ℝ) := by
          exact_mod_cast hm₃'_decomp
        push_cast [Nat.cast_sub hkω] at h1
        exact h1
      have hcastZ3 : H₃'.firstZagrebIndex ≤
          (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2 +
            ((ω₂ : ℝ) - (k : ℝ)) ^ 2 +
            ((ω₂ : ℝ) - (k : ℝ)) * (2 * (p : ℝ) + 1) := by
        rwa [Nat.cast_sub hkω] at hZ₃'_ub
      have hm₂R : (#H₂'.edgeFinset : ℝ) = 0 := by exact_mod_cast hm₂'
      have hlR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : l ≤ n)
      have hkR : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hkω.trans hω₂_n)
      have hqR : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hq_lt.le.trans (by omega : ω₂ - k ≤ n))
      have hωkR : (ω₂ : ℝ) - (k : ℝ) ≤ (n : ℝ) := by
        rw [← Nat.cast_sub hkω]; exact_mod_cast (by omega : ω₂ - k ≤ n)
      have hpR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hp_le.trans (by omega : l ≤ n))
      have hωk0 : 0 ≤ (ω₂ : ℝ) - (k : ℝ) := by rw [← Nat.cast_sub hkω]; exact Nat.cast_nonneg _
      have hcast_l1 : ((l + 1 : ℕ) : ℝ) = (l : ℝ) + 1 := by push_cast; ring
      have herr_B : B_hat.firstZagrebIndex - ((k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 +
          2 * (k : ℝ) * (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) +
          (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2) ≤
          14 * (n : ℝ) ^ 2 := by
        have h1 : 2 * (k : ℝ) * (l : ℝ) + (k : ℝ) + (k : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
          nlinarith only [hkR, hlR, hnR, Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) l]
        have h2 : 2 * (k : ℝ) * (q : ℝ) + ((ω₂ : ℝ) - (k : ℝ)) ^ 2 +
            ((ω₂ : ℝ) - (k : ℝ)) * (2 * (p : ℝ) + 1) ≤ 8 * (n : ℝ) ^ 2 := by
          nlinarith only [hkR, hqR, hωkR, hpR, hωk0, hnR,
            Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) q, Nat.cast_nonneg (α := ℝ) p]
        have hB_eq : B_hat.firstZagrebIndex =
            (k : ℝ) * ((l + 1 : ℕ) : ℝ) ^ 2 +
            2 * ((l + 1 : ℕ) : ℝ) * (#H₂'.edgeFinset : ℝ) +
            ((l + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 +
            2 * (k : ℝ) * (#H₃'.edgeFinset : ℝ) +
            H₂'.firstZagrebIndex + H₃'.firstZagrebIndex := hsplit.2
        have h_alg : ((k : ℝ) * ((l : ℝ) + 1) ^ 2 + 2 * ((l : ℝ) + 1) * 0 +
            ((l : ℝ) + 1) * (k : ℝ) ^ 2 +
            2 * (k : ℝ) * ((p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) + (q : ℝ)) + 0 +
            H₃'.firstZagrebIndex) -
            ((k : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (k : ℝ) ^ 2 +
              2 * (k : ℝ) * (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) +
              (p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 + ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2) =
            (2 * (k : ℝ) * (l : ℝ) + (k : ℝ) + (k : ℝ) ^ 2) + 2 * (k : ℝ) * (q : ℝ) +
              (H₃'.firstZagrebIndex - ((p : ℝ) * ((ω₂ : ℝ) - (k : ℝ)) ^ 2 +
                ((ω₂ : ℝ) - (k : ℝ)) * (p : ℝ) ^ 2)) := by ring
        rw [hB_eq, hZ₂', hm₂R, hcast_l1, hcast3]
        linarith only [hcastZ3, h_alg, h1, h2, sq_nonneg (n : ℝ)]
      linarith only [herr_B]
    exact hZ_F3_from_p p (k + q) hp_le hq_tot_le hmB_eq hZ_B_ub

private lemma zagreb_le_of_appendixF4_boundary {n m l : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hn : 200 ≤ n) (hm_eq_n : m = ⌊ρ * (n.choose 2 : ℝ)⌋₊)
    (hl_eq_n : l = ⌊α * (n : ℝ)⌋₊)
    {ω₂ : ℕ} (hn_2ω₂ : n ≤ 2 * ω₂) (hω₂_le : ω₂ ≤ n - l)
    {Z A : ℝ} (hA0 : 0 ≤ A) (hA_hi : A ≤ (ω₂ : ℝ))
    (hZ_ub : Z ≤ (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * A * ((n - ω₂ : ℕ) : ℝ) +
        A * ((n - ω₂ : ℕ) : ℝ) ^ 2 + ((n - ω₂ : ℕ) : ℝ) * A ^ 2 + 20 * (n : ℝ) ^ 2)
    (hm_err : |2 * (m : ℝ) - ((ω₂ : ℝ) ^ 2 + 2 * A * ((n - ω₂ : ℕ) : ℝ))| ≤ 10 * (n : ℝ)) :
    Z ≤ (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) * (n : ℝ) ^ 3 + 50000 * (n : ℝ) ^ 2 := by
  obtain ⟨hnR, hn_pos, hn_ne⟩ := real_n_ge_200_props hn
  have ⟨hρ₁, hρ₂⟩ := hρ
  have ⟨hα₁, hα₂⟩ := hα
  obtain ⟨hl_leR, hl_ltR⟩ := floor_mul_bounds (by linarith only [hα₁]) hl_eq_n
  have hω₂_n : ω₂ ≤ n := hω₂_le.trans (Nat.sub_le n l)
  set x : ℝ := A / (n : ℝ)
  set y : ℝ := (ω₂ : ℝ) / (n : ℝ)
  set u : ℝ := 1 - y
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
    have hAn : A ≤ (n : ℝ) := hA_hi.trans (by exact_mod_cast hω₂_n)
    exact ⟨by positivity, (div_le_one hn_pos).mpr hAn⟩
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hω₂_n)⟩
  have hyx : x ≤ y := div_le_div_of_nonneg_right hA_hi hn_pos.le
  have hu_eq : u = ((n - ω₂ : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hω₂_n]; dsimp [u, y]; field_simp [hn_ne]
  have hu_le_half : u ≤ 1 / 2 := by
    have : (n : ℝ) ≤ 2 * (ω₂ : ℝ) := by exact_mod_cast hn_2ω₂
    have : 1 / 2 ≤ y := (le_div_iff₀ hn_pos).mpr (by linarith only [this])
    dsimp [u]; linarith only [this]
  have hu_ge_alpha_sub : α - 1 / (n : ℝ) ≤ u := by
    have hω_sub : (l : ℝ) ≤ ((n - ω₂ : ℕ) : ℝ) := by exact_mod_cast (by omega : l ≤ n - ω₂)
    have h1 : α * (n : ℝ) - 1 < ((n - ω₂ : ℕ) : ℝ) := by linarith only [hl_ltR, hω_sub]
    rw [hu_eq, le_div_iff₀ hn_pos]
    have hmul : (α - 1 / (n : ℝ)) * (n : ℝ) = α * (n : ℝ) - 1 := by
      field_simp [hn_ne]
    linarith only [h1, hmul]
  have hu_lb_quarter : (1 / 4 : ℝ) ≤ u := by
    have : 1 / (n : ℝ) ≤ 1 / 12 := by
      rw [div_le_div_iff_of_pos_left (by norm_num) hn_pos (by norm_num)]
      linarith only [hnR]
    linarith only [hu_ge_alpha_sub, hα₁, this]
  have hu_pos : 0 < u := by linarith only [hu_lb_quarter]
  have h2m_sub := abs_two_mul_floor_sub_sq_le ⟨hρ₁, hρ₂⟩ hn
  rw [← hm_eq_n] at h2m_sub
  have hxy_err : |y ^ 2 / 2 + (1 - y) * x - ρ / 2| ≤ 10 / (n : ℝ) := by
    have hdiff_mul : 2 * (n : ℝ) ^ 2 * (y ^ 2 / 2 + (1 - y) * x - ρ / 2) =
        ((ω₂ : ℝ) ^ 2 + 2 * A * ((n - ω₂ : ℕ) : ℝ) - 2 * (m : ℝ)) +
          (2 * (m : ℝ) - ρ * (n : ℝ) ^ 2) := by
      rw [Nat.cast_sub hω₂_n]; dsimp [x, y]; field_simp [hn_ne]; ring
    have h1 := (abs_le.mp hm_err).1
    have h2 := (abs_le.mp hm_err).2
    have h3 := (abs_le.mp h2m_sub).1
    have h4 := (abs_le.mp h2m_sub).2
    have htot : |2 * (n : ℝ) ^ 2 * (y ^ 2 / 2 + (1 - y) * x - ρ / 2)| ≤ 20 * (n : ℝ) := by
      rw [hdiff_mul, abs_le]
      constructor <;> linarith only [h1, h2, h3, h4, hnR]
    rw [abs_mul, abs_of_nonneg (by positivity)] at htot
    rw [le_div_iff₀ hn_pos]
    have hdiv : (n : ℝ) * |y ^ 2 / 2 + (1 - y) * x - ρ / 2| ≤ 10 := by
      nlinarith only [htot, hn_pos]
    linarith only [hdiv]
  set δ : ℝ := 15 / (n : ℝ)
  have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; positivity
  have hxy_err' : |y ^ 2 / 2 + (1 - y) * x - ρ / 2| ≤ δ := by
    have : 10 / (n : ℝ) ≤ 15 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    exact hxy_err.trans this
  have hx_eq_g : 1 - x = (u + (1 - ρ) / u) / 2 -
      (y ^ 2 / 2 + (1 - y) * x - ρ / 2) / u := by
    have hu_eq' : u = 1 - y := rfl
    have hu_ne : u ≠ 0 := hu_pos.ne'
    have h2u : 2 * u * ((1 - x) - ((u + (1 - ρ) / u) / 2 -
        (y ^ 2 / 2 + (1 - y) * x - ρ / 2) / u)) = 0 := by
      have hy_eq' : 1 - y = u := hu_eq'.symm
      rw [hy_eq']
      field_simp [hu_ne]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2u).resolve_left (by linarith only [hu_pos]))
  have h_err_div : |(y ^ 2 / 2 + (1 - y) * x - ρ / 2) / u| ≤ 40 / (n : ℝ) := by
    rw [abs_div, abs_of_pos hu_pos]
    have h1 : |y ^ 2 / 2 + (1 - y) * x - ρ / 2| / u ≤ (10 / (n : ℝ)) / (1 / 4) :=
      div_le_div₀ (by positivity) hxy_err (by norm_num) hu_lb_quarter
    linarith only [h1, show (10 / (n : ℝ)) / (1 / 4 : ℝ) = 40 / (n : ℝ) by ring]
  have hx_ub : x ≤ 2 * (ρ / 2) - 1 / 4 + 40 / (n : ℝ) := by
    have hg_lb : 5 / 2 - 2 * ρ ≤ u + (1 - ρ) / u := by
      have hid : (u + (1 - ρ) / u) - (5 / 2 - 2 * ρ) =
          (1 / 2 - u) * ((1 - ρ) / (u * (1 / 2)) - 1) := by
        have hu_ne : u ≠ 0 := hu_pos.ne'
        field_simp [hu_ne]
        ring
      have hratio : 1 ≤ (1 - ρ) / (u * (1 / 2)) := by
        rw [le_div_iff₀ (by positivity)]
        have : u * (1 / 2) ≤ 1 / 4 := by linarith only [hu_le_half]
        linarith only [hρ₂, this]
      have hprod : 0 ≤ (1 / 2 - u) * ((1 - ρ) / (u * (1 / 2)) - 1) :=
        mul_nonneg (by linarith only [hu_le_half]) (by linarith only [hratio])
      linarith only [hid, hprod]
    have hdiv_ub : (y ^ 2 / 2 + (1 - y) * x - ρ / 2) / u ≤ 40 / (n : ℝ) :=
      (abs_le.mp h_err_div).2
    have h_lin : 1 - ((u + (1 - ρ) / u) / 2 - (y ^ 2 / 2 + (1 - y) * x - ρ / 2) / u) ≤
        2 * (ρ / 2) - 1 / 4 + 40 / (n : ℝ) := by
      have h_alg : (1 - (u + (1 - ρ) / u) / 2) - (2 * (ρ / 2) - 1 / 4) =
          ((5 / 2 - 2 * ρ) - (u + (1 - ρ) / u)) / 2 := by ring
      linarith only [hg_lb, h_alg, hdiv_ub]
    linarith only [hx_eq_g, h_lin]
  have hx_lb : 1 - α / 2 - (1 - 2 * (ρ / 2)) / (2 * α) - 45 / (n : ℝ) ≤ x := by
    set u_min : ℝ := min u α
    have hu_min_le_α : u_min ≤ α := min_le_right u α
    have hu_min_le_u : u_min ≤ u := min_le_left u α
    have hu_min_ge : α - 1 / (n : ℝ) ≤ u_min := le_min hu_ge_alpha_sub (by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith only [this])
    have hu_min_lb : (1 / 4 : ℝ) ≤ u_min := le_min hu_lb_quarter (by linarith only [hα₁])
    have hg_ub1 : u + (1 - ρ) / u ≤ u_min + (1 - ρ) / u_min := by
      rcases le_total u α with hle | hge
      · have hEq : u_min = u := min_eq_left hle
        rw [hEq]
      · have hEq : u_min = α := min_eq_right hge
        rw [hEq]
        have hid : (α + (1 - ρ) / α) - (u + (1 - ρ) / u) =
            (u - α) * ((1 - ρ) / (u * α) - 1) := by
          field_simp [hu_pos.ne', (show α ≠ 0 by linarith only [hα₁])]
          ring
        have hratio : 1 ≤ (1 - ρ) / (u * α) := by
          rw [le_div_iff₀ (mul_pos hu_pos (by linarith only [hα₁]))]
          have : u * α ≤ (1 / 2) * (2 / 5) :=
            mul_le_mul hu_le_half hα₂ (by linarith only [hα₁]) (by norm_num)
          linarith only [hρ₂, this]
        have hprod : 0 ≤ (u - α) * ((1 - ρ) / (u * α) - 1) :=
          mul_nonneg (by linarith only [hge]) (by linarith only [hratio])
        linarith only [hid, hprod]
    have hg_ub2 : (u_min + (1 - ρ) / u_min) - (α + (1 - ρ) / α) ≤ 10 / (n : ℝ) := by
      have hid : (u_min + (1 - ρ) / u_min) - (α + (1 - ρ) / α) =
          (α - u_min) * ((1 - ρ) / (u_min * α) - 1) := by
        field_simp [(show u_min ≠ 0 by linarith only [hu_min_lb]),
          (show α ≠ 0 by linarith only [hα₁])]
        ring
      have hratio : (1 - ρ) / (u_min * α) - 1 ≤ 10 := by
        have hmul : (1 / 4) * (1 / 3) ≤ u_min * α :=
          mul_le_mul hu_min_lb hα₁ (by norm_num) (by linarith only [hu_min_lb])
        have hdiv : (1 - ρ) / (u_min * α) ≤ (1 - 17 / 25) / ((1 / 4) * (1 / 3)) :=
          div_le_div₀ (by linarith only [hρ₂]) (by linarith only [hρ₁]) (by norm_num) hmul
        linarith only [hdiv]
      have hdiff_le : α - u_min ≤ 1 / (n : ℝ) := by linarith only [hu_min_ge]
      have hratio_nonneg : 0 ≤ (1 - ρ) / (u_min * α) - 1 := by
        have hu_min_le_25 : u_min ≤ 2 / 5 := hu_min_le_α.trans hα₂
        have h1 : u_min * α ≤ (2 / 5) * (2 / 5) :=
          mul_le_mul hu_min_le_25 hα₂ (by linarith only [hα₁]) (by norm_num)
        have h2 : 1 ≤ (1 - ρ) / (u_min * α) := by
          rw [le_div_iff₀ (mul_pos (by linarith only [hu_min_lb]) (by linarith only [hα₁]))]
          linarith only [hρ₂, h1]
        linarith only [h2]
      have hprod : (α - u_min) * ((1 - ρ) / (u_min * α) - 1) ≤ (1 / (n : ℝ)) * 10 :=
        mul_le_mul hdiff_le hratio hratio_nonneg (by positivity)
      linarith only [hid, hprod, show (1 / (n : ℝ)) * 10 = 10 / (n : ℝ) by ring]
    have hdiv_lb : -(40 / (n : ℝ)) ≤ (y ^ 2 / 2 + (1 - y) * x - ρ / 2) / u :=
      (abs_le.mp h_err_div).1
    have hα_div : (1 - 2 * (ρ / 2)) / (2 * α) = ((1 - ρ) / α) / 2 := by
      field_simp [(show α ≠ 0 by linarith only [hα₁])]
    have hg_tot : (u + (1 - ρ) / u) ≤ (α + (1 - ρ) / α) + 10 / (n : ℝ) := by
      linarith only [hg_ub1, hg_ub2]
    have h_alg : 1 - α / 2 - ((1 - ρ) / α) / 2 - 45 / (n : ℝ) -
        (1 - ((u + (1 - ρ) / u) / 2 - (y ^ 2 / 2 + (1 - y) * x - ρ / 2) / u)) =
        ((u + (1 - ρ) / u) - (α + (1 - ρ) / α) - 10 / (n : ℝ)) / 2 +
          (-(40 / (n : ℝ)) - (y ^ 2 / 2 + (1 - y) * x - ρ / 2) / u) := by ring
    linarith only [hx_eq_g, hα_div, hg_tot, hdiv_lb, h_alg]
  set δ₄ : ℝ := 45 / (n : ℝ)
  have hδ₄_nonneg : 0 ≤ δ₄ := by dsimp [δ₄]; positivity
  have hxy_err₄ : |y ^ 2 / 2 + (1 - y) * x - ρ / 2| ≤ δ₄ := by
    have : 10 / (n : ℝ) ≤ 45 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    exact hxy_err.trans this
  have hx_lb₄ : 1 - α / 2 - (1 - 2 * (ρ / 2)) / (2 * α) - δ₄ ≤ x := hx_lb
  have hx_ub₄ : x ≤ 2 * (ρ / 2) - 1 / 4 + δ₄ := by
    have : 40 / (n : ℝ) ≤ 45 / (n : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    linarith only [hx_ub, this]
  have hyx₄ : x ≤ y + δ₄ := by linarith only [hyx, hδ₄_nonneg]
  have hd_mem : ρ / 2 ∈ Set.Icc (17 / 50 : ℝ) (7 / 20) :=
    ⟨by linarith only [hρ₁], by linarith only [hρ₂]⟩
  have hF4 := appendixF4_le_add_error hd_mem ⟨hα₁, hα₂⟩ hδ₄_nonneg hx_mem hx_lb₄ hx_ub₄
    hy_mem hyx₄ hxy_err₄
  rw [show 2 * (ρ / 2) = ρ by ring] at hF4
  have hid_F4 : (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * A * ((n - ω₂ : ℕ) : ℝ) +
      A * ((n - ω₂ : ℕ) : ℝ) ^ 2 + ((n - ω₂ : ℕ) : ℝ) * A ^ 2 =
      (n : ℝ) ^ 3 * appendixF4 x y := by
    rw [appendixF4_def, Nat.cast_sub hω₂_n]
    dsimp [x, y]
    field_simp [hn_ne]
    ring
  have hmul_F4 := mul_le_mul_of_nonneg_left hF4 (by positivity : 0 ≤ (n : ℝ) ^ 3)
  have herr_mul : (n : ℝ) ^ 3 * (1000 * δ₄) = 45000 * (n : ℝ) ^ 2 := by
    dsimp [δ₄]; field_simp [hn_ne]; ring
  rw [mul_add, herr_mul] at hmul_F4
  nlinarith only [hZ_ub, hid_F4, hmul_F4, hnR, sq_nonneg (n : ℝ)]

private lemma firstZagrebIndex_le_alpha_beta_case2_of_G {n m l k ω₂ : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hn : 200 ≤ n) (hm_eq_n : m = ⌊ρ * (n.choose 2 : ℝ)⌋₊)
    (hl_eq_n : l = ⌊α * (n : ℝ)⌋₊) (hk_eq_n : k = ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊)
    (hl : l ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG_clean : IsCleanShiftedSplit n m l k G)
    (hG_ω : omegaThreshold n l G = ω₂)
    (hω_max : ∀ H : SimpleGraph (Fin n), IsCleanShiftedSplit n m l k H →
      omegaThreshold n l H ≤ omegaThreshold n l G)
    (hn_2ω₂ : n ≤ 2 * ω₂) :
    G.firstZagrebIndex ≤
      (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) * (n : ℝ) ^ 3 + 50000 * (n : ℝ) ^ 2 := by
  classical
  rcases hρ with ⟨hρ₁, hρ₂⟩
  rcases hα with ⟨hα₁, hα₂⟩
  subst ω₂
  have hω₂_le : omegaThreshold n l G ≤ n - l := omegaThreshold_le n l G
  have hω₂_n : omegaThreshold n l G ≤ n := hω₂_le.trans (Nat.sub_le n l)
  have hk_pos : 1 ≤ k := by
    have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : (1 / 5 : ℝ) * (n : ℝ) < (k : ℝ) + 1 := by
      rw [hk_eq_n]; exact Nat.lt_floor_add_one _
    exact Nat.succ_le_of_lt
      (by exact_mod_cast (by linarith only [hlt, hnR] : (0 : ℝ) < (k : ℝ)))
  have hl_lt_k : k ≤ l := by
    rw [hk_eq_n, hl_eq_n]
    have : (1 / 5 : ℝ) * (n : ℝ) ≤ α * (n : ℝ) := by
      nlinarith only [hα₁, Nat.cast_nonneg (α := ℝ) n]
    exact Nat.floor_mono this
  have hn_l_k : n - omegaThreshold n l G - l ≤ k := by
    have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hk_ltR : (1 / 5 : ℝ) * (n : ℝ) < (k : ℝ) + 1 := by
      rw [hk_eq_n]; exact Nat.lt_floor_add_one _
    have hl_ltR : α * (n : ℝ) < (l : ℝ) + 1 := by
      rw [hl_eq_n]; exact Nat.lt_floor_add_one _
    have hω_half : (n : ℝ) ≤ 2 * (omegaThreshold n l G : ℝ) := by exact_mod_cast hn_2ω₂
    have hlt_n_ω_l : (n : ℝ) - (omegaThreshold n l G : ℝ) - (l : ℝ) < (k : ℝ) + 1 := by
      nlinarith only [hω_half, hl_ltR, hk_ltR, hα₁, hnR]
    have hcast_sub : ((n - omegaThreshold n l G - l : ℕ) : ℝ) =
        (n : ℝ) - (omegaThreshold n l G : ℝ) - (l : ℝ) := by
      rw [Nat.cast_sub (by omega : l ≤ n - omegaThreshold n l G), Nat.cast_sub hω₂_n]
    have hsubR : ((n - omegaThreshold n l G - l : ℕ) : ℝ) < (k : ℝ) + 1 := by
      linarith only [hlt_n_ω_l, hcast_sub]
    have hlt_nat : n - omegaThreshold n l G - l < k + 1 := by exact_mod_cast hsubR
    omega
  obtain ⟨B_star, instB_star, i₀, j₀, hi₀, hj₀, hFerr, hB_star_Z, hki₀, hlj₀, hH₁, hH₄,
      hH₂_le, hH₃_1, hH₃_2, hmB₂_lt⟩ :=
    exists_maximal_rect_decomposition hl hk_pos hl_lt_k hG_clean hω_max hn_2ω₂ hn_l_k
  obtain rfl : instB_star = Classical.decRel B_star.Adj := Subsingleton.elim _ _
  let ω₂ := omegaThreshold n l G
  have hω₂_def : ω₂ = omegaThreshold n l G := rfl
  have hnR : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hω₂_pos : 0 < ω₂ := by dsimp only [ω₂]; omega
  have hmG : #G.edgeFinset = m :=
    (isOrderedConstrained_iff_degree.mp hG_clean.isOrderedConstrained).1
  have hclq : G.IsClique {x : Fin n | x.1 < ω₂} := hG_clean.isClique_prefix
  have hind : G.IsIndepSet {x : Fin n | ω₂ ≤ x.1} := hG_clean.isIndepSet_suffix
  have hchoose_le : ω₂.choose 2 ≤ m := by
    have hsp := card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight hω₂_n hclq hind
    dsimp only [ω₂]
    omega
  have hm_B_eq : #(splitCrossBipartiteRight ω₂ hω₂_n G).edgeFinset = m - ω₂.choose 2 := by
    have hsp := card_edgeFinset_eq_choose_two_add_splitCrossBipartiteRight hω₂_n hclq hind
    change #(splitCrossBipartiteRight (omegaThreshold n l G) hω₂_n G).edgeFinset =
      m - (omegaThreshold n l G).choose 2
    omega
  change B_star.firstZagrebIndex =
      (splitCrossBipartiteRight ω₂ hω₂_n G).firstZagrebIndex at hB_star_Z
  have hZ_split : G.firstZagrebIndex ≤
      (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * ((m - ω₂.choose 2 : ℕ) : ℝ) + B_star.firstZagrebIndex := by
    rw [firstZagrebIndex_eq_splitCrossBipartiteRight hω₂_n hclq hind, hB_star_Z, hmG,
      Nat.cast_sub hchoose_le]
    have hsub : ((ω₂ - 1 : ℕ) : ℝ) = (ω₂ : ℝ) - 1 := by
      rw [Nat.cast_sub hω₂_pos, Nat.cast_one]
    have h1R : (1 : ℝ) ≤ (ω₂ : ℝ) := by exact_mod_cast hω₂_pos
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) - (ω₂.choose 2 : ℝ) := by
      rw [← Nat.cast_sub hchoose_le]; exact Nat.cast_nonneg _
    rw [hsub]
    nlinarith only [h1R, hm_nonneg]
  rcases eq_or_lt_of_le hlj₀ with rfl | hl1_le_j₀
  · by_cases h_sub211 : ω₂ - i₀ ≤ l
    · let H₂ := topRightBlock i₀ l hi₀ hj₀ B_star
      let H₃ := bottomLeftBlock i₀ l hi₀ hj₀ B_star
      have hdec := card_edgeFinset_and_zagreb_of_rectSplit hi₀ hj₀ hFerr.isBipartiteWith hH₁ hH₄
      have hm₂_ub : #H₂.edgeFinset ≤ n := by
        dsimp only [H₂]
        exact hH₂_le.trans (by dsimp only [ω₂] at *; omega)
      have hm₃_ub : #H₃.edgeFinset ≤ n := by
        dsimp only [H₃]
        exact (hH₃_1 h_sub211).trans (by dsimp only [ω₂] at *; omega)
      have hbip₂ := isBipartiteWith_topRightBlock (hi := hi₀) (hj := hj₀) hFerr.isBipartiteWith
      have hbip₃ := isBipartiteWith_bottomLeftBlock (hi := hi₀) (hj := hj₀) hFerr.isBipartiteWith
      have hZ₂ : H₂.firstZagrebIndex ≤ (n : ℝ) ^ 2 := by
        have h1 := firstZagrebIndex_bipartite_le_add_mul_edges hbip₂
        change H₂.firstZagrebIndex ≤
          ((i₀ : ℝ) + ((n - ω₂ - l : ℕ) : ℝ)) * (#H₂.edgeFinset : ℝ) at h1
        have hlen : (i₀ : ℝ) + ((n - ω₂ - l : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by dsimp only [ω₂] at *; omega : i₀ + (n - ω₂ - l) ≤ n)
        have hmR : (#H₂.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₂_ub
        nlinarith only [h1, hlen, hmR, Nat.cast_nonneg (α := ℝ) #H₂.edgeFinset]
      have hZ₃ : H₃.firstZagrebIndex ≤ (n : ℝ) ^ 2 := by
        have h1 := firstZagrebIndex_bipartite_le_add_mul_edges hbip₃
        change H₃.firstZagrebIndex ≤
          (((ω₂ - i₀ : ℕ) : ℝ) + (l : ℝ)) * (#H₃.edgeFinset : ℝ) at h1
        have hlen : ((ω₂ - i₀ : ℕ) : ℝ) + (l : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by dsimp only [ω₂] at *; omega : ω₂ - i₀ + l ≤ n)
        have hmR : (#H₃.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₃_ub
        nlinarith only [h1, hlen, hmR, Nat.cast_nonneg (α := ℝ) #H₃.edgeFinset]
      have hmB_card : #B_star.edgeFinset = m - ω₂.choose 2 := hFerr.card_edgeFinset
      have hZ_ub : G.firstZagrebIndex ≤ (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * (i₀ : ℝ) * (l : ℝ) +
          (i₀ : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (i₀ : ℝ) ^ 2 + 30 * (n : ℝ) ^ 2 := by
        have hmR : ((m - ω₂.choose 2 : ℕ) : ℝ) =
            (i₀ : ℝ) * (l : ℝ) + (#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ) := by
          exact_mod_cast (hmB_card ▸ hdec.1)
        have hm₂R : (#H₂.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₂_ub
        have hm₃R : (#H₃.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₃_ub
        have hωR : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
        have hlR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl
        have hiR : (i₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hi₀.trans hω₂_n)
        have herr : 2 * (ω₂ : ℝ) * ((#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ)) +
            2 * (l : ℝ) * (#H₂.edgeFinset : ℝ) + 2 * (i₀ : ℝ) * (#H₃.edgeFinset : ℝ) +
            H₂.firstZagrebIndex + H₃.firstZagrebIndex ≤ 30 * (n : ℝ) ^ 2 := by
          nlinarith only [hZ₂, hZ₃, hm₂R, hm₃R, hωR, hlR, hiR,
            Nat.cast_nonneg (α := ℝ) #H₂.edgeFinset,
            Nat.cast_nonneg (α := ℝ) #H₃.edgeFinset,
            Nat.cast_nonneg (α := ℝ) ω₂, Nat.cast_nonneg (α := ℝ) l,
            Nat.cast_nonneg (α := ℝ) i₀]
        have hZ_step : G.firstZagrebIndex ≤
            (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * ((i₀ : ℝ) * (l : ℝ) + (#H₂.edgeFinset : ℝ) +
              (#H₃.edgeFinset : ℝ)) + B_star.firstZagrebIndex := by
          rw [← hmR]; exact hZ_split
        have hZ_alg : (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * ((i₀ : ℝ) * (l : ℝ) + (#H₂.edgeFinset : ℝ) +
              (#H₃.edgeFinset : ℝ)) +
            ((i₀ : ℝ) * (l : ℝ) ^ 2 + 2 * (l : ℝ) * (#H₂.edgeFinset : ℝ) +
              (l : ℝ) * (i₀ : ℝ) ^ 2 + 2 * (i₀ : ℝ) * (#H₃.edgeFinset : ℝ) +
              H₂.firstZagrebIndex + H₃.firstZagrebIndex) =
            (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * (i₀ : ℝ) * (l : ℝ) +
              (i₀ : ℝ) * (l : ℝ) ^ 2 + (l : ℝ) * (i₀ : ℝ) ^ 2 +
              (2 * (ω₂ : ℝ) * ((#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ)) +
                2 * (l : ℝ) * (#H₂.edgeFinset : ℝ) + 2 * (i₀ : ℝ) * (#H₃.edgeFinset : ℝ) +
                H₂.firstZagrebIndex + H₃.firstZagrebIndex) := by ring
        linarith only [hZ_step, hdec.2, herr, hZ_alg]
      have hm_err : |2 * (m : ℝ) - ((ω₂ : ℝ) ^ 2 + 2 * (i₀ : ℝ) * (l : ℝ))| ≤ 10 * (n : ℝ) := by
        have h2c : 2 * (ω₂.choose 2 : ℝ) = (ω₂ : ℝ) ^ 2 - (ω₂ : ℝ) := by
          rw [two_mul_cast_choose_two_eq]; ring
        have hmR : (m : ℝ) = (ω₂.choose 2 : ℝ) + ((m - ω₂.choose 2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hchoose_le).symm
        have hmB_R : ((m - ω₂.choose 2 : ℕ) : ℝ) =
            (i₀ : ℝ) * (l : ℝ) + (#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ) := by
          exact_mod_cast (hmB_card ▸ hdec.1)
        have hm₂R : (#H₂.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₂_ub
        have hm₃R : (#H₃.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₃_ub
        have hωR : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
        rw [abs_le]
        constructor <;> linarith only [h2c, hmR, hmB_R, hm₂R, hm₃R, hωR,
          Nat.cast_nonneg (α := ℝ) #H₂.edgeFinset,
          Nat.cast_nonneg (α := ℝ) #H₃.edgeFinset,
          Nat.cast_nonneg (α := ℝ) ω₂]
      exact (zagreb_le_of_appendixF2_rect ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn hm_eq_n hl_eq_n hk_eq_n hω₂_n
        (by dsimp only [ω₂] at *; omega) (by exact_mod_cast hki₀) (by exact_mod_cast hi₀)
        hZ_ub hm_err).trans (by nlinarith only [sq_nonneg (n : ℝ)])
    · push Not at h_sub211
      have h_sub212 := subcase212_appendixF3_bound ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn hm_eq_n hl_eq_n
        hk_eq_n hG_clean rfl hω₂_le (by dsimp only [ω₂] at *; omega)
        (by dsimp only [ω₂] at *; omega : l < ω₂ - k) hFerr hB_star_Z hki₀ hi₀
        hH₁ hH₄ hH₂_le (by dsimp only [ω₂] at *; omega)
      exact h_sub212.trans (by nlinarith only [sq_nonneg (n : ℝ)])
  · have hl1_j₀ : l + 1 ≤ j₀ := hl1_le_j₀
    let H₂ := topRightBlock i₀ j₀ hi₀ hj₀ B_star
    let H₃ := bottomLeftBlock i₀ j₀ hi₀ hj₀ B_star
    have hdec := card_edgeFinset_and_zagreb_of_rectSplit hi₀ hj₀ hFerr.isBipartiteWith hH₁ hH₄
    have hm₂_ub : #H₂.edgeFinset ≤ n := by
      dsimp only [H₂]
      exact hH₂_le.trans (by dsimp only [ω₂] at *; omega)
    have hm₃_ub : #H₃.edgeFinset ≤ n := by
      dsimp only [H₃]
      rcases le_or_gt (ω₂ - i₀) j₀ with hle | hlt
      · exact (hH₃_1 hle).trans (by dsimp only [ω₂] at *; omega)
      · exact (hH₃_2 hlt hl1_j₀).trans (by dsimp only [ω₂] at *; omega)
    have hbip₂ := isBipartiteWith_topRightBlock (hi := hi₀) (hj := hj₀) hFerr.isBipartiteWith
    have hbip₃ := isBipartiteWith_bottomLeftBlock (hi := hi₀) (hj := hj₀) hFerr.isBipartiteWith
    have hZ₂ : H₂.firstZagrebIndex ≤ (n : ℝ) ^ 2 := by
      have h1 := firstZagrebIndex_bipartite_le_add_mul_edges hbip₂
      change H₂.firstZagrebIndex ≤
        ((i₀ : ℝ) + ((n - ω₂ - j₀ : ℕ) : ℝ)) * (#H₂.edgeFinset : ℝ) at h1
      have hlen : (i₀ : ℝ) + ((n - ω₂ - j₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by dsimp only [ω₂] at *; omega : i₀ + (n - ω₂ - j₀) ≤ n)
      have hmR : (#H₂.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₂_ub
      nlinarith only [h1, hlen, hmR, Nat.cast_nonneg (α := ℝ) #H₂.edgeFinset]
    have hZ₃ : H₃.firstZagrebIndex ≤ (n : ℝ) ^ 2 := by
      have h1 := firstZagrebIndex_bipartite_le_add_mul_edges hbip₃
      change H₃.firstZagrebIndex ≤
        (((ω₂ - i₀ : ℕ) : ℝ) + (j₀ : ℝ)) * (#H₃.edgeFinset : ℝ) at h1
      have hlen : ((ω₂ - i₀ : ℕ) : ℝ) + (j₀ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by dsimp only [ω₂] at *; omega : ω₂ - i₀ + j₀ ≤ n)
      have hmR : (#H₃.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₃_ub
      nlinarith only [h1, hlen, hmR, Nat.cast_nonneg (α := ℝ) #H₃.edgeFinset]
    have hmB_card : #B_star.edgeFinset = m - ω₂.choose 2 := hFerr.card_edgeFinset
    set C_prod : ℝ := (i₀ : ℝ) * (j₀ : ℝ)
    have hC0 : 0 ≤ C_prod := by dsimp [C_prod]; positivity
    have hz_lo_pos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    have hlo_z : (l : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast hl1_j₀
    have hhi_z : (j₀ : ℝ) ≤ ((n - ω₂ : ℕ) : ℝ) := by exact_mod_cast hj₀
    have hconv := inv_add_self_le_max_endpoints hC0 hz_lo_pos hlo_z hhi_z
    have hZ_conv : G.firstZagrebIndex ≤
        (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * C_prod +
          C_prod * max (C_prod / ((l : ℝ) + 1) + ((l : ℝ) + 1))
            (C_prod / ((n - ω₂ : ℕ) : ℝ) + ((n - ω₂ : ℕ) : ℝ)) + 20 * (n : ℝ) ^ 2 := by
      have hmR : ((m - ω₂.choose 2 : ℕ) : ℝ) =
          C_prod + (#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ) := by
        dsimp [C_prod]; exact_mod_cast (hmB_card ▸ hdec.1)
      have hm₂R : (#H₂.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₂_ub
      have hm₃R : (#H₃.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₃_ub
      have hωR : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
      have hjR : (j₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hj₀.trans (Nat.sub_le n ω₂))
      have hiR : (i₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hi₀.trans hω₂_n)
      have herr : 2 * (ω₂ : ℝ) * ((#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ)) +
          2 * (j₀ : ℝ) * (#H₂.edgeFinset : ℝ) + 2 * (i₀ : ℝ) * (#H₃.edgeFinset : ℝ) +
          H₂.firstZagrebIndex + H₃.firstZagrebIndex ≤ 20 * (n : ℝ) ^ 2 := by
        nlinarith only [hZ₂, hZ₃, hm₂R, hm₃R, hωR, hjR, hiR,
          Nat.cast_nonneg (α := ℝ) #H₂.edgeFinset,
          Nat.cast_nonneg (α := ℝ) #H₃.edgeFinset,
          Nat.cast_nonneg (α := ℝ) ω₂, Nat.cast_nonneg (α := ℝ) j₀,
          Nat.cast_nonneg (α := ℝ) i₀]
      have hprod_eq : C_prod * (C_prod / (j₀ : ℝ) + (j₀ : ℝ)) =
          (i₀ : ℝ) * (j₀ : ℝ) ^ 2 + (j₀ : ℝ) * (i₀ : ℝ) ^ 2 := by
        have hj_pos : (0 : ℝ) < (j₀ : ℝ) := lt_of_lt_of_le hz_lo_pos hlo_z
        dsimp [C_prod]; field_simp [hj_pos.ne']; ring
      have hmul_c : C_prod * (C_prod / (j₀ : ℝ) + (j₀ : ℝ)) ≤
          C_prod * max (C_prod / ((l : ℝ) + 1) + ((l : ℝ) + 1))
            (C_prod / ((n - ω₂ : ℕ) : ℝ) + ((n - ω₂ : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hconv hC0
      have hZ_step : G.firstZagrebIndex ≤
          (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * (C_prod + (#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ)) +
            B_star.firstZagrebIndex := by
        rw [← hmR]; exact hZ_split
      have hZ_alg : (ω₂ : ℝ) ^ 3 +
            2 * (ω₂ : ℝ) * (C_prod + (#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ)) +
            ((i₀ : ℝ) * (j₀ : ℝ) ^ 2 + 2 * (j₀ : ℝ) * (#H₂.edgeFinset : ℝ) +
              (j₀ : ℝ) * (i₀ : ℝ) ^ 2 + 2 * (i₀ : ℝ) * (#H₃.edgeFinset : ℝ) +
              H₂.firstZagrebIndex + H₃.firstZagrebIndex) =
          (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * C_prod +
            ((i₀ : ℝ) * (j₀ : ℝ) ^ 2 + (j₀ : ℝ) * (i₀ : ℝ) ^ 2) +
            (2 * (ω₂ : ℝ) * ((#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ)) +
              2 * (j₀ : ℝ) * (#H₂.edgeFinset : ℝ) + 2 * (i₀ : ℝ) * (#H₃.edgeFinset : ℝ) +
              H₂.firstZagrebIndex + H₃.firstZagrebIndex) := by ring
      linarith only [hZ_step, hdec.2, herr, hprod_eq, hmul_c, hZ_alg]
    have hm_err_C : |2 * (m : ℝ) - ((ω₂ : ℝ) ^ 2 + 2 * C_prod)| ≤ 5 * (n : ℝ) := by
      have h2c : 2 * (ω₂.choose 2 : ℝ) = (ω₂ : ℝ) ^ 2 - (ω₂ : ℝ) := by
        rw [two_mul_cast_choose_two_eq]; ring
      have hmR : (m : ℝ) = (ω₂.choose 2 : ℝ) + ((m - ω₂.choose 2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le hchoose_le).symm
      have hmB_R : ((m - ω₂.choose 2 : ℕ) : ℝ) =
          C_prod + (#H₂.edgeFinset : ℝ) + (#H₃.edgeFinset : ℝ) := by
        dsimp [C_prod]; exact_mod_cast (hmB_card ▸ hdec.1)
      have hm₂R : (#H₂.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₂_ub
      have hm₃R : (#H₃.edgeFinset : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm₃_ub
      have hωR : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
      rw [abs_le]
      constructor <;> linarith only [h2c, hmR, hmB_R, hm₂R, hm₃R, hωR,
        Nat.cast_nonneg (α := ℝ) #H₂.edgeFinset,
        Nat.cast_nonneg (α := ℝ) #H₃.edgeFinset,
        Nat.cast_nonneg (α := ℝ) ω₂]
    by_cases hmax_side :
        C_prod / ((n - ω₂ : ℕ) : ℝ) + ((n - ω₂ : ℕ) : ℝ) ≤
          C_prod / ((l : ℝ) + 1) + ((l : ℝ) + 1)
    · rw [max_eq_left hmax_side] at hZ_conv
      set A : ℝ := C_prod / ((l : ℝ) + 1)
      have hAl1 : A * ((l : ℝ) + 1) = C_prod := div_mul_cancel₀ C_prod hz_lo_pos.ne'
      have hA_lo : (k : ℝ) ≤ A := by
        have hk_le_i₀ : (k : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast hki₀
        have h1 : (k : ℝ) * ((l : ℝ) + 1) ≤ (i₀ : ℝ) * (j₀ : ℝ) :=
          mul_le_mul hk_le_i₀ hlo_z (by positivity) (by exact_mod_cast (Nat.zero_le i₀))
        rw [le_div_iff₀ hz_lo_pos]
        exact h1
      have hA_hi : A ≤ (ω₂ : ℝ) := by
        have hC_lt_B : i₀ * j₀ ≤ m - ω₂.choose 2 := by
          have := hmB_card ▸ hdec.1; omega
        have hB_lt : m - ω₂.choose 2 < (l + 1) * ω₂ := hm_B_eq ▸ hmB₂_lt
        have hC_lt_R : C_prod ≤ ((l : ℝ) + 1) * (ω₂ : ℝ) := by
          dsimp [C_prod]
          exact_mod_cast (hC_lt_B.trans hB_lt.le)
        rw [div_le_iff₀ hz_lo_pos]
        linarith only [hC_lt_R]
      have hA_le_n : A ≤ (n : ℝ) := hA_hi.trans (by exact_mod_cast hω₂_n)
      have hA_nonneg : 0 ≤ A := le_trans (Nat.cast_nonneg k) hA_lo
      have hZ_F2 : G.firstZagrebIndex ≤
          (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * A * (l : ℝ) + A * (l : ℝ) ^ 2 +
            (l : ℝ) * A ^ 2 + 30 * (n : ℝ) ^ 2 := by
        have hωR : (ω₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hω₂_n
        have hZ_conv_A : G.firstZagrebIndex ≤
            (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * (A * ((l : ℝ) + 1)) +
              (A * ((l : ℝ) + 1)) * (A + ((l : ℝ) + 1)) + 20 * (n : ℝ) ^ 2 := by
          change G.firstZagrebIndex ≤
              (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * C_prod + C_prod * (A + ((l : ℝ) + 1)) +
                20 * (n : ℝ) ^ 2 at hZ_conv
          rw [← hAl1] at hZ_conv
          exact hZ_conv
        have hZ_diff : ((ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * (A * ((l : ℝ) + 1)) +
              (A * ((l : ℝ) + 1)) * (A + ((l : ℝ) + 1)) + 20 * (n : ℝ) ^ 2) -
            ((ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * A * (l : ℝ) + A * (l : ℝ) ^ 2 +
              (l : ℝ) * A ^ 2 + 20 * (n : ℝ) ^ 2) =
            2 * (ω₂ : ℝ) * A + A ^ 2 + 2 * A * (l : ℝ) + A := by ring
        have h_bd : 2 * (ω₂ : ℝ) * A + A ^ 2 + 2 * A * (l : ℝ) + A ≤ 10 * (n : ℝ) ^ 2 := by
          have hlR : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast hl
          nlinarith only [hωR, hA_le_n, hA_nonneg, hlR, hnR,
            Nat.cast_nonneg (α := ℝ) ω₂, Nat.cast_nonneg (α := ℝ) l]
        linarith only [hZ_conv_A, hZ_diff, h_bd]
      have hm_err_F2 : |2 * (m : ℝ) - ((ω₂ : ℝ) ^ 2 + 2 * A * (l : ℝ))| ≤ 10 * (n : ℝ) := by
        have hdiff : (2 * (m : ℝ) - ((ω₂ : ℝ) ^ 2 + 2 * A * (l : ℝ))) -
            (2 * (m : ℝ) - ((ω₂ : ℝ) ^ 2 + 2 * C_prod)) = 2 * A := by
          rw [← hAl1]; ring
        have h1 := (abs_le.mp hm_err_C).1
        have h2 := (abs_le.mp hm_err_C).2
        rw [abs_le]
        constructor <;> linarith only [h1, h2, hdiff, hA_nonneg, hA_le_n]
      exact (zagreb_le_of_appendixF2_rect ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn hm_eq_n hl_eq_n hk_eq_n hω₂_n
        (by omega) hA_lo hA_hi hZ_F2 hm_err_F2).trans
        (by nlinarith only [sq_nonneg (n : ℝ)])
    · push Not at hmax_side
      rw [max_eq_right hmax_side.le] at hZ_conv
      have hnw_pos : (0 : ℝ) < ((n - ω₂ : ℕ) : ℝ) := lt_of_lt_of_le hz_lo_pos (hlo_z.trans hhi_z)
      set A : ℝ := C_prod / ((n - ω₂ : ℕ) : ℝ)
      have hAnw : A * ((n - ω₂ : ℕ) : ℝ) = C_prod := div_mul_cancel₀ C_prod hnw_pos.ne'
      have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
      have hA_hi : A ≤ (ω₂ : ℝ) := by
        have hC_le : C_prod ≤ (i₀ : ℝ) * ((n - ω₂ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hhi_z (Nat.cast_nonneg i₀)
        have hi_le : (i₀ : ℝ) ≤ (ω₂ : ℝ) := by exact_mod_cast hi₀
        have h1 : A ≤ (i₀ : ℝ) := (div_le_iff₀ hnw_pos).mpr hC_le
        exact h1.trans hi_le
      have hZ_F4 : G.firstZagrebIndex ≤
          (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * A * ((n - ω₂ : ℕ) : ℝ) +
            A * ((n - ω₂ : ℕ) : ℝ) ^ 2 + ((n - ω₂ : ℕ) : ℝ) * A ^ 2 + 20 * (n : ℝ) ^ 2 := by
        change G.firstZagrebIndex ≤
            (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * C_prod + C_prod * (A + ((n - ω₂ : ℕ) : ℝ)) +
              20 * (n : ℝ) ^ 2 at hZ_conv
        rw [← hAnw] at hZ_conv
        have hid : (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * (A * ((n - ω₂ : ℕ) : ℝ)) +
            (A * ((n - ω₂ : ℕ) : ℝ)) * (A + ((n - ω₂ : ℕ) : ℝ)) + 20 * (n : ℝ) ^ 2 =
            (ω₂ : ℝ) ^ 3 + 2 * (ω₂ : ℝ) * A * ((n - ω₂ : ℕ) : ℝ) +
              A * ((n - ω₂ : ℕ) : ℝ) ^ 2 + ((n - ω₂ : ℕ) : ℝ) * A ^ 2 + 20 * (n : ℝ) ^ 2 := by
          ring
        linarith only [hZ_conv, hid]
      have hm_err_F4 :
          |2 * (m : ℝ) - ((ω₂ : ℝ) ^ 2 + 2 * A * ((n - ω₂ : ℕ) : ℝ))| ≤ 10 * (n : ℝ) := by
        have h2w_eq_C : 2 * A * ((n - ω₂ : ℕ) : ℝ) = 2 * C_prod := by rw [← hAnw]; ring
        rw [h2w_eq_C]
        exact hm_err_C.trans (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      exact zagreb_le_of_appendixF4_boundary ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn hm_eq_n hl_eq_n hn_2ω₂
        hω₂_le hA_nonneg hA_hi hZ_F4 hm_err_F4

/-- Case 2 extremal first Zagreb index bound (`n ≤ 2 * minCleanOmega n m l k`): for
$\rho \in [17/25, 7/10]$, $\alpha \in [1/3, 2/5]$, and $n \ge 200$,
$\phi(n, m, \ell, k) \le \bigl(\alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2}\bigr) n^3 +
50000 n^2$. -/
theorem firstZagrebIndex_le_alpha_beta_case2 {n : ℕ} {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5))
    (hn : 200 ≤ n)
    (hne : (constrainedGraphFamily n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
      ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊).Nonempty)
    (hclean_ne : (cleanShiftedSplitSet n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
      ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊).Nonempty)
    (hcase2 : n ≤ 2 * minCleanOmega n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
      ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊) :
    maxConstrainedZagreb n ⌊ρ * (n.choose 2 : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊
        ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊ ≤
      (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) * (n : ℝ) ^ 3 + 50000 * (n : ℝ) ^ 2 := by
  classical
  set m := ⌊ρ * (n.choose 2 : ℝ)⌋₊
  set l := ⌊α * (n : ℝ)⌋₊
  set k := ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊
  obtain ⟨G, hG_mem, hG_ω⟩ := exists_cleanShiftedSplit_omegaThreshold_eq_max hclean_ne
  have hG_clean : IsCleanShiftedSplit n m l k G := mem_cleanShiftedSplitSet_iff.mp hG_mem
  have hG_ext : G ∈ extremalGraphFamily n m l k := hG_clean.mem_extremalGraphFamily
  have hZ_max : maxConstrainedZagreb n m l k = G.firstZagrebIndex :=
    (mem_extremalGraphFamily_iff.mp hG_ext).2.symm
  rw [hZ_max]
  have hl : l ≤ n := le_of_constrainedGraphFamily_nonempty hne
  have hmin_le : minCleanOmega n m l k ≤ maxCleanOmega n m l k :=
    minCleanOmega_le_maxCleanOmega n m l k
  have hn_2ω₂ : n ≤ 2 * maxCleanOmega n m l k := hcase2.trans (Nat.mul_le_mul_left 2 hmin_le)
  have hω_max : ∀ H : SimpleGraph (Fin n), IsCleanShiftedSplit n m l k H →
      omegaThreshold n l H ≤ omegaThreshold n l G := fun H hH ↦
    hG_ω.symm ▸ omegaThreshold_le_maxCleanOmega (mem_cleanShiftedSplitSet_iff.mpr hH)
  exact firstZagrebIndex_le_alpha_beta_case2_of_G hρ hα hn rfl rfl rfl hl hG_clean hG_ω hω_max
    (hG_ω.symm ▸ hn_2ω₂)

/-- Theorem 1.5 (`arXiv:2510.19681`): for
$\rho \in [17/25, 7/10]$ and $\alpha \in [1/3, 2/5]$,
$I(S_2, \rho, \alpha, 1/5) = \max\{2\rho - 1 + (1 - \rho)^{3/2},
\alpha^3 + (\rho - \alpha^2)\sqrt{\rho + \alpha^2}\}$. -/
theorem asymptoticCherryDensity_eq_of_one_fifth {ρ α : ℝ}
    (hρ : ρ ∈ Set.Icc (17 / 25 : ℝ) (7 / 10))
    (hα : α ∈ Set.Icc (1 / 3 : ℝ) (2 / 5)) :
    asymptoticCherryDensity ρ α (1 / 5) =
      max (2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2))
        (α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)) := by
  rcases hρ with ⟨hρ₁, hρ₂⟩
  rcases hα with ⟨hα₁, hα₂⟩
  have hρ_01 : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hρ₁], by linarith only [hρ₂]⟩
  have hα_01 : α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hα₁], by linarith only [hα₂]⟩
  have hβ_01 : (1 / 5 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hαβ : α + 1 / 5 ≤ 1 := by linarith only [hα₂]
  have hρ_lb : 2 * (1 / 5 : ℝ) - (1 / 5 : ℝ) ^ 2 ≤ ρ := by linarith only [hρ₁]
  have hρ_ub : ρ ≤ 1 - α ^ 2 := by nlinarith only [hρ₂, hα₁, hα₂]
  have h_lb := max_two_le_asymptoticCherryDensity hρ_01 hα_01 hβ_01 hαβ hρ_lb hρ_ub
  set B₁ : ℝ := 2 * ρ - 1 + (1 - ρ) ^ ((3 : ℝ) / 2)
  set B₂ : ℝ := α ^ 3 + (ρ - α ^ 2) * Real.sqrt (ρ + α ^ 2)
  set B : ℝ := max B₁ B₂
  have hB_nonneg : 0 ≤ B := by
    have h1 : 0 ≤ α ^ 3 := by positivity
    have h2 : 0 ≤ ρ - α ^ 2 := by nlinarith only [hρ₁, hα₁, hα₂]
    have h3 : 0 ≤ Real.sqrt (ρ + α ^ 2) := Real.sqrt_nonneg _
    have hB2_nonneg : 0 ≤ B₂ := add_nonneg h1 (mul_nonneg h2 h3)
    exact hB2_nonneg.trans (le_max_right B₁ B₂)
  refine le_antisymm ?_ h_lb
  refine asymptoticCherryDensity_le_of_eventually_zagreb_div_cube hB_nonneg (C := 50000) ?_
  refine Filter.eventually_atTop.mpr ⟨200, fun n hn hne ↦ ?_⟩
  set m := ⌊ρ * (n.choose 2 : ℝ)⌋₊
  set l := ⌊α * (n : ℝ)⌋₊
  set k := ⌊(1 / 5 : ℝ) * (n : ℝ)⌋₊
  have hl : l ≤ n := le_of_constrainedGraphFamily_nonempty hne
  have hω_lb : ∀ G ∈ extremalGraphFamily n m l k, IsOrderedConstrained n m l k G →
      k ≤ omegaThreshold n l G := fun G hG_ext hG_ord ↦
    omegaThreshold_alpha_beta_lb ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ (by omega) hG_ext hG_ord
  have hclean_ne : (cleanShiftedSplitSet n m l k).Nonempty :=
    cleanShiftedSplitSet_nonempty hl hne hω_lb
  by_cases hcase : 2 * minCleanOmega n m l k < n
  · have hm_abs := abs_two_mul_floor_choose_two_sub_le (ρ := ρ) hρ_01.1 n
    have hl_ge_k : k ≤ l := by
      have : (1 / 5 : ℝ) * (n : ℝ) ≤ α * (n : ℝ) := by
        nlinarith only [hα₁, Nat.cast_nonneg (α := ℝ) n]
      exact Nat.floor_mono this
    have hclean_lb : ∀ G, IsCleanShiftedSplit n m l k G →
        k + 2 ≤ omegaThreshold n l G ∧ l + 1 ≤ omegaThreshold n l G := by
      intro G hG_clean
      obtain ⟨hl50, hk5, _⟩ :=
        omegaThreshold_clean_alpha_beta_lb ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn hG_clean
      dsimp only [l, k]
      have h50 : 4 ≤ n / 50 := by omega
      have h5 : 40 ≤ n / 5 := by omega
      exact ⟨by omega, by omega⟩
    have hc1 := firstZagrebIndex_le_of_minCleanOmega_case1 ⟨hρ₁, hρ₂⟩ (by omega) hm_abs hne
      hclean_ne hl_ge_k hclean_lb hcase
    have hB1_le : B₁ ≤ B := le_max_left B₁ B₂
    nlinarith only [hc1, hB1_le, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
      sq_nonneg (n : ℝ)]
  · push Not at hcase
    have hc2 := firstZagrebIndex_le_alpha_beta_case2 ⟨hρ₁, hρ₂⟩ ⟨hα₁, hα₂⟩ hn hne hclean_ne hcase
    have hB2_le : B₂ ≤ B := le_max_right B₁ B₂
    nlinarith only [hc2, hB2_le, pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3,
      sq_nonneg (n : ℝ)]

end Papers.arxiv_2510_19681
